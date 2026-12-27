import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s1872408 : Store4 := (node (node (node (node (node (lf 548871) (lf 14027448525) (lf 113259898847256) (lf 548871)) (node (lf 102815008792731) (lf 1810641) (lf 16241770610) (lf 102815008792731)) (node (lf 12685025453) (lf 68727329415221) (lf 136354072559706) (lf 12685025453)) (node (lf 499769) (lf 3539287) (lf 499769) (lf 499769))) (node (node (lf 11208417415) (lf 8043744303020015894674) (lf 133051376877596) (lf 11208417415)) (node (lf 1302681) (lf 1612345298024710182) (lf 1597626) (lf 1302681)) (node (lf 1466419) (lf 1990875) (lf 1466419) (lf 1466419)) (node (lf 1876169) (lf 3457387) (lf 1876169) (lf 1876169))) (node (node (lf 1204243) (lf 119311441649815) (lf 16644292728) (lf 1204243)) (node (lf 1368103) (lf 9150666052578913616040) (lf 14631329882) (lf 1368103)) (node (lf 16443187381) (lf 3522841) (lf 16443187381) (lf 16443187381)) (node (lf 14564270279) (lf 3375481) (lf 14564270279) (lf 14564270279))) (node (node (lf 100615985488019) (lf 16711884953) (lf 16107462768) (lf 100615985488019)) (node (lf 12416524455) (lf 132506990739664) (lf 13825294414) (lf 12416524455)) (node (lf 136901614297269) (lf 3522881) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027432139) (lf 12214992912) (lf 14027432139) (lf 14027432139)))) (node (node (node (lf 1138823) (lf 16174948559) (lf 10201415704) (lf 1138823)) (node (lf 120407194820755) (lf 63229100089443) (lf 1491011) (lf 120407194820755)) (node (lf 11812593834) (lf 1103514964915290292) (lf 16241279077) (lf 11812593834)) (node (lf 614467) (lf 3473755) (lf 614467) (lf 614467))) (node (node (lf 40133852274697) (lf 14564368595) (lf 1523870) (lf 40133852274697)) (node (lf 352291) (lf 127008761233574) (lf 1523813) (lf 352291)) (node (lf 133602945179827) (lf 1711436585663037532) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834058006599) (lf 3408241) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 12013756563) (lf 118211594469526) (lf 1523747) (lf 12013756563)) (node (lf 100616656707719) (lf 1630361895557480490) (lf 15436636262) (lf 100616656707719)) (node (lf 101717107859607) (lf 3211559) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638143177) (lf 3473785) (lf 15638143177) (lf 15638143177))) (node (node (lf 118208171532423) (lf 1558296054712647706) (lf 1335420) (lf 118208171532423)) (node (lf 15637881001) (lf 1990771) (lf 119861129461846) (lf 15637881001)) (node (lf 1116994424494424216) (lf 3293509) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8707854109071898132620) (lf 9664544784) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 1204363) (lf 8855378520966094717072) (lf 11678220316) (lf 1204363)) (node (lf 8043618171440365453450) (lf 958565) (lf 14631223386) (lf 8043618171440365453450)) (node (lf 3288702993) (lf 1693419988130136120) (lf 133056342933606) (lf 3288702993)) (node (lf 1663171) (lf 3514795) (lf 1663171) (lf 1663171))) (node (node (lf 11476885643) (lf 16443449557) (lf 14362591318) (lf 11476885643)) (node (lf 1466531) (lf 66527500754985) (lf 16107651184) (lf 1466531)) (node (lf 8929061900174174208146) (lf 3162371) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211393167559) (lf 3539313) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 29139004497941) (lf 66526426767385) (lf 13825761358) (lf 29139004497941)) (node (lf 127005338427527) (lf 68726792478765) (lf 16241942642) (lf 127005338427527)) (node (lf 101167352135830) (lf 3309867) (lf 101167352135830) (lf 101167352135830)) (node (lf 58829979639883) (lf 3391869) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 7896026202252887867526) (lf 990912328639266970) (lf 1597614) (lf 7896026202252887867526)) (node (lf 96218878664843) (lf 1666395090623021106) (lf 14362165334) (lf 96218878664843)) (node (lf 12550824107) (lf 3440975) (lf 12550824107) (lf 12550824107)) (node (lf 114363102478534) (lf 85772107743256) (lf 114363102478534) (lf 114363102478534)))) (node (node (node (lf 1597587) (lf 63228026216531) (lf 113260167282716) (lf 1597587)) (node (lf 14832345243) (lf 2007269) (lf 16241836146) (lf 14832345243)) (node (lf 132503030849709) (lf 136905574121688) (lf 1015914) (lf 132503030849709)) (node (lf 11953940565911115726914) (lf 3506535) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 24740957921293) (lf 1540279456911474710) (lf 15436333158) (lf 24740957921293)) (node (lf 1482921) (lf 136904835915977) (lf 13825065027) (lf 1482921)) (node (lf 12416622771) (lf 3449251) (lf 12416622771) (lf 12416622771)) (node (lf 8486430125394151096454) (lf 3473779) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 100615582834835) (lf 136903762043081) (lf 15435874339) (lf 100615582834835)) (node (lf 3825541159) (lf 62129722695761) (lf 117661569302606) (lf 3825541159)) (node (lf 3825639449) (lf 3326259) (lf 3825639449) (lf 3825639449)) (node (lf 981896882577490058) (lf 3539325) (lf 981896882577490058) (lf 981896882577490058))) (node (node (lf 1269787) (lf 14832853197) (lf 1876142) (lf 1269787)) (node (lf 7315234859) (lf 68727597867123) (lf 15369715802) (lf 7315234859)) (node (lf 1548349) (lf 3408215) (lf 1548349) (lf 1548349)) (node (lf 1712209) (lf 12215058456) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 548875) (lf 132505178595533) (lf 117657945423896) (lf 548875)) (node (lf 102814874558611) (lf 1777873) (lf 16644423800) (lf 102814874558611)) (node (lf 15906250925) (lf 112434528969722038816768052) (lf 15435874405) (lf 15906250925)) (node (lf 466993) (lf 3359067) (lf 466993) (lf 466993))) (node (node (lf 13355901063) (lf 8929188018558074372242) (lf 1335454) (lf 13355901063)) (node (lf 1302673) (lf 128108608413863) (lf 13825949774) (lf 1302673)) (node (lf 1378130076700524562) (lf 1990843) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1745101) (lf 3539307) (lf 1745101) (lf 1745101))) (node (node (lf 10403111059) (lf 118761685926086) (lf 1294460) (lf 10403111059)) (node (lf 1324080283297005574) (lf 59930565173323) (lf 827459) (lf 1324080283297005574)) (node (lf 16443220149) (lf 3522845) (lf 16443220149) (lf 16443220149)) (node (lf 15638012103) (lf 3408249) (lf 15638012103) (lf 15638012103))) (node (node (lf 118208171532435) (lf 1794139) (lf 16241279011) (lf 118208171532435)) (node (lf 15637749927) (lf 132506990739632) (lf 133054732320846) (lf 15637749927)) (node (lf 101717107875993) (lf 3547567) (lf 101717107875993) (lf 101717107875993)) (node (lf 14832738507) (lf 12483428368) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 1204359) (lf 14027448465) (lf 133051108442136) (lf 1204359)) (node (lf 102815008776331) (lf 1035953273856082082) (lf 1597622) (lf 102815008776331)) (node (lf 11812593830) (lf 2039929) (lf 1876092) (lf 11812593830)) (node (lf 680003) (lf 3490139) (lf 680003) (lf 680003))) (node (node (lf 1138699) (lf 14832804051) (lf 1294403) (lf 1138699)) (node (lf 417827) (lf 1908841) (lf 1876154) (lf 417827)) (node (lf 102816619585683) (lf 1711436585663037500) (lf 102816619585683) (lf 102816619585683)) (node (lf 56630687948871) (lf 3441009) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14161240211) (lf 1777753) (lf 1523875) (lf 14161240211)) (node (lf 127005875314855) (lf 1941613) (lf 868419) (lf 127005875314855)) (node (lf 100617327796375) (lf 3326247) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663051) (lf 3187075) (lf 1663051) (lf 1663051))) (node (node (lf 118209782210711) (lf 1558296054712582170) (lf 1491118) (lf 118209782210711)) (node (lf 1400875) (lf 1666395641519816786) (lf 14362124374) (lf 1400875)) (node (lf 12685107379) (lf 3342661) (lf 12685107379) (lf 12685107379)) (node (lf 1695823) (lf 131951059927056) (lf 1695823) (lf 1695823)))) (node (node (node (lf 1335435) (lf 1728595) (lf 12215091228) (lf 1335435)) (node (lf 1286173) (lf 1876195) (lf 15436529766) (lf 1286173)) (node (lf 3288670225) (lf 1693419987324829752) (lf 15436054630) (lf 3288670225)) (node (lf 1728707) (lf 3359079) (lf 1728707) (lf 1728707))) (node (node (lf 13624369291) (lf 16443482325) (lf 14631026778) (lf 13624369291)) (node (lf 1859747) (lf 108807751488355205353373736) (lf 16241868914) (lf 1859747)) (node (lf 1482805) (lf 3187075) (lf 1482805) (lf 1482805)) (node (lf 127007486189767) (lf 3359091) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 46731190542357) (lf 14564384981) (lf 14362001443) (lf 46731190542357)) (node (lf 127005875298439) (lf 132507057627309) (lf 16643981379) (lf 127005875298439)) (node (lf 101167352037526) (lf 3162419) (lf 101167352037526) (lf 101167352037526)) (node (lf 113813212455051) (lf 3416479) (lf 113813212455051) (lf 113813212455051))) (node (node (lf 48929945346069) (lf 1810525) (lf 13825851470) (lf 48929945346069)) (node (lf 102815948431499) (lf 16309313715) (lf 133055269191766) (lf 102815948431499)) (node (lf 12550824091) (lf 3457359) (lf 12550824091) (lf 12550824091)) (node (lf 13960339658) (lf 10604445720) (lf 13960339658) (lf 13960339658)))) (node (node (node (lf 873787397950750854) (lf 50033618214931) (lf 117658213859356) (lf 873787397950750854)) (node (lf 10671579287) (lf 1612345848116297798) (lf 16644489336) (lf 10671579287)) (node (lf 132503030849705) (lf 136905574121656) (lf 133057014022256) (lf 132503030849705)) (node (lf 1646787) (lf 3342697) (lf 1646787) (lf 1646787))) (node (node (lf 43431850270731) (lf 1540279456911376406) (lf 1294442) (lf 43431850270731)) (node (lf 1482925) (lf 136905372803273) (lf 13826023502) (lf 1482925)) (node (lf 12685058227) (lf 3482023) (lf 12685058227) (lf 12685058227)) (node (lf 8486466154191170060422) (lf 3506547) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 100615985504407) (lf 16711885013) (lf 15436374118) (lf 100615985504407)) (node (lf 7046766631) (lf 1657386792527921200) (lf 119860592590926) (lf 7046766631)) (node (lf 3825541145) (lf 3350935) (lf 3825541145) (lf 3825541145)) (node (lf 6241755211) (lf 3383707) (lf 6241755211) (lf 6241755211))) (node (node (lf 50029725442067) (lf 14832803997) (lf 15436464230) (lf 50029725442067)) (node (lf 7315234829) (lf 66528306159701) (lf 126458467762266) (lf 7315234829)) (node (lf 8389107741) (lf 3424599) (lf 8389107741) (lf 8389107741)) (node (lf 44535523155985) (lf 12483493912) (lf 44535523155985) (lf 44535523155985))))) (node (node (node (node (lf 548883) (lf 14027448521) (lf 119856968712216) (lf 548883)) (node (lf 102814874558603) (lf 14765719760) (lf 1425532) (lf 102814874558603)) (node (lf 96768768688294) (lf 136905641320629) (lf 868453) (lf 96768768688294)) (node (lf 175925887434800) (lf 3391835) (lf 175925887434800) (lf 175925887434800))) (node (node (lf 13356032135) (lf 8929206032956583854226) (lf 1425566) (lf 13356032135)) (node (lf 1335331) (lf 127558852821190) (lf 14362820694) (lf 1335331)) (node (lf 102816619602099) (lf 1794235) (lf 102816619602099) (lf 102816619602099)) (node (lf 1026937276964864194) (lf 3285391) (lf 1026937276964864194) (lf 1026937276964864194))) (node (node (lf 12013723795) (lf 118761685926038) (lf 1425571) (lf 12013723795)) (node (lf 100617059377319) (lf 1630362445917470794) (lf 1876163) (lf 100617059377319)) (node (lf 101717107957927) (lf 3178789) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564335817) (lf 3424633) (lf 14564335817) (lf 14564335817))) (node (node (lf 118209782145171) (lf 51133398278219) (lf 16241680498) (lf 118209782145171)) (node (lf 12416589993) (lf 132506990543024) (lf 136353267253326) (lf 12416589993)) (node (lf 136901614297257) (lf 3178821) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906480331) (lf 117657408552976) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 1335431) (lf 16174948557) (lf 10604478492) (lf 1335431)) (node (lf 120407194820747) (lf 1089996469384528034) (lf 13825917006) (lf 120407194820747)) (node (lf 11745444006) (lf 1693419988130267224) (lf 15435907174) (lf 11745444006)) (node (lf 811075) (lf 3539291) (lf 811075) (lf 811075))) (node (node (lf 2885804043) (lf 16443416787) (lf 1597598) (lf 2885804043)) (node (lf 1368227) (lf 66528037642343) (lf 15436562534) (lf 1368227)) (node (lf 133603213631667) (lf 1711436585662906428) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834057990151) (lf 3457393) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 14161436819) (lf 48934106505241) (lf 1597475) (lf 14161436819)) (node (lf 100617059360903) (lf 68727060930667) (lf 1597546) (lf 100617059360903)) (node (lf 828762948696850582) (lf 3162411) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 58829174317131) (lf 3219847) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 118209782145159) (lf 1558295504352788506) (lf 1523886) (lf 118209782145159)) (node (lf 1342096881098178570) (lf 1666395641519816754) (lf 15369683030) (lf 1342096881098178570)) (node (lf 12685107355) (lf 3359055) (lf 12685107355) (lf 12685107355)) (node (lf 1504246261309063238) (lf 133050571571216) (lf 1504246261309063238) (lf 1504246261309063238)))) (node (node (node (lf 1597579) (lf 50033618231379) (lf 12483526684) (lf 1597579)) (node (lf 10478164998020038606868) (lf 1908965) (lf 1491050) (lf 10478164998020038606868)) (node (lf 7583703057) (lf 136905641238745) (lf 16241279082) (lf 7583703057)) (node (lf 1859779) (lf 3408231) (lf 1859779) (lf 1859779))) (node (node (lf 13624500363) (lf 1761367) (lf 1294437) (lf 13624500363)) (node (lf 10773348927599370633250) (lf 136905372803303) (lf 16644522104) (lf 10773348927599370633250)) (node (lf 7852171315) (lf 3260675) (lf 7852171315) (lf 7852171315)) (node (lf 127008023109831) (lf 3391859) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1237015) (lf 14564384969) (lf 14362632278) (lf 1237015)) (node (lf 8486285992611741450374) (lf 130307430383788) (lf 16644595832) (lf 8486285992611741450374)) (node (lf 100617260679318) (lf 3195187) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410282221707) (lf 3441021) (lf 120410282221707) (lf 120410282221707))) (node (node (lf 10330573028832560988180) (lf 68725718605853) (lf 14362722390) (lf 10330573028832560988180)) (node (lf 102816082649227) (lf 1099011914909499570) (lf 136353804124246) (lf 102816082649227)) (node (lf 12550758555) (lf 3539279) (lf 12550758555) (lf 12550758555)) (node (lf 13960339654) (lf 10939990040) (lf 13960339654) (lf 13960339654)))) (node (node (node (lf 1105927) (lf 63228026183699) (lf 126454307012636) (lf 1105927)) (node (lf 10671571094) (lf 1612345848116297766) (lf 1491068) (lf 10671571094)) (node (lf 132503030849681) (lf 136905573990584) (lf 16241361010) (lf 132503030849681)) (node (lf 1679561) (lf 3359083) (lf 1679561) (lf 1679561))) (node (node (lf 43431850270727) (lf 1540278906820018198) (lf 16107421808) (lf 43431850270727)) (node (lf 1876141) (lf 8855486620552901755048) (lf 14362001475) (lf 1876141)) (node (lf 16443154611) (lf 3547567) (lf 16443154611) (lf 16443154611)) (node (lf 7047094345) (lf 3309941) (lf 7047094345) (lf 7047094345))) (node (node (lf 118208171548823) (lf 14564368537) (lf 868387) (lf 118208171548823)) (node (lf 7046897705) (lf 1657386792527724592) (lf 15369617486) (lf 7046897705)) (node (lf 8120639513) (lf 3408193) (lf 8120639513) (lf 8120639513)) (node (lf 7315628109) (lf 10604380176) (lf 7315628109) (lf 7315628109))) (node (node (lf 50029725442059) (lf 995415378645057692) (lf 1425514) (lf 50029725442059)) (node (lf 11879686315) (lf 66528306159669) (lf 14630600794) (lf 11879686315)) (node (lf 103916399665309) (lf 3473751) (lf 103916399665309) (lf 103916399665309)) (node (lf 44535523123217) (lf 10201096216) (lf 44535523123217) (lf 44535523123217))))) (node (node (node (node (lf 9518817198302440800262) (lf 132505178595529) (lf 126454038577176) (lf 9518817198302440800262)) (node (lf 102815008776339) (lf 1859683) (lf 1523894) (lf 102815008776339)) (node (lf 96768768688294) (lf 136905641074869) (lf 16108003440) (lf 96768768688294)) (node (lf 581699) (lf 3440987) (lf 581699) (lf 581699))) (node (node (lf 13745036271623) (lf 7852433429) (lf 1491102) (lf 13745036271623)) (node (lf 319523) (lf 127558852821158) (lf 14631256154) (lf 319523)) (node (lf 100617462112403) (lf 16242131130) (lf 100617462112403) (lf 100617462112403)) (node (lf 1630279) (lf 3375473) (lf 1630279) (lf 1630279))) (node (node (lf 14161207443) (lf 118761685827734) (lf 1491107) (lf 14161207443)) (node (lf 127005338443943) (lf 1630362445917470762) (lf 15435874371) (lf 127005338443943)) (node (lf 101717107957911) (lf 3309861) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638077641) (lf 3449251) (lf 15638077641) (lf 15638077641))) (node (node (lf 100615985488007) (lf 1558296054712647754) (lf 16644333688) (lf 100615985488007)) (node (lf 15637815465) (lf 132506722107568) (lf 13825441870) (lf 15637815465)) (node (lf 833265998702641304) (lf 3227973) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15906513101) (lf 126453501706256) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1597575) (lf 16174948553) (lf 10940022812) (lf 1597575)) (node (lf 120409073901723) (lf 860261) (lf 14362787926) (lf 120409073901723)) (node (lf 1450033) (lf 1693419988130267192) (lf 131956831289446) (lf 1450033)) (node (lf 1630403) (lf 3318163) (lf 1630403) (lf 1630403))) (node (node (lf 10403029131) (lf 14832836821) (lf 13825720398) (lf 10403029131)) (node (lf 1400995) (lf 66527500755017) (lf 1523818) (lf 1400995)) (node (lf 133602945163411) (lf 1711436585126035516) (lf 133602945163411) (lf 133602945163411)) (node (lf 56630151012359) (lf 3482023) (lf 56630151012359) (lf 56630151012359))) (node (node (lf 15944596496403) (lf 66526426882073) (lf 1597603) (lf 15944596496403)) (node (lf 127005875364007) (lf 68726792478797) (lf 16107724912) (lf 127005875364007)) (node (lf 101167352135846) (lf 3244331) (lf 101167352135846) (lf 101167352135846)) (node (lf 58829979623499) (lf 3375485) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 7895918115861830975622) (lf 121510733373595) (lf 1425475) (lf 7895918115861830975622)) (node (lf 102816082665643) (lf 1666395641519685682) (lf 126458199326806) (lf 102816082665643)) (node (lf 102816351084699) (lf 3408207) (lf 102816351084699) (lf 102816351084699)) (node (lf 1504245711217672206) (lf 136349106503696) (lf 1504245711217672206) (lf 1504245711217672206)))) (node (node (node (lf 1335443) (lf 63228026200147) (lf 13087506460) (lf 1335443)) (node (lf 10478164998020038606860) (lf 1941733) (lf 16107618416) (lf 10478164998020038606860)) (node (lf 97318524526737) (lf 136904835801273) (lf 16643981418) (lf 97318524526737)) (node (lf 598083) (lf 3457383) (lf 598083) (lf 598083))) (node (node (lf 15944059559947) (lf 1540279456911474758) (lf 1876126) (lf 15944059559947)) (node (lf 1417385) (lf 132506789404873) (lf 1523836) (lf 1417385)) (node (lf 7852171285) (lf 3293443) (lf 7852171285) (lf 7852171285)) (node (lf 7896134315035445444742) (lf 3424627) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 47830433718291) (lf 16711885015) (lf 14631067738) (lf 47830433718291)) (node (lf 8486322021408760414342) (lf 1974385) (lf 1597564) (lf 8486322021408760414342)) (node (lf 1515577) (lf 3277107) (lf 1515577) (lf 1515577)) (node (lf 120410416439435) (lf 3473789) (lf 120410416439435) (lf 120410416439435))) (node (node (lf 10330573028832560988168) (lf 14832853205) (lf 14631157850) (lf 10330573028832560988168)) (node (lf 837764100167843978) (lf 2007157) (lf 14362312790) (lf 837764100167843978)) (node (lf 846779546229620890) (lf 3359063) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 13893189830) (lf 11678187544) (lf 13893189830) (lf 13893189830)))) (node (node (node (lf 1543626759) (lf 120410953375891) (lf 10469851164) (lf 1543626759)) (node (lf 1302685) (lf 1612345848116068390) (lf 1523779) (lf 1302685)) (node (lf 1080961228892078224) (lf 136904768684216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1745097) (lf 3391851) (lf 1745097) (lf 1745097))) (node (node (lf 14027202705) (lf 119311441748119) (lf 16241639538) (lf 14027202705)) (node (lf 1026919682631073954) (lf 9150634525732254580904) (lf 14362894422) (lf 1026919682631073954)) (node (lf 12685090997) (lf 3383707) (lf 12685090997) (lf 12685090997)) (node (lf 14027399367) (lf 3252619) (lf 14027399367) (lf 14027399367))) (node (node (lf 118209782161559) (lf 16711885001) (lf 1335402) (lf 118209782161559)) (node (lf 11879653543) (lf 1657386792259289136) (lf 126457662455886) (lf 11879653543)) (node (lf 101717107974297) (lf 3473729) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315496973) (lf 11678122000) (lf 7315496973) (lf 7315496973))) (node (node (lf 87421711769739) (lf 1810649) (lf 16107552880) (lf 87421711769739)) (node (lf 12684992683) (lf 68727329415253) (lf 133055537627226) (lf 12684992683)) (node (lf 103915929829532) (lf 3490135) (lf 103915929829532) (lf 103915929829532)) (node (lf 62127843434513) (lf 13087473688) (lf 62127843434513) (lf 62127843434513))))))
set_option maxRecDepth 65536 in
private def p1872408 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6a28fc11507bd 0x692290c187031a 0x6fc0f94523838a 0xf6c1c9452583ee) (w 0xc3c19d83c88727 0xcf41b043c9872e 0xf141e383aa867b 0xeae1c983c086c3)) (q (w 0x2d41b4838f068d 0xcec1cb43478332 0xa72293c2a1072f 0x38c16043c98792) (w 0x7d40f085228a53 0x14ae1ed83a68a47 0xd4a291c52303ed 0x1ac04e43538796))) (q (q (w 0x6e410181a48a5b 0x33c1534203837e 0x12fc22a801a8a5f 0x14ce19f83ce8a63) (w 0xe0a1b9c3af06e5 0x115c00d453587b6 0x14d41e744578982 0x11a426b801a8a6f)) (q (w 0x1284225801a88d3 0x80610081a48897 0xdda1bdc3c706f5 0x135e1e0837787b6) (w 0x111e24584470035 0x55229cc37b06e1 0xf4c1e8453b819e 0x13b422a80be8a7b)))) (q (q (q (w 0x13b61b2819888ab 0x55229fc08f0139 0x115a2a0c0ad0162 0x150e047808b010e) (w 0x9222a2c08b0139 0xe122a3c18f0326 0x15261bc838587a6 0x864219454b84d2)) (q (w 0xe5c1be454d887e 0x15460c781ba8a9f 0xd42a9c0cf0219 0x6ee0fa81f30376) (w 0x1556288821909f5 0x153619283230a99 0x155e208817b0909 0x111622284710035))) (q (q (w 0x15062a385410035 0x114625d84510035 0x156621f82890875 0x3522adc0f50211) (w 0x71c15f40d5815a 0xc6a2aec2e505c6 0x5422afc2950532 0x16602c85618256)) (q (w 0xe7219dc33b0759 0xf1c1db439d87b6 0xede1ed83b2875b 0x14cc1d943c7874e) (w 0xf6e1e083128767 0xf14196833907a9 0xa5e14b82d48673 0xd1416ac3cb0661))))) (q (q (q (q (w 0x11021e2c0b5000e 0xf4c1da43d585f2 0xbb41db83c08a67 0xed41e983948ac7) (w 0x159617882a1076b 0x1a1eac3d50885 0x1542198c3330662 0x14f41d44333837e)) (q (w 0x15a601181f48acf 0xcce0fb833303e5 0x27207bc0fd01ed 0x14ac1b6456b80aa) (w 0x14ae1d783a086db 0x3fe07f81010211 0xe7a2b6c0df0211 0x8b4111439f87a6))) (q (q (w 0x15c617c84e68adf 0x112a2b9c2090509 0xb3419745758112 0x15e61bb83a68aef) (w 0x9140d882530349 0xb3416e41b18492 0x35407081508af7 0x8401282488afb)) (q (w 0x160605d811e8aff 0xb8417280e7057d 0x94c12a81a4857f 0x160e12f81a484ab) (w 0xc6418f81410611 0x161e12783108b0b 0xc6418e80e90579 0x162e073831e8b13)))) (q (q (q (w 0x434078811f01ca 0x814100458d8216 0x8160c781f68403 0x6a2c7c0e101a9) (w 0x8121fac3ff07ea 0xf3c19742058322 0xb541b2433f867e 0x9c16ac199000e)) (q (w 0x1dc029804f0052 0x83c0d2402780ea 0x14e09681548053 0xa2a03ac2ab0635) (w 0x7040db40778526 0x99c19f8382841f 0x86c10a82d48517 0xb5612d85828437))) (q (q (w 0xe22014c20d0051 0xb2413383a1075e 0xd962b6810c867f 0x3521c1c03303e5) (w 0xdac0cc40df81be 0xdfe1c8837e86d7 0xcba1d0c0a10849 0xebe13a83d307a2)) (q (w 0xf460d3824b0485 0xa6a1e9c22d0b11 0x32c15343ff855a 0xd9e1b381988197) (w 0xa941538025036d 0xa9429482a88adb 0x160e15a83188a53 0x6622c8c0e30579)))))) (q (q (q (q (q (w 0xe441c5419986d2 0x93c1d083f686d3 0x1094035846a8717 0x11ec1ff847e8723) (w 0x164e0d581ec87ff 0xa722cac2b505c1 0x2cc03b45978182 0x4c6058813080ef)) (q (w 0xc22110c1930441 0x2cc14642998532 0x6de0c781b6851b 0x88a112c1930449) (w 0x2b406b42238326 0x6e60c781b881af 0xaf20c8c19103b1 0xa5416041d9852a))) (q (q (w 0x64e0c9856e857b 0x83a07bc0af01ed 0xa3c159420f831e 0xb0614883028567) (w 0x30a055c0ab0245 0x2a407640a7814e 0x3b60c782028187 0x6c2091c0150375)) (q (w 0x62c10d41b18a8e 0x80e19b80068377 0x2d2003c335000d 0xd8c1a040b5868a) (w 0xc0e1b183428437 0xd52184c3cb0699 0xefc1b34335879a 0x1e1d28006866f)))) (q (q (q (w 0x662101c38f0405 0xd6c1a54199871e 0xd0e1ad83588683 0x6a056c0ad0035) (w 0x29400d40b38166 0x2be057801a814b 0x6a058c0b10035 0x116c00d43458846)) (q (w 0xd36232801a8697 0x6a1aac4610035 0x119c00d4359881e 0x6e22f801a86b7) (w 0x2fa006c00d017d 0x5c05f40138026 0x2fe22780be802f 0xa3203bc19500ed))) (q (q (w 0x654059428d8526 0x29622680a48167 0xd1205fc4c5017d 0x13241a54293885a) (w 0xd2e268834c868b 0xd621a6c4cf06a9 0x13541ad4355882e 0x6e266801a86b3)) (q (w 0x164a091c0090245 0xe141b7435b83a2 0x8241ad847286c7 0xc8c236436783f2) (w 0x4c00680b0871f 0xabc1588346874b 0xd1e29c81ee8563 0xa5a1dfc0a30849))))) (q (q (q (q (w 0x40e17082e70206 0xb721e5c2750515 0x82e0fc820b0a3e 0xcaa110c0470441) (w 0x24216ec2dd0ace 0xecc19443cd8016 0xbe414482cd05d6 0x103e03180ae8767)) (q (w 0xd9c1b1c36304cd 0x82423981d10432 0x105e29e839486cf 0xa2416683ff0652) (w 0x108e29b826887ff 0x10b616681d10515 0xa6c13383690731 0x11f21b4c1d10356))) (q (q (w 0xbe41ff43b38766 0x69c23e847b08fe 0xecc10c84750486 0x8da1d9c47f08f6) (w 0x69c1e783770716 0xa3416685290652 0x11e4238821908fa 0xe3c240848305f2)) (q (w 0xb3423e43ff88fe 0xe44122444d8652 0xffc22dc475089f 0xe3c24084830766) (w 0x11dc115822f04e6 0x11e40d2848504ee 0xb0c19443b388e2 0xb0e29e826705d6)))) (q (q (q (w 0xf041e18535076e 0xe2c186432985f2 0xa0408182ab0652 0x9cc23a821908fa) (w 0x120c17c827708ee 0x694242838f0902 0x113c1d9847108f2 0x11e40d2822b045e)) (q (w 0xcf40c2428188e2 0xcbc28f830d87b2 0x121421285570146 0x11fc23e82cd02ae) (w 0x7d2194c48504e6 0x6441c5c0090aa2 0xd9c1b4847303e6 0x160c23d847d0512))) (q (q (w 0x9cc23a82190652 0x120413b847704f6 0xc64155831d071e 0x69411782330502) (w 0x8ac227847108f2 0x11c423c81a5045e 0x8be04f84248457 0x9de03380610889)) (q (w 0x5ec13dc3390621 0xbaa140c2f904ea 0x14ac1be43298a66 0x6ac1448237058a) (w 0x121219cc21903a2 0x8bc20842818502 0x93c140c15d0502 0xe861d083f70767))))))) (q (q (q (q (q (q (w 0x116a1ecc1d108f9 0xd8c0f643ff8742 0x12140d381d104ea 0x113e1c8824708fa) (w 0x11cc212809f0822 0xffc109828503f2 0x8ac24183a108ea 0x113222dc38f0902)) (q (w 0x1e417c82750846 0x10441c8809d090a 0x15cc23f8425013e 0x84c1d0847508b6) (w 0xe3c240848307fe 0xc9423643a18456 0xe861d083ff88ee 0xffa226c2f90909))) (q (q (w 0x92c12e83f70502 0x11c423c81a50742 0x9761c784810906 0xd9c23d82b50ad9) (w 0xe3c2408471046a 0xe4410982448503 0x9d41408475089e 0x1214212809f0822)) (q (w 0xefc108847d051a 0x11e40d2825b071e 0xa1423981f908e2 0x11c423c81a504b6) (w 0xeba140c25d0456 0x27c1d484110aae 0x121416684250416 0xa042b9847f08fa)))) (q (q (q (w 0x69412d822b050a 0xffc12e847108f2 0x90c02382248417 0x76c1624047848e) (w 0xac19841db83ba 0xaa40e182a683bb 0x9760d582368457 0xa060ce82b70205)) (q (w 0x4c215bc12d029d 0xd9e0aa81530272 0xc721d0c06701a6 0xae415243a98496) (w 0x67c15d85848573 0x7760ee84ec875f 0xefe0cf81c70b09 0xc2605a83090185))) (q (q (w 0x82a1ffc1610639 0xa62227c19f0346 0x97222dc1d90172 0xc141ff425d8432) (w 0x117e07381d887ff 0xb02230c2f90659 0x5420ccc199077a 0x70c08142c180b6)) (q (w 0x40e103819d03ea 0x892103c3570155 0xdfc1dd43578452 0xef617b82ee8777) (w 0x8e20d9c1b30571 0x86411b42398432 0x99c2a4823c8573 0x119e127848288cb))))) (q (q (q (q (w 0xd6a1a1c34306d5 0xde21b1c1d106c6 0xad415243298652 0x1316118829886d7) (w 0x126a26ac1430635 0x47408444ed82ba 0x147e08c8108823b 0x14a60348063088d)) (q (w 0x35e1b280d70219 0xae615c82190a95 0x3de08580f70219 0xf6a110c2290441) (w 0x7840c843db86ee 0x6ac1a3825c83c3 0x22c0438446868f 0xc4c1d5829e8a6f))) (q (q (w 0x16221d5c15d055a 0xbaa22dc58508b6 0x14e615083b5876a 0x2c22a4c357048d) (w 0x7840fa40b1808a 0x7040dc41e183ee 0x54a2a5c249048a 0x2b4086456f819e)) (q (w 0x7940f94583815e 0xa82076c0ed057e 0x2342ba41e5834e 0x15d62a48248857f) (w 0x7ca2c2c2ab0539 0xe7c1ca458983a6 0xc6a2c9c2a10592 0x18429845858b0a)))) (q (q (q (w 0x44038459980ce 0x166404e40718012 0x53c03380b08b37 0x70c2a8459d82a6) (w 0xa0c2c482d48b3f 0x168e0e085508b43 0x97e12f827d0509 0xf122d2c1750219)) (q (w 0x25201bc0370072 0xbb201cc07b009e 0x7fc16f43c58512 0xa1404c827c85bf) (w 0x30c10183508133 0x4c006844a8407 0x4c14943518956 0x4322d3c437001a))) (q (q (w 0x169c07e8177028a 0x3f40bb45a98852 0x10a42d480170256 0x5c2d345a9886e) (w 0xc342bb45a7886e 0x4322d5c17b04ea 0x21414985ad819a 0x10ec21985ab081a)) (q (w 0x10322d7c3250886 0x10ec21980830b56 0x10f419285af0886 0x3f408081190b52) (w 0x169c2148157021e 0x15641ea83c88b53 0xf262208323087e 0x169c07785a90211)))))) (q (q (q (q (q (w 0x158c18745a98852 0x4b421f855907aa 0x10922b1c4410242 0x109c0b1815f0b52) (w 0xb9c0f3829682bf 0x2840af416385c6 0x79e043809c82bf 0xa5e0d582190a71)) (q (w 0x41a0dbc22b036d 0xe22173c0e501c2 0x12ac00b45a98a4e 0x5a22d8c0870b5f) (w 0x94c07645b384ae 0x12d41d584b10362 0xfec25685b102c2 0x384060815f0956))) (q (q (w 0x33c0dc81a70496 0x9140e0804902aa 0x3b6035804b0492 0x57c07680bb0b65) (w 0x914024815501c2 0x11b403585410096 0x67c0df80988097 0x33c12381b9033a)) (q (w 0x12c046806b08da 0x7440bd83ca8133 0x7a416584af096e 0x264141827f04aa) (w 0x12ac20a84a70946 0xcc2a3854b0426 0x12c046802f00fe 0xbe23680cf00d6)))) (q (q (q (w 0x2f40b483d30401 0x824122811f0176 0x1494084803f0506 0x11b4067802f0706) (w 0xcc018854702be 0xbe070806b0096 0xc4017810d08d9 0xc34230402f8096)) (q (w 0xbe017852c807f 0x2423680cd01ed 0x5da017c487005e 0xb9c0b38139027e) (w 0x1ac04d844701ea 0x12e017815f00d2 0x1fe2bf80250a91 0x2740478323021a))) (q (q (w 0x274045844702ea 0x43204cc02f0096 0x2f6066815502de 0x27404580990a82) (w 0x272025c02f0096 0xbc025808700c6 0x26603585408097 0x3b604385410a6d)) (q (w 0x2720b4c0cd02a9 0x1fc2a0416d82da 0x79c0b681770116 0x12c235814500d6) (w 0x5b60178323064a 0x55401781730a59 0x5b4025846b00d6 0x12c296846a82db))))) (q (q (q (q (w 0xbe017816d02ea 0x138a025c3230931 0xc8c2ba416d8ae2 0x6c6144849282eb) (w 0x6fe0ce819f04f9 0x169a0f4c0210215 0x1642129c11b0232 0x95618d831d0392)) (q (w 0x8c40cf8591063d 0x10e213ec2550532 0x384085427f853a 0xa4140428381ca) (w 0xa120cdc19f0336 0x74413542818052 0xc361da829a85cf 0x11921a9c3530169))) (q (q (w 0x93c1fd43ab8432 0x93c1ac43b5896a 0x134098435987ea 0x67c0d182108797) (w 0x23405641a3850a 0x4f40a742118112 0x151e2a0853087a7 0x9c22a4c0650525)) (q (w 0xa720eac27903aa 0x15c61dc8279872e 0x4c220bc4170539 0x1160a9814f008a) (w 0x30411c854f0539 0xc5c0a8814f00aa 0x109c2ac824b0556 0xeec178413185d2)))) (q (q (q (w 0x42a18bc2190472 0x151a1ddc0e701c6 0x1ac296808b010e 0x6740c885248a8f) (w 0x90c0e1831e833b 0x158603085608a4b 0x74414485a904d9 0x15d610c81ab099a)) (q (w 0xc8c06784d1068a 0x14c410284bb0a6e 0x150c04380ed015a 0x3b606080790116) (w 0x153c11e44d1813a 0x14c614482190542 0x15fe056820508a1 0x882146c1950519))) (q (q (w 0x1ac2cc4221847e 0xe9600b83a4847f 0xd42036c06d02d1 0x6841d743518b5e) (w 0x1646296859a875f 0xe8212cc2590a49 0xa440cc43a18016 0x80e05482028333)) (q (w 0xac212ac55f04a9 0x2fc1d2428f851e 0x5d619281748523 0x642158c1150b55) (w 0xd9a0c8c03304de 0x6d406b426f819a 0xd9e230849a836b 0xd1a1d2c0090799)))))))) (q (q (q (q (q (q (q (w 0x1342a5434783a2 0x13601781510a82 0xf3627381ab0a25 0x1572292c1b9048d) (w 0x9522a0c0cf018a 0x4bc0aa4255819e 0x6742a8412f80c2 0xc4084419d83c2)) (q (w 0xa9c11582bc8063 0xab41ed823a8457 0xad418d42bd8356 0x167406680ac87b7) (w 0x18403385828aa3 0x7060e082848abb 0x4f618d813d02a1 0x532142c0170b05))) (q (q (w 0xaa20a6c0cd00ce 0xbe427b41b7836e 0x744164459989e6 0x167601781508b37) (w 0xcaa02fc05f02a1 0x105e1668289082e 0xa622d4c1250521 0x7fc27145ab845a)) (q (w 0xf1c16d45af87da 0xb6e14482ad05da 0x10c2176c3250865 0x14401b43c78a9a) (w 0xde04b8095009e 0x13e2bb85670af5 0x1460be812502ed 0x5422b3c02302a5)))) (q (q (q (w 0x16c609682b70042 0x8406485a902a1 0x30e1a780c28193 0x169c2d48161029d) (w 0x744176434f886e 0x16ce077810c85db 0x10a22dac2530849 0x42c21245b78646)) (q (w 0xbb617684288b73 0x11040ab83d50621 0x2ac17d83428b77 0x10ba17dc2f105d6) (w 0x69c0e582ed03ee 0xe4c1ce82a10592 0x16e406085bb0782 0x10e2176c43b01d6))) (q (q (w 0xa3421382ed0a5e 0x9fa176c42505d2 0xf0406080cf0726 0x109c15583130b72) (w 0xbb42208157084a 0x3bc06285a702c2 0x109c06784390ab2 0x9fe17484250852)) (q (w 0xe540e7853305f5 0x87c15085930866 0x91c12281a70426 0x110413f824b04a2) (w 0x10409981610ab2 0x52414985a70872 0x30406680c5019e 0x3bc07584350856))))) (q (q (q (q (w 0x1094214843b01ea 0x109c174815f07e6 0x150421e40418b72 0xa7416382ad0596) (w 0x16ec1e08393073a 0x5842ac8441049e 0x31406785a70872 0x109c21b85b90182)) (q (w 0x10a421d80ef01d6 0xba40af83f3084a 0x169a020c0410862 0x73e212813f01fe) (w 0x2ec10fc2530211 0xa4a128c42901de 0xac42068083010a 0x5dc084811707ba))) (q (q (w 0x73c0ab80cd028a 0x10cc21d842501de 0x10f42d98429064a 0x20e214842504a2) (w 0x154a084c24f0471 0x10c4032829301ea 0xc3c1e083770212 0xaa402a82ab0046)) (q (w 0x10a40678155054e 0x45e0af83f302ae 0xa4c0a2c0f50219 0x1b4214814900ca) (w 0x92406081e4839f 0x153421881cf02aa 0xe4c1db82eb0426 0x10a41918559087e)))) (q (q (q (w 0x304109853883cb 0x91c0aa8245034e 0x92c1278431039e 0x15640f283c10622) (w 0x10cc1ea81170872 0xc8c192843f051a 0x16a42d381610882 0x55c21484370106)) (q (w 0x20e212815f07e6 0x1062db8041087d 0x41a041c0830885 0x109407280e10082) (w 0x1b42a440418106 0x106020842680db 0x20e00780150525 0x3860e381c5063d))) (q (q (w 0x45e12b826100dd 0x54409e812d0989 0x95c130831b00de 0x4b4092829880df) (w 0x71e291842e827b 0x10a4020806f084d 0x2ec064814e80df 0xc6c11884c5027a)) (q (w 0x10a421b806f0b62 0x1092037c4270082 0x16d422f40c9819a 0x4942128553020a) (w 0x10421480c9029e 0x32603781c9084e 0x54a0e7c253020d 0x3242138041022e)))))) (q (q (q (q (q (w 0xa416982e483cb 0x16a412982d504b6 0x10a421b8151024a 0x91604184270082) (w 0x912028c08500a1 0x38c2128255022e 0x1bc18a80c903ca 0x10ba037c4270082)) (q (w 0x10ec219827306d2 0xa42ac82810246 0xc1c18283250a9a 0xc740418429086e) (w 0xad421c82bb0556 0x109c020806f063e 0x147c2d340858862 0x11c1c181b88193))) (q (q (w 0x21419281770052 0x4940a18307060a 0xc740418429086e 0x1bc18f82b50576) (w 0x32414984270082 0x109a014c4270b5a 0x154c0ec40478b5a 0x10a41918299033e)) (q (w 0xc7c21380bb0052 0x1bc18e804100de 0x10418e40838082 0x10c414b842e810b) (w 0x3840e1825903e2 0x89418f84330066 0x5dc21f845b0ab2 0x50c1838305064a)))) (q (q (q (w 0x33c21c808505ee 0x169c1a785a90182 0xa402382930106 0x109c0208429086e) (w 0x162c083402980de 0x109c062804100de 0xc6a014c4250052 0xc94219831d0262)) (q (w 0x109406784390852 0xce0208427029e 0xc7c1dc82ab04f1 0xbdc0a184c505d6) (w 0x33c21c85590066 0x5dc2a6843f084a 0x19402184310646 0x4ac0a781510182))) (q (q (w 0x109c02084290052 0x153419481088053 0xf5421c84310ab2 0xfcc067805500ca) (w 0x53c0a8843f0866 0x104191832500b2 0x10a4213812b0882 0x9d421184608087)) (q (w 0x1094014804280cb 0xbe4156841680df 0x17c1e382ea8107 0x5741ca83f30a66) (w 0x53c06083c9053a 0x110c17c8041084e 0xc8c2ac8441087e 0x30c16440858852))))) (q (q (q (q (w 0x76c13282d1066e 0xe7c29e84610656 0xa8205dc21705f2 0xf0c1ca831107a2) (w 0x17c1f9815d0176 0x10ac109854d0862 0xc94219843b086a 0x104213814f0182)) (q (w 0x156421f844305f2 0x16d202fc4290646 0xb2c206854102fa 0xf3c230832b04ea) (w 0xabc02f82eb076e 0x1564041843d010a 0xac21280cf0872 0x30401082f90526))) (q (q (w 0x10ec221843f0866 0xc940b5814f02a2 0x10a421b81790646 0xa422084270082) (w 0x11c212402180de 0x5ec0328432808f 0x5dc206832500f2 0xa4220812500a2)) (q (w 0x109c0108323087e 0x1bc02382930852 0x19610f84248043 0x110c010817b00bd) (w 0x10a40928051081a 0xa4c01582af084e 0x1bc0148441008e 0x1104156843d00ca)))) (q (q (q (w 0x49404240218052 0xa4213842900ca 0xa404240478042 0xb340c182da80a3) (w 0x110421d85630886 0x109c191843f0052 0x10f402881210852 0x8aa010c021008e)) (q (w 0x33c297810701ce 0x10e401482d7084a 0x109c191828d0042 0x4940a740478852) (w 0x10a421280cf039e 0x10f2028c4270082 0x8421c8051008e 0x11e10c83688043))) (q (q (w 0xc8c21f83d50041 0x16a2010c4290052 0xa6066814f0776 0x156417b857105d5) (w 0x10c421c80330a9a 0x1b406080cf0086 0xa4c095814f02a2 0x10421b82ab0052)) (q (w 0x109407a80ef084e 0xa621f80210852 0x8c40d381ab038d 0x10cc18f831b0a62) (w 0x15419280430862 0x53c0a8806d0182 0x10421b80190256 0x10a421d80f5084e))))))) (q (q (q (q (q (q (w 0x5c40a740198042 0x10e400c8293019a 0x109c02080290a5e 0x1094146843f01ea) (w 0x53a00cc0210852 0xc8c00c4021819e 0xd40f940198852 0xce262831e8053)) (q (w 0x1ac2b740418636 0x5c00680ae8087 0x4c006845080a3 0x11a00bc4dd002e) (w 0xd1c25240478512 0x12bc25984ad094e 0x156c2b0855080bf 0x1b61a980aa80cb))) (q (q (w 0xb02037c1d703e5 0x46422a408582be 0x1e404e40bb8236 0x32608a82de8187) (w 0xbc2070c0cf0215 0x3a406541178512 0x4ec09f814e8197 0x4c6155859681d3)) (q (w 0x8f20c1c0c50089 0x4f20dcc1870316 0x13b41fc41c38466 0x73e062810a838f) (w 0x14605f801300a1 0x11cc240825d08f5 0x63c15241db88ee 0x4f418e418f832a)))) (q (q (q (w 0x10640be8016832b 0x6ac144856482fb 0x7c607e805083cb 0x13dc27a85990659) (w 0x924012854a842f 0x904107421f82a6 0x9f4022420f8046 0x78c0c840458abe)) (q (w 0x78e035859c8323 0x151a0cdc1a10335 0x6841df422b846a 0x136035804c8343) (w 0x682054c0a90611 0x18405741a1838a 0x1fc11540af80ce 0x87a03fc06b011e))) (q (q (w 0xb0a0e2c1510796 0xc5a10fc3850a66 0xed425242318512 0x129c13a84148467) (w 0x8e40d584fa8483 0x6e425e42458476 0x1e00382068373 0xbc0a980cd0455)) (q (w 0x2e40c1420780d6 0x84606682108307 0x14a028c0ef00a1 0xd52123c12d0afa) (w 0x138a040c0870102 0x8a429242498356 0x149a128c225033e 0x86408b42538182))))) (q (q (q (q (w 0x8ec1248510822f 0x9442a542498472 0x96608d81ce84a3 0x46e08d80c5020d) (w 0x782130c2890959 0x5cc0aa81e1804a 0x9e6033809c84cb 0x42c08680e500a1)) (q (w 0x9f6046809c80a3 0x15da027c115009d 0x22c1a6427f82f6 0x3d406b4281810e) (w 0x13e0bd804e81af 0x8840a8429383fe 0x5b60b684e48443 0xce1ed82b50065))) (q (q (w 0x7ec01d803d0375 0x6ac0e8835b03de 0x7ee11082f48377 0x8f2110c0250acd) (w 0x95c12142978426 0x5060a081668487 0x59e0b083d30639 0x3f42d6828d036d)) (q (w 0x1542070c0cf01c2 0x57c02d80590a8a 0x33409580ac80b3 0x161a056c15302a2) (w 0x3f608482f909ae 0xbc4175813500d9 0x42606782a880db 0x27214cc0d109a1)))) (q (q (q (w 0xa6614c82af8b4a 0x2a20f0c1e10b49 0x54a158c0f9026a 0x1a404385b100fe) (w 0xb0e10c826c8583 0x36009800d0509 0x922142c21d04d9 0x30402a829d0a9e)) (q (w 0x4ee09d80e902a2 0xad40c7c18f0ad9 0xeac25342d387ce 0x86411e42d78966) (w 0xb7e09f84d485b7 0x50618c8141063d 0xda172c0a10031 0x9d40bd818502b6))) (q (q (w 0xbe604e801885db 0xbe4140c2810031 0xc260a982fb819a 0xc24092850700a1) (w 0x14617d815505f6 0x434057c0af0879 0x1440a484cf028a 0x52c140817685f7)) (q (w 0xa0602885ad021a 0xbec26780650879 0x47c05180188613 0x53c06283090202) (w 0x40617d828102d6 0x14426780f5015d 0x2be25880518202 0x6240c682c50995)))))) (q (q (q (q (q (w 0x67c0e481948203 0x494096804103b2 0x41c08c829082d7 0x4f208cc1250236) (w 0x95c18e81c30346 0x4b4148816b01c2 0x51c2af8119024a 0x432070c14b01ea)) (q (w 0x4ac222411b82e2 0x5ac0a5811a82d7 0x88c114831c8237 0x6ac16d416b8b56) (w 0x46c033801882e3 0x46607a81188237 0x65627f83c509f9 0x11da0cfc09f0031))) (q (q (w 0x11d423e847b0462 0x6940ea81a38902 0x48412d824b002a 0x4ac0b5808b00aa) (w 0x1ac0a581190576 0x157c020811b0032 0x4b40a381250066 0xc74227813c8067)) (q (w 0x157c08c80330257 0xce08d814b028e 0x46c0a2806b0345 0x48409680550296) (w 0x8042cf81f48233 0x92c23c844f063e 0x5400481470232 0x52c08d814500d6)))) (q (q (q (w 0x16840a3812a8233 0xa9c14a8145002a 0x52c08c812d051a 0x15e406440158236) (w 0x137c1f382390233 0xfa2095c51109f6 0xe5c064829b0512 0x9140d5837d0676)) (q (w 0x136c11884e0827b 0x464124413d827a 0x4f427184ff07da 0x8640ca41198256) (w 0xedc1de413d85de 0x32412583a7063a 0x137c1f385550256 0x382095c50f0a22))) (q (q (w 0x52c07a810501ce 0x11ca070c11b0146 0xcec07083df0192 0x28c17b813d0772) (w 0x51c00a80410556 0x39e0968121024a 0x39c18e824b0231 0x49402082ab0256)) (q (w 0x51c01980150146 0x39e090812d00aa 0xcc073805108fd 0x3241b6835a81cf) (w 0x13fc28d83ed0b5e 0x4ac073851509c6 0x5402082ab0146 0x49402a81470066))))) (q (q (q (q (w 0x240db8121025a 0x46c0358015051a 0x11d2019c12d0296 0x54020803301c2) (w 0x1ac0a38125025a 0x8b41124015864a 0x62019c357063a 0x7ec1ff40e1802a)) (q (w 0x39e0b08129060a 0x8c07a81b500e1 0x156c0f4857e80e3 0x7842c141058216) (w 0x46e0478119810e 0x21c13b82650889 0x11ac236808f0116 0x20c241412b8032))) (q (q (w 0x58c020817908fe 0x2e405b80e302ee 0x37c06a858f0296 0xc8c24084850182) (w 0x10623d846d08fa 0x27c241820104bd 0x55c07e844f0416 0x12142388479029e)) (q (w 0xc9423b83230902 0x16c1fb847500aa 0xccc01a804103a6 0x274033827700d6) (w 0x119c18b403588da 0xfdc01a8121002a 0x154035805b08ea 0x120423d8289013a)))) (q (q (q (w 0xc9423b847d0646 0x57407e403588da 0x5423a83f70906 0x274296805500b6) (w 0xecc240401588da 0x82c10085888083 0x6cc2388479089e 0x27413b80410906)) (q (w 0x78c23a808507ee 0xa3423b8035002a 0x11b419183250902 0x11ac239812b090a) (w 0x78429b40158032 0xd6192809d0a8a 0x1060bb80ff023d 0x7e4104804f092d))) (q (q (w 0x111c031848e8107 0x72c0d380710756 0x20c0f981f50ad2 0x27c1f0841304ea) (w 0xd402a82e50146 0xc9424c849d0922 0x121c24684950646 0x70201ac0150032)) (q (w 0x15740918071837e 0x98c0fa820500d6 0x33c0f185a28107 0x12c407b80490ae6) (w 0x9fc08c8091074a 0x6441358535079e 0x20c04e80790706 0x7d4049820504c6))))))))) (q (q (q (q (q (q (q (q (w 0x150a042c1f30396 0x129a048c09d017a 0xe0c04880f70422 0x1c2048c205013a) (w 0x1ac2ae812300de 0x24c10280850122 0x1bc2ae407183ea 0x216102809109fa)) (q (w 0xde01b811305d9 0xe3400e833d0606 0x21c204826b0b06 0x151404e80a100f2) (w 0x141422e84cb0106 0x5ec0498205095e 0x1c404281f30396 0x672038c07107d2))) (q (q (w 0x160c044804903c6 0x20e102855d013a 0x5bc08f80e50299 0x43408580f701de) (w 0x8142ae809d019a 0x20c024853a810b 0x157404e80850b06 0x13c2584049840a)) (q (w 0x102027c3e3095e 0x3d40a283650296 0x1062a281050116 0x8240248011009e) (w 0x6401a807103f2 0x44020404f802a 0x12940d382968023 0x7dc138805506ee)))) (q (q (q (w 0x75c13e83a70a5a 0x90408a857b011a 0x441f184af0962 0xd400a81f90412) (w 0x42020c2730032 0x154c25385a30ae6 0x244014806f00d6 0xd4004804103ea)) (q (w 0xa613980150032 0x157402482090121 0x6410280350052 0x24c0278275002a) (w 0x824081838a8053 0x4607a80110aa6 0x1ac2ae809f082a 0xd40148019040a))) (q (q (w 0x3342d24041802a 0x151404383550093 0x10404e809f082a 0x5401a80190052) (w 0x274102811a8053 0x151425b4041896e 0xb5418f40418082 0x157400884b6809f)) (q (w 0xd4014804100d6 0x28c00a8019040a 0x1242c140118032 0xd425184bb010e) (w 0x2740088019002a 0x128c00c85450032 0x51425140298022 0xa4033806108a2))))) (q (q (q (q (w 0x4400c8015006a 0x93c18e84e48083 0xb7c0b640498496 0x4ec1bc82ab043e) (w 0x50c13a80490472 0x136c00b817d0432 0x138419280ff0512 0x52c0a4817709ce)) (q (w 0x138c26f8041018a 0x22c07a83230aa6 0x18402d84510802 0x1364014805500ce) (w 0xd400884a3040e 0x54a008c019002a 0x9e200ac14f01c2 0x22c0404017811e))) (q (q (w 0xd6078851e8053 0x42020c0ed0031 0x2fc0064049857a 0x1be043807e801b) (w 0x1c61fd815d0969 0x1fe20a817b096d 0xf6a040c5b1048d 0xbc00c408385ee)) (q (w 0x22617483ae810b 0x23610c832307d9 0x1654155804707cd 0xd8c169404785c2) (w 0xfbc02381f90342 0x14d416583cf08c2 0xa3410c82670516 0x7440f5832307da)))) (q (q (q (w 0x234216404787ca 0x81c1f2804707d6 0x641f083e307be 0xa72023c17b04ea) (w 0x12ba046c0dd01b2 0x6c424a409184c2 0x2de1cd82b28127 0xd1425681e70031)) (q (w 0x2f600c84ad0a8a 0x144c13a817b006d 0x9b41c6833d0606 0x1554286807903a2) (w 0x5c029809d09f6 0x107405e801d019a 0x140c05183e7013e 0x13bc0088459098e))) (q (q (w 0x11ec0508407040e 0x5e2498019095a 0x76289817b0839 0x9ba01bc1eb0021) (w 0x2406b40538016 0x2e605c85808013 0xd5205ec32300fd 0x120a05fc06100ce)) (q (w 0x14d415a83cf08c2 0x9d4216826708fe 0x11f4208855703a2 0x8c15783a081ab) (w 0x35e0678109036e 0x12c2025c04b090d 0xcb40ab80710106 0xcf41e7818504fe)))))) (q (q (q (q (q (w 0x9042cd83a3073a 0x3ac07a84af082a 0x42c05e810f0aa6 0x98c033805b0166) (w 0xa3409782870022 0x14ea041c019019e 0x12c146808305e6 0x2f61c784808107)) (q (w 0x21402140838106 0x14ec09c81f081b3 0x154c01180cb0216 0xa5406c81b70442) (w 0x2f406781090a5e 0x7ac00c804b0106 0x36406b404b8022 0x11fa041c01103d6))) (q (q (w 0x354216818f0336 0x11d410c81eb08fa 0x20c2ab841104ea 0x4400c804b05d2) (w 0xaa411081b68197 0x8aa067c01103d6 0x214035815301a6 0x64041846d0196)) (q (w 0xba4146804b05d2 0xa6423540cb8096 0x34e0658019090e 0x8c07a840f036d) (w 0xfa011c2a9021a 0x50201fc49b038e 0x90a06ac2a5041e 0xfc01980d50546)))) (q (q (q (w 0x174223855b021e 0x9d4131808500c6 0x31c068841302f6 0xba414680d30046) (w 0x7ac243848b0096 0x32c23580190022 0xdac1e783668047 0x99c0d384970a6a)) (q (w 0x123c10c8465085a 0x74406980550046 0x9d40bd8495051a 0x12c17480cb0826) (w 0x20a011c19f0022 0x6b40ee4033851a 0x19c1d583450352 0xbfc00b805500c2))) (q (q (w 0xc0c1e78039065a 0x99c167838d0a6a 0x9d40e884070516 0x1444286855500b2) (w 0x1164264801d083a 0x98c27784c70a06 0x81c0cf80230022 0x119200ec3230032)) (q (w 0x9340cc403f8ad6 0xcb411d815d059e 0x14f41bd8185065e 0xdd41b78371067a) (w 0xd6c0fe81ba8097 0x3fc0bf81330096 0x43c1f6814b02ee 0x3d42ad80a3021a))))) (q (q (q (q (w 0x15403080670696 0x854284846305f2 0x74401f818b0432 0x9d4191819f0032) (w 0x4400e81ab02f6 0x145c03a829e8097 0x1184060814905ee 0xe5c29e810d065a)) (q (w 0x6c1be837901ea 0x1540308067047a 0x27400881ab0032 0x6402585150432) (w 0x5ec13a801d0646 0x23408981848097 0xeb4023803900da 0x47419e8303072e))) (q (q (w 0x3e41c68389070e 0x99c145805101d6 0x5ec13a842d067e 0xe600881d10512) (w 0x11e083813105c5 0x50c10b80c10b09 0x5dc29e80e9027e 0x2ec0c2812506ba)) (q (w 0xb141658047021e 0x13cc14483970a56 0x164a023c019040e 0x2a40608331035e) (w 0x1f41808107016a 0xb9c196810f0226 0xd7c1c483d7030a 0x12f4275817b008e)))) (q (q (q (w 0xc8c279828908a6 0xa4c02881d1003a 0x6410384f104ea 0x3d42c8405d8022) (w 0xd7c088818480c7 0x74191804700ba 0x14403181d102f6 0x81c27882750526)) (q (w 0x2a2023c0110032 0xe7c2cd82c505a2 0xb7c155829d072a 0xac09280c102ee) (w 0x13d42a880bb002a 0x5640ad856100ca 0x144023815702ba 0x74414482750526))) (q (q (w 0x13c401c821d0022 0x13cc00e84eb08a6 0x81c25f80630646 0xf9402c84030032) (w 0xe600c8207097e 0x102410c81d1007d 0xfc2023c0110816 0x11e00c804704ea)) (q (w 0x3d4086825306f9 0xbe402a80bf047a 0x107c21082190512 0x440d580470096) (w 0x28400e8323033e 0xe420d40478032 0x81c0cf80a3008e 0x2fc0b440398032))))))) (q (q (q (q (q (q (w 0x102014c08b0052 0xeaa020c155019a 0x74411f80478356 0x154033801b0696) (w 0x5cc01482750082 0x7401c80870116 0x67c00c80110646 0x5d40d5848e803b)) (q (w 0xabc06080250542 0x24c1738389072e 0x124c0088499092a 0x67c20982750046) (w 0x7429b808700f2 0x6404e83230032 0x11c294848e8053 0x12540e883230932))) (q (q (w 0x9d401480550012 0x4400e84930826 0x260cf80230032 0x1c417a82f704f5) (w 0x4a41098233096a 0x3401f82d701ce 0x129412c80350356 0x1ac02d809b0aba)) (q (w 0x64008826300aa 0x7625084ab090e 0x28403880e7064d 0x43c1c6833d030a) (w 0x27403c803105ce 0x98c12c8035001a 0x12ac24380110032 0xa3c0cc402980fe)))) (q (q (q (w 0x77c07d81bd0512 0xcbc1968227026e 0x25c1ad82a1053e 0xdcc1cb83cf012a) (w 0xe341c485350606 0x30c00881ab05ce 0x304066804d094a 0x12b40f5801901ee)) (q (w 0xa4008849f0892 0x105424384ad003a 0x2403f82630482 0x1dc00881d1033e) (w 0x28c1f1401d8046 0x4400e84b10526 0x98c12084150032 0x8ca00ec19f0012))) (q (q (w 0x7425740298142 0x1cc11e40098012 0xe1c181837b012a 0x86415c8269071a) (w 0x8641ec803e803b 0x441c884750356 0x104413a847b0032 0x2f417c80230012)) (q (w 0x2405e40318012 0x440d5801c8073 0x11d404282c0803b 0x22c2228039003a) (w 0xfdc0188079010e 0x10442ab827505ca 0x8c23d846b0032 0x11d200ec00908da))))) (q (q (q (q (w 0x8ba011c46b0a5a 0x1474004c01d0012 0x76259832509fe 0xc8c00e40318642) (w 0x101412785008073 0xfe11d823d0432 0x11e2538009096d 0x72025c2f30039)) (q (w 0xba40c9404d825a 0x16615b801c80a3 0x76a02ec2e900bd 0xba4022405f85d2) (w 0x18e17481c4808b 0x1ba032c2e90305 0xba4128406d85d2 0x76040801c80df))) (q (q (w 0x14a019c2e90065 0xba406b405385d2 0xabc012817480e7 0x1272005c0690016) (w 0x1462012c4910012 0x11a2034c4fd0012 0x22c03ac5430012 0x111a005c0870016)) (q (w 0xc9401240778132 0x2e005852d004b 0x1f6242800908ed 0xc40234081864a) (w 0x1e09a80068063 0x154a03dc07b0509 0x1142041c53b02de 0x150c161801b03a2)))) (q (q (q (w 0x142a046c079010e 0x12ac19284f90012 0x4a04ac1a50127 0x24c00640138126) (w 0x13e049804e801b 0x2aa049c039093d 0x29c17e8349066a 0x148417582f101b6)) (q (w 0xde41cb85330542 0xff4127823706fa 0x127c10384bd05ca 0x6340c384c70032) (w 0x12240c580050002 0x1604984d308de 0x11bc04980330031 0x1600280978912))) (q (q (w 0xa8429080db014d 0x6000818d030e 0x36c1a082d9016d 0x7b415080010202) (w 0xee41b983970a56 0x6240c3830d05d6 0x24c0cb818b031a 0xbc406d82b08003)) (q (w 0xa8429081010592 0xde41cb852b0a66 0x6340c4818706fa 0x24c0c580030986) (w 0x10404e40038996 0xe5c1dc82f10242 0x92c18c82ab0536 0xc0dc823700aa)))))) (q (q (q (q (q (w 0x131c25e800105ee 0x61c00c8097040e 0x11bc049818b031a 0x1424f84890616) (w 0x11fa000c0370972 0x3e41014003815e 0x74419c859b00f6 0x24402e803d0076)) (q (w 0x28c20a83e3095e 0x98c11a8019013e 0xde41c2837d0a56 0x4256801104ba) (w 0x27402982be800b 0x642538487006f 0x834027403b88da 0x9c170815700e2))) (q (q (w 0xb2416381cd0596 0xaac060810d01d6 0xe5c295829b0542 0xdf425780910436) (w 0x157411d802b0702 0x1124243803b00aa 0x12b40d584a10952 0x27c20a846d0022)) (q (w 0x2841fd80a307c6 0x322013c0010032 0x1c4156831306c2 0x612015c011096a) (w 0xee1d8833d00fe 0x45401d857b096d 0x12bc001801103fe 0xbdc12a403b890e)))) (q (q (q (w 0xb3405c82dd0216 0x55c0c084b7008a 0x7fc01584af0076 0x28c05083e3022a) (w 0x12b42368019013e 0x1401380030022 0x9f40374005890e 0x14c031812700ee)) (q (w 0x7ac03581e3010a 0x11b424380190022 0xa60148018804f 0x64243803708d9) (w 0x25418383508057 0x3242588089006a 0xaac02883a703aa 0xa8418f831d0726))) (q (q (w 0x128423680c10292 0x26c00884a50356 0x121c03380610896 0xde00c80a307c6) (w 0x59c1a880350b19 0x112c04880a3006e 0x64015806100ce 0xa412584ad08da)) (q (w 0x121c01384a5000a 0xc2002c031008e 0x121c00280190066 0x12c067400588da) (w 0xcc14180210086 0x11b400c8487018a 0x1940184021800a 0x11b4243800502ca))))) (q (q (q (q (w 0x8cc0248002804f 0x1ac12c8071094a 0x640a9805500b6 0x11b42438005018a) (w 0x12001c4ad096a 0x3942368487039e 0x1401080270006 0xcc002c0810007)) (q (w 0x8600180390032 0x54c00e806d0045 0x6411a806b0016 0x62005c0210006) (w 0x166a00ec0030a7e 0x8e1be84770a56 0xc940f282190981 0x304090804d0036))) (q (q (w 0x54400784bf0992 0x442a280ad02a6 0x142b0800b0042 0x5c2007c0190006) (w 0x1304013c2a10a9e 0xe419281ab0512 0x8fc1a285510036 0x19c02a85610022)) (q (w 0xc00280c10032 0x9a014c021001e 0x13dc1e685130512 0x9e00881eb0012) (w 0xdfc11d83a9007d 0xa240d582a10732 0x50c01384fb09d2 0x5dc03480ff001a)))) (q (q (q (w 0xa407a83250072 0x2c01080030022 0x30400c805b00aa 0x3c0a58005018a) (w 0x15442ba80388017 0x22c2a1823f068a 0x44060800b00f2 0xc00285610042)) (q (w 0x2e00c800f00ce 0xc9414483170981 0x8fc1a28359099a 0x19c02a85610162) (w 0x5400c800f00b6 0x484010800300b2 0x2c0a2800b029e 0x1d2005c0050006))) (q (q (w 0xc043808b00ce 0x15c003400d8032 0x45c175801f005a 0xeb40f7859b047a) (w 0xe1c1b9852b06f6 0x8640e882890712 0x2941fa801b011a 0x21c04581eb0a86)) (q (w 0x440d580190006 0x33415740018002 0x57c00080030032 0x102000c00d0016) (w 0xc0068001009a 0x64001808f00fa 0xc047807c8003 0x20c00b40078032)))))))) (q (q (q (w 0x3600c800300ce 0x7ac05980730689 0x22c005802f0022 0x3400c8003010e) (w 0xc01c8001000e 0x13a400484f68003 0xc0478001000f 0x60058019005e)) (q (w 0x3600082790031 0xbc0018325000d 0x115a003c0190016 0xc9403084690012) (w 0x40018019013a 0x26001800d01ea 0x7402f82890045 0xc00881eb0072))) (q (q (w 0xe2007c47b000e 0xddc1e08587089a 0x6ac00780550476 0x44127802108f6) (w 0xfdc075800702ae 0xc23e800b02be 0x58400940078012 0x3cc003848302ca)) (q (w 0x1e004800b0006 0x6400382770139 0x12000c0090002 0x1342000c001021a) (w 0x40a48019001a 0x9400280030016 0x6 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872408 : (runProg 5 (evenMask 217) (s1872408,get4 s1872408 0) p1872408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h29 h31 h32 h55 h59 h71 h80 h96 h112 h117 h125 h126
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u112 Z2039 112),Z3928,(R u1 Z11 1)⟩,⟨Z647,(R u112 (R u80 Z2476 80) 112),(R Z4031 u23 23),Z647⟩,⟨(R u82 Z1113 82),Z2972,Z4131,(R u82 Z1113 82)⟩,⟨(R u32 (R u31 Z1607 31) 32),Z3724,(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩⟩,⟨⟨(R u65 Z128 65),Z2112,Z3958,(R u65 Z128 65)⟩,⟨(R u112 (R u80 Z810 80) 112),(R (R Z2620 u55 55) u59 59),(R Z4052 u29 29),(R u112 (R u80 Z810 80) 112)⟩,⟨Z1235,(R u127 (R u125 Z3162 125) 127),Z1235,Z1235⟩,⟨(R u98 Z1737 98),Z3806,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z406,Z2205,(R Z3979 u15 15),Z406⟩,⟨Z917,Z2699,Z4084,Z917⟩,⟨(R u82 Z1329 82),Z3439,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1827 98),Z3858,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z550,(R u112 Z2268 112),Z4010,Z550⟩,⟨(R u82 Z998 82),(R (R Z2906 u119 119) u128 128),(R Z4109 u117 117),(R u82 Z998 82)⟩,⟨Z1424,Z3619,Z1424,Z1424⟩,⟨(R u98 Z1932 98),(R Z3901 u27 27),(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u112 Z2045 112),(R Z3935 u117 117),(R u65 Z24 65)⟩,⟨Z657,Z2499,(R Z4036 u27 27),Z657⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z3016 u126 126),Z4147,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3738,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z159,(R u98 Z2145 98),(R (R Z3965 u15 15) u29 29),Z159⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2646 u119 119) u123 123),(R Z4057 u29 29),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1265,(R (R Z3198 u61 61) u64 64),Z1265,Z1265⟩,⟨Z1751,Z3827,Z1751,Z1751⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2222 u111 111) u123 123),(R Z3985 u29 29),(R u65 Z449 65)⟩,⟨Z951,(R (R Z2726 u55 55) u61 61),Z4092,Z951⟩,⟨Z1375,Z3500,Z1375,Z1375⟩,⟨(R u98 Z1839 98),Z3862,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z556,(R (R Z2299 u47 47) u61 61),(R Z4016 u126 126),Z556⟩,⟨(R u82 Z1011 82),Z2912,Z4114,(R u82 Z1011 82)⟩,⟨(R Z1446 u96 96),Z3639,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z1955,(R Z3913 u117 117),Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2060,(R Z3943 u23 23),(R u65 Z28 65)⟩,⟨Z669,(R u34 (R u18 Z2561 18) 34),(R Z4040 u27 27),Z669⟩,⟨(R u32 Z1196 32),(R (R Z3094 u59 59) u64 64),Z4155,(R u32 Z1196 32)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3763,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2157 98),(R Z3970 u15 15),(R u65 Z237 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2656,(R Z4061 u29 29),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1286,Z3317,Z1286,Z1286⟩,⟨Z1777,Z3832,Z1777,Z1777⟩⟩,⟨⟨Z471,Z2243,Z3994,Z471⟩,⟨Z962,Z2762,Z4098,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),Z3524,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1866,Z3874,Z1866,Z1866⟩⟩,⟨⟨Z562,(R Z2324 u111 111),(R Z4021 u23 23),Z562⟩,⟨Z1052,(R (R Z2938 u59 59) u61 61),(R Z4119 u117 117),Z1052⟩,⟨(R u125 Z1491 125),Z3683,(R u125 Z1491 125),(R u125 Z1491 125)⟩,⟨(R (R Z2005 u111 111) u119 119),Z3918,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2076,Z3949,(R u65 Z32 65)⟩,⟨(R u80 Z701 80),(R u98 (R u82 Z2587 82) 98),(R Z4047 u27 27),(R u80 Z701 80)⟩,⟨Z1212,(R (R Z3118 u123 123) u128 128),(R (R Z4161 u117 117) u126 126),Z1212⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3791,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z261,(R (R Z2193 u47 47) u59 59),(R Z3975 u15 15),Z261⟩,⟨(R u82 Z907 82),Z2681,Z4079,(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),Z3333,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1795,Z3839,Z1795,Z1795⟩⟩,⟨⟨Z541,Z2257,Z4005,Z541⟩,⟨(R u18 Z972 18),Z2871,Z4103,(R u18 Z972 18)⟩,⟨(R u32 Z1406 32),Z3561,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z1903 u117 117),Z3879,(R Z1903 u117 117),(R Z1903 u117 117)⟩⟩,⟨⟨Z618,(R u112 Z2357 112),(R Z4027 u23 23),Z618⟩,⟨(R u18 Z1083 18),Z2966,Z4126,(R u18 Z1083 18)⟩,⟨Z1500,Z3718,Z1500,Z1500⟩,⟨Z2011,(R Z3923 u27 27),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2040,Z3929,(R u1 Z14 1)⟩,⟨Z650,(R u112 (R u80 Z2479 80) 112),(R Z4032 u23 23),Z650⟩,⟨(R u82 Z1115 82),Z2989,Z4141,(R u82 Z1115 82)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3733,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩⟩,⟨⟨(R u65 Z129 65),Z2114,(R Z3962 u15 15),(R u65 Z129 65)⟩,⟨(R u112 (R u80 Z812 80) 112),Z2630,(R Z4053 u29 29),(R u112 (R u80 Z812 80) 112)⟩,⟨(R (R Z1256 u27 27) u29 29),(R u127 (R u125 Z3163 125) 127),(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R u98 Z1739 98),Z3809,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2217 u111 111) u123 123),(R (R Z3980 u15 15) u126 126),(R u65 Z443 65)⟩,⟨(R (R Z938 u23 23) u27 27),Z2706,Z4087,(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1332 82),Z3458,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1828 98),Z3859,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z551,Z2276,Z4011,Z551⟩,⟨(R u82 Z1000 82),(R (R Z2907 u119 119) u128 128),Z4111,(R u82 Z1000 82)⟩,⟨Z1428,Z3620,Z1428,Z1428⟩,⟨(R u98 Z1936 98),(R Z3902 u29 29),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u112 Z2046 112),Z3937,(R u65 Z25 65)⟩,⟨Z658,(R Z2537 u117 117),(R Z4037 u27 27),Z658⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z3071,(R Z4152 u126 126),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3739,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z194,(R u98 Z2148 98),(R Z3967 u15 15),Z194⟩,⟨(R u18 (R u1 Z838 1) 18),Z2647,(R Z4058 u29 29),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1273,(R (R Z3199 u61 61) u64 64),Z1273,Z1273⟩,⟨Z1763,Z3828,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z450 65),Z2223,(R Z3986 u29 29),(R u65 Z450 65)⟩,⟨Z952,Z2753,(R Z4093 u117 117),Z952⟩,⟨Z1381,Z3506,Z1381,Z1381⟩,⟨Z1852,Z3866,Z1852,Z1852⟩⟩,⟨⟨Z557,(R (R Z2300 u47 47) u61 61),(R (R Z4017 u23 23) u27 27),Z557⟩,⟨Z1023,(R (R Z2933 u59 59) u61 61),Z4116,Z1023⟩,⟨(R u125 Z1480 125),Z3641,(R u125 Z1480 125),(R u125 Z1480 125)⟩,⟨Z1958,Z3914,Z1958,Z1958⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2064,(R Z3944 u27 27),(R u65 Z29 65)⟩,⟨Z671,(R u98 (R u82 Z2577 82) 98),(R Z4044 u27 27),Z671⟩,⟨(R u32 Z1199 32),(R (R Z3096 u59 59) u64 64),(R Z4157 u126 126),(R u32 Z1199 32)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3784,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2160 98),(R Z3971 u15 15),(R u65 Z238 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2673,(R Z4062 u29 29),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1288,Z3318,Z1288,Z1288⟩,⟨Z1778,Z3833,Z1778,Z1778⟩⟩,⟨⟨Z472,(R u112 Z2250 112),Z3995,Z472⟩,⟨Z963,Z2795,Z4099,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),Z3553,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1882,Z3875,Z1882,Z1882⟩⟩,⟨⟨Z569,Z2329,(R Z4022 u23 23),Z569⟩,⟨Z1057,(R u125 Z2956 125),Z4121,Z1057⟩,⟨(R u125 Z1492 125),Z3684,(R u125 Z1492 125),(R u125 Z1492 125)⟩,⟨(R (R (R Z2008 u71 71) u111 111) u119 119),(R Z3919 u15 15),(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2077,Z3950,(R (R u65 Z34 65) u66 66)⟩,⟨(R u80 Z751 80),(R (R Z2615 u55 55) u59 59),(R Z4048 u27 27),(R u80 Z751 80)⟩,⟨Z1215,(R (R Z3119 u123 123) u128 128),Z4162,Z1215⟩,⟨(R u98 Z1730 98),Z3800,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z304,(R (R Z2195 u47 47) u59 59),(R (R Z3976 u15 15) u117 117),Z304⟩,⟨(R u82 Z910 82),Z2690,Z4080,(R u82 Z910 82)⟩,⟨(R u82 Z1319 82),Z3335,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1796,Z3840,Z1796,Z1796⟩⟩,⟨⟨Z544,(R u112 Z2261 112),Z4006,Z544⟩,⟨(R u18 Z974 18),(R (R Z2881 u55 55) u64 64),Z4104,(R u18 Z974 18)⟩,⟨(R u32 Z1411 32),Z3613,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u34 Z1910 34),Z3881,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨Z625,(R u112 Z2368 112),(R Z4028 u23 23),Z625⟩,⟨(R u18 Z1095 18),Z2968,Z4127,(R u18 Z1095 18)⟩,⟨(R u32 Z1516 32),Z3719,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2015,(R Z3924 u29 29),Z2015,Z2015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z2042 112),Z3930,(R u1 Z16 1)⟩,⟨Z652,(R (R u112 (R Z2482 u111 111) 112) u128 128),(R (R Z4033 u23 23) u126 126),Z652⟩,⟨(R (R Z1176 u71 71) u95 95),Z2995,(R Z4143 u117 117),(R (R Z1176 u71 71) u95 95)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3735,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u65 Z130 65),Z2115,(R (R Z3963 u15 15) u23 23),(R u65 Z130 65)⟩,⟨Z830,(R (R Z2641 u119 119) u123 123),(R Z4054 u29 29),Z830⟩,⟨Z1262,(R u127 (R u125 Z3166 125) 127),Z1262,Z1262⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3823,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2219 u111 111) u123 123),(R Z3982 u23 23),(R u65 Z446 65)⟩,⟨Z948,(R (R Z2721 u55 55) u61 61),Z4090,Z948⟩,⟨Z1369,Z3488,Z1369,Z1369⟩,⟨(R u98 Z1836 98),Z3860,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z554,Z2281,Z4012,Z554⟩,⟨(R u82 Z1007 82),(R (R Z2909 u119 119) u128 128),Z4112,(R u82 Z1007 82)⟩,⟨Z1429,Z3632,Z1429,Z1429⟩,⟨(R u98 Z1937 98),Z3907,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u112 Z2051 112),(R Z3940 u15 15),(R u65 Z26 65)⟩,⟨Z659,(R Z2539 u117 117),(R Z4038 u27 27),Z659⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z3092 u59 59) u64 64),(R Z4153 u117 117),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3741,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z2151 98),(R Z3968 u15 15),(R u1 Z206 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2652,(R Z4059 u29 29),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1274,(R (R Z3200 u61 61) u64 64),Z1274,Z1274⟩,⟨Z1764,Z3829,Z1764,Z1764⟩⟩,⟨⟨(R u65 Z452 65),Z2232,Z3990,(R u65 Z452 65)⟩,⟨Z960,Z2755,(R Z4094 u117 117),Z960⟩,⟨(R Z1388 u95 95),Z3517,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z1855,Z3868,Z1855,Z1855⟩⟩,⟨⟨Z558,(R (R Z2302 u47 47) u61 61),(R (R Z4018 u23 23) u29 29),Z558⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2934 u59 59) u61 61),Z4117,(R (R Z1044 u23 23) u29 29)⟩,⟨(R u125 Z1483 125),Z3680,(R u125 Z1483 125),(R u125 Z1483 125)⟩,⟨(R (R Z1979 u47 47) u55 55),Z3915,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2065,(R Z3945 u29 29),(R u65 Z30 65)⟩,⟨(R Z694 u16 16),(R u98 (R u82 Z2583 82) 98),(R (R Z4045 u27 27) u117 117),(R Z694 u16 16)⟩,⟨(R u32 Z1202 32),Z3111,(R Z4159 u117 117),(R u32 Z1202 32)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3786,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2170,(R Z3973 u15 15),(R u65 Z239 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2678,(R Z4063 u29 29),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1297 18),Z3323,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1789,Z3835,Z1789,Z1789⟩⟩,⟨⟨Z512,(R u112 Z2254 112),Z3996,Z512⟩,⟨Z966,(R (R Z2804 u117 117) u126 126),Z4100,Z966⟩,⟨(R (R Z1393 u95 95) u123 123),Z3555,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1887,Z3876,Z1887,Z1887⟩⟩,⟨⟨(R Z588 u16 16),Z2339,(R Z4023 u23 23),(R Z588 u16 16)⟩,⟨Z1063,(R Z2962 u123 123),Z4122,Z1063⟩,⟨(R u125 Z1493 125),Z3688,(R u125 Z1493 125),(R u125 Z1493 125)⟩,⟨(R (R (R Z2009 u71 71) u111 111) u119 119),Z3921,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z2083,Z3955,Z88⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R (R Z2616 u55 55) u59 59),(R (R Z4049 u27 27) u126 126),(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨Z1218,(R (R Z3120 u123 123) u128 128),(R Z4166 u126 126),Z1218⟩,⟨(R u98 Z1735 98),Z3801,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z307,(R (R Z2196 u47 47) u59 59),(R Z3977 u15 15),Z307⟩,⟨(R u82 Z912 82),Z2696,Z4081,(R u82 Z912 82)⟩,⟨(R u82 Z1323 82),Z3339,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u34 Z1811 34),Z3848,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨Z545,(R u112 Z2262 112),(R Z4007 u117 117),Z545⟩,⟨(R u18 Z985 18),(R (R Z2883 u55 55) u64 64),Z4107,(R u18 Z985 18)⟩,⟨(R u32 Z1413 32),Z3615,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u34 Z1922 34),(R Z3897 u15 15),(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z627,(R Z2380 u126 126),(R (R Z4029 u23 23) u117 117),Z627⟩,⟨(R u82 Z1103 82),Z2969,(R Z4128 u117 117),(R u82 Z1103 82)⟩,⟨Z1532,Z3721,Z1532,Z1532⟩,⟨Z2018,Z3926,Z2018,Z2018⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2043,Z3934,(R (R u1 Z18 1) u2 2)⟩,⟨Z656,Z2488,(R (R Z4034 u27 27) u29 29),Z656⟩,⟨(R (R Z1177 u95 95) u119 119),Z3007,Z4146,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3737,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z146,(R u34 Z2137 34),(R (R Z3964 u15 15) u27 27),Z146⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2642 u119 119) u123 123),(R Z4055 u29 29),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1264,(R (R u125 (R Z3175 u117 117) 125) u126 126),Z1264,Z1264⟩,⟨Z1746,Z3826,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2221 u111 111) u123 123),(R Z3984 u27 27),(R u65 Z447 65)⟩,⟨Z950,(R (R Z2722 u55 55) u61 61),Z4091,Z950⟩,⟨Z1370,Z3495,Z1370,Z1370⟩,⟨(R u98 Z1837 98),Z3861,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨Z555,(R (R Z2297 u47 47) u61 61),Z4014,Z555⟩,⟨(R u82 Z1009 82),(R (R Z2910 u119 119) u128 128),(R Z4113 u126 126),(R u82 Z1009 82)⟩,⟨(R Z1441 u96 96),Z3635,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u98 Z1943 98),Z3912,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u112 Z2054 112),Z3942,(R u65 Z27 65)⟩,⟨Z660,(R u34 (R u18 Z2557 18) 34),(R Z4039 u27 27),Z660⟩,⟨Z1182,(R (R Z3093 u59 59) u64 64),Z4154,Z1182⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3756,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z2154 98),(R Z3969 u15 15),(R u65 Z225 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2655,(R (R Z4060 u29 29) u117 117),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1277,(R (R Z3201 u61 61) u64 64),Z1277,Z1277⟩,⟨Z1765,Z3830,Z1765,Z1765⟩⟩,⟨⟨Z460,Z2233,Z3992,Z460⟩,⟨Z961,Z2761,Z4096,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),Z3521,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1860,Z3873,Z1860,Z1860⟩⟩,⟨⟨Z560,Z2311,(R Z4020 u23 23),Z560⟩,⟨Z1051,(R (R Z2935 u59 59) u61 61),Z4118,Z1051⟩,⟨Z1490,Z3682,Z1490,Z1490⟩,⟨(R (R Z1984 u47 47) u55 55),Z3916,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2070,Z3948,(R u65 Z31 65)⟩,⟨(R Z695 u16 16),(R u98 (R u82 Z2586 82) 98),(R Z4046 u27 27),(R Z695 u16 16)⟩,⟨Z1211,Z3117,(R Z4160 u117 117),Z1211⟩,⟨(R u34 Z1714 34),Z3789,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩,⟨⟨Z249,(R (R Z2191 u47 47) u59 59),(R Z3974 u15 15),Z249⟩,⟨(R u82 Z906 82),Z2679,(R (R Z4064 u29 29) u126 126),(R u82 Z906 82)⟩,⟨(R u18 Z1308 18),Z3325,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1794,Z3837,Z1794,Z1794⟩⟩,⟨⟨Z516,(R u112 Z2255 112),Z3998,Z516⟩,⟨Z967,Z2859,(R Z4102 u126 126),Z967⟩,⟨Z1394,Z3559,Z1394,Z1394⟩,⟨Z1893,Z3877,Z1893,Z1893⟩⟩,⟨⟨(R Z590 u16 16),(R u112 Z2356 112),(R Z4024 u23 23),(R Z590 u16 16)⟩,⟨(R Z1074 u117 117),Z2965,(R Z4123 u126 126),(R Z1074 u117 117)⟩,⟨(R Z1494 u95 95),Z3716,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z3922 u23 23),(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R (R Z2010 u71 71) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2103,(R Z3956 u117 117),(R u1 Z99 1)⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z2619 u55 55) u59 59),(R Z4051 u29 29),(R u112 (R u80 Z807 80) 112)⟩,⟨(R Z1234 u96 96),(R (R Z3122 u123 123) u128 128),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u98 Z1736 98),Z3803,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u80 Z399 80),Z2200,(R Z3978 u15 15),(R u80 Z399 80)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2697,Z4082,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1325 82),Z3341,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1826 98),Z3854,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z548,(R u112 Z2266 112),(R Z4008 u117 117),Z548⟩,⟨(R u82 Z997 82),(R (R Z2884 u55 55) u64 64),Z4108,(R u82 Z997 82)⟩,⟨Z1423,Z3617,Z1423,Z1423⟩,⟨(R u34 Z1924 34),(R Z3900 u23 23),(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨Z646,(R u112 (R u80 Z2474 80) 112),(R Z4030 u23 23),Z646⟩,⟨(R u82 Z1107 82),Z2971,Z4130,(R u82 Z1107 82)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3722,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨Z2021,Z3927,Z2021,Z2021⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872408 ok1872408)
