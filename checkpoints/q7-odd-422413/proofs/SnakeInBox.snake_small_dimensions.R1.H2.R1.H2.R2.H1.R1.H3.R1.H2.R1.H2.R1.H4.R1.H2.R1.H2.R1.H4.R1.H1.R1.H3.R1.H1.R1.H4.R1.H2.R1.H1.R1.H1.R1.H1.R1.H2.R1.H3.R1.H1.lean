import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2569663 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 35738221912093) (lf 3457393) (lf 141838208024582)) (node (lf 954848893111279762) (lf 14832804051) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 160532187676712) (lf 1941613) (lf 160532187676712) (lf 160532187676712)) (node (lf 132504104607919) (lf 942139) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 110510650499207) (lf 14228750536) (lf 1245208) (lf 110510650499207)) (node (lf 101715094462601) (lf 66526426882073) (lf 101715094462601) (lf 101715094462601)) (node (lf 1384489) (lf 132506990739664) (lf 1384489) (lf 1384489)) (node (lf 102816619585683) (lf 3547567) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 112710479093899) (lf 8560262142083443769480) (lf 138550679928886) (lf 112710479093899)) (node (lf 102814874558603) (lf 16980353229) (lf 102814874558603) (lf 102814874558603)) (node (lf 102816082649227) (lf 133605898215603) (lf 102816082649227) (lf 102816082649227)) (node (lf 101717107957927) (lf 3277107) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 7674638247921714299016) (lf 183623408467982) (lf 131956831289446) (lf 7674638247921714299016)) (node (lf 157232310468630) (lf 13282160193960348811304) (lf 157232310468630) (lf 157232310468630)) (node (lf 792729753094504590) (lf 1990871) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136901614280857) (lf 3440975) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 9799024774) (lf 1441187618913386528) (lf 3375481) (lf 9799024774)) (node (lf 5838675991) (lf 16443449557) (lf 5838675991) (lf 5838675991)) (node (lf 12081004712) (lf 139104127639757) (lf 12081004712) (lf 12081004712)) (node (lf 106114751733905) (lf 16980541676) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 110511187435657) (lf 127007083520135) (lf 100066027552796) (lf 110511187435657)) (node (lf 7969822186296669536392) (lf 136903761928345) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7046897705) (lf 1990771) (lf 7046897705) (lf 7046897705)) (node (lf 4094107701) (lf 3473695) (lf 4094107701) (lf 4094107701))) (node (node (lf 918828892453707914) (lf 15772246155) (lf 117660629778496) (lf 918828892453707914)) (node (lf 12550627467) (lf 15705358563) (lf 12550627467) (lf 12550627467)) (node (lf 1053937981860438154) (lf 139104933028083) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1515577) (lf 3506487) (lf 1515577) (lf 1515577))) (node (node (lf 5570256915) (lf 7583965201) (lf 133056611369066) (lf 5570256915)) (node (lf 1318945) (lf 136905372803241) (lf 1318945) (lf 1318945)) (node (lf 96218677297294) (lf 1761463) (lf 96218677297294) (lf 96218677297294)) (node (lf 9150418326558640242840) (lf 3342675) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 11208302727) (lf 12953518256) (lf 3187075) (lf 11208302727)) (node (lf 100615582834823) (lf 1540279456911474710) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617059377319) (lf 1080994218401956012) (lf 100617059377319) (lf 100617059377319)) (node (lf 8855301943827363070096) (lf 3162371) (lf 8855301943827363070096) (lf 8855301943827363070096))) (node (node (lf 5033517067) (lf 14564270279) (lf 100067235512366) (lf 5033517067)) (node (lf 1946378259) (lf 14161633435) (lf 1946378259) (lf 1946378259)) (node (lf 15637815465) (lf 16443662563) (lf 15637815465) (lf 15637815465)) (node (lf 12416622741) (lf 3195173) (lf 12416622741) (lf 12416622741))) (node (node (lf 3154239499) (lf 14832738507) (lf 1753174) (lf 3154239499)) (node (lf 121506572230805) (lf 1612345848116297766) (lf 121506572230805) (lf 121506572230805)) (node (lf 11879686285) (lf 139104933028021) (lf 11879686285) (lf 11879686285)) (node (lf 66524816023607) (lf 3440961) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 12013756563) (lf 1522279351851835410) (lf 138554706460786) (lf 12013756563)) (node (lf 2214797329) (lf 1925227) (lf 2214797329) (lf 2214797329)) (node (lf 62126769446959) (lf 1693419988130136120) (lf 62126769446959) (lf 62126769446959)) (node (lf 3959840811) (lf 3490135) (lf 3959840811) (lf 3959840811)))) (node (node (node (lf 13355835527) (lf 178126521466952) (lf 1179664) (lf 13355835527)) (node (lf 963870386017198214) (lf 972895731106496662) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 127005338427527) (lf 1657386792527921200) (lf 127005338427527) (lf 127005338427527)) (node (lf 11289920815357093109778) (lf 3350935) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 13624369291) (lf 14027399305) (lf 117659958689846) (lf 13624369291)) (node (lf 3959644171) (lf 120960373571738) (lf 3959644171) (lf 3959644171)) (node (lf 1400875) (lf 134706483585203) (lf 1400875) (lf 1400875)) (node (lf 1396146674501828646) (lf 3440943) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 96216999387271) (lf 15906611405) (lf 1966192) (lf 96216999387271)) (node (lf 990879889489084556) (lf 15504007335) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1360113478899417102) (lf 2040039) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115288719529) (lf 3547567) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 86321931657363) (lf 14430134419) (lf 86321931657363) (lf 86321931657363)) (node (lf 106113677893785) (lf 129758144512202) (lf 106113677893785) (lf 106113677893785)) (node (lf 106114751783081) (lf 1024115) (lf 106114751783081) (lf 106114751783081)) (node (lf 12550815914) (lf 3424615) (lf 12550815914) (lf 12550815914))))) (node (node (node (node (lf 1138823) (lf 1581121) (lf 3482023) (lf 1138823)) (node (lf 954862087519248530) (lf 16443416787) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1417385) (lf 139104396091627) (lf 1417385) (lf 1417385)) (node (lf 132503030849681) (lf 876603) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 92919001325703) (lf 1630279) (lf 126454038577176) (lf 92919001325703)) (node (lf 6789122479188201341064) (lf 119311441764505) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825541159) (lf 132506990739632) (lf 3825541159) (lf 3825541159)) (node (lf 133603213631667) (lf 3326235) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 95118293082253) (lf 1663051) (lf 1523770) (lf 95118293082253)) (node (lf 10537361547) (lf 14832738461) (lf 10537361547) (lf 10537361547)) (node (lf 129205167055019) (lf 1099011914909499570) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416639155) (lf 3359031) (lf 12416639155) (lf 12416639155))) (node (node (lf 7674638256168252850312) (lf 1712209) (lf 136354877866086) (lf 7674638256168252850312)) (node (lf 157232310468622) (lf 13282196222757367775272) (lf 157232310468622) (lf 157232310468622)) (node (lf 96768768688294) (lf 1990839) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115288604825) (lf 3457359) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1105927) (lf 1441187618644951072) (lf 3424633) (lf 1105927)) (node (lf 3691175943) (lf 16443482325) (lf 3691175943) (lf 3691175943)) (node (lf 1368103) (lf 139104127639725) (lf 1368103) (lf 1368103)) (node (lf 132504104607913) (lf 16980541660) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 900812294115631238) (lf 117661167575174) (lf 1277980) (lf 900812294115631238)) (node (lf 7969822190145161576584) (lf 1117012018962530504) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11879653543) (lf 7852679219) (lf 11879653543) (lf 11879653543)) (node (lf 12416622771) (lf 3490079) (lf 12416622771) (lf 12416622771))) (node (node (lf 1171471) (lf 128656552321162) (lf 1572928) (lf 1171471)) (node (lf 1286173) (lf 16242229475) (lf 1286173) (lf 1286173)) (node (lf 4094009387) (lf 139104664576213) (lf 4094009387) (lf 4094009387)) (node (lf 35737953558581) (lf 3522871) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 5570453523) (lf 132505178579089) (lf 138554169589866) (lf 5570453523)) (node (lf 2214830105) (lf 1117024664621465800) (lf 2214830105) (lf 2214830105)) (node (lf 1450033) (lf 1117025763931635894) (lf 1450033) (lf 1450033)) (node (lf 1531963) (lf 3359063) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 12953518240) (lf 3219847) (lf 13355786375)) (node (lf 118207768879239) (lf 1540279456911376406) (lf 118207768879239) (lf 118207768879239)) (node (lf 96218610196615) (lf 1135039063399170220) (lf 96218610196615) (lf 96218610196615)) (node (lf 1466419) (lf 3227907) (lf 1466419) (lf 1466419))) (node (node (lf 10403045515) (lf 13490512009) (lf 1425454) (lf 10403045515)) (node (lf 1946378251) (lf 14765670602) (lf 1946378251) (lf 1946378251)) (node (lf 15637881001) (lf 16443662547) (lf 15637881001) (lf 15637881001)) (node (lf 16443187381) (lf 3260709) (lf 16443187381) (lf 16443187381))) (node (node (lf 3154239495) (lf 15906480331) (lf 131955757547606) (lf 3154239495)) (node (lf 720662262378037388) (lf 1612345848116068390) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15906250925) (lf 139104664330421) (lf 15906250925) (lf 15906250925)) (node (lf 66524279136281) (lf 3473729) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161240211) (lf 14430150867) (lf 138555109113976) (lf 14161240211)) (node (lf 4362346521) (lf 7315742763) (lf 4362346521) (lf 4362346521)) (node (lf 62125695688721) (lf 1693419987324829752) (lf 62125695688721) (lf 62125695688721)) (node (lf 3959840795) (lf 3539287) (lf 3959840795) (lf 3959840795)))) (node (node (node (lf 11208417415) (lf 1679561) (lf 131951059927056) (lf 11208417415)) (node (lf 963870385950048390) (lf 1777753) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035927981531660455) (lf 1657386792527724592) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 102816619602099) (lf 3449251) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 13624500363) (lf 15638143177) (lf 1490998) (lf 13624500363)) (node (lf 10404224881745549475850) (lf 14094516378) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 102816082665643) (lf 16309313747) (lf 102816082665643) (lf 102816082665643)) (node (lf 1396146674501828630) (lf 3457327) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 97317584773263) (lf 183623811153990) (lf 1982578) (lf 97317584773263)) (node (lf 990879889489035404) (lf 1044962122311188646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1360113478899384334) (lf 2040023) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 106115288719513) (lf 3342661) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 117108257235091) (lf 16309182611) (lf 117108257235091) (lf 117108257235091)) (node (lf 106113677893777) (lf 129758144512170) (lf 106113677893777) (lf 106113677893777)) (node (lf 97318524493969) (lf 1024107) (lf 97318524493969) (lf 97318524493969)) (node (lf 12550815898) (lf 3211625) (lf 12550815898) (lf 12550815898))))) (node (node (node (node (lf 1204359) (lf 35737953509409) (lf 3539313) (lf 1204359)) (node (lf 1237015) (lf 14295916693) (lf 1237015) (lf 1237015)) (node (lf 1482921) (lf 132507057873101) (lf 1482921) (lf 1482921)) (node (lf 106114751766673) (lf 139104664527069) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 110511187370119) (lf 6912925767) (lf 131951596797976) (lf 110511187370119)) (node (lf 7969714099905612644488) (lf 119311441666201) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3825606697) (lf 132506990543024) (lf 3825606697) (lf 3825606697)) (node (lf 133603213598867) (lf 3359007) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 112710479126669) (lf 1486246156249423882) (lf 133053390143546) (lf 112710479126669)) (node (lf 12550643867) (lf 16980353181) (lf 12550643867) (lf 12550643867)) (node (lf 129204361715851) (lf 2007157) (lf 129204361715851) (lf 129204361715851)) (node (lf 100617327796375) (lf 3424567) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 7674638256168252833928) (lf 7583965261) (lf 138553901154406) (lf 7674638256168252833928)) (node (lf 157232310435854) (lf 132506789404873) (lf 157232310435854) (lf 157232310435854)) (node (lf 96768768688270) (lf 1892567) (lf 96768768688270) (lf 96768768688270)) (node (lf 136902151184553) (lf 3490127) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 2617434119) (lf 106115288670369) (lf 3449251) (lf 2617434119)) (node (lf 5838921751) (lf 14832803989) (lf 5838921751) (lf 5838921751)) (node (lf 30239724216359) (lf 139104396091597) (lf 30239724216359) (lf 30239724216359)) (node (lf 132504104607889) (lf 16980476124) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 2885902347) (lf 7047094345) (lf 126454307012636) (lf 2885902347)) (node (lf 7969822190145161560200) (lf 14832787611) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416524455) (lf 7718199347) (lf 12416524455) (lf 12416524455)) (node (lf 12148170901) (lf 3522847) (lf 12148170901) (lf 12148170901))) (node (node (lf 3154255887) (lf 5436448843) (lf 126456722931776) (lf 3154255887)) (node (lf 121506840682651) (lf 16242262243) (lf 121506840682651) (lf 121506840682651)) (node (lf 11879686315) (lf 139104664576181) (lf 11879686315) (lf 11879686315)) (node (lf 66524279136309) (lf 3350935) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 10403094675) (lf 132505178546321) (lf 133057014022256) (lf 10403094675)) (node (lf 2214830097) (lf 1117020816129196200) (lf 2214830097) (lf 2214830097)) (node (lf 35737416622125) (lf 2039929) (lf 35737416622125) (lf 35737416622125)) (node (lf 4094124083) (lf 3424599) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 10134610055) (lf 12953452704) (lf 3383707) (lf 10134610055)) (node (lf 819738705199775878) (lf 1540278906820018198) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 127005338443943) (lf 1974385) (lf 127005338443943) (lf 127005338443943)) (node (lf 63225610018867) (lf 3285391) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 13624270987) (lf 14564335817) (lf 102266795671606) (lf 13624270987)) (node (lf 3959660571) (lf 14765670554) (lf 3959660571) (lf 3959660571)) (node (lf 15637749897) (lf 16443662515) (lf 15637749897) (lf 15637749897)) (node (lf 16443154581) (lf 3326245) (lf 16443154581) (lf 16443154581))) (node (node (lf 122887) (lf 14832771277) (lf 1884262) (lf 122887)) (node (lf 8117288054694580748428) (lf 1612345298024710182) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1433647) (lf 1117027414004367540) (lf 1433647) (lf 1433647)) (node (lf 66524816023577) (lf 3506497) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 14161436819) (lf 118211795902611) (lf 14161436819) (lf 14161436819)) (node (lf 4362346513) (lf 130307900334251) (lf 4362346513) (lf 4362346513)) (node (lf 106114751783085) (lf 16712114361) (lf 106114751783085) (lf 106114751783085)) (node (lf 3959775259) (lf 3514795) (lf 3959775259) (lf 3959775259)))) (node (node (node (lf 7305658333200028598407) (lf 1745097) (lf 100065759117336) (lf 7305658333200028598407)) (node (lf 101715094462613) (lf 66526426882133) (lf 101715094462613) (lf 101715094462613)) (node (lf 1035927981128999046) (lf 1657386792259289136) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102816485367955) (lf 3482023) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 86321394720907) (lf 14564270217) (lf 131953610063926) (lf 86321394720907)) (node (lf 102814874558611) (lf 16980353237) (lf 102814874558611) (lf 102814874558611)) (node (lf 102815948431499) (lf 16309313715) (lf 102815948431499) (lf 102815948431499)) (node (lf 1396146674501730326) (lf 3506479) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 97317584773257) (lf 183623811153934) (lf 2031736) (lf 97317584773257)) (node (lf 2214813719) (lf 1908841) (lf 2214813719) (lf 2214813719)) (node (lf 1360112928808026126) (lf 2039991) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 106115288703129) (lf 3244363) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 99516339658901) (lf 1089988771796639890) (lf 99516339658901) (lf 99516339658901)) (node (lf 106113677861009) (lf 1062978719843958954) (lf 106113677861009) (lf 106113677861009)) (node (lf 132503030849705) (lf 1024059) (lf 132503030849705) (lf 132503030849705)) (node (lf 12550750362) (lf 3342697) (lf 12550750362) (lf 12550750362))))) (node (node (node (node (lf 1204363) (lf 1441187618913452064) (lf 3252619) (lf 1204363)) (node (lf 3691192343) (lf 14832836821) (lf 3691192343) (lf 3691192343)) (node (lf 1482925) (lf 132507057873069) (lf 1482925) (lf 1482925)) (node (lf 132504104607917) (lf 139104597410012) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 92919001391241) (lf 118210990497927) (lf 136349643374616) (lf 92919001391241)) (node (lf 7969822190145161576596) (lf 136903762026649) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7046832169) (lf 132506722107568) (lf 7046832169) (lf 7046832169)) (node (lf 1089971177462849682) (lf 3440927) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 112711552966797) (lf 15772262603) (lf 138550948364346) (lf 112711552966797)) (node (lf 12550627475) (lf 194621209395299) (lf 12550627475) (lf 12550627475)) (node (lf 129205167022219) (lf 66528306159701) (lf 129205167022219) (lf 129205167022219)) (node (lf 828762948696850582) (lf 3473719) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1812127763) (lf 7583965257) (lf 131957099724906) (lf 1812127763)) (node (lf 157231907782670) (lf 132506789404841) (lf 157231907782670) (lf 157231907782670)) (node (lf 96768768655502) (lf 1892535) (lf 96768768655502) (lf 96768768655502)) (node (lf 9150449853405433594024) (lf 3539279) (lf 9150449853405433594024) (lf 9150449853405433594024)))) (node (node (node (lf 9597689991) (lf 106115221553312) (lf 3539321) (lf 9597689991)) (node (lf 118207768879251) (lf 1761367) (lf 118207768879251) (lf 118207768879251)) (node (lf 56628540203047) (lf 139104396091565) (lf 56628540203047) (lf 56628540203047)) (node (lf 8855234388183685070992) (lf 139104597410012) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 5033385995) (lf 14027399367) (lf 136349911810076) (lf 5033385995)) (node (lf 1269787) (lf 14832722075) (lf 1269787) (lf 1269787)) (node (lf 12416589993) (lf 63228563054643) (lf 12416589993) (lf 12416589993)) (node (lf 16443154611) (lf 3178789) (lf 16443154611) (lf 16443154611))) (node (node (lf 139279) (lf 14027432139) (lf 131954281152576) (lf 139279)) (node (lf 86322065875085) (lf 1892455) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906218155) (lf 139104933028053) (lf 15906218155) (lf 15906218155)) (node (lf 35737953558553) (lf 3375425) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403111059) (lf 1728595) (lf 136355548954736) (lf 10403111059)) (node (lf 4362346525) (lf 1117024664621220008) (lf 4362346525) (lf 4362346525)) (node (lf 26941189365777) (lf 1693419988130267192) (lf 26941189365777) (lf 26941189365777)) (node (lf 4094124059) (lf 3473751) (lf 4094124059) (lf 4094124059)))) (node (node (node (lf 11208351879) (lf 106115221553312) (lf 100065222246416) (lf 11208351879)) (node (lf 963870386017198226) (lf 14564384979) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 100617059360903) (lf 1657386792527921232) (lf 100617059360903) (lf 100617059360903)) (node (lf 32439284424723) (lf 3326211) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 11476885643) (lf 15638077641) (lf 105565330604086) (lf 11476885643)) (node (lf 3959644179) (lf 14765605018) (lf 3959644179) (lf 3959644179)) (node (lf 8560118009301034123400) (lf 134706483716275) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1098979476296319124) (lf 3359023) (lf 1098979476296319124) (lf 1098979476296319124))) (node (node (lf 385039) (lf 14027432077) (lf 1917034) (lf 385039)) (node (lf 990879889489084564) (lf 15638257891) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1360113478899417126) (lf 2040051) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 106115288719541) (lf 3522881) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 7748434236364146507923) (lf 16309215443) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 88521223381137) (lf 130307900137643) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849709) (lf 1121530463204868280) (lf 132503030849709) (lf 132503030849709)) (node (lf 102816351084699) (lf 3342691) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 84122371432583) (lf 1745101) (lf 117657945423896) (lf 84122371432583)) (node (lf 119307280507029) (lf 66526426882121) (lf 119307280507029) (lf 119307280507029)) (node (lf 1035927981531652230) (lf 132507057856689) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133603213615283) (lf 3514795) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 95118293049483) (lf 15638012041) (lf 136351656640566) (lf 95118293049483)) (node (lf 10537361555) (lf 14832803997) (lf 10537361555) (lf 10537361555)) (node (lf 129205167038635) (lf 16309182643) (lf 129205167038635) (lf 129205167038635)) (node (lf 1396146124410372118) (lf 3522863) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 6493974569610265067656) (lf 183623811121166) (lf 2064508) (lf 6493974569610265067656)) (node (lf 2214813711) (lf 66528037642343) (lf 2214813711) (lf 2214813711)) (node (lf 97318524510375) (lf 1990887) (lf 97318524510375) (lf 97318524510375)) (node (lf 136902151184565) (lf 3359055) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 117108525703317) (lf 5973385299) (lf 117108525703317) (lf 117108525703317)) (node (lf 88521156264080) (lf 129207784521898) (lf 88521156264080) (lf 88521156264080)) (node (lf 106114751783057) (lf 942187) (lf 106114751783057) (lf 106114751783057)) (node (lf 102816283967642) (lf 3375473) (lf 102816283967642) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def p2569663 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56223ac2350441 0x10541d24477809a 0xee223cc3cf074b 0x11ee1fc83b9881a) (w 0x11f622a82df08b9 0xf5a23fc415079d 0xe7c1ea43d78742 0x7ea1eac3ab0416)) (q (w 0x10342054481815e 0x120e15282208817 0xeda242c415076d 0x93c23a43b788fe) (w 0x11fe20a83fe849f 0x5a21d6c3a10759 0x43c0ab44878286 0x12260b8820a82af))) (q (q (w 0x122e1dd84030751 0x22246c0f50831 0x7440dc448f834a 0x124624580e28373) (w 0xc82249c14f0711 0xc0c17c44958606 0x12660ee8108892f 0x85a24dc40307c5)) (q (w 0xfd41f2449d8316 0xe6c1e243e5877a 0xe340a982148737 0x12660f18498893f) (w 0xeea241c2a30905 0xf4c0ad83bb873a 0xf0e20a83c287a7 0xe7c1e444a1879e)))) (q (q (q (w 0x12961d581bd0947 0xe9c1f6c40d07d9 0xfaa254c293094f 0xe6c1d343eb882a) (w 0xc741d084048957 0xeac25181be895b 0x12be037809a8947 0x8521d0c3a1077d)) (q (w 0xb0411044b182ea 0xe7e1cf83aa8967 0x112c1d5c1d108b9 0xe541e044b58876) (w 0xed20ccc3b30332 0x7e21cac1010732 0x7e21ccc211029a 0x58a1d9c1fb006e))) (q (q (w 0x10541ef43b58286 0xee61dc83c48783 0x3921e2c1870429 0xf5407244158952) (w 0xa340688082896f 0xb0c06a408380da 0x56c24580e481a3 0xc8c11b82ec8973)) (q (w 0x66c0fc42ed864a 0xe761ce84008977 0x1006081810703d1 0x116225ec0c501fd) (w 0x9cc14c44bf8646 0x130e09982408983 0x572262c1ab03f5 0x10441c843b98772))))) (q (q (q (q (w 0xe460808001075e 0xebe0ac83b70411 0x10460e781d1084d 0xbfa16ac10f05a9) (w 0xbea213c0370072 0x11fc1ef44c78606 0x11fe1a2838687bf 0x13261ac83570595)) (q (w 0x132e1b183670595 0xacc259c2bd0965 0x31c13c82ba899b 0x81c25081ba899f) (w 0x11fe180847e8943 0x842268c28304f9 0x9dc15d44d383b2 0xfe620683f889ab))) (q (q (w 0x642206c2870441 0x94c1254191820e 0xe601c824a89af 0xefa1e1c3c307fd) (w 0xfc06943bf895a 0x84c09781e8807f 0x68c0ff44ad842a 0xa2614483868347)) (q (w 0xb061608247056d 0x10c6218804d082d 0xa420ccc1990201 0xad2148c0e1094e) (w 0xb2a128c2bb04a2 0xaca26cc36106ca 0x39201cc2b50072 0xd5226dc1bb0956)))) (q (q (q (w 0x84a26ec1af0672 0x6bc0fc44df81f2 0x138e18482f889c3 0x6ea272c24905fd) (w 0x12a407044e78956 0x862274c08d0953 0xfd41f8421987b6 0xf2e1ec83ca87b7)) (q (w 0xaca1ecc18b0421 0x3821f8c25904a6 0xea407143f5811a 0xaea1f1c3e30806) (w 0x2340dd44038192 0x13b615e838689d7 0x21cbc3970001 0xec408040018726))) (q (q (w 0x101c00041018826 0xe4e1e683a28003 0x13721cbc3cd072d 0xdc0a443a38506) (w 0xf361f182608763 0xfda1f1c39d0635 0xf7c12d43f7872e 0xc0417c4407862e)) (q (w 0x1376141838a8827 0x22277c14f0625 0xfec17044f1802e 0xd3c1c341018202) (w 0xa26143828885c3 0xc8a1fdc18d0429 0xbe2279c325046e 0xe32182c305048e)))))) (q (q (q (q (q (w 0xe541fe44f58606 0xff606184d4872b 0x7ea26ac4b30719 0x3140fd44f7855e) (w 0x8d411d849489f3 0x13ee06081fc846b 0x1ce15b807304f9 0xada27ec13f03f9)) (q (w 0xafc11044ff8496 0x96427742bf8586 0x882277c2f905fe 0x11d2153c2a9054e) (w 0xaca12ac28704aa 0x2fc15a407380e6 0x91e12384e28553 0xe2a23ac30b0719))) (q (q (w 0x1c40d344e386a2 0x104a280c1f903fa 0xb8411044138486 0xa2415542e18966) (w 0xe3a11ac303046a 0x1ec03b42898746 0x1ee04680e480ef 0x1262155c0fb0425)) (q (w 0xe3e1098215030a 0xe3213dc27b0551 0x87c18842a9861a 0x141604384da8a07) (w 0xc82283c34d0715 0x9f2284c22104b2 0x5040fe450b80ea 0x7560ea843e8a1b)))) (q (q (q (w 0x10d221fc14303fd 0xedc0ac443586fa 0x2dc05c8396876f 0x143e06281fc8173) (w 0x7f2288c05902cd 0x22420a45138286 0xb241a1836a882b 0x145e0cf81f88a2b)) (q (w 0x14660c481e3042d 0x85228dc1dd0425 0x4540b1451d830a 0x7f403881f88a3f) (w 0xccc14183548a43 0x148e25982b48507 0xbb2292c1af034d 0x56a293c10302ee))) (q (q (w 0x52c1c843bf877e 0x14a60c382108297 0x1152295c28104f9 0x1374291452d821e) (w 0xbfa15ec21d057a 0x97a26ec2fb04a6 0x14b421d425f844a 0xc1e18382fa8a5f)) (q (w 0x13c2298c08d09b5 0x13c60b281630066 0x14d60fe85338a42 0xa2e1c4828b06a9) (w 0x8942244537871a 0x4b40b14449889a 0xa2c23a4539825e 0x94052428b8616))))) (q (q (q (q (w 0x149e18785268a77 0x7e229ec30b05f5 0xc0c191453f8356 0xaec128824a8647) (w 0x13140d381fa8497 0x15061a4838884a3 0x17c03182570091 0x95e12c831080bf)) (q (w 0x150e1c583890286 0xbfa2a2c1b30a7e 0xd7c28a45478286 0xaec03a81fa8a2b) (w 0x95c1c54549818e 0x152e0d982578712 0xd0a2a2c5450425 0x44c28842ad855a))) (q (q (w 0x92406182b68a23 0x5c416f83188a9b 0xa601480a48a9f 0xe222a8c2c501fd) (w 0x794108455386a2 0x155e259838a8aab 0x8822acc3030711 0x31415a455b84da)) (q (w 0x8de11b82ee8abb 0x1174150c2a10841 0x50c270455f88a2 0xd4e1a982208ac3) (w 0x146a246c48d0895 0x3f428c456381f2 0xa8615084508a33 0xa2a276c34b09d9)))) (q (q (q (w 0x41c2a2428b820e 0x25c00280988a8b 0x1004108409781fa 0x10060eb82108133) (w 0xe5417145658212 0xe56134841885c7 0xc4e17d84dd0625 0x14d226ec2af05f1)) (q (w 0x33407f45678286 0x7060e081f88ad3 0x12ec2b5c3b103f5 0x62c269456d820e) (w 0x5860e081608adf 0x8420e0c19b0211 0xdba0afc4bb02be 0x2c41cb457185be))) (q (q (w 0x31415b43978166 0x15d612484028ae7 0x152a2bbc05902d1 0x140c1aa454b820e) (w 0x14da1aac2570a6e 0xbea281c35502a6 0x147a189c31302a6 0x14e4084451f82f2)) (q (w 0x4ec29045398a7e 0x11ee23d815a8af3 0xe2a2bdc37f08b5 0xc7c1bb82a70aa2) (w 0x6341098389061a 0xd44084430d8422 0x8440c383d9061a 0x77c1878108830f))))))) (q (q (q (q (q (q (w 0xdd41c4818703ca 0x1d41254187830e 0x234043841e83cb 0x10740448438861b) (w 0x3c420c4089861a 0x5641f2825c81e3 0xf6602b8260861b 0x2340de43e5844a)) (q (w 0x10e609f853c883f 0x82229ec2250799 0x15c25c457d82e2 0x16060bf82148aff) (w 0x7ea2c1c0c90011 0x5dc0844585833a 0xc8a2c4c17d0b0f 0x544069432385ce))) (q (q (w 0x162e1a4838a82a3 0x6e22c6c1df0425 0x6e6087854f0786 0x562192c3030649) (w 0x9ac2ad43c38916 0x153e0d9838884d7 0xc9a2adc2c50719 0x10a2136c2e504da)) (q (w 0x122c0ae42e583a2 0x7f22c7c0e50917 0xe4c1f44591829e 0x1a603482710176) (w 0x2ee04684e707e9 0xe4e1bd837908d1 0x15da16ac22505a9 0xdec22b44e78286)))) (q (q (q (w 0x10440ea841c8aef 0xc1e09f830683ab 0x7e2208c05701c9 0xbdc0a4456b8ad6) (w 0xe8c2c882b90076 0x3141c581fb071a 0xea21d1c50f058a 0xbdc26b43e387c6)) (q (w 0xdfc23644d78076 0xb4e23d82d28b23 0x2209ec13d03f9 0x6fa23dc0c1017a) (w 0x67c0fd43b98772 0xb96172842e8b27 0x11aa217c14d0211 0x41c12b446b86fe))) (q (q (w 0x414083818e8b2b 0xe041be84708b2f 0x111c1bc84448b33 0x3b421544458b32) (w 0x111e124800881db 0x85a2ccc22508c1 0x76424e459b81f6 0x15c1128414893b)) (q (w 0xe4c2358470882b 0xaec1a084ee8727 0xaf42854341856e 0x314162855d03f6) (w 0x11ae0c480fe857b 0x15b20a8c20d02a1 0x51c17f44718336 0x142e0a9818e89df))))) (q (q (q (q (w 0x5622aec0e90425 0xc0c26e44918922 0x42423884f589ea 0xb2c29481c103f6) (w 0x11c610883670316 0x57a2b6c2af03f9 0x12ec084415f83ae 0xa0410f84fe8b3b)) (q (w 0x422140c24b04fa 0xaa41a944ff829e 0x522154c4b30716 0x75c1094353829a) (w 0x117c1bc845a8b3f 0x3fa2d1c3630b43 0x2bc0fe42bd857a 0xeb40ac80e30272))) (q (q (w 0xc0418c84050742 0x165c22c853708fa 0x76c108847102d6 0x55420c804d057a) (w 0x1082238c5a301d2 0x11c407e855f082a 0x1144074836708aa 0x168e1c0844288e3)) (q (w 0xd741b1845b08e2 0x70e0e181f888e3 0x116a2d2c37908bd 0x11c410945a78b46) (w 0xc2c27f859c8b53 0x8542d385370a06 0x16842cf85a903b2 0x1274084430b88e2)))) (q (q (q (w 0x11c42cf830b078a 0x97a185c36306ba 0x5e4219426984d2 0xed2238c30b078b) (w 0x11c4269449d8222 0x2402c80fe88e3 0x5840fe80c9018a 0x16720b0c13b0af2)) (q (w 0x5d422284d38286 0x159c22244ff8422 0x10cc23884ff041a 0x4221c9c3930616) (w 0x5d40bc821303ae 0xc2c1c98433042a 0x3b6076841883af 0x10aa0ebc36303ad))) (q (q (w 0xda40eb40eb81d6 0xda4185843283af 0xaf60bf82bc8617 0x50415e80910011) (w 0x57c0e3806f0976 0x70428181fb041a 0x75c185817902ea 0x7640b0810880df)) (q (w 0x1bc108840103b6 0x5e424e406f8616 0x140a0afc28b09a6 0xda403782150b3e) (w 0x1be0eb830b02be 0x15bc0c085270ac9 0x57c1b1806e82bf 0xd8c2d381d70616)))))) (q (q (q (q (q (w 0x57e0bc821680df 0x586221838308ad 0x422037c36700dd 0x68400441d78276) (w 0xdfc23341d983f6 0x85e063800883b7 0xa2e03c80f70145 0x7fa15ec14509c9)) (q (w 0xad20ffc1430342 0xd8c2c8430b858a 0x7fc004439388ce 0x5f4088816283ff) (w 0x76628681d88223 0x2a2200c1af0715 0x1ca118c2310466 0xf4a039c21f04a6))) (q (q (w 0x140210fc48902e2 0x3c4210423386ae 0x57e0f1815e81e3 0x94e22580ef0855) (w 0x2921e9c4a501c1 0x13ca222c079011e 0x5ac29a44678606 0x1184087843c88e3)) (q (w 0x12962528410893b 0x1352238c4710415 0xba419044bb8606 0x2400a816885d3) (w 0x10ca0d0c1a1038a 0x43c1dc432182ca 0x129e25382948773 0x47220ec5310839)))) (q (q (q (w 0x77c280411d802e 0x77c0eb44d38422 0x75e108855509a6 0x392269c04f01c9) (w 0x135602683c38786 0xb400681230295 0x38c0ad815900ce 0x6a41d683a101ca)) (q (w 0xb609482e2801b 0xf5c105800d0411 0x19e03e80d2801b 0x1f6052825500c9) (w 0x48e1d3839b083d 0x972094c17308ed 0x14fc280414b87be 0xd0c26585148353))) (q (q (w 0xb8e05783cc8413 0x11c21a1c0f30895 0x15c07343a18286 0x78e0f184de879b) (w 0x18c06780150149 0xc9a067c01f00ca 0x5d429a432785ce 0x6411543d78276)) (q (w 0xc6c17981288033 0x5cc1d4839d0776 0x122402b83b68253 0x4740b1417382e2) (w 0x5c08f411d82ca 0x1d603a81a6802f 0x14da08fc0fd0a39 0x6a2179c1a9029e))))) (q (q (q (q (w 0xede0a681530a82 0x131a1efc4e10711 0x153c29b44718286 0x406093810088ef) (w 0x59c16d822f0031 0x661738115064e 0xec208ac2a706ed 0x153c29f84c50606)) (q (w 0x3940458396824f 0x99410c422f81c6 0x4bc217421984ce 0xb6a132c2150426) (w 0x160a133c35f059a 0xb9e08b81d90a42 0x7641738141042d 0x70c0e341d9822e))) (q (q (w 0x1be1ae806e8387 0x71e23683b503b5 0x14f20edc1db08d9 0x12c057824301ea) (w 0x121c0a1851305fe 0x106c165846103b6 0x76a07ac1c702f6 0x4ec0b1815305f6)) (q (w 0xda422980f50212 0x7641b183670596 0x70c037844f0336 0x50c1c940f583b2) (w 0xd5207ac0f50387 0xcc0d041c78a96 0x7e40fe81c502d2 0x7ea019c1c301ea)))) (q (q (q (w 0x15dc22f40f5866a 0x6860bb843282d3 0x117c0fc83350711 0xdfc1bd844308b6) (w 0x115c0a9814d0706 0x40c18782ec8387 0x72407483d2838b 0x2342258211042a)) (q (w 0x7f40c980af0372 0x43c180814f03f2 0x72410884b48373 0x6e408e843283b3) (w 0x10ec08183890926 0x43c20f41b988aa 0x103c09d83cb0866 0xd1419a836f03f2))) (q (q (w 0x116423e81d90372 0x117422a8451038a 0xd5c1af83610876 0x110c22d845f06c6) (w 0x70c1c1837f06f6 0x8a416d41b988ae 0xe2417a81f88387 0xd7c198833d0592)) (q (w 0xa5413f8270838b 0x52c18d41d98526 0x76e16285728297 0xa2114c4d10715) (w 0x4c424a402981ee 0x21c25b4271864a 0x4ac243427f839e 0x9920b2c14302ca)))))))) (q (q (q (q (q (q (q (w 0x1032164c2130356 0x8f605180a7047a 0x34a173c1390921 0xc2408a42ed817a) (w 0x4560f0855306a2 0x78604684a700f5 0x66c088858702c5 0xc3e1a184208337)) (q (w 0x3fa192c39508b1 0x50c17d43278746 0xb6116802c8663 0x8b609684c50211) (w 0xcf60fc856d0801 0x10ca1a1c1070a01 0x15ec234439380ae 0x8741a78556872b))) (q (q (w 0x8741398522869f 0x9ce1bf8456843b 0xe561b1837f872a 0x15aa1cbc30b04a5) (w 0x3b412985810a3a 0xec60b080e909f2 0x1ca1dac37b08bd 0x3cc13f407384b2)) (q (w 0x8ce1ae823284b3 0x49a067c0f7019d 0x5f400c40f7820e 0x49e08382f28033) (w 0x7820bec36108a1 0x165213fc225009e 0x9942b5834d0302 0x5840fc8215029a)))) (q (q (q (w 0xab2179c16906fe 0xab60fd838b038a 0x7e41c684d70565 0xdfc0b482ad0666) (w 0x15a402c8216881b 0x84424c812d02ce 0xdc2b5810902f2 0xdfc156834d03f2)) (q (w 0x5a40fd840d05e6 0x1172179c1610372 0xe32206c37f06ae 0xfc611084b307e2) (w 0x5ac16e82df097d 0x115425a820b06de 0xe9420583cf0896 0xe1421d83f5074e))) (q (q (w 0xe541f8821b0072 0xd2c1a282f30762 0x3d4057835f02d2 0x10341b6828f0412) (w 0x40201cc16106fe 0x12041fa40f582da 0x5b61ca843a8203 0x826112835f08a9)) (q (w 0xa541f983ad0201 0x9bc0b083b10412 0x5b4046837f0072 0x158c07c82648073) (w 0xdfc01c817c82db 0x5f61be84428073 0x3ac210420988be 0xa3e200810881d7))))) (q (q (q (q (w 0xaa179c13303cd 0xae05480a701fa 0x29e10881850649 0x10f422781d108dd) (w 0xa2e047828a8697 0x12821b6c4830889 0x14ac15d43b183a2 0x10d422042b7856e)) (q (w 0xa1c12a85088577 0xfc612483fc850f 0xff6074815f0919 0x3c2206c3570b4d) (w 0x1e417643fd87fa 0x2ac0d880a485db 0x103e25580e68363 0x7ec0fe819f04c9))) (q (q (w 0x2ee05d843a8837 0x10fa217c4d905fd 0x4140c84435891e 0x8fc09a82ee8323) (w 0x8fe0d784f6826b 0xbbe0a183130acd 0x9920b6c16d03f9 0x135c1c643138b1a)) (q (w 0x6c00a84868883 0x111623384ba8037 0xc72229c11909cd 0x116a102c36f040a) (w 0xd5c22d431d86be 0x11b61b0845a88d3 0x7a41aa83650031 0xe200cc2cd024e)))) (q (q (q (w 0x49e2b3853503ee 0x1414240c06f0875 0xd842288193083a 0x8440e4821501d2) (w 0x12c09381fb00de 0x4241a682ac824f 0x8b6116812d03ee 0x14d4116812702cd)) (q (w 0x105a093c21107ae 0x12640934167809e 0x150a093c21107ae 0x5d40848517069a) (w 0x49e093818102f2 0x10ec22c83e307e9 0xc0428980af064a 0x1bc228838904ae))) (q (q (w 0x1514074817f02d6 0x5d60c081790212 0x5d42b081af0071 0xaa20bac1790212) (w 0xe2c06680ff04da 0x85400c84c50366 0x6a40a181c70932 0x5d4108806f03ae)) (q (w 0x5d40eb836b024e 0xd0a00cc12700de 0x1bc09380190276 0x14dc1ba84928033) (w 0x5341088107029e 0x26207fc06f0686 0x1bc249814d0692 0x8541db84ac824f)))))) (q (q (q (q (q (w 0x5d6083806f0426 0xe342c5850b0131 0x103a04cc10300de 0x1064275808d009a) (w 0x2bc0fc81930876 0x106c28e82650392 0x3fc08384510426 0x5e600c806f0866)) (q (w 0x6e20d9c43101c5 0x2ec0c981f9027e 0x7240bc80e908a2 0x13429841b980de) (w 0x7ec0c9843b0832 0x10cc22881b9015e 0x5e407e80e90032 0x4a2026c06f0392))) (q (q (w 0x106422b8459014e 0x29c1fa81b2814f 0xcdc17e843300de 0xe341c480af0ada) (w 0x14a40a6815303fa 0x3f402683990422 0x64228817901d2 0x15a404c404d81fe)) (q (w 0x641088529030a 0x13409381fd02ea 0xd5c0f4409981fe 0x13404c8103020e) (w 0x1542026c06f01fe 0x13408485550312 0xd5c037850104ca 0xbdc2a4409986a2)))) (q (q (q (w 0x1bc1ab8501034e 0x13404c82570712 0x7dc15b40a7830e 0xcf417f40ff85ee) (w 0xd5c053819d01fe 0x26412b83890992 0x202053c187009a 0x6da036c28d00da)) (q (w 0x11ac2aa408183be 0x33403680810212 0x29c0fd81f90626 0x7ea036c04d0132) (w 0x1bc2808265097a 0x4242aa818906ae 0x206026806d09c6 0x1c0a482f70571))) (q (q (w 0x204292807503ee 0xe2c1c684e30a02 0x64037835700da 0x165c108406d809a) (w 0x1d603785010352 0x2061a6819f0559 0x22204cc33506d5 0x89414940a780de)) (q (w 0x74c0de83c907b6 0x14bc22a843b0842 0x1b42af843308ba 0x29c00c806f08a2) (w 0xd540d78256814f 0x88c13340cd8ad6 0x6ec1e483db0526 0x3fe191856b0326))))) (q (q (q (q (w 0x15ac12b8335038d 0x6ec0c98100820f 0xa4c1f983ad0796 0x11dc17a82db0446) (w 0x3fc083835f0352 0x8440e4812d0266 0xa4207fc06f0312 0x18402584db065a)) (q (w 0x42c16d8237026a 0x124274822307a6 0x2bc01b82f50612 0x834262853f0a9e) (w 0x42407d80e90392 0x18617b833c8093 0x2040fd819d056d 0x22080c04d0212))) (q (q (w 0xcb40df810b003a 0xe9c11182910736 0x32406380e10952 0x12042288101015e) (w 0x424040845b0abe 0xe22080c04d00da 0x186030838d047e 0x17402d80970201)) (q (w 0x18422d80490422 0x3fc0848081019a 0x1204074855f0112 0x114400c806d014e) (w 0x842024c04d00de 0x424024818d01ee 0x11442af808901fe 0x1bc036804d0032)))) (q (q (q (w 0xc9c0748481014e 0x1172024c06d0032 0xb6c20582dd06e6 0xf4c11183a70216) (w 0x22407584e907ea 0x120405384510746 0xd4c17a80af0392 0x14fc2628037042a)) (q (w 0x1bc256855f0a9e 0x64024821300da 0xc0c03082f8806f 0x20416c837f0093) (w 0x4ac084811b031e 0x84c07e821100de 0xdc00c804d0932 0x1860e182a880bb))) (q (q (w 0x12bc11882870055 0xf7c18f82db00c2 0x15ac0fb8401035a 0x424040836b0092) (w 0x84403781870316 0x64026849900ba 0x8ac16d402b806e 0x111c17f404986d6)) (q (w 0x10cc02b82e70a42 0x26412b4061815e 0x1241af80610ad6 0xc4421382168093) (w 0xb9a024c0490436 0x10cc024823300ae 0x4c42cb80af02d6 0xe141bb4049831e))))))) (q (q (q (q (q (q (w 0x9f415382f70566 0x8cc1a7807306a6 0x63c098859706ae 0x84400c821301fa) (w 0x18602680370932 0x70c25982290999 0x1b6002806f06d6 0xab414183850565)) (q (w 0x165c0fb82f700da 0x14030818f0262 0x3f402e80490006 0xac037821101d2) (w 0x6402684990426 0x15b41c5406d806e 0x7e428082ff066a 0xac2cb806f00da))) (q (q (w 0x84c07e82110032 0x1b601b804d0932 0x15ac12b83350199 0xc002806100da) (w 0x3a4108806f0092 0x1264109805d01fa 0xac01b8019009a 0x1c419a85248057)) (q (w 0x12426e856a8093 0x1bc015838d0712 0x1062015c019009a 0x8e4054808509aa) (w 0x4e411a84bb092a 0x14dc27081b50b2e 0x8440b584330712 0x126410980fd01d2)))) (q (q (q (w 0x12601b8019009a 0x12418182f500e9 0xb3426482cb05ae 0x84c07e802b038a) (w 0xdc00c804d0932 0x106404684d48057 0x5ac219806f0876 0x3f401581fd0272)) (q (w 0x1264108821301d2 0x114400c804d006e 0x107c092815a8033 0xeec1d3839b021a) (w 0xd6c228402b8752 0x1261ad8018806f 0x62026c32f08d1 0x13c134405d86ca))) (q (q (w 0x18625184d2809f 0x103201bc08d006d 0x9dc22d40498092 0x1ce1b1845a80db) (w 0x116a03ac19f08b5 0xca40d340818676 0x266194827c812f 0x116a053c33f08b5)) (q (w 0xccc22d40a98672 0x3de0d2845a819b 0x116a07fc3290595 0x9ec22d410189da) (w 0x42e1948250820f 0x1402086c3290a6d 0xd0422d41258652 0x4a60d1845a824f))))) (q (q (q (q (w 0x116a095c3290501 0x106c22d412d8a0e 0x4ce1f8845a8263 0x116a09ac59308b5) (w 0x10d422d414d8a2e 0x5d625180e682a7 0xb618d802d0631 0x4c20bcc3a10865)) (q (w 0x4ec08e40fb81f6 0x60422241038206 0x94c074838e823b 0x8e01180a28263) (w 0x120c02080f901a1 0x25404d809f0186 0x137a020c06f0006 0x1bc00180950142))) (q (q (w 0x2b401f84988137 0xc04a80f90136 0x137a01fc04100de 0xc04a803f013a) (w 0x9ca01fc0c300de 0x6042194041860a 0x26e25a84ea812b 0x11b204ec37908d9)) (q (w 0x85c0ff409f8702 0x168c050c117057a 0xb8a056c2cf01fe 0x16411281ff04a6) (w 0x5ac0a5832508a2 0x58c18082430096 0x151c1b484870a1e 0x2b42d181430662)))) (q (q (q (w 0xb3c07f8315057a 0x64225405980de 0x11e410340ad88be 0xf5407140d181c2) (w 0x52e2898272822f 0x3ce07981cf0949 0xe4c0b2828f03f1 0x10e4025838d09ae)) (q (w 0x9cc2d1836501fe 0x52c1c941658b4a 0x52e2d18165055e 0x242a3811901fd) (w 0x52c2678393090e 0x466139804b0b46 0x10ba0a5c401012d 0x4641248393028a))) (q (q (w 0x9d403b411984e6 0xfd4057851280ef 0x6ec25580e0828b 0x21e04380f282cb) (w 0xad201fc007007d 0x5ec1fe406d80da 0x24c00f81b081e7 0x3ee06280fa8303)) (q (w 0x85204fc09f0885 0x6b41d9418781d2 0x22069c03d01a6 0x42423d80d30b0a) (w 0xaaa069c1850312 0x1403780c50216 0x61c04f80d308da 0x1607880eb01d2)))))) (q (q (q (q (q (w 0x422069c1250b45 0x1474084410b8a32 0x49600280e90a32 0x1409281dd0ab9) (w 0x3b42b18004824b 0x8c0844185824a 0x22011c0930932 0x3b4002808f007e)) (q (w 0x2fc004403f824a 0x61e07680c38186 0x9400984c10441 0x8c0238483014a) (w 0x35c06d81870126 0x494076800501d2 0x24c29d4013830a 0x54424c4023854a))) (q (q (w 0xfc0c3823d042a 0x3a415f82c30046 0x4c09280ed000a 0x5b4041849e8027) (w 0x117c04f81e30212 0x3b40c28013013a 0x1609280e9000a 0x2ac120835b05e5)) (q (w 0xa941b482270302 0x123404982bf003e 0x14074830f04a6 0x11b406285a28027) (w 0x11406c800504a6 0x94c00980e90906 0x4e002830f091a 0x88408482270985)))) (q (q (q (w 0x79a011c0450086 0x1941ad812f06d2 0x294055807f0046 0x24c00f80130302) (w 0x3a41878253091a 0x142464013800a 0x8c00f830e8047 0x4641df4023800a)) (q (w 0x10cc225810f02e2 0x79c16f812f0a22 0x11b41ad843b08ba 0x2ac0c0826306d2) (w 0x3a4049836508aa 0x14246830f0046 0x1fc13584590026 0x8c0748093014a))) (q (q (w 0x142468253061e 0x95415940238026 0xc3c01182a3049e 0x8c14b80050026) (w 0x8e0b8844a8027 0x9e405f839708bd 0x10ca012c00504a6 0x4cc004403f8306)) (q (w 0xdf41c1802508ae 0x142d182530886 0x30409e40258026 0x3a402182ed0012) (w 0x94c18780250026 0x94a021c005091a 0x11e012800509f6 0x941bd81db08bd))))) (q (q (q (q (w 0xec22b800504a6 0xee0128047028e 0x9c145812f00f9 0x1e403380d50212) (w 0xec00480bd011e 0xc3c012801301d2 0x10c002848d04a6 0x4240ce80768077)) (q (w 0x1e401480270442 0x120c1b680bd011e 0xec01e80450012 0xc3c129848d0086) (w 0x94009800501d2 0x41ee8244800b 0x4e1eb84328003 0x6fa012c13b0865))) (q (q (w 0x9e08782d5009a 0x512014c2c50855 0x10ca01dc3a108f2 0x5dc081403d80b2) (w 0x116046843a8087 0xb1a023c12300f5 0x11b4228404d87ee 0xc72032c08d00b3)) (q (w 0x22c07240678b46 0x1f6185842a80ef 0x128203fc5a300e5 0xb94214808380ca) (w 0xaec0e880828117 0xec421d408388e6 0x1b4228845d008a 0x1fc0458083058a)))) (q (q (q (w 0x110c05a81f303de 0x592036c5a3015e 0x20e25a80d103da 0x10ea02cc04500b1) (w 0x114402284430106 0x168c03f806d08da 0x934017800080db 0x1b2000c25f04c2)) (q (w 0x9aa017c44b02fa 0x1b618182710202 0xfa41f083ed03b1 0x37c05b80b90002) (w 0x14228822501ba 0xb4c048852e8003 0x4bc21980ab00ae 0xe5c067816b02f6))) (q (q (w 0xa4c14a829b04de 0x1234187801f01d2 0x142288455044a 0x10cc079806280ff) (w 0xeb407383cd0096 0x7c074807f07e6 0x112025c48d061e 0x116002845100e6)) (q (w 0xffc1c383450409 0xf841e083010816 0x812031c25b080e 0xe74204831708fe) (w 0x9bc14a83ef07d6 0x98c03182430566 0x89400080450096 0x117422a800508a2))))))))) (q (q (q (q (q (q (q (w 0x2400584430706 0x116423e81070a9a 0x4b423a810900da 0x123412980ef0052) (w 0xbc2d1820902c2 0x1da000c44b00ce 0x146c084400b80aa 0xbe07e815f0962)) (q (w 0x12c42b1815f0211 0x7c4245404581d2 0xe2a025c17501ce 0x824014807d019a) (w 0xa61c080b5015e 0x1064254802f0541 0xea424d804f044a 0x11b4228808d07ea))) (q (q (w 0x19c22a845908ba 0xe04014843b081a 0x15c1dc402f80de 0x7cc0fa806508aa) (w 0xe04032404f8702 0x1440cb804c80ab 0x12c0df82d100a6 0x115422c852f08fa)) (q (w 0xe9c1cd83f90702 0x1bc027805501c2 0xbc219816105e2 0x1bc21d840d00ce) (w 0x1360748580805f 0x134078804501d9 0x14bc02b804a808b 0x23401480450866)))) (q (q (q (w 0xbc00284510876 0x12a014c06700de 0x10cc297805700b2 0x156c21580b5023a) (w 0x1bc21d82090606 0xa40b0838100ce 0x5fc21940298886 0x1160aa811a805f)) (q (w 0x10ca025c1430865 0x58c219404d8226 0x1460aa8148809f 0x10ca029c1410865) (w 0x121c219405589e2 0x18e29c843280b3 0x165a032c5330865 0x444219406782aa))) (q (q (w 0x1de21f843280db 0x10ca019c0330865 0x55400b407d88e2 0x1fe0cd8432802f) (w 0x10ca041c5890865 0xbbc219408b82a6 0x6e00d8432811f 0x10ca048c4530865)) (q (w 0x28421940438086 0x27628f84328127 0x114201dc03b0865 0xa4000409f800a) (w 0x5c418c4001881a 0xb6180802c8053 0x35c14280790131 0x203cc2c50616))))) (q (q (q (q (w 0xabc0a5409983d6 0x40fe81f900e2 0x12c07f808f05fe 0x11b400c40718002) (w 0x924093408f8002 0x194026808b00ee 0x53408483c5009e 0x286000804b0026)) (q (w 0x112a052c08f0895 0x28603880a50142 0x286050806f0895 0x11440b58119022d) (w 0x7f401d80af00ca 0x80c025843d0696 0xd1c10c40a58002 0x102c117825d0ae2))) (q (q (w 0xf4408c83a50782 0xec0bc8451079e 0x94c21d842b096a 0x29422e80010406) (w 0x143c12982ff0486 0x284101804b01fe 0x1142052c4550002 0x10ec25a846d0076)) (q (w 0x143c12980010406 0x29405082030096 0xf4019403b8002 0x1cc01d84550002) (w 0x1c423440338076 0xce019835d0066 0xb1418584d70511 0x406281db09f2)))) (q (q (q (w 0x143c000403b84a6 0x1c60fe8000807b 0x2050c19d0001 0x4fc000407580ea) (w 0x2d60a38000814b 0x2025c04b0001 0x31c00040b78192 0x2f606280008173)) (q (w 0x205fc1f70001 0x7ec00040c183f2 0x960128000818b 0x2029c0530001) (w 0x13f400040c781ee 0x33620180008193 0x202cc0590001 0x14fc00040cf898a))) (q (q (w 0x3560e0800081a3 0x206bc5750001 0x18c00040d98a92 0x196032800080c7) (w 0x2034c09900d1 0x4a400040db89de 0x1de03b800081bb 0x206fc3df0001)) (q (w 0x4c000407d80fa 0x1fe03f80008027 0x204cc0990331 0x4d400040e1860e) (w 0x39e0a6800081cb 0x2045c08b0001 0x6c00040ef89f2 0x6600c80008037)))))) (q (q (q (q (q (w 0x2048c0910001 0x17400040438086 0x24e049800080bb 0x2056c0ad0001) (w 0x3ec00040f383b6 0x3cc16284408003 0x3de019827281e7 0x2fc12580a904ad)) (q (w 0x3dc02980250072 0x9601981690066 0x1c2054c0f708d9 0x64c25a80bb015e) (w 0x6423484510072 0x9407b80330152 0xea012c03302d2 0x5a201dc0050032))) (q (q (w 0xee012803b0066 0x115c00280190769 0x2a401e82528153 0x11a401280330076) (w 0x96019839501ee 0x9ca019c04b0071 0x29c125403b8096 0x14c01980bf0076)) (q (w 0x1f42d240338096 0x36a01dc02501fe 0x22c22380d70102 0x4240278055009a) (w 0x30403a80c70106 0xcc01280430076 0x33202ac2730077 0x1340048035014e)))) (q (q (q (w 0x20c084804f0642 0x15401c8075018e 0x9402180330076 0x1fc07f8092806b) (w 0xee025807701ba 0x1940d080d50181 0xe54025806d0076 0x28a012c035004a)) (q (w 0x6e025801b01a2 0xd604b81ab0421 0xee07183f502cd 0x3e007801100b1) (w 0x4605c80b70011 0x14c01283650255 0x2e00583908087 0x10a01cc0770071))) (q (q (w 0x14c02581e50096 0xe6012831d0072 0x1c2021c09b0875 0x2f412940398072) (w 0x13600880388097 0x19402e819101a5 0x9401980910072 0x13613985a5009a)) (q (w 0xe6c06081930085 0xd94228803b074e 0x2bc0328095007e 0x94019804d0072) (w 0x30c007801a8077 0xbc0d680f101da 0x424031820f0182 0x3a4012809d0026))))) (q (q (q (q (w 0xec01980390096 0xd9c012831d04e6 0x3e0128359004a 0x53c02882f701b1) (w 0x1e003800f021a 0x31400c809706b6 0x25a009c0710b4a 0x10da003c0c5000e)) (q (w 0x114402b844903c2 0x5c402b81588037 0x1c400385a4804b 0x744296821e800f) (w 0xdc2c7402f801e 0xde01b84368067 0x6fc196835b0035 0xdc20883a70736))) (q (q (w 0x3c2268437021e 0x1ea01bc0070026 0xe7c1ad845100ae 0x3c0b88157077a) (w 0x2c4059800a8073 0xebc24881cb0402 0x15c0b9842d073e 0xe401280f3077a)) (q (w 0x4e405281090242 0xdc0b88273000e 0x2e21d8071001e 0x1c09c80570065) (w 0x2c007849d087a 0x94a003c5a500e2 0x3a4187800500f2 0x1c1bc845f0017)))) (q (q (q (w 0x15c00740078026 0x1694181810c8027 0x5ac186403384e6 0xba4121846704c6) (w 0x125c17081390212 0x38400784c70606 0x15c13980410b4a 0x1c07f800f0066)) (q (w 0x108c16e8114800f 0x6bc06240338052 0x101401940378ab2 0x1134180800d04b2) (w 0x118400780490aa6 0x21402d801c8067 0xf0c03382270042 0x2d410882210012))) (q (q (w 0x87405082c90272 0x640628071019e 0x1132004c2c1001e 0xcc2318009005e) (w 0x11840078105008a 0x842009c013006e 0x5c4226801d819e 0x4c0b5844508c2)) (q (w 0x1692009c00f08ca 0x12d2010c273006e 0x1144225820b06b6 0x24242808d079e) (w 0x43c2d2815b0972 0x11402b8273001e 0x4c010800f020a 0x26003827306f2))))))) (q (q (q (q (q (w 0x4e13984450b49 0x760b5801d0895 0x3c00e817108b1 0x240b580070026) (w 0x6400540078876 0x1e00385a5000a 0x302004c0270529 0x5740b58139006a)) (q (w 0xea41dd852d02b6 0x3c00c811901c6 0xbea009c0b9015e 0xbc0e58201005a) (w 0x12242be81710272 0x1184226842d004a 0xea41dd839d001e 0x166200cc3a5079e))) (q (q (w 0xcb400d829502e2 0x64087817502b6 0x13d400980bd001e 0xfb404680ff0b4a) (w 0xfd41d483bb074e 0x15c00380af08a2 0x120c14c401b801e 0x21c1e98425010a)) (q (w 0x8c007844f0696 0xac41ad83d90446 0x57409c82ff0486 0x126c00c810f02b6) (w 0x46407183a90776 0x2bc00782470036 0x169427a8013017a 0x9cc21d80ff000e)))) (q (q (q (w 0x4e406f80d2800f 0xeec222816b02b2 0xd94228807b0752 0x9cc0038303001e) (w 0x1a009c00f00ae 0xa7c07a401986ca 0x654237837106de 0x14c425b84890656)) (q (w 0xf3c1d3840b011a 0x11441d5807b074a 0x4c00382cf0032 0x1c02e844b001e) (w 0x1a009c00f00ae 0x169421d801306b2 0x1a009c367000f 0xd74003401986d2))) (q (q (w 0xf6420980288037 0x3411283e7080a 0x15c23e845508a2 0x112c007817101fe) (w 0x4c003845900de 0x36139801b0032 0x98c13880d50189 0x90c09c816b061a)) (q (w 0x125c26384f5088a 0x15c22f80e1001e 0x3400380ff001e 0x1e1bc82730026) (w 0x2b2005c04b0015 0x161bc8007000a 0x3607782c90079 0x80c2d2800b000d))))) (q (q (q (q (w 0x8940044005800a 0x260028468800f 0x11b2005c00500e5 0x1418e4013800a) (w 0x6e29784a48033 0x108a00ec00f0876 0xe6c00781cf000e 0xe9c21d83f907da)) (q (w 0x740ea800f0822 0x112c00984510112 0x1e0058019061e 0x115200ec005011d) (w 0x157c210800f082a 0x6400984510012 0x3c400280008043 0x6003802101d6))) (q (q (w 0x3c04684b50035 0x64004801308a2 0x1e00280730876 0x7340b7806b0131) (w 0x1a200dc0610056 0xa4c14a8031053a 0x8941f283cd02ba 0x126c1cf83db00ae)) (q (w 0x107c1e383c90776 0x14bc004845d096a 0x3c046801908aa 0x10ec00282530196) (w 0x1e0058007013e 0x8ec175400b803a 0x5c00a81370156 0x1c0378001001e)))) (q (q (q (w 0x542cd805e802b 0x7c24c81090312 0x400380fd0006 0x324072810a8007) (w 0x560038001000a 0x5e003811f0001 0x4e40b580570921 0x126400180e7041e)) (q (w 0x407e800f000a 0x2bc00b8011000e 0xfec00c8009002a 0xe003800101fa) (w 0x5405e81310001 0x2c0b440038006 0x3e400640038006 0x11a000c0070002))) (q (w 0x1ec13f857f0036 0x115422e852f011a 0xc02b80050832 0x640098451001e) (w 0x10ec003806f0012 0x4076800700de 0x6 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569663 : (runProg 5 (evenMask 217) (s2569663,get4 s2569663 0) p2569663).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h48 h55 h59 h61 h79 h94 h95 h97 h103 h109 h112 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u39 := (R (R (R Z4105 u48 48) u103 103) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2569663 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1514,Z3829,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z507 u66 66),(R u98 Z2148 98),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2753,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1217,(R u63 (R u61 Z3137 61) 63),Z1217,Z1217⟩⟩,⟨⟨Z174,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3931 u48 48) u112 112),Z174⟩,⟨Z599,Z2233,Z599,Z599⟩,⟨Z970,(R (R Z2906 u119 119) u128 128),Z970,Z970⟩,⟨Z1273,Z3339,Z1273,Z1273⟩⟩,⟨⟨Z282,Z1850,Z4049,Z282⟩,⟨Z652,(R u109 Z2363 109),Z652,Z652⟩,⟨Z1063,Z2958,Z1063,Z1063⟩,⟨Z1369,Z3559,Z1369,Z1369⟩⟩,⟨⟨Z402,(R (R (R u39 Z1984 39) u47 47) u55 55),Z4154,Z402⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z2670 u50 50),(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R Z1176 u95 95),(R u127 (R u123 Z3056 123) 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1436,Z3683,Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1630 u31 31) u64 64),Z3858,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z519 15),(R u98 Z2157 98),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2787,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1225,(R (R (R Z3225 u94 94) u125 125) u128 128),Z1225,Z1225⟩⟩,⟨⟨Z185,Z1782,Z3944,Z185⟩,⟨Z615,Z2269,Z615,Z615⟩,⟨(R u18 Z985 18),Z2912,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u18 Z1299 18),Z3464,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u109 Z1898 109),Z4068,(R Z298 u66 66)⟩,⟨(R u109 Z664 109),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1072 u81 81),Z2992,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1394,Z3578,Z1394,Z1394⟩⟩,⟨⟨(R u1 Z424 1),(R u39 Z2021 39),Z4159,(R u1 Z424 1)⟩,⟨Z777,Z2691,Z777,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 (R u123 Z3063 123) 127),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1444,Z3706,Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1654 u94 94) u95 95) u128 128),Z3866,(R u65 Z117 65)⟩,⟨Z546,(R (R Z2193 u47 47) u59 59),Z546,Z546⟩,⟨Z948,(R Z2802 u114 114),Z948,Z948⟩,⟨Z1234,Z3317,Z1234,Z1234⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1827 98),Z4017,(R u1 Z213 1)⟩,⟨(R u15 Z619 15),(R u109 Z2320 109),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u82 Z1009 82),(R u123 Z2940 123),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1328 82),Z3489,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1936 98),(R (R Z4115 u48 48) u112 112),(R u15 Z314 15)⟩,⟨Z704,(R (R Z2616 u55 55) u59 59),Z704,Z704⟩,⟨(R u82 Z1114 82),Z3004,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1401,Z3616,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2089 u33 33) u45 45),Z4166,(R u65 Z449 65)⟩,⟨(R u15 Z782 15),Z2700,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨Z1191,(R (R Z3094 u59 59) u64 64),Z1191,Z1191⟩,⟨(R u61 Z1465 61),Z3722,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z3909 u48 48) u112 112),(R u65 Z127 65)⟩,⟨(R Z563 u79 79),(R Z2218 u111 111),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z962,(R (R Z2881 u55 55) u64 64),Z962,Z962⟩,⟨(R Z1260 u17 17),Z3328,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1838 98),Z4039,(R u65 Z238 65)⟩,⟨(R u15 Z632 15),(R (R u109 Z2327 109) u125 125),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1023,Z2948,Z1023,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),Z3539,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z332,(R u98 Z1948 98),(R (R Z4137 u48 48) u112 112),Z332⟩,⟨(R Z721 u94 94),(R u123 Z2635 123),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 (R u123 Z3049 123) 127),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1425,Z3620,Z1425,Z1425⟩⟩,⟨⟨Z486,(R u109 Z2103 109),Z486,Z486⟩,⟨Z815,(R (R Z2747 u119 119) u125 125),Z815,Z815⟩,⟨Z1213,(R u63 (R u61 Z3125 61) 63),Z1213,Z1213⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3787,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1606,Z3830,(R u65 Z24 65)⟩,⟨(R Z510 u66 66),(R u98 Z2151 98),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z906 82),Z2781,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1218,(R u63 (R u61 Z3139 61) 63),Z1218,Z1218⟩⟩,⟨⟨Z175,Z1746,Z3934,Z175⟩,⟨Z612,Z2253,Z612,Z612⟩,⟨(R u18 Z972 18),(R (R Z2907 u119 119) u128 128),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1274,Z3449,Z1274,Z1274⟩⟩,⟨⟨Z287,Z1852,(R (R Z4056 u48 48) u112 112),Z287⟩,⟨(R u109 Z653 109),(R u109 Z2364 109),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1064,(R Z2963 u125 125),Z1064,Z1064⟩,⟨(R u123 Z1371 123),Z3572,(R u123 Z1371 123),(R u123 Z1371 123)⟩⟩,⟨⟨Z404,Z2011,Z4156,Z404⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z2671 u50 50),(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u127 (R u123 Z3057 123) 127),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1437,Z3684,Z1437,Z1437⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1631 u31 31) u64 64),Z3860,Z88⟩,⟨(R u15 Z529 15),(R u98 Z2160 98),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z917,Z2788,Z917,Z917⟩,⟨Z1226,(R (R (R Z3226 u94 94) u125 125) u128 128),Z1226,Z1226⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1794 u97 97) u103 103),(R (R Z3952 u48 48) u112 112),(R Z190 u66 66)⟩,⟨Z616,(R Z2270 u112 112),Z616,Z616⟩,⟨(R u82 Z997 82),(R u61 Z2919 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1316 82),Z3465,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z300,(R (R Z1901 u97 97) u103 103),(R (R Z4070 u48 48) u112 112),Z300⟩,⟨Z671,(R (R (R Z2538 u81 81) u97 97) u114 114),Z671,Z671⟩,⟨(R u18 Z1081 18),Z2997,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1395,Z3579,Z1395,Z1395⟩⟩,⟨⟨(R u1 Z426 1),Z2053,Z4161,(R u1 Z426 1)⟩,⟨(R u15 Z778 15),(R Z2694 u114 114),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1182,(R u123 Z3068 123),Z1182,Z1182⟩,⟨Z1447,Z3716,Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3868,(R u65 Z118 65)⟩,⟨Z547,(R (R Z2195 u47 47) u59 59),Z547,Z547⟩,⟨Z949,(R Z2805 u114 114),Z949,Z949⟩,⟨Z1235,Z3321,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1829 98),(R (R Z4025 u48 48) u112 112),(R u65 Z231 65)⟩,⟨(R u15 Z620 15),(R (R (R u109 Z2323 109) u111 111) u125 125),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u82 Z1011 82),(R u123 Z2941 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z3493,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u15 Z317 15),(R u98 Z1937 98),Z4120,(R u15 Z317 15)⟩,⟨(R Z718 u94 94),(R (R Z2619 u55 55) u59 59),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u82 Z1115 82),Z3010,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1404,Z3617,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z450 65),(R u109 Z2091 109),Z4167,(R u65 Z450 65)⟩,⟨(R u15 Z783 15),(R u61 Z2709 61),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1192,(R (R Z3096 u59 59) u64 64),Z1192,Z1192⟩,⟨(R u61 Z1466 61),Z3724,(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1735 98),Z3914,(R u65 Z128 65)⟩,⟨(R Z564 u79 79),Z2223,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z965 u81 81),(R (R Z2883 u55 55) u64 64),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1262,Z3333,Z1262,Z1262⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1839 98),(R (R Z4041 u48 48) u112 112),(R u65 Z239 65)⟩,⟨(R Z643 u45 45),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z643 u45 45),(R Z643 u45 45)⟩,⟨Z1051,(R u123 Z2952 123),Z1051,Z1051⟩,⟨(R (R Z1364 u31 31) u59 59),Z3540,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z387,(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z4138 u48 48) u112 112),Z387⟩,⟨(R Z723 u94 94),(R Z2643 u119 119),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 (R u123 Z3050 123) 127),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1426,Z3641,Z1426,Z1426⟩⟩,⟨⟨Z489,(R u109 Z2109 109),Z489,Z489⟩,⟨Z817,(R (R Z2748 u119 119) u125 125),Z817,Z817⟩,⟨Z1214,(R u63 (R u61 Z3126 61) 63),Z1214,Z1214⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3794,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1623,Z3832,(R u65 Z25 65)⟩,⟨Z512,(R u98 Z2152 98),Z512,Z512⟩,⟨(R u82 Z907 82),Z2782,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1222,Z3220,Z1222,Z1222⟩⟩,⟨⟨Z176,(R u39 Z1763 39),Z3936,Z176⟩,⟨Z613,Z2258,Z613,Z613⟩,⟨(R u18 Z981 18),(R (R Z2909 u119 119) u128 128),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1280,Z3460,Z1280,Z1280⟩⟩,⟨⟨Z288,(R (R Z1877 u33 33) u45 45),Z4062,Z288⟩,⟨(R u109 Z654 109),(R u109 Z2365 109),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1065,Z2965,Z1065,Z1065⟩,⟨Z1381,Z3575,Z1381,Z1381⟩⟩,⟨⟨Z405,(R u39 Z2014 39),Z4157,Z405⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2679,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u127 (R u123 Z3061 123) 127),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1438,Z3686,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1649,Z3861,(R u1 Z102 1)⟩,⟨(R u15 Z531 15),(R u98 Z2161 98),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z922,Z2793,Z922,Z922⟩,⟨Z1228,(R (R (R Z3227 u94 94) u125 125) u128 128),Z1228,Z1228⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1811 34),Z3955,(R u1 Z211 1)⟩,⟨Z617,(R u109 Z2309 109),Z617,Z617⟩,⟨(R u82 Z998 82),(R u61 Z2931 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1322 82),Z3467,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z1906 34),Z4073,(R u15 Z308 15)⟩,⟨Z701,(R (R (R Z2539 u81 81) u97 97) u114 114),Z701,Z701⟩,⟨(R u82 Z1103 82),Z2998,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1398,Z3613,Z1398,Z1398⟩⟩,⟨⟨(R u65 Z437 65),Z2056,Z4162,(R u65 Z437 65)⟩,⟨(R u15 Z779 15),(R Z2697 u114 114),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1184,Z3071,Z1184,Z1184⟩,⟨(R u61 Z1454 61),Z3719,(R u61 Z1454 61),(R u61 Z1454 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1656 u94 94) u95 95) u128 128),Z3881,(R u65 Z125 65)⟩,⟨(R Z559 u79 79),(R (R Z2196 u47 47) u59 59),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z950,Z2859,Z950,Z950⟩,⟨Z1239,Z3324,Z1239,Z1239⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1836 98),Z4034,(R u65 Z233 65)⟩,⟨(R u15 Z621 15),(R (R (R u109 Z2325 109) u111 111) u125 125),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u82 Z1012 82),(R u123 Z2942 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1334 82),Z3496,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u98 Z1942 98),(R (R Z4135 u48 48) u112 112),(R u39 (R u15 Z318 15) 39)⟩,⟨Z719,(R (R Z2620 u55 55) u59 59),Z719,Z719⟩,⟨Z1129,(R Z3015 u114 114),Z1129,Z1129⟩,⟨Z1413,Z3618,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z452 65),Z2094,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u15 Z785 15),Z2733,(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1210,(R u123 Z3101 123),Z1210,Z1210⟩,⟨(R u61 Z1467 61),Z3763,(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩⟩,⟨⟨⟨Z139,(R u98 Z1736 98),Z3923,Z139⟩,⟨Z594,Z2226,Z594,Z594⟩,⟨(R Z967 u81 81),(R (R Z2884 u55 55) u64 64),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1267,Z3335,Z1267,Z1267⟩⟩,⟨⟨Z275,(R u98 Z1840 98),Z4046,Z275⟩,⟨Z650,(R u109 Z2361 109),Z650,Z650⟩,⟨Z1057,(R u123 Z2953 123),Z1057,Z1057⟩,⟨(R (R Z1366 u31 31) u59 59),Z3542,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z396,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z4139 u48 48) u112 112),Z396⟩,⟨(R u15 Z725 15),Z2647,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u123 Z3051 123) 127),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1432,Z3665,Z1432,Z1432⟩⟩,⟨⟨Z497,(R Z2114 u97 97),Z497,Z497⟩,⟨Z820,(R Z2751 u125 125),Z820,Z820⟩,⟨Z1215,(R u63 (R u61 Z3128 61) 63),Z1215,Z1215⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3800,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1629 u31 31) u64 64),Z3854,(R u65 Z28 65)⟩,⟨(R u15 Z518 15),(R u98 Z2154 98),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z910 82),Z2783,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1223,(R (R Z3224 u125 125) u128 128),Z1223,Z1223⟩⟩,⟨⟨Z184,Z1781,Z3938,Z184⟩,⟨Z614,Z2265,Z614,Z614⟩,⟨(R u18 Z983 18),(R (R Z2910 u119 119) u128 128),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R Z1285 u81 81),Z3463,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z293,(R u109 Z1886 109),Z4064,Z293⟩,⟨(R u109 Z663 109),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1069,Z2968,Z1069,Z1069⟩,⟨(R Z1388 u95 95),Z3577,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),(R u39 Z2017 39),Z4158,(R u1 Z417 1)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2680,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u127 (R u123 Z3062 123) 127),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1442,Z3688,Z1442,Z1442⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1653 u94 94) u95 95),Z3864,(R u65 Z115 65)⟩,⟨Z542,Z2170,Z542,Z542⟩,⟨Z935,Z2794,Z935,Z935⟩,⟨Z1231,(R (R Z3228 u94 94) u125 125),Z1231,Z1231⟩⟩,⟨⟨(R u1 Z212 1),(R u98 Z1826 98),Z3959,(R u1 Z212 1)⟩,⟨Z618,(R u109 Z2311 109),Z618,Z618⟩,⟨(R u82 Z1007 82),Z2932,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z3488,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u98 Z1932 98),Z4075,(R u39 (R u15 Z309 15) 39)⟩,⟨Z702,Z2594,Z702,Z702⟩,⟨(R u82 Z1109 82),Z3003,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1400,Z3614,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z443 65),Z2064,Z4163,(R u65 Z443 65)⟩,⟨(R u15 Z780 15),(R Z2699 u114 114),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1185,(R (R Z3093 u59 59) u64 64),Z1185,Z1185⟩,⟨(R u61 Z1457 61),Z3721,(R u61 Z1457 61),(R u61 Z1457 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1657 u95 95) u128 128),Z3901,(R u65 Z126 65)⟩,⟨(R Z561 u79 79),(R u123 Z2199 123),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z960,(R (R Z2880 u55 55) u64 64),Z960,Z960⟩,⟨Z1247,Z3327,Z1247,Z1247⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1837 98),Z4035,(R u65 Z237 65)⟩,⟨(R u15 Z630 15),(R (R (R u109 Z2326 109) u111 111) u125 125),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1021,Z2947,Z1021,Z1021⟩,⟨(R Z1337 u94 94),Z3536,(R Z1337 u94 94),(R Z1337 u94 94)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u98 Z1944 98),(R (R Z4136 u48 48) u112 112),(R u39 (R u15 Z320 15) 39)⟩,⟨(R Z720 u94 94),(R u123 Z2622 123),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u127 (R u123 Z3045 123) 127),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1421,Z3619,Z1421,Z1421⟩⟩,⟨⟨Z455,(R u109 Z2102 109),Z455,Z455⟩,⟨Z814,Z2736,Z814,Z814⟩,⟨Z1212,(R Z3123 u128 128),Z1212,Z1212⟩,⟨Z1490,Z3774,Z1490,Z1490⟩⟩⟩,⟨⟨⟨Z172,(R u98 Z1739 98),Z3929,Z172⟩,⟨Z595,Z2231,Z595,Z595⟩,⟨(R Z969 u81 81),Z2898,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1268,Z3337,Z1268,Z1268⟩⟩,⟨⟨Z281,(R u98 Z1841 98),Z4048,Z281⟩,⟨(R u109 Z651 109),(R u109 Z2362 109),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1058,(R u123 Z2954 123),Z1058,Z1058⟩,⟨(R (R Z1367 u31 31) u59 59),Z3543,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z400,(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z4140 u48 48) u112 112),Z400⟩,⟨(R u15 Z726 15),Z2652,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1156,(R u127 (R u123 Z3055 123) 127),Z1156,Z1156⟩,⟨Z1433,Z3680,Z1433,Z1433⟩⟩,⟨⟨Z498,(R u34 Z2119 34),Z498,Z498⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z2752 u119 119) u125 125),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1216,(R u63 (R u61 Z3135 61) 63),Z1216,Z1216⟩,⟨(R (R Z1499 u95 95) u125 125),Z3826,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569663 ok2569663)
