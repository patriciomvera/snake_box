import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85771570872336) (lf 155655) (lf 155655)) (lf 10847144904496058220550) (lf 50033081278475) (lf 108807456308923179341512744)) (node (node (lf 17043571204107) (lf 15033171998) (lf 17043571204107) (lf 17043571204107)) (lf 16174817449) (lf 132506252353681) (lf 68727329415253)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136297) (lf 53332287348761) (lf 3350935)) (node (node (lf 8117414157133615939732) (lf 133055537627226) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905971869) (lf 123709890977949) (lf 3211591))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 14832738507) (lf 7181459531)) (node (node (lf 88520417992841) (lf 13825761358) (lf 88520417992841) (lf 88520417992841)) (lf 133603213631667) (lf 133605092925651) (lf 9298276040563618513076)) (node (node (lf 84628054252200188107210772) (lf 113262583201856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288703129) (lf 136903762043081) (lf 3359007)) (node (node (lf 35736342749201) (lf 16241279077) (lf 35736342749201) (lf 35736342749201)) (lf 630857) (lf 9298154428528259072156) (lf 3359067))) (node (node (node (lf 756688309946753158) (lf 10201415704) (lf 756688309946753158) (lf 756688309946753158)) (lf 783720904639398026) (lf 5302181903) (lf 925803)) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 5704933397) (lf 136905573990584)) (node (node (lf 7969822190145161560200) (lf 15435874371) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1414163272303001626) (lf 51133398278219) (lf 3244331)) (node (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 127008023060679) (lf 1859683) (lf 3211625))) (node (node (node (lf 13624270987) (lf 15369207836) (lf 13624270987) (lf 13624270987)) (lf 11745419407) (lf 101553901283135817486237712) (lf 64329148424243)) (node (node (lf 117108525670547) (lf 16644423800) (lf 117108525670547) (lf 117108525670547)) (lf 101717107957927) (lf 1540279456911376406) (lf 1711436585126035516)) (node (node (lf 120407060603019) (lf 119861129461846) (lf 120407060603019) (lf 120407060603019)) (lf 68723570860077) (lf 68725987057755) (lf 3506491)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 6913024039) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 113813212455051) (lf 136904835915977)) (node (node (lf 9961593089371192508422) (lf 16107044894) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1466419) (lf 8855446076609772716176) (lf 112434676543674628493180980)) (node (node (lf 100615582834823) (lf 117660227125306) (lf 100615582834823) (lf 100615582834823)) (lf 35737953443865) (lf 66526963769429) (lf 3383707)) (node (node (lf 1288047087694594070) (lf 126458870415456) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 1581121) (lf 121510733389981) (lf 3457359))) (node (node (node (lf 11208351879) (lf 10939990040) (lf 11208351879) (lf 11208351879)) (lf 1908905) (lf 15906513101) (lf 68727060930667)) (node (node (lf 14026940553) (lf 14631067738) (lf 14026940553) (lf 14026940553)) (lf 8929043885775664726162) (lf 133604958691475) (lf 2039929)) (node (node (lf 101715631349911) (lf 12885729344) (lf 101715631349911) (lf 101715631349911)) (lf 136902151184553) (lf 123709622493337) (lf 3490079)) (node (node (lf 35736342732825) (lf 16912449637) (lf 35736342732825) (lf 35736342732825)) (lf 1876169) (lf 1585320401323098144) (lf 3539291))) (node (node (node (lf 2885787659) (lf 138548666662936) (lf 2885787659) (lf 2885787659)) (lf 7315234859) (lf 113813078204559) (lf 876623)) (node (node (lf 12013723795) (lf 12886327360) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 14832804051) (lf 2072819)) (node (node (lf 32437673631771) (lf 16643981379) (lf 32437673631771) (lf 32437673631771)) (lf 12685107371) (lf 1558295504352788506) (lf 3309875)) (node (node (lf 123708011454617) (lf 138555109113976) (lf 123708011454617) (lf 123708011454617)) (lf 127007486173319) (lf 827491) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 133051376877596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745468561) (lf 123709085573321) (lf 1666395090623021106)) (node (node (lf 117110136348821) (lf 12214362166) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 119311441649815) (lf 16980484317)) (node (node (lf 981870491076804746) (lf 126458199326806) (lf 981870491076804746) (lf 981870491076804746)) (lf 68723839311917) (lf 68725718605901) (lf 3408193)) (node (lf 1384611) (lf 13490512009) (lf 128108608413863) (lf 3506553)))) (node (node (node (node (lf 89070240874630) (lf 117657408552976) (lf 89070240874630) (lf 89070240874630)) (lf 6715398561535624495238) (lf 5436448843) (lf 8855486620552901755048)) (node (node (lf 113809185431687) (lf 1425443) (lf 113809185431687) (lf 113809185431687)) (lf 92487031301390908245950482) (lf 63228026216531) (lf 136905641320629)) (node (node (lf 118209782145159) (lf 15369453626) (lf 118209782145159) (lf 118209782145159)) (lf 106115288719541) (lf 66526963769369) (lf 3277077)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (lf 175926222979104) (lf 139103322218701) (lf 3342675))) (node (node (node (lf 13356032135) (lf 105563317338136) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 15906480269) (lf 68726792233005)) (node (node (lf 1543675923) (lf 15436374118) (lf 1543675923) (lf 1543675923)) (lf 3557187605) (lf 1089990970954121427) (lf 1693419988130136120)) (node (node (lf 119309428007061) (lf 131954281152576) (lf 119309428007061) (lf 119309428007061)) (lf 9150449853405433594024) (lf 136904298930329) (lf 3227941)) (node (node (lf 53330676293661) (lf 133056342933606) (lf 53330676293661) (lf 53330676293661)) (lf 125358554317000) (lf 123709890961569) (lf 3408225))) (node (node (node (lf 5033385995) (lf 100066027552796) (lf 5033385995) (lf 5033385995)) (lf 12684992683) (lf 114363102445710) (lf 7584194641)) (node (node (lf 14161436819) (lf 14631157850) (lf 14161436819) (lf 14161436819)) (lf 1499191) (lf 16443449557) (lf 1990843)) (node (node (lf 50029859659795) (lf 123159127523406) (lf 50029859659795) (lf 50029859659795)) (lf 1548349) (lf 14832853195) (lf 3506487)) (node (lf 1008911880453030032) (lf 1035945575462789254) (lf 1876195) (lf 3391859))) (node (node (node (lf 95118293049483) (lf 1425438) (lf 95118293049483) (lf 95118293049483)) (lf 16174669993) (lf 123709085573265) (lf 16309313747)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 101167352037526) (lf 118761685926038) (lf 3162371)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 53332555767837) (lf 3547567)) (node (lf 1482921) (lf 15638143177) (lf 1044962122311188646) (lf 3375485)))) (node (node (node (node (lf 2617368583) (lf 126453501706256) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 7315529805) (lf 7315742795)) (node (node (lf 783705509597364358) (lf 12482723875) (lf 783705509597364358) (lf 783705509597364358)) (lf 133602945179827) (lf 102157552558725185994768402) (lf 139104933028021)) (node (node (lf 963870386017198214) (lf 133053390143546) (lf 963870386017198214) (lf 963870386017198214)) (lf 136902151184567) (lf 119311441764505) (lf 3244315)) (node (node (lf 53328528793629) (lf 868453) (lf 53328528793629) (lf 53328528793629)) (lf 581699) (lf 139103053652125) (lf 3490135))) (node (node (node (lf 84122371432583) (lf 119856968712216) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 44535523106831) (lf 139104127393965)) (node (node (lf 3422773267) (lf 16107462768) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 1089990970954113170) (lf 136905641107641)) (node (node (lf 7969714099905612644488) (lf 13825065027) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9150449853405299277976) (lf 9150562459341049888920) (lf 3162407)) (node (node (lf 53330676293649) (lf 16241279082) (lf 53330676293649) (lf 53330676293649)) (lf 56630687948871) (lf 123709823844512) (lf 3539297))) (node (node (node (lf 11476770955) (lf 113260167282716) (lf 11476770955) (lf 11476770955)) (lf 1941677) (lf 53331750412305) (lf 16175177937)) (node (node (lf 86321931657363) (lf 15436464230) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501828646) (lf 9003002018649834406036) (lf 68727329235005)) (node (node (lf 85232590957988797898440714) (lf 131955220676686) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 68723839311931) (lf 990912328639266970) (lf 3326265)) (node (lf 811043) (lf 7047028807) (lf 1892455) (lf 3178869))) (node (node (node (lf 112711552966797) (lf 548894) (lf 112711552966797) (lf 112711552966797)) (lf 12953428113) (lf 132505178579089) (lf 2007157)) (node (node (lf 30238650327059) (lf 12214681654) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136309) (lf 53332287348821) (lf 3260675)) (node (node (lf 121506572181645) (lf 15369715802) (lf 121506572181645) (lf 121506572181645)) (lf 106115557138589) (lf 105181121531399715324264476) (lf 3260741)) (node (lf 1876149) (lf 1663051) (lf 1908841) (lf 3506557))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9663922192) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 58829979607051) (lf 136905372803303)) (node (node (lf 17043571204103) (lf 1875998) (lf 17043571204103) (lf 17043571204103)) (lf 16174817425) (lf 8855446076609906966728) (lf 68727597867093)) (node (node (lf 84022336846697872777953286) (lf 105565599039546) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136281) (lf 66526426882121) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 136354072559706) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100905906333) (lf 139103053766869) (lf 3342663))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 15906480331) (lf 7181459499)) (node (node (lf 9731956873) (lf 14362001443) (lf 9731956873) (lf 9731956873)) (lf 133602945163411) (lf 118211795902611) (lf 9150688575524852891828)) (node (node (lf 84628054252200188107210760) (lf 117660629778496) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136902151184565) (lf 119311441666201) (lf 3408159)) (node (node (lf 53328528793617) (lf 16242221170) (lf 53328528793617) (lf 53328528793617)) (lf 11953940565911115726914) (lf 1843297) (lf 3391835))) (node (node (node (lf 900812294115631238) (lf 131951596797976) (lf 900812294115631238) (lf 900812294115631238)) (lf 837764100167843978) (lf 12322785372643846045710) (lf 925799)) (node (node (lf 12013707411) (lf 16912769148) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 7852466261) (lf 1121530463204868280)) (node (node (lf 1269787) (lf 868419) (lf 1269787) (lf 1269787)) (lf 1414163272302936090) (lf 1558296054712647754) (lf 3326251)) (node (node (lf 123705863938193) (lf 138554572243056) (lf 123705863938193) (lf 123705863938193)) (lf 118210990497927) (lf 106993846205060452603936802) (lf 3309929))) (node (node (node (lf 11476885643) (lf 126454307012636) (lf 11476885643) (lf 11476885643)) (lf 96218744414351) (lf 123709085573325) (lf 1666395641519816786)) (node (node (lf 99516339658901) (lf 16912859260) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 1540278906820018198) (lf 14020088509751603462204)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 68723570860061) (lf 53332555816989) (lf 3522875)) (node (lf 434217) (lf 14027399367) (lf 6912794663) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (lf 127005875364007) (lf 120410416439435) (lf 136904835915945)) (node (node (lf 96216999387275) (lf 16241279006) (lf 96216999387275) (lf 96216999387275)) (lf 63225878454323) (lf 1728595) (lf 112434676557187076642734132)) (node (node (lf 118207768879239) (lf 119859250413626) (lf 118207768879239) (lf 118207768879239)) (lf 66524816023593) (lf 53332287332377) (lf 3211529)) (node (node (lf 1288047087694594062) (lf 15033253984) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 175926223011896) (lf 139103053766813) (lf 3244369))) (node (node (node (lf 13355835527) (lf 11678187544) (lf 13355835527) (lf 13355835527)) (lf 12416524425) (lf 14027432077) (lf 68726792478765)) (node (node (lf 14027071633) (lf 15033720928) (lf 14027071633) (lf 14027071633)) (lf 8929061900174174208146) (lf 133605361377491) (lf 66528305946681)) (node (node (lf 119307817394327) (lf 15369502784) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184537) (lf 136903762026649) (lf 3522847)) (node (node (lf 53328528777241) (lf 16913309820) (lf 53328528777241) (lf 53328528777241)) (lf 1745101) (lf 1585320401323032608) (lf 3244381))) (node (node (node (lf 1812062219) (lf 10469228572) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 114363102478534) (lf 843855)) (node (node (lf 14161207443) (lf 1425475) (lf 14161207443) (lf 14161207443)) (lf 16443220149) (lf 16443416787) (lf 2072795)) (node (node (lf 50029859676187) (lf 16912449603) (lf 50029859676187) (lf 50029859676187)) (lf 12550824107) (lf 121510733439179) (lf 3359031)) (node (lf 123708011454609) (lf 127008023044231) (lf 860261) (lf 3309935))) (node (node (node (lf 42333143965709) (lf 136349911810076) (lf 42333143965709) (lf 42333143965709)) (lf 16174669997) (lf 132505178595529) (lf 16443662563)) (node (node (lf 954862087250813074) (lf 113261912113206) (lf 954862087250813074) (lf 954862087250813074)) (lf 101167352135846) (lf 118211661586583) (lf 16980484285)) (node (node (lf 981886983818403986) (lf 14362165334) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311901) (lf 51133398229021) (lf 3440961)) (node (lf 1417379) (lf 14564335817) (lf 127008828350631) (lf 3539321)))) (node (node (node (node (lf 1006706695) (lf 119856431841296) (lf 1006706695) (lf 1006706695)) (lf 8486322021408760414342) (lf 6241755211) (lf 9150634525732254580904)) (node (node (lf 113811198713999) (lf 1425571) (lf 113811198713999) (lf 113811198713999)) (lf 92487031319405306755432466) (lf 50033618214931) (lf 139104664576181)) (node (node (lf 819738705199775878) (lf 126456320278586) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107974297) (lf 103972048106303450790821912) (lf 3162391)) (node (node (lf 18144022470681) (lf 138553498501216) (lf 18144022470681) (lf 18144022470681)) (lf 12953559225) (lf 123709890863261) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 1695823) (lf 110016382146554406048989228)) (node (node (lf 1812111379) (lf 868387) (lf 1812111379) (lf 1812111379)) (lf 7852171315) (lf 981902380739747986) (lf 1693419987324829752)) (node (node (lf 101715631349897) (lf 133053792796736) (lf 101715631349897) (lf 101715631349897)) (lf 9150449853405433594008) (lf 136903761928345) (lf 3260709)) (node (node (lf 35736342700049) (lf 136354877866086) (lf 35736342700049) (lf 35736342700049)) (lf 1630279) (lf 123709890896033) (lf 3440993))) (node (node (node (lf 5033517067) (lf 102265050841116) (lf 5033517067) (lf 5033517067)) (lf 15906218155) (lf 113813011087502) (lf 7584161873)) (node (node (lf 7748434236364146507923) (lf 15033811040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772796967) (lf 14564368533) (lf 1794235)) (node (node (lf 32437673615371) (lf 15369617486) (lf 32437673615371) (lf 32437673615371)) (lf 35738222026805) (lf 14832853147) (lf 3522871)) (node (lf 319523) (lf 1646665) (lf 1908965) (lf 3424627))) (node (node (node (lf 112710479093899) (lf 12214255646) (lf 112710479093899) (lf 112710479093899)) (lf 12953444497) (lf 132505178595473) (lf 16309313715)) (node (node (lf 30238650343447) (lf 12214640694) (lf 30238650343447) (lf 30238650343447)) (lf 100617260679318) (lf 118761685827734) (lf 3187075)) (node (node (lf 85837127663781805736280084) (lf 138552827412566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399665309) (lf 68725987057741) (lf 3178821)) (node (lf 1876137) (lf 14564270217) (lf 1044962122311188646) (lf 3391869)))) (node (node (node (node (lf 4764852231) (lf 9664544784) (lf 4764852231) (lf 4764852231)) (lf 7046897705) (lf 5436448781) (lf 7315742763)) (node (node (lf 927820697673220230) (lf 12483584058) (lf 927820697673220230) (lf 927820697673220230)) (lf 102816485367955) (lf 102158438002440724053245970) (lf 136905641074869)) (node (node (lf 963870385950048390) (lf 136351925076026) (lf 963870385950048390) (lf 963870385950048390)) (lf 101717107875993) (lf 123709622509769) (lf 3375389)) (node (node (lf 18144022437905) (lf 1876074) (lf 18144022437905) (lf 18144022437905)) (lf 614467) (lf 9298167940976811344076) (lf 3539287))) (node (node (node (lf 110511187370119) (lf 123155503644696) (lf 110511187370119) (lf 110511187370119)) (lf 96218878664843) (lf 5436465167) (lf 1135039063399366828)) (node (node (lf 5570256915) (lf 16241279011) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 5973385299) (lf 136904835801273)) (node (node (lf 7969822190145161576596) (lf 14362001475) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 9150593986187843141784) (lf 3211559)) (node (node (lf 88521223381137) (lf 16643981418) (lf 88521223381137) (lf 88521223381137)) (lf 98531217785703672605851654) (lf 123709823778976) (lf 3162467))) (node (node (node (lf 13624254603) (lf 117658213859356) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 53331750395921) (lf 16175145169)) (node (node (lf 99516071190675) (lf 1425514) (lf 99516071190675) (lf 99516071190675)) (lf 1396146674501828630) (lf 1761367) (lf 1711436585663037532)) (node (node (lf 102814874558611) (lf 133054732320846) (lf 102814874558611) (lf 102814874558611)) (lf 33539064504349) (lf 1810525) (lf 3359035)) (node (lf 1368227) (lf 4899528713) (lf 7047274595) (lf 3309941))) (node (node (node (lf 918828891648401546) (lf 13825064990) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174817453) (lf 132506252353737) (lf 68727597867123)) (node (node (lf 47830836371475) (lf 131953610063926) (lf 47830836371475) (lf 47830836371475)) (lf 35737953558569) (lf 48934106603545) (lf 3285391)) (node (node (lf 121508719730837) (lf 126458467762266) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472885) (lf 123709890978005) (lf 3293509)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 66527500755017) (lf 3539325))))) (node (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (lf 127005338443943) (lf 99740291179273090748661770) (lf 132506789404873)) (node (node (lf 43432789811215) (lf 15435874334) (lf 43432789811215) (lf 43432789811215)) (lf 864786797510852752) (lf 8265082710607389065360) (lf 68727597867061)) (node (node (lf 100615582834835) (lf 12482797626) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 48934106505241) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 138553095848026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084401006900703232156) (lf 121510733455517) (lf 3424585))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 1515689) (lf 13758980237) (lf 7181262891)) (node (node (lf 10805715087) (lf 14362632278) (lf 10805715087) (lf 10805715087)) (lf 6863008549520194945170) (lf 133605361361107) (lf 9298262528114529304756)) (node (node (lf 84628054252200188107194376) (lf 119859653066816) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 136903762043033) (lf 3440927)) (node (node (lf 53330676293663) (lf 16643981413) (lf 53330676293663) (lf 53330676293663)) (lf 1679561) (lf 53332555800657) (lf 3440987))) (node (node (node (lf 1138699) (lf 133051108442136) (lf 1138699) (lf 1138699)) (lf 4094009387) (lf 114912858300615) (lf 925775)) (node (node (lf 14161191059) (lf 12215238710) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 7852433429) (lf 136904768684216)) (node (node (lf 17044376608787) (lf 16107044931) (lf 17044376608787) (lf 17044376608787)) (lf 1414162721943142426) (lf 1558296054712647706) (lf 3162419)) (node (node (lf 123708011454621) (lf 136355683172466) (lf 123708011454621) (lf 123708011454621)) (lf 127008023109831) (lf 126459139874978) (lf 3309933))) (node (node (node (lf 13624369291) (lf 10469851164) (lf 13624369291) (lf 13624369291)) (lf 96218677297294) (lf 132505178595533) (lf 1666395641519816754)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 119311441748167) (lf 16980549869)) (node (node (lf 120409073868947) (lf 14362124374) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311925) (lf 68725718605909) (lf 3350935)) (node (lf 434221) (lf 14564270279) (lf 128108608643271) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 105562780467216) (lf 1335435) (lf 1335435)) (lf 127005338427527) (lf 119860459298954) (lf 136905372803273)) (node (node (lf 113809185431691) (lf 16643981342) (lf 113809185431691) (lf 113809185431691)) (lf 63225878470707) (lf 63227757764691) (lf 139104933028083)) (node (node (lf 118209782161559) (lf 123157785346106) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023577) (lf 66526963769417) (lf 3244303)) (node (node (lf 1288047087694561294) (lf 131956428636256) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 1441187618913452064) (lf 139103322218709) (lf 3162451))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 15637881001) (lf 15906611405) (lf 68727060930637)) (node (node (lf 7674566190327676371080) (lf 1876131) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 120410953375891) (lf 1693419988130267224)) (node (node (lf 101715094462601) (lf 126456722931776) (lf 101715094462601) (lf 101715094462601)) (lf 136901614182553) (lf 136904298930377) (lf 3178789)) (node (node (lf 35736342732817) (lf 15435907174) (lf 35736342732817) (lf 35736342732817)) (lf 1876173) (lf 1585320401054597152) (lf 3318163))) (node (node (node (lf 2885804043) (lf 10940022812) (lf 2885804043) (lf 2885804043)) (lf 7315234829) (lf 936862535504150670) (lf 1648379043383132238)) (node (node (lf 12013756563) (lf 13825851470) (lf 12013756563) (lf 12013756563)) (lf 16443154581) (lf 14295916693) (lf 2072763)) (node (node (lf 50031738724379) (lf 117661569302606) (lf 50031738724379) (lf 50031738724379)) (lf 12550758555) (lf 14832853203) (lf 3408183)) (node (lf 864779649611399312) (lf 963883583378350214) (lf 893029) (lf 3482023))) (node (node (node (lf 86321394720907) (lf 138548935098396) (lf 86321394720907) (lf 86321394720907)) (lf 12953444521) (lf 114912858284177) (lf 16443662547)) (node (node (lf 954862087519248530) (lf 117659958689846) (lf 954862087519248530) (lf 954862087519248530)) (lf 101167352135830) (lf 118761685926086) (lf 139104664395965)) (node (node (lf 981886983818403978) (lf 131955757547606) (lf 981886983818403978) (lf 981886983818403978)) (lf 106115557187765) (lf 68725718605853) (lf 3506497)) (node (lf 1482915) (lf 15638077641) (lf 127558852821190) (lf 3187075)))) (node (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 8486322024707295297670) (lf 7315497035) (lf 9150666052578913616040)) (node (node (lf 113811198697611) (lf 12214255651) (lf 113811198697611) (lf 113811198697611)) (lf 102816619602099) (lf 63227757748243) (lf 134706483601589)) (node (node (lf 963853893275631750) (lf 12483117114) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614297269) (lf 123709622509781) (lf 3424537)) (node (node (lf 18144022470673) (lf 15435874405) (lf 18144022470673) (lf 18144022470673)) (lf 12953526433) (lf 139103322218653) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 113259898847256) (lf 40134926016521) (lf 40134926016521)) (lf 58827831861259) (lf 5436465227) (lf 139104396091597)) (node (node (lf 1812127763) (lf 1335402) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 1089988771796639890) (lf 136905641238745)) (node (node (lf 119309428072601) (lf 136352327729216) (lf 119309428072601) (lf 119309428072601)) (lf 9150418326558640242840) (lf 9150593986187843240136) (lf 3309861)) (node (node (lf 53328528744465) (lf 138553901154406) (lf 53328528744465) (lf 53328528744465)) (lf 47834058006599) (lf 123709622460577) (lf 3490145))) (node (node (node (lf 9597722763) (lf 105563585773596) (lf 9597722763) (lf 9597722763)) (lf 1548461) (lf 1712209) (lf 132507057856721)) (node (node (lf 1220629) (lf 1425509) (lf 1220629) (lf 1220629)) (lf 31339772796951) (lf 16443482325) (lf 138554707230906)) (node (node (lf 50029859659787) (lf 126457662455886) (lf 50029859659787) (lf 50029859659787)) (lf 35738222026797) (lf 14698569931) (lf 3211577)) (node (lf 352291) (lf 5436416071) (lf 1941733) (lf 3506547))) (node (node (node (lf 95118293082253) (lf 12482723870) (lf 95118293082253) (lf 95118293082253)) (lf 16174817455) (lf 132506252353741) (lf 16309182643)) (node (node (lf 47830836387863) (lf 15369420854) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 118211594469526) (lf 3195139)) (node (node (lf 85837127663781805736280076) (lf 123159932829786) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100906021045) (lf 53332555702301) (lf 3195205)) (node (lf 1482925) (lf 15638012041) (lf 127558852591782) (lf 3416479)))) (node (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 1384615) (lf 7315496973) (lf 59930565173323)) (node (node (lf 927837190414786698) (lf 12885426211) (lf 927837190414786698) (lf 927837190414786698)) (lf 133602810945683) (lf 102158438020455122562727954) (lf 139104664330421)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 136904298930391) (lf 3391773)) (node (node (lf 35736342749209) (lf 16107044965) (lf 35736342749209) (lf 35736342749209)) (lf 680003) (lf 9298167940976811344028) (lf 3211609))) (node (node (node (lf 110511187435657) (lf 15369175064) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 5302214727) (lf 1080994217999302828)) (node (node (lf 5570453523) (lf 16241680498) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 6241820755) (lf 136905574121688)) (node (node (lf 7969822186296669536392) (lf 14630469699) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487963) (lf 9150593986187708924056) (lf 3309863)) (node (node (lf 106113677893785) (lf 16912449642) (lf 106113677893785) (lf 106113677893785)) (lf 118211393167559) (lf 123709555343520) (lf 3260771))) (node (node (node (lf 10403045515) (lf 119857237147676) (lf 10403045515) (lf 10403045515)) (lf 11745452199) (lf 53331750363153) (lf 132506990739664)) (node (node (lf 117108257235091) (lf 16107552880) (lf 117108257235091) (lf 117108257235091)) (lf 1396146674501730326) (lf 1540279456911474758) (lf 1711436585663037500)) (node (node (lf 120407060603027) (lf 136353267253326) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860085) (lf 53332555817045) (lf 3391803)) (node (lf 1400995) (lf 5973352521) (lf 7047274535) (lf 3342709))) (node (node (node (lf 918828892453732493) (lf 14362001438) (lf 918828892453732493) (lf 918828892453732493)) (lf 16174653585) (lf 123709085524113) (lf 66528306159701)) (node (node (lf 30238650327047) (lf 133053121708086) (lf 30238650327047) (lf 30238650327047)) (lf 35737953558553) (lf 53332287348809) (lf 3293443)) (node (node (lf 6936696433977169445004) (lf 14630600794) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557073053) (lf 123709890977997) (lf 3342661)) (node (lf 1368103) (lf 58829979623499) (lf 66527500754985) (lf 3383707))))) (node (node (node (node (node (lf 1204359) (lf 11678122000) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 43432789794827) (lf 868382) (lf 43432789794827) (lf 43432789794827)) (lf 1080969475229286544) (lf 8855378520966094717072) (lf 112434528969722038816768052)) (node (node (lf 118207768879251) (lf 113262180548666) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 66526426882073) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 15369764960) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401697964) (lf 139103053766861) (lf 3342667))) (node (node (node (lf 10134610055) (lf 10200793112) (lf 10134610055) (lf 10134610055)) (lf 1384585) (lf 14832771277) (lf 1941613)) (node (node (lf 14026940557) (lf 14630469667) (lf 14026940557) (lf 14026940557)) (lf 8929061901273753084066) (lf 120410819158163) (lf 9298276040562678857908)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 106115288604825) (lf 136904298930389) (lf 3473695)) (node (node (lf 18143888220177) (lf 16644874360) (lf 18143888220177) (lf 18143888220177)) (lf 1745097) (lf 1585320401323098192) (lf 3490139))) (node (node (node (lf 1006739467) (lf 136349643374616) (lf 1006739467) (lf 1006739467)) (lf 3020251149) (lf 114912858267791) (lf 876647)) (node (node (lf 10403111059) (lf 12483674170) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 14564368595) (lf 1121530463204868280)) (node (node (lf 17044376608779) (lf 16241279043) (lf 17044376608779) (lf 17044376608779)) (lf 12685107379) (lf 1558296054712582170) (lf 3277107)) (node (node (lf 123705863905425) (lf 138554706460786) (lf 123705863905425) (lf 123705863905425)) (lf 118211393151111) (lf 133056209641634) (lf 3342701))) (node (node (node (lf 13624500363) (lf 131951865233436) (lf 13624500363) (lf 13624500363)) (lf 12953444525) (lf 114912858316945) (lf 1666395641519685682)) (node (node (lf 117110136316053) (lf 105565330604086) (lf 117110136316053) (lf 117110136316053)) (lf 100617327796375) (lf 119311441748119) (lf 16980549853)) (node (node (lf 120409073868939) (lf 15369683030) (lf 120409073868939) (lf 120409073868939)) (lf 35738221912093) (lf 51133398294557) (lf 3375425)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 128108608643239) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (lf 127005875298439) (lf 1679437) (lf 136905372803241)) (node (node (lf 96216999387271) (lf 16912449566) (lf 96216999387271) (lf 96216999387271)) (lf 92484965266054652776169490) (lf 63228026200147) (lf 136905641320661)) (node (node (lf 118209782145171) (lf 12483076154) (lf 118209782145171) (lf 118209782145171)) (lf 94300641436780481642561560) (lf 53332287234073) (lf 3178773)) (node (node (lf 1288046537603203086) (lf 133055940280416) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 175926223011872) (lf 123709890928797) (lf 3277139))) (node (node (node (lf 13355901063) (lf 102264782405656) (lf 13355901063) (lf 13355901063)) (lf 15637749897) (lf 14832738445) (lf 68727060930605)) (node (node (lf 1204243) (lf 15435874339) (lf 1204243) (lf 1204243)) (lf 4094074931) (lf 133605092909203) (lf 1693419988130267192)) (node (node (lf 119307817394325) (lf 12885770304) (lf 119307817394325) (lf 119307817394325)) (lf 7084382990303170461848) (lf 123709622395033) (lf 3195173)) (node (node (lf 53328528777233) (lf 131956831289446) (lf 53328528777233) (lf 53328528777233)) (lf 1876181) (lf 123709890961617) (lf 3375457))) (node (node (node (lf 5033287691) (lf 11678220316) (lf 5033287691) (lf 5033287691)) (lf 1417387) (lf 114363102478478) (lf 1974385)) (node (node (lf 14161240211) (lf 14362722390) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 14832836821) (lf 1990875)) (node (node (lf 32437673615379) (lf 119860592590926) (lf 32437673615379) (lf 32437673615379)) (lf 846779546229620890) (lf 121510733439131) (lf 3424567)) (node (lf 1008911880453062800) (lf 1035941177416278150) (lf 958565) (lf 3359091))) (node (node (node (lf 112709673787531) (lf 1335326) (lf 112709673787531) (lf 112709673787531)) (lf 11745435793) (lf 132506252353743) (lf 16443662515)) (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 972895731106496662) (lf 1139544861982818492)) (node (node (lf 981886983751221386) (lf 133055269191766) (lf 981886983751221386) (lf 981886983751221386)) (lf 106115557187757) (lf 68725987057749) (lf 3522881)) (node (lf 1417385) (lf 14027399305) (lf 127558852821158) (lf 3219847)))) (node (node (node (node (lf 1543626759) (lf 15369109520) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 6241787981) (lf 7315742819)) (node (node (lf 113811198697607) (lf 12215148598) (lf 113811198697607) (lf 113811198697607)) (lf 100617462112403) (lf 63228026183699) (lf 139104933028053)) (node (node (lf 963870386017198226) (lf 131953878499386) (lf 963870386017198226) (lf 963870386017198226)) (lf 106115288719513) (lf 136903762043093) (lf 3522841)) (node (node (lf 35736342749213) (lf 15436914790) (lf 35736342749213) (lf 35736342749213)) (lf 106115490054304) (lf 139103053717661) (lf 3424599))) (node (node (node (lf 9740205152083120300038) (lf 117657945423896) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 10994736873683535806474) (lf 5436465223) (lf 132507057627309)) (node (node (lf 5570224147) (lf 16107044899) (lf 5570224147) (lf 5570224147)) (lf 7852204085) (lf 1089990970819895442) (lf 136905641238713)) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9150449853405433495704) (lf 8265118743802991411352) (lf 3326245)) (node (node (lf 53330676293657) (lf 16107044970) (lf 53330676293657) (lf 53330676293657)) (lf 56630687899719) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 10403029131) (lf 10469531676) (lf 10403029131) (lf 10403029131)) (lf 1417357) (lf 53331750412361) (lf 16175177961)) (node (node (lf 10182981059645553156114) (lf 1876142) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 31339772698647) (lf 14832803989) (lf 2072701)) (node (node (lf 50031738740763) (lf 13825294414) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026781) (lf 14698504347) (lf 3277113)) (node (lf 417827) (lf 5973286983) (lf 2007269) (lf 3539315))) (node (node (node (lf 112710479126669) (lf 12885426206) (lf 112710479126669) (lf 112710479126669)) (lf 16174669969) (lf 123709085556881) (lf 1099011914909499570)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558581) (lf 1777753) (lf 3227907)) (node (node (lf 103914386186389) (lf 14630559834) (lf 103914386186389) (lf 103914386186389)) (lf 103916399599773) (lf 68725987057693) (lf 3227973)) (node (lf 1876141) (lf 8560262142083443769480) (lf 127008761233574) (lf 3441021)))) (node (node (node (node (lf 4764917767) (lf 133050571571216) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 14027432139) (lf 59930564976683)) (node (node (lf 927837190414786694) (lf 12886237248) (lf 927837190414786694) (lf 927837190414786694)) (lf 102816619585683) (lf 120410953392339) (lf 9298276040563618513108)) (node (node (lf 48932092911641) (lf 12885450816) (lf 48932092911641) (lf 48932092911641)) (lf 136901614297241) (lf 123709622509721) (lf 3490077)) (node (node (lf 53328528793625) (lf 16108003440) (lf 53328528793625) (lf 53328528793625)) (lf 811075) (lf 9298167940976811278492) (lf 3293529))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 5302214671) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 16643981347) (lf 10134659219) (lf 10134659219)) (lf 12148170901) (lf 7852433491) (lf 136905574121656)) (node (node (lf 7969822190145161576584) (lf 15033172035) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414163272303001642) (lf 1794139) (lf 3326247)) (node (node (lf 123705863938201) (lf 133057014022256) (lf 123705863938201) (lf 123705863938201)) (lf 127007486189767) (lf 1013430876934635680) (lf 3309923))) (node (node (node (lf 11476787339) (lf 123155772080156) (lf 11476787339) (lf 11476787339)) (lf 11745452175) (lf 62128917192721) (lf 1990771)) (node (node (lf 99516339626131) (lf 16241770610) (lf 99516339626131) (lf 99516339626131)) (lf 1396146124410372118) (lf 1540279456911474710) (lf 1711436585662906428)) (node (node (lf 102814874558603) (lf 138552290541646) (lf 102814874558603) (lf 102814874558603)) (lf 33539064438813) (lf 53332555817037) (lf 3440955)) (node (lf 1466531) (lf 7047094345) (lf 6913024071) (lf 3252619))) (node (node (node (lf 1171471) (lf 14630469662) (lf 1171471) (lf 1171471)) (lf 12953395345) (lf 132505178546321) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 136351656640566) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023607) (lf 66526963769431) (lf 3326211)) (node (node (lf 8117288054694580748428) (lf 131956025983066) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472861) (lf 139103322218715) (lf 3162439)) (node (lf 56628540153895) (lf 58829979639883) (lf 66527500509225) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25524e5c4ab09d9 0xec24e6c6430c8a 0xf8c22749cf87d6 0x190c46e49d188a6) (w 0x1ff439049d391b2 0x6244ebc76713ab 0x276e288883e93b3 0x210a4eec7fd0ecd)) (q (w 0x277e4e0898d0a22 0x113a4f0c1570311 0x1dba4f1c09308ce 0x27961c8876f8e0e) (w 0x276e4d989db1311 0x1ca41c887050ed9 0x27a63f387e493cf 0xe4435789eb8ed6))) (q (q (w 0x27be29183b093db 0x1f944f8c7e70f65 0x1ac44f9c5ad0fcb 0x27de0d285ac93eb) (w 0x27e64bd81571225 0x1f824fdc9d50f5d 0x1ff43ad49fd8ffa 0x200a4ffc7af0eb7)) (q (w 0x1cd2500c88908be 0xe8c0f3877b0f5a 0x27f64fe874a9407 0x1852502c2f505d9) (w 0x9c2284a078446 0x282e20f89ce9413 0x11b41d84a0d88a2 0x10241d8446d88ce)))) (q (q (q (w 0x284638287e8941f 0x2782395c7070e55 0x28560d28a138202 0xbb250bc35710cd) (w 0x6d42d64a1981de 0x191c4d74a1b88be 0x55c0c54a1d8c82 0x114a510c1a5143f)) (q (w 0x68440a4a0d941a 0xf1440c4a23834a 0x11c42284a259022 0x1d163f68744944f) (w 0x28a60f382910e5a 0x184a515c2ff05b1 0x112a516c3e70bd2 0xe2a517c4650812))) (q (q (w 0xb1c3534a3186b2 0x1a141ae86dc9467 0xf8c1f584f2946b 0x67c079818c946f) (w 0x28ee15d82a49473 0xcfc51ec75b0ecd 0x6941ac838d147f 0x249c2bf89369483)) (q (w 0x11bc32e4a43924a 0x282e2638a0a948b 0xe8c3d587df0eed 0x291e10585ee8f57) (w 0x2324473892d0c06 0x1b12524c9351262 0x275c0c64a4b8a62 0x1fd43d84a4d871e))))) (q (q (q (q (w 0x11bc2de4a4f8fe6 0x294e452801094a3 0x1ed2384c7090fe1 0x295e3b68a558f6e) (w 0x1f343c44a598b56 0xcac29886c68f13 0x1f362e985d7134e 0x1d3a52dc47b0b79)) (q (w 0x1c2439047038e06 0x1c864fd85aa8e13 0x1d3e3f987f50ed1 0x5840084a5d871e) (w 0x1ff43d04a5f82ba 0x1d82530c7af0f43 0x1fd43ae4a638e0a 0x1e9a532c7230ebb))) (q (q (w 0x297c4854a6394c6 0x22a40084a5f9136 0x58c0ad815f1153 0x1e843f8416394be) (w 0x299e52c838e94bf 0x42534c8c30021 0x22ac008489f913e 0x226e44d80109157)) (q (w 0x1634535c4690761 0x16e42de8a6d8b22 0x29c61e2844a94df 0x16ea535c57d14d5) (w 0x14a41d8859108c6 0xec2539ca6f0a5e 0x27ba53ac5910b1a 0x2c0b549ef8a32)))) (q (q (q (w 0x118c1d8416b82da 0xec4456801082db 0x1d2e3fe874a915b 0x1ac2508ca110d61) (w 0x1d2c3b34a7793d6 0x1d4253dc2dd14f3 0x1ca416e8a7d8e0a 0x2a063f3879694ff)) (q (w 0x2a162708a838e4a 0x1f84543c7fd0f25 0x2a2e38187249513 0x2a363948a7d05bd) (w 0x42547c0c70235 0x28443cc4897912e 0x23b417f89709423 0x82c1794a919246))) (q (q (w 0x161e2c383b09527 0x23c447684ff11fd 0x2a5e54387ae952b 0x1ca23f9c7f50fe5) (w 0x149436047058e0a 0x1e4e4ee87928e53 0xbfc4c849dd871e 0x1cba54cc8f1124e)) (q (w 0x1cbe0f387550fde 0x1d1a3aac26703f5 0x1bee39982930df6 0x1cce4b388a503f5) (w 0x7ea452c7730745 0x21ea461c9ab1186 0x1cda4d5c8890c8a 0x992380c1e70e02)))))) (q (q (q (q (q (w 0x1a343604737812a 0x1d5613687549537 0x13c254eca57071d 0x77c1794a9f895a) (w 0x18d432e4aa183b6 0xd043ae874c9547 0x1fd43d14aa585be 0x1514554c795154f)) (q (w 0x2ab634686bc9557 0x2abe4b6860312d1 0x2ac60ed81df05d5 0xb2426b817b01d9) (w 0x112c03080989567 0x10841d84ab588a2 0xbaa55bc5bb0896 0x2a140c64ab9857a))) (q (q (w 0x2af643888cf1577 0x2aca55bc463156d 0x5ac0344ab3817e 0x1d5255fc4210afa) (w 0x1d56558820b1572 0x2334558c64911b5 0x222432088869573 0x2b0e10585f49583)) (q (w 0x19c562c20b04c9 0x254228844f07a2 0x21ec3248886958f 0xd641ab886c9593) (w 0x244c1ab88629597 0x21a41ab8918959b 0x24942488932959f 0x238a568c6d30da2)))) (q (q (q (w 0x26f2569c84f06d6 0x63256ac86506d6 0x224c0084ad793ce 0x2a86550801095b3) (w 0x3b2450c8a10021 0x52c4ba4adb857e 0x128c2784add90be 0x26da570c51915bf)) (q (w 0x1afa571c6470c86 0xbb2572c5d30bae 0x1222573c105053e 0x114422983eb083e) (w 0x237432088da95d3 0x233c27f88e095d7 0x264c2b6897495db 0xeac2444aef90be))) (q (q (w 0xf242284af1874e 0xcdc0f8833295e7 0xcde3f387d28667 0x107c20647d38ebe) (w 0x2bde228845315eb 0x11423e7c7fd0f9d 0x1d3c1c647fd878e 0x1fd43a64af98dbe)) (q (w 0xfda57ec7d115f7 0x11542284aff845a 0x2c0e2ea863e9603 0xe34582ca3d0681) (w 0x2c263f686f0960f 0x2c2e0f380030e5a 0x2232586c67d0d61 0x1fd43e84b0f8cf6))))) (q (q (q (q (w 0x2c463e787e08fa3 0xe3a589c3f30085 0xbfc4974b158ece 0x2c3c4474b179376) (w 0x1bcc3788002961f 0x1bce1f183d08de3 0x199a58cc02f08a1 0x27f43594b1b8cf6)) (q (w 0x1bcc2274b1d85ba 0x93c12146f388a6 0x7741324b1f84ca 0x2c7e58f8b2183b6) (w 0x2c8e17e82ff108d 0x2322592ca3d0685 0xec2593c8c505fe 0x1c1c3b14b2988d6))) (q (q (w 0x1d8e33d86de8e0f 0x1fc2595c36310b9 0xbfc1c84b2d8eb6 0x2cc61188264965f) (w 0xbfc43b4b3383fa 0x160e2c18586966b 0x224a2c3c4d10d45 0xd02449c0111642)) (q (w 0x132c25a4b21851a 0x2ce632c863c966f 0x1e3259dc6270cb9 0x2cf63b9878d8fda) (w 0x29aa59fc67b12bd 0x11bc2db4a6b8af6 0x2d0e0fe82dc9683 0xbb25a2c6290dc1)))) (q (q (q (w 0xc0c49a4b478512 0xef428a83b09693 0xf3a5a5c4f509e2 0x2d3627a84f107ca) (w 0x2d3e28d83bd09e5 0x114a5a8c2c70ddd 0x15f41d84b53878a 0x2d5e1b1885496ab)) (q (w 0x13c45acc4cf0761 0x112a5adc427146e 0x7d41434b5d877a 0x282e50584f296bf) (w 0x2d8632e82290c25 0xec25b1c4d10761 0xec21f9c4d107e6 0xe125b2c5150a36))) (q (q (w 0xf1c27a4b6784aa 0x2dae29683b096d3 0xce257dcafb0f45 0x13241d84b6d83de) (w 0x1b1416386a496df 0x15ec5aa4b718d7a 0x2dd628386b096e7 0x1af4360822d0c21)) (q (w 0x2de611486c496ef 0x112a0b6c46902d9 0x20a40084b7b88de 0xc58487729053) (w 0xaf41cb47738746 0x1a9a51dca3b054a 0x5f2376c6ed0596 0x16e2584c07106fa))))))) (q (q (q (q (q (q (w 0x425bec4f10992 0x89419a41e983d2 0x11ec1d84335872e 0x16f421385b888f7) (w 0xe941d5853916ff 0x16ec1f585b89703 0x17162e885c49707 0x16a25c2c3e50799)) (q (w 0xeac2cf4a9d953a 0x117c2d6459d8b3a 0x1af411686c08b3f 0x13d41f284f0970f) (w 0xbc1e2811a9713 0x1bee37d81e69717 0x280a5c6ca8309bd 0xc2c262841d049a))) (q (q (w 0x5d436f86e1060e 0x1c6c3f8838d02e6 0x27ec2d4441d8ece 0x6225c7c1890e37) (w 0xa5c1764b9181ea 0x2e563fa87229727 0xd045cbca650315 0xb6a5ccc3590342)) (q (w 0x1244146854515f6 0xfec200877295f7 0xdac0a5841c87f7 0xf8c2fa4401832e) (w 0x29941a1441d87da 0x13c25cdc1491722 0x2a2c0c64b9d8a3a 0xdac1c64b9f85b6)))) (q (q (q (w 0x29de53b838c9743 0x16dc2dc81c3090d 0x18fa5d1c3ab074e 0x2a5c2d6463f885a) (w 0x6f41cb4ba589c2 0x1e8e5ca87a2974f 0x2e560ab854713c2 0x2ea629785290761)) (q (w 0x2daa5d5c30d0721 0x11d423d4b6b8a4e 0xffc0a5854688f7 0x197412c863e975b) (w 0x2ec64fd85ac975f 0x21422c8bb38316 0x2ede0a48188976b 0x2e4407a85011509))) (q (q (w 0x1ffc0ca88249773 0x2ef61e284f49777 0x9925dfc5610a8d 0xa455a4bc1843a) (w 0x1742274bc388a2 0x29842d44bc580ca 0x1edc3ea4bc78a8a 0x1e1a5e4c7a70cc6)) (q (w 0xc20286ff0eca 0x29f653e87989797 0x2a2c16d4bcd85b6 0x16a25e8c189179f) (w 0x6323cbc79713e2 0x6224f8c4df1506 0x2a140c44bd39762 0x21c25eac101150b))))) (q (q (q (q (w 0x67c4384bd78202 0x81c30385ee97b3 0x2f7622b85ac97b7 0x2e9a3bec77d0745) (w 0x1d3c3704bdf86fe 0x2f8603f818c8e9f 0x113c3d784550b55 0x2f960e48a7297c7)) (q (w 0x1e625f3c6550d79 0x71c2de47998f6e 0x1d4e3b8875297d3 0x13c25f5c14b10e1) (w 0x112a5f6c4ed005e 0x1b025f7c44f0056 0x9c2294bf1863e 0x2fd61ac88c897e7))) (q (q (w 0x21c25fbc3630681 0x11bc5f74bf9834a 0x2ff60e4839697f7 0x1ed43db87f90dc1) (w 0x2ffe3a982de8f6b 0x30065f683cf09d9 0x300e2258bef07a1 0x30162d589fb0315)) (q (w 0x301e018802f05e1 0x16da604c31d0d89 0x13dc2db4c0b8a3a 0x303e53085aa981b) (w 0x622608c1a310e1 0x10a42db4c138202 0x1eb43ed4c15885a 0x1a261d186890ef6)))) (q (q (q (w 0x201a60bc22505e1 0x68c60cc8c90506 0x2a0426f4c1b834a 0x307e06582ec983b) (w 0x182c2f7821f0d89 0x308e10385ee9843 0x1ddc1d14c258c16 0x17bc01883cc8eef)) (q (w 0xf242fb4c278bda 0x17b450385f69853 0x30ae30186bc940f 0x1842616c1910b79) (w 0x30c63628c2f8446 0x151a619c6790dbd 0x2a5c2d34c3582ae 0x43429e4c3789c2))) (q (q (w 0xe8a61cc4ed09ea 0x1f94356477b8ef6 0x2cf659e83a29877 0x1e9a61ec52b0d81) (w 0x40416d47a78f6e 0x310607284d8987f 0x55c2d489ff0681 0xe324ffc359034a)) (q (w 0x31163598c4393d6 0x311e2dd84cf0b79 0x13b2624c4550b59 0x180c32e4c4b878a) (w 0x313e042818a989b 0x2b6a628c3190d81 0x7842e24adb8186 0xaae0ef82aa8b8b)))))) (q (q (q (q (q (w 0x852108c1db0421 0x175c34f421583b6 0x1a8e2eb86a28d3f 0x171a352c5d70d49) (w 0x77c15445c783c2 0x8fe0ee823e8553 0x902121c1dd0485 0x76c109424183ba)) (q (w 0x28b62e98a2c8427 0xa9a350c5d70d41 0x77c15242a783be 0x28ce2eb8a32854b) (w 0x18f2353c5d70d4d 0x174c308463d8baa 0x18562e986148c23 0x184a31dc5d50c75))) (q (q (w 0x175c1f946138ba6 0x161e2eb858687e7 0x8da376c4d50dd9 0x172c300423783aa) (w 0x10161cd84048c03 0x1a1a345c5cf0d15 0x75c14946878b9e 0xa460eb82908527)) (q (w 0x18ca147c1d7051d 0xe7424e46338b9a 0x12661ce8498893b 0x80224dc39d0935) (w 0xe641dd420183a6 0x170e0ec85c28777 0x2ce2570c10715c1 0x77c51d4b398baa)))) (q (q (q (w 0x28a60eb8a289477 0x2e8a1c9c3930ea9 0xe6c5e547558b1e 0x2afe2c98abe9747) (w 0x2ada1fdc39b07f5 0x1bf40014ab7874a 0x1bfe37f80028dfb 0xa37ac6f50005)) (q (w 0x1be400146f78dee 0x1be639681e68007 0x79a396c73103cd 0x1dd41d141e78e6a) (w 0xe8e3bc83a28e63 0x19321f0c78507c1 0x1fd438e464d8f96 0x1c563f387148e3b))) (q (q (w 0x1c7a1f0c7e707c1 0x1dc438b471f8f6e 0x1cd63f687ba8e2f 0x1c4a3b8c7ed0efd) (w 0x1fb439c47138fda 0x1bd63f786f48e73 0x1bda398c7ef0e61 0x1f7c39646f78fbe)) (q (w 0x1dd63ef87768e5b 0xa3bbc7c90f79 0x1f241d140038f92 0x1de63d6879e8747) (w 0x1dea37ec7ad0df9 0x1d9439f477b8f5a 0x1d0e3b287428e7f 0x1bfa3acc7650eb1))))) (q (q (q (q (w 0x76c00846ff8eca 0x7b60f6801083b7 0x420f0c1e10021 0x77c00841dd83ba) (w 0x7ae0f5801083bf 0x423b2c86f0021 0x22f4008477f9162 0x1e7e45c80108f0b)) (q (w 0x423d6c84d0021 0x22d400847b79182 0x4640280108f77 0x7ea004c00903f5) (w 0x3c0fd400d801a 0x17241cf85c2801f 0x170e2e885c683f7 0x1bb22e3c2231459))) (q (q (w 0x10a459c46ed8bae 0x1f262178abe8f7b 0x2e6a3e5c005158d 0x68c5da47df8326) (w 0x1fb60cf8bb88fcf 0x112a3f7c3ad156d 0x1d741a047f58766 0x213612c8b02900b)) (q (w 0x5345fb486f96c2 0x22d632388d89163 0x240ef48b991b6 0x55c5c848bd801a) (w 0x6440df882b10e2 0x28b61ab838c9183 0xe3a55bc63516c1 0x187c3714abf8ede)))) (q (q (q (w 0x2a9c3f983430a8e 0x1bf43a446e38eba 0x1ac454484de8e93 0x2ce62038c02958f) (w 0x304a402c8050e45 0x213c4388b9b8296 0x2ee60c58870976b 0x112c5e5c0610819)) (q (w 0x213432e4bf788a2 0x31561b4870098a7 0x5343708a5f0a8d 0x2e5262bc3630ada) (w 0x21c4415856d01ea 0x6440e281c9109e 0x316e3478c2a98b3 0x1b8262ec6491199))) (q (q (w 0xd043ad87f10c32 0x314c2f286770512 0xfe4575846f16f6 0x132426a855b11b6) (w 0x213c0a688e306c6 0xe3c4644c5f8b1e 0x11bc2de819118b2 0x18a43d488dd0ede)) (q (w 0x233c62f8c570a8e 0x213c6258363029a 0x236c2ad858f0992 0x1c243704c5f91c6) (w 0xd8c2b6814d1722 0x72442788711056 0x312a630c191038a 0x2d045754c638942)))))))) (q (q (q (q (q (q (q (w 0xe3262fcc5f18cb 0x3182633c359061a 0x3112630cc590c32 0x31844648359061a) (w 0x16ec62981910bf2 0x20ac4708aeb08de 0x133c2948b6b119e 0x2ae462f84f70a2a)) (q (w 0x235c1d888b911b6 0x1b4446386c911c6 0xe3a622c6cf11a2 0x32c2594c5f8e9e) (w 0x31a60e185ba98c3 0x62a635c59308ee 0x2332384c6e10e12 0x31b61fc83ff14e2))) (q (q (w 0x55c1ac8b970685 0x1fc31286d1118e 0xfe41ff88cd089e 0x27ac3594b9790e2) (w 0x19742fc8c6f8722 0x31ce1198a2898e3 0x31d6007800915b1 0xc8413d8c77801a)) (q (w 0x31e646b8397064e 0x152263dc47515d5 0x52c5c84c7d8286 0x714415884f18ff) (w 0x10a640c1910392 0x186c1a142218442 0x315c2a387a90e0e 0x1b8459683429907)))) (q (q (q (w 0x156c642c6190c4a 0x164c4278363029a 0xd8c0a6855b1906 0x236c6228593109e) (w 0x1b4446386c911c6 0x31ee63d8c449907 0x14e40e48b971191 0xeac45c88db18da)) (q (w 0x16dc36488e3188a 0x320c63d85bb0322 0x151c55f87a8972f 0x2b4c0ab856d157f) (w 0x6fc4648871109e 0x238c467853918b2 0xe545a34c878322 0x3cc38388c50682))) (q (q (w 0x151c5ca87a901de 0x213c0ab856d06c6 0x32260c881c510e2 0x21c400180830315) (w 0x126c635878f100e 0x15942b680bd109e 0xd042a38549046a 0x64444888cb0686)) (q (w 0x1e3e0ab8870846b 0x27543ad87a1046a 0xd64186838d0ece 0x147c4158c891192) (w 0x6445cb8c8709b6 0x320c63d85b70b76 0xeac46d865f11c2 0x231c36488e3188a))))) (q (q (q (q (w 0x180c5d742358da2 0x16ec641caeb172f 0x235c6414c8791ae 0x32261448a049907) (w 0x64443880f51579 0x322e415807f119e 0x180c32e862718bd 0x13dc2988c8a98bf)) (q (w 0x112c1d98c830b6e 0xffc63688cd089e 0x320e64388db07f2 0x213c46e862918ad) (w 0x236c46b8593172e 0x18a446e4c8b91c6 0xd642b68c5718be 0xc141848a28991b))) (q (q (w 0xe34119849305fa 0x1d9c1a183410a92 0x27540ab875d154e 0x213c46088710e46) (w 0x31644648359191a 0x302c29888cf1056 0x6446418c8b0b6e 0x231c11a8c7b190e)) (q (w 0x235436486d111c6 0x311445c88db0cbe 0x1c942838c1c846b 0x8d436788d08927) (w 0x43c0888ad8846b 0x21c45c8882a9183 0x3116203844e983b 0x151262cc52718b5)))) (q (q (q (w 0x2fac2a24c7b94be 0x3dc5634beb8922 0xc8c1948c76958f 0x1e8c2a24c8391ae) (w 0x20ac0a58b91190f 0x322e0c881c910e2 0xd8c0a68c7b0dbd 0x1fc43d08bea98f7)) (q (w 0x19ec46d86290db6 0x23325f5c8dd11c2 0x2fac4678c4b0c8a 0x8d446f855b13a6) (w 0x213c26484cf11ba 0x238c2bd88d10b1e 0x2fae46b83b10b1a 0x3172646c9e110e1))) (q (q (w 0x187436d4c5d88de 0x18763f985430cc6 0x1f843f187a10f9e 0x1e842a24c8f8cf6) (w 0x232443884010296 0x141c281882b0392 0x314c2fc8c8f0d5a 0x124446d8c5d0b7a)) (q (w 0x224446588d5119e 0x163c42784cf0ab6 0x238433d857b11a2 0x1634471823511be) (w 0x10065f588d70762 0x22e42008c4b1571 0x235c1d884c9099e 0x141e884508803)))))) (q (q (q (q (q (w 0x30ac45c450380c2 0x133c26a840115d6 0xe42200c8d70762 0x3d426f857b8f26) (w 0x20ac4388507061a 0x6440e281bf1192 0x2fae1468bd08f27 0x15b41b58a5d0dbd)) (q (w 0x31760d68a5d8cf6 0x3204249c0f50925 0x72441588710922 0x323e07b84de9903) (w 0x2b1a50cc2891431 0x3d44384ac78606 0x3d40cd89f09923 0x1dec3e24c938a0e))) (q (q (w 0x180264ac24b0c66 0x18456c4c978f82 0x326e0cd8b909933 0x275464ec7671755) (w 0x3d45c68b90993f 0x319455c4b8d90e2 0x15b463d4c658802 0xa041bc8c7498f7)) (q (w 0x31d646b839704f6 0x18b6317862d1405 0x16ec55c846f15d5 0x52c5c644018802) (w 0x6443c9884f10e2 0x1fcc36e462f8922 0x1f7c0c4861b0e46 0x21c41b180f50292)))) (q (q (q (w 0x1e4e0c881c5109e 0x2324186835914ed 0x231c471867b0f26 0x234436986cb11b6) (w 0x20ac20081910c5e 0x13dc28a8529119e 0x238446b83b118ca 0x309a200c23511be)) (q (w 0x122c278462f8c06 0xbd433c86c08f27 0x149c6324a038dbe 0x100620088d70762) (w 0x151255cc3190d89 0x150a5c6c14b0ada 0x235c63b4bc99792 0x31de0d88a9c98cb))) (q (q (w 0x126a650c25518c9 0x7f42f74ca3967a 0x86c3004ca58bf2 0x306e60d8870994f) (w 0x16662cb85990761 0x20aa654c78f0a8d 0x32c25b4cab836e 0x2322656c4f309da)) (q (w 0x18142f64caf98f2 0x2cea659c3c11963 0x32d635686db0bf2 0x306265bc10d0421) (w 0x197260cc1b7036a 0x20aa65cc3e707c6 0x2324648cba71922 0x32f636588d09977))))) (q (q (q (q (w 0x238a65fc6cf11bd 0x329c3584cc18d96 0x2fd41474ca78d5a 0xd4417a82d51922) (w 0x1f046534bf5855e 0xdfc64847c18e62 0x198c05e84989987 0xde40064cc58cca)) (q (w 0x332652785a8998f 0x295c2d44ccb8dbe 0x2cf46624ccd871a 0x331639e8200967b) (w 0x333e2fb83e70bdd 0x13ca63bc35718ed 0x1c840c44cd18796 0x42c0838ad899a7))) (q (q (w 0x335e23d85ba99ab 0x138266cc5ed11b1 0xee426e4cdb81ea 0x18b4185838a8773) (w 0x1b8436f86850d06 0x4fc55981408c5b 0x14542dc4683872e 0xf04656468599ae)) (q (w 0x18146294ab3874e 0x1b4c4634cdd874a 0x1fcc4f48cb499bf 0x50405f80ec996b) (w 0x16141d840bf827e 0x19e435f4ce18b12 0x1fcc1c686df05ea 0x16ac3dc87b10ede)))) (q (q (q (w 0x8da62fcc5f08aa 0x317a396c72d0e82 0x1ed42d547418c06 0x8423dac57706c6) (w 0x317e2f785ed0062 0xbcc17882bb0555 0x148428b83b099c7 0x339e30485ec99cb)) (q (w 0x33a62f683e5184d 0x33ae299852b0761 0x1afc17682c10d49 0x40441588c5063e) (w 0x2dc2676c0ef01ea 0x33be3018c2b09aa 0x273e2678427139d 0x33c61d3860d16e1))) (q (q (w 0x1b12679c60916e1 0xd641c64cf58656 0xbc267cc8c919ef 0xd641c74cfb8bd2) (w 0x1a6418a86be99fb 0x67c07a8ba499ff 0x340e14f82f29a03 0x1a92682c3150d81)) (q (w 0x32ac4644d078596 0xe9c1d584009957 0x18440f886a49a13 0x2f5e5eb88c49a17) (w 0x34361c0838318c9 0x2a7267dccfb09e9 0xc546324d0f86b2 0x344e68686ee9a23))))))) (q (q (q (q (q (q (w 0x34121dcc4910771 0x308462f4d058d22 0x345e27382ec9a2b 0x337268cc3590e81) (w 0x18dc6324d1b87d6 0x347e07981889a3b 0x169c36d84551675 0x2cee2b087af0fe2)) (q (w 0x319464183251955 0x1fd61fc87f49907 0x150a655ca1f10e1 0x2a1c3d084dd0fea) (w 0x2bac30188d88feb 0x17b2690c8db0c8e 0x341c1cb4d23878a 0x2fe4464832b0d7e))) (q (q (w 0x6445ec882b0a56 0x87c31b8c829a4b 0x115435f865d18a6 0x2cec2d485a70cf2) (w 0x13745408a870f66 0x21c259dc8e30922 0x320e62983ab19da 0xec40a1852b1839)) (q (w 0x273c23284450ab2 0x1374270848b1906 0x1ee43d7872b150e 0x346c27b88d70b52) (w 0x349455888cd0766 0x17bc1d98b3b11a2 0x348c46788df09ee 0x170c2f68ab1119a)))) (q (q (q (w 0x2bac46d864711b2 0x300a59dc8d31a42 0x2baa60ec44b07ca 0x11945754aa39546) (w 0x235c6728d211546 0x2a8e59d8ab1119a 0x1974415863519d5 0x1ebc2d48aeb1832)) (q (w 0x348427b88d70fea 0x170c3238cd89907 0x2a1c26e83b311b6 0x320c22a85a70f5e) (w 0x2a8c46784911a42 0x237c4698ab1119a 0x2ee2551cb3b09ee 0x2a8c65e4bb980fe))) (q (q (w 0xe841dd4aa39676 0x2d437f8ba30f06 0x150c2a2801f00a2 0x30ca028c4df09ba) (w 0x1fc65540b586a2 0x151259dc44f0743 0x1a6c3604c338f1e 0xf1c50484f29907)) (q (w 0xe9c34b8b769413 0x191c69188d89957 0x32f646d85c31a42 0x2b6266cc4cb0761) (w 0x3232692c091011a 0x32f44664c8d81de 0x196c67a4cbd9562 0x6d40dc882b1192))))) (q (q (q (q (w 0x6dc3cb84dc99eb 0xc6441588c90a02 0x17b468a83b3063e 0x348432386c511b2) (w 0x233c24888db0b86 0x2a8c46f88d3197a 0x323e2808c8e9a4f 0x1b1468a82591a21)) (q (w 0x30845758d210cba 0x1b1418f8d149a23 0x232468c88c69a53 0x201c18c8cf50da6) (w 0x344423986c51a2a 0x1b2c4718aeb1a42 0x234c55888cd0b86 0x22e469388d11546))) (q (q (w 0x282464c84509547 0x2ed264cc3c514e2 0x7c1dd4bb5974e 0x13ca67ac4df09ba) (w 0x312c1e28c990196 0x14624880509933 0x32d63d88cb50f65 0xef46564d118b52)) (q (w 0x17c2274d15874e 0x13cc66a882a9a4f 0x1992695c4f70a22 0x28143594b47968e) (w 0x150c3d289e9140b 0x230461c848b01a2 0x103456c82110756 0x13dc1f880610052)))) (q (q (q (w 0x3264538845118da 0x17e446d8aa311c2 0x348c1e285f70446 0x234455888cd0b86) (w 0xf1432d8a069183 0x348c46083ed1546 0x235c55888cd0b86 0x20ac0028cb69183)) (q (w 0x13dc2888d2b09e6 0x32de0878bbc98db 0xec456c8211093e 0xfc4203840b0052) (w 0x235c64c8a7108a2 0x3302695c223078a 0x1ecc4f486ad0cf6 0x230469584550b4e))) (q (q (w 0x17dc2fc822318da 0x238446983c51a46 0x23342e188df1546 0xdfc42748c19562) (w 0x20ac4638c79029a 0x19ec4718c190d9a 0x150c2a286210cc6 0x23243ca8aa70fa2)) (q (w 0x112c1d98bf909ba 0x1cc260cc1910922 0x1ab4206867d081e 0xeec2fc80610f02) (w 0xf5400f85ed08a2 0x2a0426e84df0766 0x17641fc85430f4a 0x306424887f50fc2)))))) (q (q (q (q (q (w 0x1fd43d785a90b4e 0x233446d88cb11aa 0x234457584911562 0xa2450282108cfb) (w 0x19a411185f90052 0x18842fb85ed08a6 0x150c1d980ef07f2 0x1f3c4f484dd09be)) (q (w 0x1ebc3d98a870f42 0x124433e84550b4e 0x2ac446688db11a2 0x314c20787c08cfb) (w 0x1ab424685f907be 0x1fdc54389e909ba 0x31e41a886df0fe2 0x2f645fc882b1192))) (q (q (w 0x32d42d485a70322 0x235436588e30cf6 0x2bac32785d91196 0x2ac4466844b0766) (w 0x237c2e188cf0cfa 0xd441ac8cae8fef 0x2f643f9882b0dbe 0x1ab42d487e30322)) (q (w 0x314c33d85f9196a 0x1b4c36588c711c6 0x23343fb840715d6 0x170c467867d1562) (w 0x2fd461b47f791be 0x213c1d98745092a 0x17b437c86630cca 0x18ac30b836306ba)))) (q (q (q (w 0x1b7c35885f90436 0x238c33d86ad0db6 0x235436986cb118e 0x1f3c3f989e91122) (w 0x169c3d787b10f66 0x2bb433e87f708aa 0x238446988c1119e 0x237c46d85c31546)) (q (w 0x19f63f285a88437 0x63210dc21b1171 0x12443fa47458202 0x1fde1fc844e8fcb) (w 0xe5a460c0290421 0x1f6c3434a058632 0x10845ac4aa38ef6 0xae42618aa297eb))) (q (q (w 0x130e1f3844a8573 0x3066257810f09e1 0xae637082b90db5 0x29c4657c4230cb9) (w 0x2cea660c4650c06 0x4ac63c4d2d8812 0x1b7c29b82ed06a2 0x1afc33c868f0cde)) (q (w 0x1fcc68c88c90632 0x180c46985a90f62 0x339466088b89a5f 0x34c655888cd11ae) (w 0xecc17a8b430be9 0x3dc34784e10d7e 0x2d0e467882b0a6e 0xcac35f80b51769))))) (q (q (q (q (w 0x1d4c54387f31686 0x1ec446488c50e56 0x346469787b90f5e 0x180c46788d30b52) (w 0x1b3c46886d1118e 0x238c6988d1b1836 0x2d657588d30436 0x2ca25a1c3f91951)) (q (w 0x2d445c4b2988ca 0x11ac3068c52816b 0x11ac5ae4bb58762 0x1a441128d1c96bb) (w 0x30ac362865d18a6 0x32a646d88b50c06 0x11945da8c5b1169 0x235c05a88db1952))) (q (q (w 0x2bac10d8ab1119a 0x238427b8ca8816b 0xec462d88b89953 0x13dc654846508d6) (w 0x233410d88d7016a 0x1b2457588e11562 0xa42fb40b58436 0x2ef4257867115b2)) (q (w 0xf145068a2f19aa 0x14f445a83ab11ae 0x233457583a50756 0x236c05a86a91562) (w 0x2f2c2284ca98436 0x22e45e5c3c514e2 0x233410d86cf1952 0x32345de4ca99562)))) (q (q (q (w 0x1b3c46388d11172 0x2f6455888cd0da2 0x1ee441584a10e56 0x11ac2d389ef0762) (w 0x235c654845508ca 0x2334575821b11a6 0x14d25ecc4f71562 0x2f5a654c3a50756)) (q (w 0xbd464684e105e2 0x1cac54389e90d66 0x16a43dc87af0f66 0x2f14038817e99ab) (w 0xa8c14c8ad918ca 0x13844278bd700e3 0xa243ad8a871162 0x213c0388b8a97af))) (q (q (w 0x13843cd87071162 0xf241d980ef0192 0xa0c02140718512 0x1c41788137164e) (w 0x2f5c3f086b305ea 0x171c33b8cd50322 0x2fdc1d983c90bca 0x233462985f90c0e)) (q (w 0x231c47186a91562 0x1c636788d10da2 0x6f443889ff1191 0x10c4588137109e) (w 0xbc4176820f0512 0x17e430386b305ea 0xbd418b8cf893ff 0x17b433982ed1717))))))))) (q (q (q (q (q (q (q (q (w 0x234436888c713fe 0x284c43849ff8d9e 0x32344ff8bd7918a 0x1b444638d1b11c6) (w 0x233423986cf11a2 0x1c1c395876f1562 0x169c3d989e90f72 0xa424ffc4f708aa)) (q (w 0x18643a38345146a 0x2042a380030c4a 0xa4650f815701fe 0x224446582d110e2) (w 0x1ee4383872b11c6 0x1ec43f987af0f42 0x2dc5eb84f70b4e 0x27fc1d98c3709ba))) (q (q (w 0x234436888c70cbe 0x11cc40388db0d9e 0x1ee43958ab1119a 0x11542d387af150e) (w 0x11cc4038c1109ee 0x133c26384d300e2 0x346c29a853b09a2 0x2bac10d88d31172)) (q (w 0x233c27b8ab1119a 0x2d43548bd91952 0x1b8430d833e80e3 0x1284594453b86b2) (w 0x27fe46b8c4b1932 0x22e251ac3bd17ed 0x27fe55888cd13fe 0x1142426c4231099)))) (q (q (q (w 0xe8655888cd0742 0xa0c2118099089d 0xf2433b85e50cba 0x231c1518bd697b3) (w 0x2f5e36788d10da2 0x2f5c5ec8cfd1191 0x34b41d083c915b2 0x1b444638ab1119a)) (q (w 0x32421d0c6cf11a2 0x213c46482a506f2 0x3bc458853b05e2 0x138417a828917ae) (w 0x171c1d986b30cee 0x314c5fb85f90bca 0x1fcc4f486790742 0x1dbc3958707150e))) (q (q (w 0x1ebc3d887b3196a 0x2ac446685a90f72 0x231c47188db0d52 0xa9636788d10da2) (w 0xa921d0cb430895 0x31d442742a59836 0x1acc40382f5035e 0x19744f485f90506)) (q (w 0x2fe421187a51192 0x2bb42258a2f0742 0x32821d0c1910d52 0x319229dc397057a) (w 0x14ee29d82bb04f6 0x1aa457682a5119d 0x23441d08bf6854b 0x1e545538c328743))))) (q (q (q (q (w 0x16a41d083b309ba 0xa9424587f50f5e 0x1b4436788c711a2 0x2bb44678ab1119a) (w 0x32bc62942a58d52 0x21364268b608743 0x233446b82a51806 0x2f1a152c6a91562)) (q (w 0x55c4f08291016e 0xfe42294a2f9426 0x232c51788709687 0x201c467865f1122) (w 0x1cac55888cd08e6 0x1ebc3d087b90e0e 0x1ec43f988e311b6 0x2bb415284550b4e))) (q (q (w 0x234436888c70d52 0xa0463248918d9e 0x213c63c837d06f2 0x6e40d7882b1192) (w 0x201c4488191036a 0xa9455888cd08e6 0x2fdc1f38c52854b 0x224623583a50d9e)) (q (w 0x234c03889ff054a 0x2ac44668aeb0436 0x1c610d86c9016a 0x14205ac42116dd) (w 0x16a43d78a870f42 0x86e3a3828e80a3 0x2f82152c2890cd1 0x180c69149ff8e56)))) (q (q (q (w 0x2f5e2248558945f 0x11544f94bd989ea 0x17dc2fc8d2b0d5a 0x191c46c83c51a46) (w 0x236c65e88e10cf6 0x238c2b088d10b86 0x233446f88d300e2 0x181c63649f39562)) (q (w 0x2f861e28d230bee 0x27cc65e88e1116a 0x236c55888cd119e 0x27ce46985c315d6) (w 0x115403f8c4518a5 0x2fe626d8ba5157a 0x33b4415852b1a51 0x17b41d98bf901ea))) (q (q (w 0x23343238d2111b2 0x30462e188db1562 0x1fc580c3b31601 0x29540c684e10b5a) (w 0x1f843f4872b150e 0xf645fc4c338fd6 0x30cc3e086ad0bf2 0x2ac446688cb11aa)) (q (w 0x1d41c34bf98c9e 0x5fc0c0853b052e 0x34940dd80d901a6 0x112c5e185550aae) (w 0x14ee36985f708a2 0x14ec2e38b8b05e1 0x1dbc52a85ad08aa 0x181c35687eb0fd2)))))) (q (q (q (q (q (w 0x156c55888cd0bf2 0x1b4c4638577109e 0x1c4471856111a2 0x32ea29dc8e111a6) (w 0x185c36e835106b2 0xbd417682890cca 0x1f3c3f989e90d62 0x19ec3d787b10f66)) (q (w 0x28c0214b8b81de 0x319418980e3027a 0x32a42038637089e 0x16b422a8c530cba) (w 0xefc1e482071716 0x20ac29d85ed0bde 0x3bc08080f5118a 0x19ec32388d917f2))) (q (q (w 0x15cc2b78c1111c2 0x2ac44668577109e 0x2bac46d86d3118e 0x1c42b088d10b86) (w 0x27cc26d88e311a6 0x34a446c40a391be 0x140441586471a42 0x136c05184f715da)) (q (w 0x234c46d85c313e6 0x14ee1e484528147 0x18de5178be111c1 0x16b435683df0f81) (w 0x21c23e0c7af0fc2 0x83c61440a38146 0x27ce1e485f4841f 0x158446886cf0145)))) (q (q (q (w 0x28e03888d311c6 0x2ef45c5c4c7096d 0x11440308ad9004e 0x2b661e28a711932) (w 0xf1427980cb1895 0x8440628c3897c3 0x109401483ab030a 0x29c42288bcb15b2)) (q (w 0x170c2f685f70446 0x13446254bf9878a 0x19541d886ef0996 0x88c6868bf908ca) (w 0x17dc2f68a2f1966 0x156c46b8aeb0b86 0x23442b1884f0146 0x23341e288d300e2))) (q (q (w 0x2ef25fcc8cf1562 0x2bd2608c0cf018e 0x1cac5dc845300ca 0x2b6422a85ad0f72) (w 0xf145fc81431822 0x2ac446688cf11a6 0xb943604ad99172 0x281c111802d0422)) (q (w 0x18dc65684f30996 0x312c55985f70bda 0x22d427b88d7078a 0x233c56c88db0b86) (w 0x18de4698ab1119a 0x2b662f683f1140d 0x33d25dccc3b0b59 0x1f525fcc8a50ee2))))) (q (q (q (q (w 0x33fc1084c338f32 0x197410e825918ca 0x2a043d985ad08aa 0x17bc1d983c909ba) (w 0x61261cc6030bda 0x1f0416687a118fa 0x343437786790d46 0xeac31a83f9084a)) (q (w 0x17b45fb844b0c0e 0x170c46888cb11aa 0xb36470864f0bb2 0x1e3c2a483f91675) (w 0x1e6c3ca872b154e 0x231c16683b309ba 0x158c427855b0d9a 0x157c2ae8aeb1872))) (q (q (w 0x234424885c300e2 0x234c051863711be 0x344a166cab1119a 0x17dc2f682070caa) (w 0xbd433c8cc3164e 0xecc1ec86b30d5a 0x27a426f84dd17f2 0x16b43d787b3150e)) (q (w 0x176446588d508aa 0xb344668c3911c2 0x28c2ad8ab115d6 0x158c427855d0abe) (w 0x18dc24888d300e2 0x22d42e188d111be 0xcb4362407191b6 0x180c57542cd8c16)))) (q (q (q (w 0x20ac45c85c31a52 0x1c427b8aed0a02 0x1b2c469863709b6 0xefc67340718146) (w 0x195610e82108c6f 0x1c23c7c4290761 0x29c2038c0a30d92 0x306c57540a38846)) (q (w 0x137a038c8d300e2 0x124426e47c18922 0x124436888de91a7 0x1c8c553854311ab) (w 0x3d45ca818d118e 0x2fda576c8cf10e2 0x10042c08b2787ca 0x5b42de8c6b0b76))) (q (q (w 0x235c55888cd1a12 0x29da59dc0710386 0x31c44e94a778cf6 0x238429c830d078a) (w 0x1004211882b09ee 0x5b4227845107ca 0x233446b80711a12 0x348432e4bf99562)) (q (w 0x108c5fc8aeb1837 0x113c22883e50802 0x23340388d0902da 0x27c25fcc8d71562) (w 0x236261cc0f50922 0x2bac3238c710146 0x2d94470830d11b6 0x5b461c88cf0a3a))))))) (q (q (q (q (q (q (w 0x2ac446680711a12 0x2c9a051c4f711ae 0x237c11a88d9874a 0x23445fc807f0146) (w 0x23340388d0902da 0x28e41588d71562 0x112c07a83b31579 0x2dac28e8407119e)) (q (w 0x2af643884f711ae 0xc3453b835919bd 0x16dc27b8abd11c2 0x20ac0e288c90322) (w 0x34240b685bb037e 0x2fe403f8cbf11ae 0x6fc46488710146 0x16dc2dd8191038a))) (q (q (w 0x23340388d0902da 0x2fe647188d71562 0x20ac468855b15d9 0x1fc2c08b651752) (w 0xf9422583f908a2 0x2fe42c984010b7a 0x23340388d0902da 0x21c261dc8d71562)) (q (w 0x2ea44158c3b0336 0x2334684816d0b7a 0x2cec40388d71562 0x30ee0388bf90b26) (w 0x31962a18aa909c5 0x3d45ca88c711aa 0xfe41d983bd119e 0x34240b6844f08a2)))) (q (q (q (w 0x100446b8ab1119a 0x13ba46ac82b00e2 0x2ad40038027096e 0xecc5bd4c6d877a) (w 0x150c27189d307f2 0x23845538a8119e6 0x63464987230e4a 0x31b446780f50922)) (q (w 0x1c4684816d0cbe 0x201c46b8ab1119a 0x201e03f887111a2 0x2ad61de8a091569) (w 0xfe45ca86d1118d 0x1c4684816d0896 0x237c46b8ab1119a 0x231e438882b01ea))) (q (q (w 0x231c1df889113a5 0x201c46f8ab5119e 0x6fc438882b11aa 0x234461d81910b62) (w 0x156c2c985810802 0x1c4684816d17f2 0x2cec46b8ab1119a 0xe942e18a06900f)) (q (w 0xf145b089d29123 0x1c4684816d0a3a 0x231e46b8ab1119a 0x1e545538b8d10e1) (w 0x231c467849111a6 0xe943f7842d0766 0x16f42dd84f70b42 0x23340388d0902da))))) (q (q (q (q (w 0x238c46888d71562 0x2242463c807109e 0x2ac446689d3078a 0x2945e1489191ae) (w 0x21342e188d58bee 0x22e255ac4510896 0x2d944488ab5078a 0x34240b6851d0a36)) (q (w 0x235c55888cd00e2 0x21c2448c8c70cbe 0x19ec47085310146 0x23243f88ad30dbe) (w 0x233c2488c8b0fea 0x34240b684f71122 0x235c55888cd00e2 0x213c47188d10ada))) (q (q (w 0x28e4638191100e 0x16842108a7113a5 0x5b405185b7100e 0x233403888d71a12) (w 0x34845b047f59562 0xe9453887f50cba 0x201c2d08421182a 0x34240b680a30b6e)) (q (w 0x1c455888cd11ae 0x224653183428feb 0x2bac6778a5d11c1 0x300c2488c8b1192) (w 0xe9421087f5119e 0x64405185b70b42 0x5b4468856d118e 0x2ac446680711a12)))) (q (q (q (w 0x197c403884f11ae 0x29c445c40a391c6 0x34240b68b65080e 0x235c55888cd00e2) (w 0x10041f88c528feb 0x22e646b8d0902da 0x6442988abd1055 0x113c03f857d0b76)) (q (w 0x12d42ac48c7880e 0x71c04c800b178a 0x2fbc22788c70a72 0xe942be84070b76) (w 0x5b43fa8aeb1172 0x2ac446680711a12 0x1fd6051865f11ae 0x2bac46d8cdd1169))) (q (q (w 0x1fd42db857d0802 0x1c4684816d0146 0x28e46b8ab1119a 0x112c03f83f915d9) (w 0xf940c8882b08a2 0x16dc2dd851b0a5e 0x5b446885a10ada 0x235c55888cd1a12)) (q (w 0xe94403884f11c6 0x1c405188df046a 0x28e05188df0d9e 0x5b45b586351835) (w 0x1c405188d71a12 0x114211acab1119a 0x34240b683c511aa 0x1a8c37747f591ae)))))) (q (q (q (q (q (w 0x71c14281f504aa 0x1fd446785391902 0x170c32e8b610452 0x100453a86350b76) (w 0x28c46b8d0902da 0x238455888cd00e2 0x2bac46c88df046a 0x23340388d0902da)) (q (w 0x8d646888d71562 0x22d2142c6e90cb9 0x164446d8bf7077e 0x5b411a85b714ea) (w 0x235c55888cd1a12 0x28c36480710146 0x1b02038c0a30d96 0x14b453a40a38d32))) (q (q (w 0x2e7a11ac5bd0b76 0x10b432e440181e6 0x3dc57d47f58762 0x20ae1468aa4900f) (w 0x2daa427c6030bd9 0x15fc5a048b588c6 0xe5c26a8d069173 0x134435248c78d82)) (q (w 0x235616586be91a3 0x1ea46bc5771995 0x5342a248db884a 0xb406581da91c3) (w 0x2a960cb887291c7 0x23aa558c3c709e5 0x343a55ac8f90c92 0x15dc54e4abd8ac2)))) (q (q (q (w 0xc3447f4ad386d6 0x158452c8cfc95db 0x2bee1b5890094b3 0x2cee22984670819) (w 0x28325e1c3630dc1 0x2da41e384f3098e 0x2fe63a78cfc96d3 0x306e288830d1999)) (q (w 0x30ee0a781530dfd 0xe3415bc2b70dbd 0x2c9467e4c6d86ca 0x55437e4c7586b2) (w 0x163c1d8415182a2 0x31f62db8c798b26 0x225a640c56318ed 0x322e47a800f001a))) (q (q (w 0x164457dcafb10a1 0x19ec3314c8d8b26 0x326632488f89923 0x328601482610ca9) (w 0xe9c47a85f5141a 0x326447583e507e2 0x191c47c4c9991ee 0x17d264ccc99195f)) (q (w 0x23e432388f71942 0x23e432488eb08a2 0x114465085f69967 0x191c47b864911d6) (w 0x2fda65ac5c311f2 0x31d265dc3ab0d9e 0x684638830b18e6 0x240447281571732))))) (q (q (q (q (w 0x239c15686c90da2 0x23bc13582751916 0x32ec1d884070846 0x181c47f8cb50cbe) (w 0x20240578cb30c06 0x25c0498873112e 0x112c228806100fe 0x326427b88f311ea)) (q (w 0x23dc32088fb118a 0x23e432488eb0c8e 0x19ec2b08d1098e7 0x32d62b18bc69967) (w 0x21ca65dc0091915 0x2ea44784cbd833e 0x55c3f34cbf905a 0x330e1ac87628fcf))) (q (q (w 0x1b242e1865b0bd9 0x190447d864711ee 0x1ab2665cc7311f2 0x17e430188ff0cf6) (w 0x23ec47e85c30bda 0x23e432388f70c82 0x30d403f8b42999b 0x333436888e5143e)) (q (w 0x335647c864911d6 0x335266fc6250689 0x27a466589010ac2 0x1cac3d787a10f66) (w 0x68c22a85ad0f72 0x11bc47884731012 0x23ac639864111f6 0x21cc27b88f90c92)))) (q (q (q (w 0x333436589009997 0x16b43d989e90d9e 0x11cc40488730346 0x115423788f109ee) (w 0x19244758ccb11de 0x31cc47c864111f6 0x332e04a845298e7 0x9d42bb8c7711cd)) (q (w 0x1b2c42888e51202 0x131c2ac816102ce 0x11bc23288f10762 0x113c4e78c9909ee) (w 0x23e263bc8f5012a 0x31dc666c8fb0c82 0x335626384b298ef 0x1b444808a5911c9))) (q (q (w 0x234c1a888fd0dde 0x1ebc3b78a87071e 0x239c0dc85ad0f72 0x11541d982750cb2) (w 0x20b429588fe99cf 0x2dc68081a30522 0x1e843f984dd10e6 0x1ec43958707150e)) (q (w 0x169c61b87b90f5e 0x240436a85610cbe 0xecc27b889511d2 0x239447c88ef18e6) (w 0x33b60d188728523 0x13dc1e28ce711d9 0x23c44e788ef18e6 0x1344239880908de)))))))) (q (q (q (q (q (q (q (w 0x23d464c84650762 0x2f04109826499cf 0x33e665788f699e7 0x2542278ccd19ce) (w 0xd5c4ee4c7798ee 0x23f442888d3154a 0x1b34364818511ca 0x239c32e8c530dd6)) (q (w 0x23b413282750bd2 0x191c47d88f7078a 0x23e426784d30c82 0x19c02d88ef0762) (w 0x1114205840900ca 0x13dc47a809518ee 0x231463983b31932 0x169e2b085a693bb))) (q (q (w 0x23fc4168c6711cd 0x234c2488aaa98cf 0x23b466d882c98ef 0x13dc47a8b651752) (w 0x20b266dcc730766 0x52407a8851037e 0x339e0c8818b031a 0xd0c680c61b0db9)) (q (w 0x214447f83630cf6 0x20b40a1815d0a62 0x138424580f50ab2 0x1d743f98a8109ba) (w 0x16ec67387230e4a 0xf1447683b309ee 0x191c47b83c9112e 0x1b3c47e89dd18e6)))) (q (q (q (w 0x1b4c47286cb1202 0x11bc227807f10e6 0x339e47c864111f6 0x2c7a5aac4cf16a9) (w 0x101c683cc530bd2 0x1b4c5aa8ce70892 0x326447a846f0d96 0x23ec46289dd18e6)) (q (w 0x23e432388f70c82 0x23143658d0696ab 0x191c47b864111f6 0x111422489dd11f2) (w 0x339e369840718e6 0x113c683cca10bdd 0xec429a84650c06 0x190447d8c9911ea))) (q (q (w 0x1b3c2e18b55078a 0x23e432388f719ce 0x1fcc3b14d0998e6 0x16a467587b111fe) (w 0x6642bb8363105a 0x57443988510fda 0xeac26385590286 0x23f448088e51a12)) (q (w 0x339c36786cb0da6 0x23b41d984f711ea 0x23dc1e48897078a 0x277463988f90c8e) (w 0x14d23f6cb5511e2 0x133c4e78583172e 0x326447a8b550fda 0x23dc1e2864111f6))))) (q (q (q (q (w 0x160e63988f90c8e 0x239c4ea8c8d1629 0x9d40a581950316 0x278c428807f1012) (w 0x313429a8593089e 0xec4216842110e6 0x326447a84cf139e 0xf1432088fb118a)) (q (w 0x31cc47c864711ee 0x19da29ac58311de 0x23f42458679053a 0x27a446984dd0d5a) (w 0x1fb63b3876b150e 0xd5c48086cd11c9 0x322c3f6838f06d6 0x17e430385e504d6))) (q (q (w 0x1c223f6c3b30cba 0x240403f836b0ada 0x189c2118635089e 0x239c428814b0fda) (w 0x6440e481bf10e6 0xeac654853919ae 0x231464c84f711ea 0xf14476864111f6)) (q (w 0x191c47b83c9112e 0x23bc4ee8c7311f2 0x1c2647f85350b06 0x1e6c416876f1755) (w 0x21cc47a8cdb1752 0x158436489008fdb 0x295446985a911fa 0xe3c3b3876d150e)))) (q (q (q (w 0xecc27b87ed11e2 0x191c47b83c511da 0x160c4778c7311f2 0x3236366824296ab) (w 0x1b2422785c31a0d 0x103413586571606 0x23ec32388f70b06 0x277447c88c50c82)) (q (w 0x32cc14e88fc99b7 0xbd44808c8b059e 0x31c4377860704d6 0x23c41a88cdb0cba) (w 0x225c27b87ed16aa 0x14d42c188ef0792 0x32641d884d109a6 0x23dc13a88e711ea))) (q (q (w 0x231432088fb0c8e 0x181e63989dd11f2 0x181c0ce81a5197d 0x1c24439827511ce) (w 0x190447d88c511ea 0xa42303c8ff11f2 0x2a1c46988fd0da2 0x13dc48085a70f5e)) (q (w 0x23dc1e288ed0766 0x11542c188ef0c8e 0x202423788f118e6 0x23ec23283b108e6) (w 0x23d464c88f90c82 0x6e413a88e68523 0x234c54387af0b5a 0x202414886c911fa)))))) (q (q (q (q (q (w 0x1154237847311e2 0x23ec46283b309ee 0x23dc1e288ed0c82 0x23bc63988f90c8e) (w 0x18d466d42918b06 0x181c32388f7189a 0x23e432088fb0522 0x21440ad81848b4f)) (q (w 0xd441b580db11ca 0x15843a085371a32 0x225c1e28c990b46 0x14d42c188ef13ba) (w 0x31cc1e482711916 0x10c41d5890104d6 0x169c62988730342 0x239c13b8809189a))) (q (q (w 0x191c47b860304ea 0x23ec46282910c0e 0x2aea29ac8f90c82 0x20b403f858381ea) (w 0x14d44788531089e 0x314c21188730342 0x9dc47388090b4e 0x181c3018c4d04ea)) (q (w 0x23dc1e288ed0522 0x190432388c511f6 0x31cc1d984f711f2 0x131c6304291956a) (w 0x169e53085428a6b 0x2aa426e46078b52 0x23d465d47098a92 0x277623885ba8fdb)))) (q (q (q (w 0xe5a530c1a510e5 0x231255dc3790642 0x56c0c04b5584e6 0xdf41bc87ec98c3) (w 0x318606f8c6098e7 0x322e0c180c1030d 0x1ea64cc2230425 0x96e0bf818104b6)) (q (w 0x32ce19083270fd9 0xec265dc14b0315 0x6bc4254cbf877e 0x273c02e8558835f) (w 0x336e205844b08a6 0x2dc65b88d0b16ed 0xb72673c2c10551 0x19e417a866315fa))) (q (q (w 0x13ca683c6bd0d8a 0x17da684c4ed11c6 0x7f458e4d0b8b86 0x2c762f685f70bf2) (w 0x77a53dca7b0721 0x2bd42284d0d8192 0x282e505845095eb 0x1562687c20b05e1)) (q (w 0x76c1324d11884e 0x19c6794d1383ba 0x3476228844f078a 0x84253dc2fd14f5) (w 0x8462f685f70446 0xe3a694c5fd1615 0x17da695c357035a 0xf141084d2d878a))))) (q (q (q (q (w 0x34be14686668423 0x1222698cae5134d 0xa3416c4d33884e 0x174c691899685b3) (w 0x282c5de4d358ba2 0x2832505c3c516a6 0x113a272c4c709ca 0x17245854d378812)) (q (w 0xf142fa4b0b873e 0xfc41f384f29a73 0xa401585f69a77 0x34fe1448b1a9a7b) (w 0x35061d28a371469 0x1fda244c41d0911 0xf9c22847f788aa 0x17ba6a1c46b18a6))) (q (q (w 0x163c0b64d458c06 0x16ea6a4c5bd1a8f 0xefc53a4d4b97ea 0x353e210840c9a9b) (w 0xf426a8c3e707a1 0x183432e4d5387ca 0x355e08084de9aab 0x20326acc36b10bd)) (q (w 0x356e49388770346 0x219a5e6cbcd191d 0x323e48b88890292 0x24ca6aec101173d) (w 0x1e126afc81f04e6 0x35864d1800d0012 0x358e13682670011 0x359613682671179)))) (q (q (q (w 0x226a6b3c883001d 0x35a6488800d0012 0x220c00680090ec9 0x3c6b44d679ace) (w 0xd3c36882a89ad3 0x35b611e81dc9ad7 0x153e2a784c9096d 0x246b7c00f113d)) (q (w 0x35c64958239047a 0x24ac004800d1add 0x31ee33d8c7a9adf 0xcc233ec67d0d61) (w 0xb8610f82bb05c2 0x17da6b9cccf0799 0x13242594d758766 0xee01d81389aef))) (q (q (w 0x35e62b0856310d9 0x315a6bdc20904c9 0x14444124c5787fe 0x158c4294d7d90d6) (w 0x10ac0c34d7f921a 0x19f26c0c5930b76 0x8241794d838cf6 0x361e2b08bc69b0b)) (q (w 0x1af26c4c4a30761 0x15dc4c24d8b8bd2 0x256a6bccd7910ba 0x2dfc2d04b3f967e) (w 0x3246b54d8d8b72 0x1e5c3e04d8f869e 0x36461b683968f2f 0x1ea6c9c34d04c9))))))) (q (q (q (q (q (q (w 0xe9c2d04d95885e 0x35e45774d97874a 0x13c45f6811295df 0x1b442e185ee9b33) (w 0x11dc23e83b09b37 0x9c41358d669b3b 0x1c410588849b3f 0xfc46174da18c8e)) (q (w 0x30c26d1c6bf0d82 0x368c35284d1074e 0x36961d584849863 0x4e26d3c25d05d5) (w 0x11ec66e4da9807a 0x367c4384cdd874e 0x36b623d85b69b57 0x36be30782250d89))) (q (q (w 0x36c64428647110d 0x36bc6b386991856 0x36d63018db09b67 0x36cc44189cf0509) (w 0xb0c35f42859b6a 0x2f326dbc6990dde 0xbd424880f7051a 0x1afc445887f10e6)) (q (w 0x21d436486cb19fe 0x21f441388810d32 0x18d46728ceb16d6 0x36d41428dab1b6e) (w 0xa1644186cd1b66 0xec25e6c3ff0a8d 0x13546c6447f88fe 0x1c1e74db38b72)))) (q (q (q (w 0x18526dac4b7195a 0x36e635d822d07e2 0x17ba6ddc56110fd 0x141c5634dbd8c16) (w 0x36fe032816e958f 0x37062388093089d 0x300c1e8842117ed 0x371618c82ea9b87)) (q (w 0x20b26e3c49118c9 0x34226e4c8ff0a0e 0x18526e5c0050062 0x141c41d4dcd87da) (w 0x14044c84dcf89fe 0x20da6e7cdcf108e 0x9926e8c9630a22 0x196c3084dd385ce))) (q (q (w 0x37444b84dd587da 0xb041754dd19b9e 0x13b41f38c009baf 0x262c28088409bb3) (w 0x2114280898e9bb7 0xbac06482aa9bbb 0xfbc0214ddf85e2 0x347604a8d1c9bc3)) (q (w 0x378e1d28ba914b5 0xa06140827b1acd 0x12443e08c330cd1 0x35446ea84509bcb) (w 0x350e1d28d429bcf 0x37a61d2840d13a1 0x1b126f5c1931a3d 0x1e1a6f6c4ed07ce))))) (q (q (q (q (w 0xdc41cb4def8e86 0x6e44404df18656 0x5b2511ca231006 0x16f26f9c5bb0a2a) (w 0x19e41674df596ca 0xd0436f80d50512 0x1c743ae87f302e6 0x6c453340d586c6)) (q (w 0xeac29b4a6786ae 0x9643de4537874a 0x14d627385348f7b 0x236a2a7c0cf0a9d) (w 0x175431f48db80b6 0x30be2e98c2e8c7f 0x32ca692c0931a49 0x288c6ad4317862e))) (q (q (w 0x2aee0de8aba9447 0x3182659c1bd1be1 0x3c45e4c6186e6 0x35562358d54917b) (w 0x33c26adc1111b09 0x64c63f4cf18752 0x23661f588d898ff 0x37b2585c1d91615)) (q (w 0xeac3f74d858a42 0x328e1ce8ca28fdf 0x2a8a655c3af1955 0x1468e4aa38b9e) (w 0x368e5728da29a3b 0x2ce2569c1b115a5 0x1404f4b39874a 0x1c08c409d813a)))) (q (q (q (w 0x148468a409f822e 0x4660db8c1a822f 0x18f260dcbc11bcd 0x1c340444de784a6) (w 0x24446b440898dee 0x35a61048ce28e1b 0x2846469867b1421 0x326601885e91931)) (q (w 0x13ca6f6c6cf10fd 0x9c1784df1879e 0x37e61058da29bef 0xa8c6b7823b03d5) (w 0x37a41e84dfb8532 0x37fe6fc82f09bfb 0x113c1d983f90e11 0x17bc66786149c03))) (q (q (w 0x17e41d98ac29c07 0x132424385b69c0b 0x222a703c3a70756 0x2bbc63b4ded9bda) (w 0x25c04a876498ef 0x382e14b82ea9c13 0x344a706c3630ec5 0x358c0068e0f801e)) (q (w 0x1eda708c26704da 0x269c004800d001e 0x35ce6b985f69c27 0x25ca70ac5c31c05) (w 0x314a70bc96f0cf6 0x21ba218c65d0862 0x132c278486f88aa 0x386e06381689c33)))))) (q (q (q (w 0x38765c68a5f0dbd 0x2d9270fc10d05d9 0xbc08a4e218b26 0x3400781e09c47) (w 0x380a712c5d10012 0xa5445e4e278416 0x38ae00781da9c53 0x26fa716c4cb0d49)) (q (w 0x260a717c9c30cf6 0x23fa718c86b0ada 0xfb42614e338cf6 0x16d460e44c38c22) (w 0x14ee04b853a9c6b 0x51e0a381450dfd 0x38de1b98295069d 0x45271cc15b069d))) (q (q (w 0x1743b24e3b89d2 0xbca71ec027018e 0xf945ac4e3f8696 0x220227ac4f109ea) (w 0x141c3e04b598b6e 0xa60148df69c83 0x452619cc330ccd 0x1a926fbc51d0a62)) (q (w 0x38da721c2a1052a 0x31c1764e4582be 0x209a723c29f069e 0x8a47014e49821a) (w 0x393608782ec9c97 0x38a2727c20b05d5 0x394617682f1040e 0x293e2d48a4f0ec5))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(20,101167351849095),(29,65289410570967669760229511),(40,1282437145588709876344517400990511179273355296),(56,174),(68,193138594659002634868287946758),(78,113261375783055),(79,117659959230615),(81,1139547609419415733),(90,1026942225236975816),(95,534854176828936409132123234440),(106,69289822828910869351608530264234631194),(139,9187568539678377894089),(140,4464548965583463874585),(163,123615100178952994481725446),(168,122407096840658888262115334),(177,707150362641645626),(181,119859250954395),(182,1026944424327389391),(215,702614870398582801),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,194620672491619),(256,1324114368224616454),(263,1040455772629557383),(264,69823804979453883109982342),(265,1035927981128999046),(266,1035927981531652230),(269,14757656497436332810258),(272,900811744359817350),(282,9335174022963675136160),(283,1342130966025822218),(287,102266259734699),(288,95669055742090),(289,102266125508746),(301,544755278406032920444406988938),(320,132504104632350),(322,1139547611097038878),(327,11289668611578937106450),(328,14564114486),(329,11289920815357093109778),(338,1666430276136091730),(339,1089973376620331187),(340,1089971177462849682),(341,1089973376486105234),(347,14020088496554242416693),(348,517249969341432039186687935647780430217282),(358,1121523315305160857),(364,11437499272096421175334),(368,1116998273120755879),(395,869296444452053046),(409,1116998273120780440),(410,74960522106096258303393944),(411,3449203),(457,8523422688884410474671),(464,1135039612819472587),(465,14794739153262386675778),(476,103367400792108542938767439),(477,12027736546106405347334),(496,127243279833567804797796360),(505,134704738697353),(509,2028466290842674116885172300431366),(512,16926990841650492131713038),(514,12175328513094859710474),(526,127007620407462),(536,1135039612819472525),(566,1026937277300465809),(573,1085492869623087313),(575,8892357580805304320145),(580,72544072581561033482879120),(585,10588976081698453446681),(588,12470404365078758055954),(589,12470512451469814947858),(590,12470512453668838203410),(609,8855486620551492485288),(626,8412692696942356586638),(634,8412710711340798935190),(641,69521130771167260804972683),(666,119861331779735),(667,1008925627905581208),(669,1040445326933483655),(679,133055739748507),(701,188570606698528),(705,26599578080260235488075790),(707,1117027414004408500),(716,1139536064882999453),(718,1135030266232520860),(719,12987016787981636993041),(723,1589821252104241226),(737,1982691),(738,1884387),(739,136355079839911),(768,13282160193960348811304),(771,29319845736440270149992480),(776,1080992019110232232),(777,1117020816129196200),(778,1117024664621220008),(782,69293514628534381390676508779802746962),(790,4237577169922119083631047376055497164277121058),(791,75264524642109967228846280),(793,13429734148749316948012),(795,1121523315976560841),(797,138554573168812),(798,131957301805228),(799,138554371711148),(806,1819515829223211086),(810,100067236438150),(830,36574286124867380446691360),(833,66801121396443998319747208),(834,8892357587952868188320),(835,13724918087124272185396),(836,2515308503280075497729613917339700),(837,13724936103172250435636),(847,1135043461982863572),(848,1135043461982863540),(849,1117027414004367540),(850,1135041812513849524),(851,1135043461982617780),(881,8458074324795364698291946002014234),(886,136355885326525),(888,14351864145614343323654),(889,8486466158039661658246),(890,14499438098204019736582),(891,14647012050793696149510),(892,14315123789751604543522),(893,2312442300355490579888528234397714),(894,14942159955973048975366),(895,15089733908562725388294),(896,15089887040847405711394),(897,3449143),(898,3514655),(899,3547451),(900,27506309415048039130251290),(902,837768498281513018),(905,3186967),(906,3449113),(907,3547417),(909,1292586425544015904),(910,3416349),(911,3514653),(912,1292586425543950368),(916,1121530462063755417),(917,3547423),(918,262473513392650549699564290058),(919,11548112178695171801122),(920,14499591248083033849922),(921,963869287847886934),(922,3187043),(923,932341341542989963),(924,3186983),(927,3350823),(928,5050916748228279694518374927663136),(929,3350827),(930,10551929453568162258958),(932,11326598117525976858630),(933,3383607),(935,1445724207111176252),(937,3547447),(938,8855450584058294812829),(940,3350841),(941,3383611),(942,3416379),(945,14020088512500852293692),(946,80273610948638),(951,3547457),(952,3187015),(953,2028448957264014187361744988487686),(954,14647165200672710262850),(955,3285347),(956,3318105),(957,14942313105852063088706),(958,15052993570294320398402),(959,1035908187906162790),(962,1089951383434608754),(964,3481935),(966,3187027),(967,1067478470241165512),(969,118761685434451),(971,284755528881373903497283764246),(972,3514711),(975,1080944184179867760),(976,3383643),(977,2842911),(979,3514715),(981,12876277769596593307714),(982,702641815480746012),(986,37782916796570231252451357),(987,1116972981198831736),(989,80273610948714),(990,1941713),(992,12618090910408166268950),(996,68010231737543660301041803),(997,64685206127272410331078795),(998,1031448022679232632),(999,3383667),(1000,3416435),(1001,3039547),(1007,26296350451642499535708185),(1010,1022601344229814078840305811543),(1011,29319808829436374502596625),(1014,819754099772031030),(1015,1013423729370775712),(1017,3416445),(1018,72846340947973834312122568),(1019,113808983597131),(1022,968388282986643591),(1026,1292566082363998234),(1027,2332704912893443004169322554933273),(1044,684627416971264024),(1045,34758831188952051053969430),(1062,623996742093014362358575358152),(1063,1121528813870399686),(1079,623996742093014362358306898001),(1096,1562782060006162458),(1097,80273879416966),(1099,819735405792378934),(1101,837749804301860922),(1103,864771402066083904),(1104,927821796849270862),(1106,14315123807345938333762),(1108,981864992377716826),(1109,1008886590141939808),(1110,7822338331537795268742),(1112,11585118278274758623261),(1114,9187505493132019638479),(1116,9335137992516986142927),(1118,1026919683100868776),(1120,819750800968704143),(1121,1135006073687965820),(1123,623997044361322215168565248160),(1128,1135041812513890484),(1129,12618090910408166268998),(1130,1121523863249158325),(1131,37783211944479808718897181),(1132,119861331747017),(1133,111611974123661),(1136,12765561280206010277917),(1137,116009685147786),(1237,16107814942),(1253,1094495120471548102),(1254,15436726385),(1255,125359158403281),(1256,113813011112078),(1257,16108011694),(1258,3383583),(1259,2629919),(1260,1445673074652561430),(1261,9150621011629736509529),(1262,1013430876330262673),(1263,9150666047626010296409),(1264,10551947470165694996502),(1265,932357836364963985),(1266,238048629948448),(1267,157784281120800),(1268,3449209),(1269,3088705),(1270,4464634540573453647904),(1271,1026940026482163865),(1272,26599578134303431016497166),(1273,1044962121035858055),(1274,36574286124865180886564896),(1275,12986944725439260139551),(1276,8486484160886587252763),(1277,2892063),(1278,3088695),(1279,1950137255880548374),(1280,1080943081916342302),(1281,114857140314784724117061689),(1282,1121502422705299616),(1283,74962256293719262832951494),(1284,972895730972352647),(1285,8523422700980246069390),(1286,8412692695292820635790),(1287,8412670174545636294795),(1288,309521584070549424160954171448),(1289,86441553801713007995387935),(1290,708131022280062442320593084447),(1291,8855139778499468304443),(1292,101167351095319),(1293,12987016787981636935697),(1294,16108011627),(1295,10551947470165694996494),(1296,86441775180659589822799886),(1297,123158188392481),(1298,7637848342013284106256),(1299,1013423728900579470),(1300,282280554095039643588122443794),(1301,11437526296992653131814),(1302,11806208973589243494429),(1303,9187564043226314367183),(1304,1441220604597854264),(1305,1135043461982617785),(1306,8043748804420351656137),(1307,118211527385238),(1308,10551974489564368805902),(1309,7121280982050149761170),(1310,2629947),(1311,1445688469694595114),(1312,309514328670813196232205615135),(1313,8154325639884241059904),(1314,1085497268139466959),(1315,1044962122311065775),(1316,68311392898444387619962934),(1317,1121523865665077401),(1318,2398346963154150539278),(1319,309521584070576447957808676896),(1320,1085491219751624864),(1321,963850593868234838),(1322,3514721),(1323,2892097),(1324,37782510941179012280967200),(1325,1085491219751575712),(1326,37783396492986988710068253),(1327,3121499),(1328,819708462857895969),(1329,2842939),(1330,2580767),(1331,3579082725450198769693),(1332,1134987379708313724),(1333,8412728729038447321295),(1334,9335079445721964486863),(1335,9335079445721628926112),(1336,1040449725382910154),(1337,9335079445721024561305),(1338,1139536065151606984),(1339,309521584070535900715876286496),(1340,2629943),(1341,2398324448454615703574),(1342,2810167),(1343,1292563883072208918),(1344,3449175),(1345,2810143),(1346,26599578080260235488083990),(1347,3383639),(1348,3088727),(1349,2547999),(1350,1292563332980850710),(1351,963870386218524806),(1352,9150548936445525671993),(1353,1040432131183337622),(1354,9150593984536427307062),(1355,2892119),(1356,9150593972441799458873),(1357,1139547611231617208),(1358,3579082729848245288992),(1359,986407080079573139),(1360,824241204979908742),(1361,297140974714950986839901093940),(1362,819690869933482013),(1363,3416411),(1364,2842967),(1365,1544785255830536218),(1366,1139547611231748312),(1367,9187528005075795230806),(1368,972895730904776839),(1369,8929264583050610270409),(1370,13825916982),(1371,626472622171585122908373622984),(1372,1121523865061171383),(1373,106115020071065),(1374,37782510941183410327478304),(1375,27808651491859996736749594),(1376,1966110),(1377,1044962120432017583),(1378,1040432130981970062),(1379,4464634531228745654297),(1380,1687582),(1381,1134992872366907451),(1382,8486340029205837258813),(1383,8929061886975671803965),(1384,864793938631483456),(1385,563003285641371677),(1386,1134992875118403645),(1387,2398328948755641057294),(1388,74962256293719262833090758),(1389,116560246309013),(1390,8265123215508995563547),(1391,972895731307430035),(1392,118211795427475),(1393,1966183),(1394,16711983288),(1395,842274297670213779),(1396,72543814295617704243101838),(1397,1966254),(1398,9150404751430072582169),(1399,1135030266030686301),(1400,1080987070167130256),(1401,1040445877024571527),(1402,8043712772873949134986),(1403,981898531508961418),(1404,37783211921949166198521888),(1405,9297978754048064987190),(1406,3039543),(1407,65289669010057027776749704),(1408,113808983597127),(1409,138554371571884),(1410,1445688469694595098),(1411,19647258443769736931311642),(1412,58337054090517623562469515),(1413,29922832695026112912244742),(1414,13872496542212319518776),(1415,1135043453391888414),(1416,3088755),(1417,977373487780929670),(1418,226503757889568),(1419,1116998267818156087),(1420,936862532081139847),(1421,13651153631026661179442),(1422,571996609764109550677930729494),(1423,837765749099577482),(1424,11585073225236054728730),(1425,1116976274834137143),(1426,1445688469694529562),(1427,8043757811619606397129),(1428,1085492868750647503),(1429,8043483046404751335483),(1430,3121467),(1431,1441218405574565920),(1432,96218408665131),(1433,96216797241383),(1434,864757652734271518),(1435,1103514963975757970),(1436,8486488679886492393677),(1437,65894168840374084862853258),(1438,503637179181652529255754080857739783372866),(1439,9298248997517256466510),(1440,1085491220020134095),(1441,113812742193227),(1442,14020088508102268911676),(1443,111832427540413526741770338),(1444,9150449786876590481433),(1445,68917073721256414755258518),(1446,8486470663288824971398),(1447,1013428127551529110),(1448,9335115471767989592245),(1449,1040449725315760270),(1450,106115087081526),(1451,7084252354570109820987),(1452,990910679236739102),(1453,8412710711340798976150),(1454,1085485721589465289),(1455,1080969475833266320),(1456,74962293209726508034818248),(1457,1103507267595632840),(1458,1026944424662982860),(1459,864795044787683484),(1460,8412683685340961161351),(1461,1121521666642092236),(1462,9150449853405299318936),(1463,1026942225236984008),(1464,5111783787408652626005325860470984),(1465,1026944424931451080),(1466,13872496542762007986201),(1467,75264635363109006095352008),(1468,136903694680233),(1469,1085491219147604166),(1470,8302007728900605739158),(1471,123709555318944),(1472,9150598488137598763160),(1473,123709823721632),(1474,977398780709625990),(1475,136905573990569),(1476,118211594494102),(1477,1089990971155439762),(1478,12765709898993713274909),(1479,29319845722898681519357974),(1480,10551929440923711389721),(1481,828762948898046099),(1482,27808651491856696322809878),(1483,76171514199764864455123152),(1484,309504657042854804172140847118),(1485,86441553801710807428620317),(1486,1121520016703504534),(1487,16926990841650492131688462),(1488,11806479192865420607517),(1489,262466865186225991416331452422),(1490,29319698144468883111936022),(1491,869298094524833945),(1492,1026944424662892697),(1493,1441218405574377497),(1494,104576031414278396255133725),(1495,9298244508218461757648),(1496,1292586425275514912),(1497,29319698112917294823981070),(1498,76171514199763214113824972),(1499,10551803340134145040406),(1500,36574286156395326617550880),(1501,5756068777307792465944),(1502,1040449725517127830),(1503,12765709902292852490266),(1504,96218677321870),(1505,14020088505352482938909),(1506,114363102093451),(1507,29319845736440270149648410),(1508,35063091961364546388115530),(1509,8523377664984039940300),(1510,12765628834750780792858),(1511,1292563883072307222),(1512,16926990841650492131721238),(1513,29319698112917294823981078),(1514,26599578080272879938953242),(1515,66499000698578623949652111),(1516,544759813907237043329574289551),(1517,1085494518957400233),(1518,12986944725439193096224),(1519,1139516820946133145),(1520,1040450275608486035),(1521,124526997282158517313830944),(1522,9335079445721024831641),(1523,9187577559523492823249),(1524,1013428677374058641),(1525,284744042757759830836367278102),(1526,118761685926023),(1527,114363102478471),(1528,1121530462130856089),(1529,932356186828890247),(1530,1026942225639629000),(1531,981899081869263046),(1532,37782916774043986845720608),(1533,1085491219147604103),(1534,1013416031648415897),(1535,1950088878576943126),(1536,8486475169637500305608),(1537,8486466158589753508040),(1538,29319845686869884500393998),(1539,109413756493959),(1540,1121523865061089449),(1541,1121520017039089872),(1542,123709823778905),(1543,1562802403186180128),(1544,1040449725315375251),(1545,10551929453568162258970),(1546,130307229155533),(1547,100616656699542),(1548,1094493471136735379),(1549,576949579437753854169768378502),(1550,8486479672687237652682),(1551,950360688727310483),(1552,1121523315976634537),(1553,1044962122311065769),(1554,1121523315976364201),(1555,8560329705974331457736),(1556,1040455772629418119),(1557,1121530463808970968),(1558,123709555343393),(1559,1080992019110232231),(1560,5111783787408652626005323712725159),(1561,1544798451580682290),(1562,12765561280205473407007),(1563,29319845722928921377816598),(1564,284753715345052483775252078606),(1565,123615100291544634567647238),(1566,1121530461929537689),(1567,11437373169657520209951),(1568,73752592536779443454320793),(1569,1697892797673570336),(1570,986402681496641678),(1571,123709354016928),(1572,1585381974309797920),(1573,1040450275608510671),(1574,1121528814205984976),(1575,10551893412126692425745),(1576,1121530462130938039),(1577,1135039612819472588),(1578,1012672734756945604285477224482),(1579,37782916841612276182507549),(1580,9187573055923462873301),(1581,9187573055923462799573),(1582,37783396492986988710043665),(1583,8560329705972183711912),(1584,8117409665079062012051),(1585,8966158070098450620623),(1586,27808651550416138681237526),(1587,6490985149463174725240367836741664),(1588,1013430876397346961),(1589,123708816728209),(1590,114859759342597481028821024),(1591,4464580488581832179744),(1592,596758433233301074223644999712),(1593,7121294492848293650486),(1594,4611978784841578840090),(1595,41875225666765077449196669880588877850),(1596,1026944424931295389),(1597,37783396492986989851140125),(1598,8412728726288929980573),(1599,10551947485558790660121),(1600,3579078226248617910301),(1601,1121515068766748853),(1602,37782879880561336984756250),(1603,1292583676697788442),(1604,100615380738099),(1605,8117414157133615882380),(1606,139099765039242),(1607,1080966175620202523),(1608,13651153631026661310546),(1609,36573216146123571549315086),(1610,2271899778577775247328590166507581),(1611,14462751814677760114728),(1612,128106460790951),(1613,10551929440373620023313),(1614,1855549571292463129),(1615,1292599617871151129),(1616,12215181455),(1617,282280555275775397087943393298),(1618,127008760471591),(1619,931039717331005828323848421448),(1620,1117015867454570701),(1621,9335174029561080512725),(1622,8929206035155875692742),(1623,12214657078),(1624,1085494518957547718),(1625,1121502422637977753),(1626,29319808829438021958082586),(1627,8523364151436311453843),(1628,132506990485703),(1629,10551947455322220896270),(1630,819708462119526425),(1631,8523422699330979070151),(1632,9187564043225576104141),(1633,114852565094406981989965883),(1634,1819510327235371014),(1635,68915893012521213693763723),(1636,1715924790516842528),(1637,932356186829086859),(1638,16107618358),(1639,127008761258150),(1640,1040450275608019079),(1641,29319845686869884500394006),(1642,981904030141407378),(1643,8892357587952868163744),(1644,1103507267192979656),(1645,68916852369334729495330955),(1646,9298244507668705976521),(1647,11585037204685372932122),(1648,1026942225773822109),(1649,8929061901822569136274),(1650,1121521666105204940),(1651,1103514961828012178),(1652,8560329705974532849870),(1653,1121521666105114777),(1654,819708462119526417),(1655,623997044361412295409798979800),(1656,9298280542513911234761),(1657,8486322025257252274310),(1658,846849518089030855946956030024),(1659,11806479192865622130720),(1660,15436529718),(1661,70428452356703584194584726),(1662,1441220604597854240),(1663,1139547610493149365),(1664,14020088509751536091179),(1665,842273746773524627),(1666,1121529912375042229),(1667,5050894460773731803735194545209366),(1668,972895730300936330),(1669,133056410730662),(1670,98416425255046),(1671,1040432681274695830),(1672,8080619775119255486618),(1673,788210208669253766),(1674,8929206035155875651785),(1675,8006855317920656318642),(1676,5050916748228279694518374927654944),(1677,1135039612752437449),(1678,7933036814229268979851),(1679,10551785325735635533849),(1680,16712016046),(1681,1044962122311327951),(1682,113809252556943),(1683,936862535503929483),(1684,164714113796514690470278985388312387207174),(1685,1441187618846122001),(1686,1040455773166624934),(1687,13651113095329265180727),(1688,15369437304),(1689,8855446083207178027152),(1690,125908511481958),(1691,936862535705018507),(1692,1044962121573064870),(1693,128107534688406),(1694,127008760782983),(1695,13651396827605965365330),(1696,981902930159935638),(1697,1135039611141693582),(1698,1121528813870399654),(1699,8412728729037776216221),(1700,68917073748281311054004381),(1701,68917073730262514229903520),(1702,76473081513331774044364999),(1703,121510666264714),(1704,1049465171377447046),(1705,1035947225669755014),(1706,1121528814205788361),(1707,12617969311018801094687),(1708,8264843975289668640829),(1709,968374537145409671),(1710,26296202859679909463449614),(1711,1089967324742025232),(1712,8929034874177625145458),(1713,1026926829993582727),(1714,8412584591307698462866),(1715,98967590600734),(1716,73146875099735434166681735),(1717,56826413423925238221193362),(1718,842269349062525062),(1719,864790096045736000),(1720,58035339234529919429312576),(1721,8523413693231168536710),(1722,127008760971335),(1723,995415378779332754),(1724,1135026963334570077),(1725,824254950485901447),(1726,9150287705671201398812),(1727,8264979100320718872634),(1728,8301958174457740894356),(1729,309521584070576447957808644128),(1730,1121514518809747640),(1731,37782510941183411468107802),(1732,8412683687543608770707),(1733,9187577554024525258919),(1734,76170628652458287555674268),(1735,56826413423925238221193367),(1736,869297544769216672),(1737,842269348727054478),(1738,995390085313699978),(1739,1135028616763613340),(1740,7969961829223346929810),(1741,127558852501670),(1742,1026944424327389329),(1743,132503232176158),(1744,100616521998366),(1745,9187577558973266985127),(1746,8265100726655300206736),(1747,828762948696924331),(1748,65289410570967669760229521),(1749,16174710814),(1750,8892357587952868196564),(1751,136905372663977),(1752,1884190),(1753,76171366553747533109395612),(1754,4908912642396202648349303235002568),(1755,9335174027362191507637),(1756,131957033476281),(1757,981853444753825822),(1758,1121523315976249510),(1759,981896331680506002),(1760,1013423729169260689),(1761,569519219266552935536223912070),(1762,1121502422369714342),(1763,34760011924705551143452694),(1764,9150404799260976144438),(1765,118761685573767),(1766,1117024664621293736),(1767,1117015863091470423),(1768,1117015867252736089),(1769,6752314571529672384654),(1770,128108541386920),(1771,1103483076057931942),(1772,8597218685024632193230),(1773,1008889886528970839),(1774,8929233021562488823895),(1775,8929061902373466046630),(1776,941344690761965702),(1777,8892357587951592669337),(1778,34760233285634986286137366),(1779,131957301805227),(1780,981898531710288010),(1781,10551785325185745502233),(1782,7651147806),(1783,2711851),(1784,69521204589668203077222534),(1785,68917073743778261719703712),(1786,8412728725739174199456),(1787,9187491977930661314694),(1788,75264635363083714307678375),(1789,4929100957977402469016370397888576),(1790,569518312424582741825109966982),(1791,75264635363083714307678358),(1792,4219253764885110406635521900691482),(1793,9150666051479267508390),(1794,1040432130981437511),(1795,72543851184605551442641040),(1796,932341339932188702),(1797,828762948898177171),(1798,114852565094406981989916701),(1799,564555066033151200969620537478),(1800,1026926829993582734),(1801,1116991675178483832),(1802,9150675063626660118694),(1803,9298249001915302977622),(1804,1103500670391722134),(1805,981870491076845706),(1806,309520072064724675183499272221),(1807,968375087236792473),(1808,8412728729038313152669),(1809,963879731866034322),(1810,124806650757288),(1811,74962256293718160435437736),(1812,8412557571359201657000),(1813,68915413320611904489603206),(1814,1135041812513841332),(1815,9298249016208954138736),(1816,9150566931049000927325),(1817,9150404784419448447030),(1818,69521536640073127620591777),(1819,6899906541816393212058),(1820,6936818042713054355603),(1821,8006783227888810475654),(1822,85222285762590),(1823,842273747109200022),(1824,103367622207080622914215958),(1825,9298262511619103187123),(1826,6899906541816393212043),(1827,6936818046012461760659),(1828,968374535332282392),(1829,9150666052579115155622),(1830,968375087236792467),(1831,1040432681274720431),(1832,69823878640316744065187990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b12729c67918a1 0x1a0a72ac6bf11a2 0x1a0e0e485b9044e 0xb6a72bc3290d7d) (w 0xc8c7124e59851a 0x389272bc6bf1cae 0x20a272dc315063a 0x2441e800d001e)) (q (w 0x243dd4e5d907a 0x397e4cd800f001a 0x3986007800903b9 0x3c00680091141) (w 0x52442e4e6392a6 0x399e0c58a1f1ccb 0x317a734c27500e1 0xcdc3924e6b8c06))) (q (q (w 0x1a3634686be9cdb 0x39be4a883ff12e9 0x16e2732c1571cc9 0xffc5ca4e7194ea) (w 0x39d6323896a9ce7 0x20da5b7cb6f17d9 0x22a25f6c10101e6 0x243d688ab0ac6)) (q (w 0x22aa73bc00d001e 0x39e6006800f0012 0x61c0c0805700f5 0x347e0ab8d1e9cf7) (w 0x39f60a681571095 0x214a73fc649129d 0x3d44844e818296 0x23b2741c82f10ea)))) (q (q (q (w 0x3a165f6882d01ea 0x3a1e0cd819f1029 0x39e2744c00d0021 0x243bf4e79930e) (w 0x3a2e4cb800d001e 0x272a6b0c00f1ac1 0xb721f5c3e307d6 0x5246f549cb8202)) (q (w 0x3a3e2688a329d1b 0x3a4617e819d0719 0x1419283150225 0x19044c64e938016) (w 0x166a74bc98b1d2b 0x3a660c0817d00ee 0x2582697c4911a5d 0x174c35e4e9b8d96))) (q (q (w 0x28c44974e9d8bae 0x1b9c6d94e9f937a 0x1d3c51846e78b72 0x36ce2c98ba88e9f) (w 0x3a8641f819d1109 0x38761b5856d1c39 0x151a5b6c1f516d9 0x35c09248919122)) (q (w 0x3a8e320896c824b 0x1f143194ea592d6 0x3aa62b7877a9d4f 0x233a1b2c36518a9) (w 0x15bc3be4c5584e6 0x14345ee4eab8ae6 0x3aa62b98ea897bb 0x30a2756c65f1bbd))))) (q (q (q (q (w 0x82c7254c29841a 0x392c2f74eaf948e 0xc0417c87009c97 0x3ace0ad8a529d63) (w 0x62275ac3f91869 0x3bc1794eb781de 0x2460488af29d73 0x7437c87390401)) (q (w 0x3aee2b085aa803b 0x238a75ec097163d 0x1f3c59e4ebf8816 0x142428685610ae6) (w 0xe3453b8af90ece 0x234205844e967b 0x3b0e0a986f09d83 0x1b02762c6030d7d))) (q (q (w 0x8146de4ec78a62 0x9c413587329b7b 0x3b2e23885bc9d93 0x11bc7658d4b1b81) (w 0x6844b1881119ba 0x352e4b38191034a 0x16f42dc858f1b39 0x3b3e6358ba91d9b)) (q (w 0x25a2768c81110b6 0x1a0424c4ed38c8e 0x30ec33286690f22 0x3e407e862302ae) (w 0x1f3c72c833f0682 0xe343b3874b0eb6 0x126a76ac28d06b2 0x151c2a487910aca)))) (q (q (q (w 0x3f402686250dfe 0x278450f834301f2 0x55c4ea875b0f42 0x25a44a68d4b162a) (w 0x1904323864912da 0x1b5c47688a31276 0x25ac32f892306b2 0x65c76889628937)) (q (w 0x259c0c881a50342 0x1b3c24d89608acb 0x159441b449b90fa 0x3b544b54565833a) (w 0x23b44b788a31276 0x352e491887d0aca 0x11942038261089d 0x253436285ef19d6))) (q (q (w 0x191c324896d155e 0x1b542e18ed30c82 0xbd436b896712d6 0x352c17e88371522) (w 0x23b449189090936 0x352e0fe82de8937 0x187e370861f0a8d 0x104425d83dd1945)) (q (w 0x2efc2a285a90b56 0x27540578aa70f5e 0x25c50f8a530e46 0x55c4b2807f012a) (w 0x316423d4ed18ac2 0x190413a896c9dab 0x126e24d8ed792d6 0x2aec13682670e65)))))) (q (q (q (q (q (w 0x3b6e320896a9db3 0x3b764a6864912d5 0x2aba75dc45f1d75 0x7f45154edf8c8e) (w 0x3b8e07e86f09dc3 0x1dca772c4631751 0x1314058801707ba 0x16ac36f841b008e)) (q (w 0x5cc0c581890b52 0x1c1452a87f102ea 0xd043b0875b0e3e 0x11e1b181490aee) (w 0x2c60ab856119a5 0x25ca0b9c2bb0e65 0x5f220dc49b0d92 0x2ea42dc44c584ae))) (q (q (w 0x39d673a89688e3f 0x3a6a773c16d0b6d 0x1d9c3ad834102ae 0x25bc1468923071e) (w 0x1a2a774c87d11da 0x1f64515868b897e 0x1bc40fe86650cd2 0x195c2f7804d0c46)) (q (w 0x25a41a280f901fa 0x55c4f08a1f12da 0x170c4b086410c8e 0x24ec37786cb12d6) (w 0x25bc14689731146 0x1d2c4ea835306a2 0x723ecc7cf0eb6 0x28ac72c85dd0432)))) (q (q (q (w 0x25944b88a910d5e 0x23b44b7828d1146 0x76491835306aa 0x25a42f78edb155d) (w 0x17862e081fd0bc2 0x54c1a2804d0315 0x2c2e07c80fd1616 0x178416c82df05f6)) (q (w 0x1f6433c8665003a 0x1d2c3ad87cf13d2 0xa343b3876b13aa 0xd4c1aa88ed12de) (w 0x195c751401d9246 0x1f6637786bf12d6 0x19942f08b0b05bd 0x27543a5875b0f9e))) (q (q (w 0x167a2f0c96f051a 0x25b4362881109ee 0x258c138822904de 0x3a8e1358ea49617) (w 0x1ebc7518b0b0e65 0x1f6433c86990bc2 0xe4417a8a9105f6 0xd444b988ed003a)) (q (w 0x76491835306aa 0x740df8a731db9 0x3ba443e897312ce 0x106c24d890912e6) (w 0x17861c78922803b 0xa341a0875b0ece 0xd5c0a488ed12de 0x74484892310b6))))) (q (q (q (q (w 0x25ba00ec41b10fa 0x23b4484828d0836 0x1c144f08e9a8fb3 0x106c4b78e590ea2) (w 0x7441b8e8505fa 0x126c4b988ed1212 0x1dca00ec87d1246 0x13c20dc4bb0822)) (q (w 0x16a42d580f901fa 0x278450f8c350a8a 0x1d8438287a714aa 0xf4c4b181570682) (w 0x162c2cc859512c2 0x228c4b389651276 0x2c12585c55b10fa 0x2c2c42d85e10292))) (q (q (w 0x106a2f0c87d11da 0x16ac07c80fd009a 0xd1461a85450b52 0x1e8452a81890316) (w 0x1d9c3b689d50eb6 0x298c61a441b82ae 0x1bc4026804f068a 0x6240c580f901fa)) (q (w 0x123c2894a6382ae 0x2a9c3d785450b52 0x25bc531872313aa 0x1be40f387791536) (w 0x2a4417f82fb0a66 0x228c4b2893b05ea 0x55c1e9811d11da 0x258c20d83911246)))) (q (q (q (w 0x16642ca896107a6 0xd5c1a9885b0b16 0x259449d85e106aa 0x248c47688a312ce) (w 0xe42247c55b10fa 0x25841e989630836 0x24ec2c585990b2a 0x156c451896712ca)) (q (w 0x2014746441b85fa 0x106c42d83570292 0x1f6400e848f106e 0x126c4b988ed1212) (w 0x21f42b2887d1246 0x149c2dc401d9246 0x14a46ce441b99ae 0x2c82247c5b90b76))) (q (q (w 0x113a24dc7670eb6 0x2ff22c5c9d11a66 0x1ef437745e18642 0x723ecc5bb0ef3) (w 0x1154626401d9dae 0x13dc36e89f70c4e 0x2abc76286c50cf2 0x3b0a402c96912da)) (q (w 0x3e477148a3829e 0x5b45b585bc93ef 0x2daa531c58f0b26 0x2c162dd85bd0b26) (w 0x233a585c73503f5 0x69443e401d803a 0x3a6e34b8b289a67 0x7ec332868b0cd1))))))) (q (q (q (q (q (q (w 0x1be438087350fba 0x1f762408c688d17 0x2772634ce8510f9 0xcac7634ea38396) (w 0x55c30f8c749d87 0x1b3c4b589610ac2 0x1da43f987670f42 0x24241ac81a5071a)) (q (w 0x8c463a4ed792c6 0x25cc76b887c98eb 0x185c2ed81fa9daf 0x3aa436e86af0f7e) (w 0x1dac28687f313d2 0x2be453b8b3d0ed2 0x25bc43e81a5071a 0x2594484896306b2))) (q (q (w 0x25cc76b8e171276 0x31d456247bf92e2 0x25344b481571da2 0x1b3c324864712c2) (w 0x69432f890912d6 0x233c43e8963003a 0x196c3e5496592e6 0x291c6678e031ae6)) (q (w 0x4240f88d0d0b86 0x82c6878ddf05d6 0x2594467801d1cea 0x1efc17a830d106e) (w 0x187c1a147bf92e2 0x2cf61ff8c3492cb 0x31d618a831d0e65 0x144e398879d0a25)))) (q (q (q (w 0x201223cc47908fd 0x1db43f98a550c8e 0x9ac1c78c750ed2 0x24244b9835912c6) (w 0x25ac327801d0f7e 0x278223fc87d119e 0x11fc752479d81de 0xb04618447f9246)) (q (w 0x34cc23f47bf9b46 0x2c7a23fc9631246 0x1acc00587eb13fe 0xbcc6e880ef022a) (w 0x9ac39982bb0626 0x291c2fb85f90792 0x191c4a689690416 0x25ac2e182250c92))) (q (q (w 0x25c400e82f50d92 0x28641a0480590fa 0x1d9c4ea875b13c2 0x34324ffc157071e) (w 0x17dc32d83c90f96 0xa642e18ccf148e 0xbac13582710e66 0x25344b4820b1a1e)) (q (w 0x20144b586490c8e 0x201623f896d003a 0x25b47648edf19fd 0x11fc402896b003a) (w 0x20160828a5288ff 0x11fe4678edb08fd 0x4f250cc22d1845 0x34cc23f4c2381de))))) (q (q (q (q (w 0xbaa23fc92312c6 0x3ae24b1c2bd0586 0x294c7648a4d052e 0x2c7c03f809710fa) (w 0x253466e846f0f96 0x259c320864912da 0x24244b9835908fe 0x25ac00e820b1246)) (q (w 0x233c4b5864712d2 0x894127817298eb 0x82c6878ac505e6 0x278403f80ef1da6) (w 0x7448489d5143e 0xb04377417392d6 0xbac6ef8eaf0cae 0xe3c1c8835105ea))) (q (q (w 0x333c53a8a470416 0x1b2476985c30416 0x259c4b581730ece 0x258463a847f003a) (w 0x31d4365887d1246 0x2abc5234173919e 0x170c320864712d2 0x31d4364801d12d6)) (q (w 0x377a0b9c8cf02e6 0x2dac2dc447f8406 0x123e0e3848e955f 0x5cc2b2c56510f9) (w 0x2b8c4d641739246 0x19244ad4c75943a 0xbfc428495b9372 0xa4e3a482929a67)))) (q (q (q (w 0x1d264e485611305 0x1f841c686d90d61 0xdcc1bb87ec9b47 0x199e24886669d4b) (w 0x56637b871902b1 0x138a37bc6471375 0xa4a38cc399073a 0xe42149c1d70172)) (q (w 0x2f3c6094eaf85f6 0x2545e04bcf8202 0x3b462b086de9d73 0x1d12769c36b10b1) (w 0x115c5d24ed78e36 0x9921dac3b509fa 0x19044bf4457812e 0x192432089589dbb))) (q (q (w 0x3b8e1fa80429dbf 0x254c613864b132d 0x3ba62e883a90ba6 0xb3a5c7c14b171d) (w 0x182c2fa412f825e 0x3bb62b087969dd7 0x2bb65918aed1059 0x2c8e5918b491061)) (q (w 0x136c74280f7104d 0x3bbe32488409693 0x347304ef1906a 0x3bce19286c09cc3) (w 0x158c38d4ef58d32 0xecc469471b9736 0x2e3e2b18b8e9def 0x20226b0c9a31ac1)))))) (q (q (q (q (q (w 0xbaa77cc82105fe 0x1bdc4d94efb83b6 0x36ee6dd888e9dfb 0x3bfe433836b1385) (w 0x3c06433814b12fd 0x15c62ba85710ef9 0xa422bac72b1975 0x216276bc4f71dae)) (q (w 0x377a781c94f029a 0x172c3564f05840e 0x180c3624f078b9e 0x258408088ee9e13) (w 0x1b7c20c8c949e17 0x2ffc3cd4c958db6 0x3c362b08a6897ff 0x3aaa759c15f1d65))) (q (q (w 0x3c744436586ca 0x1dc0bf4e898012 0x3c4634b86c09e1f 0x387a77dc1df1df5) (w 0x22aa789c3130532 0x1b0278ac15f02b6 0x4143b24e439c86 0xc9434886c09e2f)) (q (w 0x3c6e19280089e33 0x3c761bb83731acd 0x3c7e4ab862912b1 0x21aa790c3730e65) (w 0xbfc4ae4d339a66 0xbfc7094f2391d6 0x3c3d64f258fda 0x1e7a793c00d0012)))) (q (q (q (w 0x3ca60068009001e 0x3cae14684910cd1 0x3cb64de856112f9 0x1afa397c72f061d) (w 0x12343b94f2f8d22 0x3cce0cc88549e63 0x152279ac6351899 0x227a79bc1550806)) (q (w 0x93c7304f3982be 0x255c1dc89ac9e77 0x3cfe2ba87a89e7b 0x20027a0ce69136d) (w 0x223a7a1c1990346 0x200a7a2c91d143e 0x2eda0d7cf43035e 0x65442f4f438332))) (q (q (w 0x3d263f88b449e8f 0x20c238dc1990e35 0x209a7a5c1a5033e 0x20927a6c1a5036e) (w 0x212a7a7c19f0332 0x6ae7a788270356 0x2572794c99f1e51 0x28a7a7c8350a22)) (q (w 0x205c7444f51862a 0x212428889c89d13 0x212428089729ea7 0x9e41418f289eab) (w 0x68c0da88268507 0x200c0cf87fe9eaf 0x140441f4f579eae 0x3d6e4b18dde9eb3))))) (q (q (q (q (w 0x5f40c184d701d5 0x3d7669888bc81d7 0x3d7e3e08a8313c1 0x31427a2cf451309) (w 0x345e33686751a2e 0x179e35f85e70ced 0x3d8627686b50bd9 0x3d8427485e91571)) (q (w 0xbb46e285e70cd6 0x13a42fb45e79a2e 0x314435f8cfb05ce 0x345c2f386730cde) (w 0x19ae56c84f28bcf 0x14f267dc4270b35 0xdf4663453d8756 0x345e0b08558998f))) (q (q (w 0x19ae1e28d350cd5 0x312c5598ebf14e1 0x348c56c8a071b9a 0x380c2ec83c51a6a) (w 0x19ae2ec866a9d7f 0x17b2782c1f11e09 0xf142794f618ba6 0x340048e2a9ec7)) (q (w 0x3d961e28a0c9c57 0x1a8a6bfcd7f1215 0x2e122c3c5871c32 0x242a351c02f09d2) (w 0x2e4a70cc8530296 0x19d42784b93820a 0x2b6a7b3c10d1c3e 0x387c278813b099a)))) (q (q (q (w 0x30c46ef4adb821a 0x278442e4c3195ca 0x8a42f74f69976e 0x3c9a103c2071ed7) (w 0x102c77d4f2790c2 0x210c280896c9edb 0x3dc65a2897e9edf 0x2d226edcddb12d5)) (q (w 0x9fc1414b4985a2 0xa0e1d48cdc84ff 0x381a341c3270d05 0x6ec7674cdd898e) (w 0x179e18c85e69c0f 0x1efa023c199008d 0xea46f147bf95ca 0x1d3e1ac874e9bc7))) (q (q (w 0x36925c7c199171d 0x234c49d4da5874e 0x3982767c399128e 0x53465a4f7384a6) (w 0x3dd62a784f4996b 0x187655387d10c39 0x14e27bbc0f5176d 0x21b2623c5bd188e)) (q (w 0x131c2ac4f79829a 0x20e27bec5b91ef7 0x3dfe43f88130336 0x209a7c0c19b1001) (w 0x64c4364bbb9776 0x64c4334f83911e 0xdb47094f859112 0xdb46b04f8786de)))))))) (q (q (q (q (q (q (q (w 0x2ea42de4f8986de 0x2eec0c98f809f17 0x16e42948cd69f03 0x16f45938c468a53) (w 0x1c6449d4b279702 0x25ac28388409f1b 0x218c0a6897a9f1f 0x3e4e2bf85ba9f23)) (q (w 0x26ca7cac26d00e1 0x77a7cbc9c10c86 0x19044dd4f99853e 0x26227cec9c11f37) (w 0x31d27cfc98d0c86 0x1c47ca85c31c4e 0x242427f890c9f43 0x26bc32589589213))) (q (q (w 0xc10d4fa3939a 0x86e71380708007 0x210c4448f7710cd 0x3e9632389b29eef) (w 0x26d27d0ce691f41 0x221a4dac9bd0c8e 0x191c4d84da19b42 0x191c72f49b19372)) (q (w 0xe4c18883969f4f 0x9b471385d11c4a 0x3d1c440431184ce 0x31d21c9c1af102a) (w 0x37840a043118622 0x19cc1754de18b7a 0x31d47138f478416 0x3e84038839504da)))) (q (q (q (w 0x25b47bb89169f43 0x264c27f89729eef 0x3eae22f881a9f53 0x210a7d6c5610b51) (w 0x3e841884f859f0a 0x191c489431180e2 0x191c4324fa1922a 0x191c4be4faf90c6)) (q (w 0x39a41884fb192f6 0x3e0e7c188488623 0x217a7d9c19310bd 0x7c423f4d7d9afa) (w 0x19ac1118ebe88ff 0xd02111cd231a5a 0x3afe1b1866b8292 0x11dc6ce8b6516f9))) (q (q (w 0x270c322895e88ef 0x38362b68e0c96fb 0x25527dac3791c49 0x26b27dbc6470c92) (w 0x3ede7db89570c96 0x200a65bc4af196d 0x3e045dd884b034e 0x384c27f8e78834f)) (q (w 0x13fc4c64bbb8e66 0x246a7c0c9c112da 0x399443f49099212 0x39a463a4fb99cfa) (w 0x3ef614f8e4c9f77 0x39822cfc1a30b3d 0x27ec50f4fbf8472 0xa8c7264ebb9d76))))) (q (q (q (q (w 0x2a7e0878a9e9f83 0x3d2e7a58f4d10ed 0x3f0e49686431261 0x2a827e2c1a51111) (w 0x33247684fc7821a 0x3446714cc98ac2 0x191c4db4fc985e6 0x56c79c4fcb935e)) (q (w 0x3ce643b819910aa 0x4da402c10d1009 0x5ca7e6c0d90376 0x3f3e27b84ff09e2) (w 0x20a2799cf3310ed 0x20a2402c0c7100a 0x6ec0be4fc79f8e 0x11443d78c489fa3))) (q (q (w 0x1c242a483b30f42 0x312637983f90e13 0x31ba7e9c9e50f71 0x194e7e985ad0ca6) (w 0x7a40f6811d0671 0x212a7eacfc71df6 0x6c679981b1034a 0x21ea799c1a50ec9)) (q (w 0x22127ebc921034a 0x227a7ecc92d034a 0x2c4c09b4fdb9e66 0x56c7994b138276) (w 0x34a2799c1b11e72 0x151c3598017009e 0x1e844f48a2113c2 0x1ecc1aa83530e56)))) (q (q (q (w 0x16a408c87b90f5e 0x1faa694c30d02ae 0x1c5c0924f3993ca 0x16b44fa87b90cfe) (w 0x1bfc040803708c2 0x1df43c5870b0e22 0x17ec3ba87310746 0x278400b8c6f0bfa)) (q (w 0x15742af830d1442 0x306468a40379a52 0x49657089ef0762 0xec43d0840917c5) (w 0x122c25083bd0a8a 0xce2230c4f109e6 0x34c10182c50262 0x12bc7e08c1905e6))) (q (q (w 0x3a3a2fdc10f0546 0x22322fec6770d92 0x131c6f8467f834a 0x24ba385c4b7074e) (w 0x19a2388c92d0c8e 0x1df437f81d703b2 0x234c07f80fb076e 0x271a0ebc4910f82)) (q (w 0x191c4aa41d98d9a 0xfe421e8ccb12ae 0x1e8446985430766 0x12442d487af150e) (w 0x158436689b4876f 0x26c473a84ff076e 0x1dd67d886d100e2 0x9ac03ec46500f9)))))) (q (q (q (q (q (w 0xfe4227806904ee 0x1e845a68547012a 0x2f1c3d780ef0916 0x158c11e85a9171e) (w 0x29744de478b8296 0x4e2510c6470d9a 0x9dc02184cd039e 0x13c475c8d15096e)) (q (w 0x276c324810d12aa 0x13dc3888a21135a 0x8f44d88faf0f16 0x31d42d1831100e2) (w 0x1dd63ba8db10016 0x323c5c0671a4d 0x266c4ab8eb904d6 0x288611e86470c96))) (q (q (w 0x255475c826b1d15 0x391451089ad0c92 0x1dd463a8071047a 0x26b23bacfb10da2) (w 0x187446986630bbe 0x1ebc3d88a870f9e 0x158433d84910b52 0x288673a89b51362)) (q (w 0x28845c7c4ff1ce9 0x1dfc32387ba9443 0x2f8e3668a208eff 0x26d44d885611b05) (w 0x34564a18c9498df 0x19ec30e85ab1332 0x29544da89b10ac2 0xe443b4876d0fe6)))) (q (q (q (w 0x1434278848b0e22 0x193c63784f70a12 0x1b347de82f5021e 0x31d41888be31faa) (w 0x18767d886d10eea 0x75e1dc81d710f5 0x36c2385c70b1699 0x1f043cd872b13c2)) (q (w 0x2e8c384477589fe 0x3fc07d8157012a 0x192c459888712ae 0x3122022c0450c8e) (w 0x19240ab8955012a 0x1dd402289ad110a 0x26c41db84910abe 0x1160b984ff1f42))) (q (q (w 0x2782185c30b0721 0x221c42083b7993e 0x22141db883e8e13 0x3bc08687090c8e) (w 0x165c0c243b78e22 0x3ebc4da838101d2 0xec46408abd001a 0x113c02d840904d6)) (q (w 0x3cb46614597812a 0x27bc4204709937a 0x122c24b84f11a52 0x26644598157178e) (w 0x1de224bc9431336 0x156c2b18faf0702 0x3434e84970eeb 0x1ec43f9870904d6))))) (q (q (q (q (w 0x11542328b290b5a 0x3504323899b0b2e 0x158433d86e28e13 0x7440c046e386b2) (w 0x27bc2698351159a 0x189427884f50686 0x168c5e38c350916 0x1a743ba899702ae)) (q (w 0x1b8c4da826b001a 0x1ebc3d887070f42 0x119459485ad0f72 0x26b42cb845508e6) (w 0x36840ab8709132e 0x1c2c6718d410406 0x31d4022800b076e 0x1c4430e8fa100e2))) (q (q (w 0x322cbc9b10622 0x9ac09e86e38626 0x80c384c2770086 0x3f3c67184b7099a) (w 0x255c086870b9a82 0x191c325899b1082 0x1dd628884f70016 0x1924086870b12a9)) (q (w 0x1dd44cb89ad13b6 0xc44022859709ee 0x1c430e800b0b46 0x2adc1d8404598ea) (w 0x1c2e55e87108b2f 0x2ade27f8779936a 0x276c5f1c6471081 0x118604a846093b7)))) (q (q (q (w 0x265c442895502ae 0x255a661c6470c92 0x221c325815708c2 0x43466189ad1336) (w 0x13dc2d1856113b6 0x5cc3bc89b50a22 0x1b241888fa1156e 0x116022861d00e2)) (q (w 0x3cf40eb8f3710f5 0x33220ebc4910772 0xee64da867b06b2 0xe941d6842316c1) (w 0x75a1d6cbf70896 0x3cdc08141d79e0e 0x22bc49686f11756 0x1c4c1d68f3d03ae))) (q (q (w 0xecc00f83d5114a 0xb4424887c111a6 0x16b40578f0708aa 0x27a454087670f5e) (w 0x1c944ea8aa70fa2 0x157c03f8a1f0e46 0x55c5e38c490aba 0x250c4ab8887003f)) (q (w 0x13fc63a86470c96 0x1244022877f1f42 0x40e30e831102e6 0x19244aa801f1109) (w 0x12440818941135a 0x1147d089b10efe 0xc440b984ff18ea 0xbd45a3401f8c3a))))))) (q (q (q (q (q (q (w 0x27a435686b10bb6 0x16a43d787b30f9e 0x246448e85610cf6 0xee438841039226) (w 0x26c408783110206 0xeac23285968207 0x210464f803683af 0x75c24b81250ac6)) (q (w 0x250c4ab8d41110e 0x192c45989991336 0x43c057864f0c8e 0x11fa01bc3110e22) (w 0xa5c74583b9844a 0x128c27884d301a6 0x25546a081d70762 0xdc4cb89ad0c92))) (q (q (w 0x40c1358fa11362 0x3f540878c750c3a 0x7c1888071008a 0x40e1358d60806f) (w 0xc4c230cfa71d15 0x3934101826b13b6 0x14447e780d11f92 0x7c7ea810f006e)) (q (w 0x11430e85a30622 0x5ca00fcc7500e2 0x1b2430e8fa1156e 0x3f5201bc311003e) (w 0x1c400f80370bf6 0x1bba00fc311008a 0xde15582c1057a 0x26d200fc01f1f61)))) (q (q (q (w 0x7a022c9b1149e 0x6ec09d44978da6 0x113c24f8b288bb7 0x34460f461d8de6) (w 0x187604a861c8e27 0x191c325899b12ae 0x192430e89548ef3 0x3bec3bc8997135a)) (q (w 0x397a30ec5590e26 0x255c7b68b9304d6 0x1c4e323864b1082 0x3db45c9826b001d) (w 0x26b441f864912aa 0x11fc30e8713132e 0x29dc2ad82f5061a 0x3e844d88359008a))) (q (q (w 0x7c24b80710e22 0x1c4e4da831118ea 0xc4c3e78d3f1c3d 0xea467e800d0ece) (w 0x9c420583cf04d6 0x187413586e292ab 0x25543bc89970a9a 0x4347e784f30916)) (q (w 0x3e844d889b513b6 0x5cc54f8fd504e2 0x1c4c27b84ff0a22 0x168c18880710e22) (w 0x1b2c24b801f18ea 0x7e00f86cf003e 0x3eba24bcb290895 0x1144da871106d6))))) (q (q (q (q (w 0x7c188815f1af2 0x18765108fb0808b 0x3ef417a8c6f1f61 0xc44022861d1faa) (w 0x35f452e8830808b 0x43441c8f53108a 0xc440af8b8f09e2 0x144427b801f0b46)) (q (w 0x201427846e3808a 0x13dc00f86e30c3a 0x1876022851109fe 0x26c44da8a5d1f5d) (w 0x3f1c0af87111f62 0x144430e80cf0972 0x1b5400f8311008a 0x5940b3877e808b))) (q (q (w 0x1b8e22a8bc48c3b 0x26d43888ad31f5d 0x2b2c46b471382c2 0x3e843888faf0cf6) (w 0x1dfc0ae89b1136a 0x2b6a389c61d0e26 0x9dc57c81cf05ea 0x1c433d83590aee)) (q (w 0x3e843888faf13b6 0x168c0b089b1136a 0xc4427f81730a22 0x5cc54f877f09ee) (w 0x187438984f709fe 0x7c63a8311008a 0xba617a82e8808b 0x3dd230ec6cd0089)))) (q (q (q (w 0xbb4155803703f2 0x1ee43b7839105ea 0x11943de83b70b5a 0x3edc5e286f308aa) (w 0x1747d88fa10e22 0x7c1888dbf02de 0xaae30e8c75008a 0x265c74580e30e11)) (q (w 0x43413582710eea 0x3edc4ed807113a2 0x5ac6df816f00ba 0x13dc27f851102e6) (w 0x31d42d183110556 0xe42155c61d003e 0x1e6c130876f05d2 0xba61d683b309ba))) (q (q (w 0x1ee43958a1f1b61 0x1fc17484550b5a 0x3edc03884911892 0x3ec44d88fa10e22) (w 0x33c7e7814302e6 0x33406383110c3a 0xba663a801f0556 0x4941dbc1d11cf5)) (q (w 0x18d437486eb04ee 0x16b2092cc710baa 0xbd409284551fa6 0x1c44038826b1c9a) (w 0x3f3c0b582e9169a 0x33406380c1019e 0x31d42d183110556 0x49630e8045003e)))))) (q (q (q (q (q (w 0xaae032805d0de5 0x11602286cb0249 0xaac7db41258da2 0xeac43742e98efe) (w 0xbd451989f5074e 0x19dc17686790bae 0xba406680c7019e 0xc440b984ff0d92)) (q (w 0x1714022801f18ea 0x1c2c7d042e9824a 0x3d4a30ecfb1136a 0x2962384c8c31e26) (w 0x3e843888fb70dc6 0x9ac30e87091f62 0xba400f8fd504e2 0x31d402280710d92))) (q (q (w 0x3932092c311024a 0x33c60c85fd8bfa 0x7c1748125019a 0x11200fc5c5008a) (w 0x35ba00fc01f0d9e 0x57c7994045834a 0x101c2ac41258362 0x1876188871085d3)) (q (w 0x7c30e81a51b61 0x125624a8f30803f 0x3bf230ec4731d81 0x32241a046e3803e) (w 0x1c263b68761071a 0x1b4c6718027163d 0x82400380050d9e 0x1c4e2038b6a8e17)))) (q (q (q (w 0x20d23bac2091d79 0x8947df4779833a 0x365c617480584ca 0x21be0e28ab91b8a) (w 0x2d2a46bc06108a1 0x2556231816d0942 0x276e5a78d891695 0x165e28a851b0b2d)) (q (w 0x213642685d30741 0x165e237851d0b2d 0x19724fac1850399 0x2f0a510c5d30baa) (w 0x253c42c89070ada 0x2ade7b08ad8953f 0x2f8468481e11a59 0x3c7c54f4ad9878a))) (q (q (w 0x2b6e24f816c953f 0x17ca5a3ca191e09 0x1f4c59045f383fa 0x2d2e2038b648fa7) (w 0x31a25a6c1290225 0x3bc5de4b4f9692 0x29c42108bca971f 0x2f0e002840c9757)) (q (w 0x2f1e0ed81e91c05 0x31c2277c3c309dd 0x152c2db4be18a0e 0x307e1b58b448a97) (w 0x1af417a867915f1 0x180c6744c498d8a 0x245c60f891c98d3 0x17ba60fc853122a))))) (q (q (q (q (w 0x39ac3018c6f843a 0x132426a86769913 0x332611e8cf29987 0x2452693c99f0761) (w 0x34fe4838d298c92 0x2612591cb2311cd 0x35064de895f179a 0xf8c35e866d09d9)) (q (w 0x8c45924d7987da 0x10bc21080690722 0x2c1a592cacb0322 0x17946618b078512) (w 0x2c942d084c909da 0x6446cb82290c26 0x2b2c2d98a21175e 0x3de44c245e58d92))) (q (q (w 0x35f63248920964b 0x19144db4d83925e 0x1d9c1c64d899dbe 0x25f26d0c3430eb6) (w 0xc0c4204dbf9ee2 0x36fe2a28dbe9be3 0x39163f98aa71a82 0x2d82735cc991a11)) (q (w 0x19c42d085f7182a 0x1b246cb84ed0992 0x19243dd4e8f9442 0x30545b08cd11142) (w 0x13c425784c90b42 0x305651086c91b2e 0x1c458f80a50135 0x1b447478c15005e)))) (q (q (q (w 0x1b245108baf1cd6 0x3c6c04d4c158b66 0x2c7c1358277039a 0x19b4360839500e2) (w 0x30545cb860f1802 0x1b445108baf1cd6 0x30562d986c91b2e 0x2a7c668c64510cd)) (q (w 0x399439187f301aa 0x2df40c88ac11ed2 0x330c3768a330d4e 0x13c40778d0d0cee) (w 0x76c1e784af0bd6 0x156c58f8d091b96 0x305436886c91b2e 0x362448340d580e2))) (q (q (w 0x1d9c67e8d408bd7 0x399c39189d5154e 0x1b442f58ac91cca 0x9c27946a78d92) (w 0x72c04d802b8056 0x35403f86a71b06 0x644368855b0bd6 0x2c7c03840d5982a)) (q (w 0x6446248e6b0ddb 0x19244af4a339596 0x28ce5198e8f937a 0x24dc62bc62918ad) (w 0x2154492892f1242 0x315c4444ec19262 0x21fc43d88871096 0x39ac1ca86c49e0b))))))))) (q (q (q (q (q (q (q (q (w 0x3b0403886d1163e 0x28ce36886c91466 0x39ae4ea876719f9 0x3d1278dcf051cce) (w 0x3c6c5928d410f46 0xac04d81cb1d82 0x6443648a3300fe 0x305406a85eb0da2)) (q (w 0x3be206ac6d10ab6 0x39ac2f28f23189e 0x2b2473286d102d6 0x1f242d045e58322) (w 0x36842648a338462 0x17940e38aed1b32 0x1b245658ac91cca 0x179600586d10322))) (q (q (w 0x1f241278275047d 0x7246cc84c90b42 0x17947474b258016 0x1b443648b251b06) (w 0x2c564ea8b148bcb 0x1b245658ac91cce 0x72c13a809c964b 0x2745928d82813b)) (q (w 0x2760c885e500fe 0x19b42798b4d0d81 0x1b245cb8c01079e 0x27469f45e59442) (w 0x16cc3648d970bca 0x35400580050da2 0x3c8c0428ef8813b 0x122c7228769071a)))) (q (q (q (w 0x39ac7b480ef09e2 0x1da22f2cacb1cca 0x36641c6848b1c8a 0x1a9c2f281c715da) (w 0x39940c886c91596 0x151459545e59e0a 0x36fa592caa71c8a 0x1d843ad87a70fe2)) (q (w 0x2144004b2b8686 0x399c595836310b2 0x1f241188b250e46 0x366424584c90b42) (w 0x17946c181c90396 0x64436886c90ab6 0x16867828e650016 0x724592848b1b31))) (q (q (w 0x1a9c7338d830e46 0x3c1473285a100fe 0x2c0c886c90ab6 0x2caa2d0c6c91d1e) (w 0x13cc2458c991662 0x3da403880ef09e2 0x2b2c7828e651cd6 0x13245198b2a8bcb)) (q (w 0x179462446a78916 0x644364855b1596 0xe5436045e58b42 0x2c0e48d990cda) (w 0x3c6c03f85e4872b 0x64436483951d82 0x17ac3648b7d0b42 0x27636880d5013a))))) (q (q (q (q (w 0x13cc33a85c705e5 0x39cc45440d589e2 0x4443b287bb1142 0x372c179439581de) (w 0x13c455086750b43 0xe3a1cacc19072a 0x171e4ea87671596 0x9dc2f2c2750399)) (q (w 0x17ae06a810d00e2 0x9f4628810d0399 0xf3c006866d09e6 0x2e5c682860f1802) (w 0x1b245108baf000a 0x39cc4c2427d8b66 0x228644789bd12be 0x28845d7827d0bd5))) (q (q (w 0xe542d986c91b2e 0x17ae2ad8191013a 0x3da407786a709e1 0x2b2c78d807f1cd6) (w 0x399436886c90ab6 0x19bc43746a79e0a 0x3b0418885e718a2 0x6441ca86c90d4e)) (q (w 0x2a4c1e745e78ab6 0x13c427980710cea 0x26141ff8b9501de 0x179c44789bd12be) (w 0x156c1ca80050bd6 0x2740c886c91b2e 0x21d475b80d4879f 0x4442d045e78da2)))) (q (q (q (w 0x9f4600889b0cea 0x1b245d785e7172e 0x244460c85b30322 0x394c188427d8da2) (w 0x307c31489030db6 0x1cac3f8827d122e 0x52c5d687a90f42 0x241c48a891d10a6)) (q (w 0x2741e788751216 0x1b246cb86d10ab6 0x9f613a8d82813b 0x3da44ea876719fa) (w 0x13c407783cf80e2 0x1b246c684c91592 0x65c40045a1813a 0x9ec71245e78342))) (q (q (w 0x1a0c6618de10642 0x41c2f38d831476 0x1b4456485a1034e 0x2dfc1d78b6f09ae) (w 0x16f424084c909e2 0x1b2404e8d8d1b2e 0x2a7a1d7c6c91d1e 0x3da439187f31b12)) (q (w 0x20e22d0c8a11e0a 0x3e14420883518ae 0x255a2f5cf050326 0xebc337cd891dbe) (w 0x34fc1e78ac8875f 0x12040d38e8f0da2 0x192443243cf8d92 0x16847c185eb10b2)))))) (q (q (q (q (q (w 0x34fc1d7810d079e 0x363426484f101de 0x1b242ad809d0b7a 0x9c376409d8da2) (w 0x12bc08980051b96 0x31e41f38d3b09da 0x16cc0df8a21175e 0xebe368809d0d92)) (q (w 0xf3e4a986491335 0xebc2de85a188f6 0x1d3a1d7c09d0b1e 0x3c7c490883505fa) (w 0x6fc2ad8d8911d6 0x19d61d7809d038a 0x3eda353c1570a89 0xf8c27686710bda))) (q (q (w 0x36244a943e387da 0x19d42de83e318f2 0x1b2474783af013a 0x1a9a1d7c6d11a7e) (w 0x3eda1f1c9e10f46 0x28845d78c790c0a 0x163c2d085bd0b66 0x1816320899a8b43)) (q (w 0x1d3a33acc7d1a4e 0x25744908835061a 0xd6431648019e3e 0x266449789bb136e) (w 0xffc3f987671166 0x2e5439189d5073a 0x2d12316c9e107c6 0x206c40e880d06b2)))) (q (q (q (w 0x1e8439587f1189e 0x13c424586a70f52 0x18b60ab862d01de 0x18b4437cedd12f9) (w 0xbd44ff462d9002 0x253c49083590e9e 0x1d9c74f474f9e3e 0x27845ca89d507fe)) (q (w 0x13c46c280ef05ea 0x1af40778d3a87ff 0xffc245866d07c6 0x18b43a7886f0d92) (w 0x70c560867507a6 0x6442d981c5037e 0xebc2c9858f0ab6 0xffe364809d0b42))) (q (q (w 0x4341888d891001 0x16ce2438a371af2 0x24ac3d083591e91 0x267c0ab8311179a) (w 0x25e44a98e9d1336 0x16f456085b31b3a 0x164c2c7855b07fe 0x1b2404e85a1075e)) (q (w 0x1b4469f86c91d1e 0x2a8c1568e62813b 0x1c4287850b04d6 0x103c17a8af9157a) (w 0x1324336859b0d82 0x312468c860f1bb2 0x20d41ac811912ba 0x254449c894f1242))))) (q (q (q (q (w 0x274364865f0ab6 0x21041ac8118875f 0xffe4c5892f1376 0x28c22c7cda519f5) (w 0x189461a459b8ece 0x3c8c2cd8da10f42 0xd644a7815712ae 0x16ce5cb8fb68b43)) (q (w 0x1686510855b0b42 0x4347b3831f01a9 0x21ec2d0892081ab 0x313c4ea859a8b43) (w 0x26ec40d815705fe 0x192444388f9125e 0x18b4324897c8c5b 0x163c51085a10b66))) (q (q (w 0x19241ff45a19446 0x9ac03843ff81aa 0x183c682800d0b67 0xe5406a83af07fe) (w 0x2ebc2ad8a230b42 0x1b2404e858f1442 0x20ec7438880813b 0x39a404e40d59eae)) (q (w 0x1c204ec6c91d1e 0x27604e839584ee 0x24ba1d7cfd712a1 0x19241ffc98b034a) (w 0x2d122c7c3af1592 0x22041ac8c3514be 0x26344ba898b1cde 0xffc44345a1924e)))) (q (q (q (w 0x34fc04e866e87ff 0x1fcc30f409d8da2 0x33dc3b387690f42 0x31e41868f031b42) (w 0x146c1ac895d106a 0x253c490851d0a3e 0x25444ab895f12a6 0x9dc406461f8ab6)) (q (w 0x33f443b8c4f00e2 0xd5c1c7462d9cfa 0x1cac316886d126e 0x39f45e687a90ede) (w 0x1c413b88128c5b 0x249473285c7189e 0x9dc40d466d90fe 0x24bc2e38c4f00e2))) (q (q (w 0x19b473e862d110e 0x16bc28d8a2118f2 0x1dbc67e45c78ab6 0x220461a87a90c5b) (w 0x25d44c589271cde 0x187c2ad85c71326 0x2a822e3c6c9013a 0x2b43e485fb004a)) (q (w 0x8c407788f904ca 0x3da474680711036 0x39ac03f80851b42 0xc34217816b10ca) (w 0x31e473283591e36 0x24bc4dd884116ca 0x19244cd8887137a 0x147428f851b0b62))))))) (q (q (q (q (q (q (w 0x27436886c90b5e 0x10be2d08992804b 0x156c30f85c7004a 0x31e2012c09d0d92) (w 0x21722d0cec11256 0x21da2d8c87f032e 0x171e42a88310326 0x288463c8395034d)) (q (w 0x17ee2d7851f0a36 0x17ec30fc3951445 0x19b60ce88248bf7 0x17ae7c185eb1e0a) (w 0x31e4441819d1079 0x147c28d85a10bd6 0x156c01285fb085e 0x19bc734809d0d92))) (q (q (w 0x24841d78abc804b 0x10be2d1895f129e 0x24944978b3d10ed 0x1ebc3b787a119fa) (w 0x168c2c785a90f72 0x146e36484f7085e 0x10bc28d86491379 0x9404e84f70ab6)) (q (w 0x34fc3378e690d92 0xc0c58e40258da2 0x3a4407989d8813b 0x146e3488c2a885f) (w 0x25f22d0c649125d 0x11f42de45eb9cfe 0x19d618f8e1e8bf7 0x2c123a7ce9d16ed)))) (q (q (q (w 0xca45bc47c9838a 0x6946078c348653 0x19b60cb866c9003 0x203a450c47d17d1) (w 0x2446490887b0342 0x249c42f81971101 0x19244c541b18362 0x29fc0c449d992a2)) (q (w 0x36408381389467 0x297e0ca8010946f 0x3520e5c1cb0bf5 0xbfc63845fb84e6) (w 0x285e50b893094ff 0x212a54fcaed0721 0x171c33688270352 0x171e769895e8353))) (q (q (w 0x16f255eca21172d 0x8147754b258a3e 0xf2c10685f69657 0x13242678c008797) (w 0x212c0d688029663 0x19fe33f8990835b 0xbb2530ca6111e1 0x179c0d645358a6a)) (q (w 0x6442de8481035b 0x30045988db48bcf 0x2cfc4ae4b31804a 0x2cfe32489ba967b) (w 0x2cb44584b4592ba 0x388455948b19c1a 0x10d46024b2d98f2 0x10ec2d54435887e))))) (q (q (q (q (w 0x1e8439587af0316 0x10d621a85470f52 0xbcc6ad810f03b9 0xbcc17a8b06969b) (w 0x35ea583c20b1a1e 0x1e8c2a34b77804e 0x2cc65b98b3096f3 0x2d3e7428b4f10e5)) (q (w 0x11bc60e8a210e25 0xa647ae47138a3a 0x14d629a867696fb 0x20325d6c19b0b05) (w 0x146a74bcd8336 0x22425f4cdc31806 0x2a0c2714891829a 0x30065b985b69507))) (q (q (w 0x30160c489e11d01 0x632607c3f90a85 0x101c5384c15810a 0x31260158ad8983f) (w 0x30ac78482c71c59 0x315e036817e98a3 0xcba596c5811659 0x357c46f4cfb858e)) (q (w 0x180c10e8d9a9a77 0x356e23a8f349a83 0x357e50f89d719ed 0x35e618a8dd70d81) (w 0x52469589d70315 0x362604684509af7 0x2b7a6c6c2971c99 0x4445584adf821e)))) (q (q (q (w 0x1b043068cd89563 0x29c1434cd98d8a 0x36860a4818a9b33 0x3b126d2c29f1c71) (w 0x4526dac3151bae 0x1dca6dfc0050016 0x2ef205dc4bd0176 0x1a5c61544bd895a)) (q (w 0x372e12c8c4c8ee7 0x3c409080b30311 0x3c60d2888a8167 0x35826ebc27311bd) (w 0x207a6ecc3270642 0x24cc44581a31bae 0x9b446f40f181e2 0x2ae655c83109c1b))) (q (q (w 0x375c40f819b1115 0x99c46f4dd7908a 0x21a40ca8d3a9c3f 0x9547068d6106f2) (w 0x222c1c48191072e 0x34ec70f8dd89a77 0x14bc0e54d3b9bae 0x24cc0d0888a9baf)) (q (w 0x21a26ecc81f1a76 0x268c44581971c0e 0x34ec49980f1131e 0x67444540f19bb2) (w 0x34ec49980f1108a 0x34ee1898d6081e3 0x376639287031395 0x77a706c7c11249)))))) (q (q (q (q (q (w 0x387e22b81df812a 0x2bda716c19b1061 0x98c57b4e398766 0x113c03e80689c8b) (w 0x36961bb8da480fb 0x390433d8a8916e9 0x2dd610585f69513 0x372a018c03115ed)) (q (w 0x2a0c0c74e4188de 0x39be13880709ca7 0x39ce1468149179d 0x138273fc28d179d) (w 0x1e644694e8194fa 0x3ade24885489d0f 0x22323e9c7d31a5d 0x1e8c2a44ec1850a))) (q (q (w 0x340048e0e9da7 0x32363c58c8c9c1f 0xb0c5c382511cc1 0x35345fb42518d82) (w 0xcb41928e609a9b 0x1adc5f486ee865b 0x1ade30686030cae 0x15e628287ab0af1)) (q (w 0x1c23d5cac500e1 0x9940384be98416 0x3bae04a80709dbb 0x3072781c6cd122d) (w 0x2fdc6728d531786 0x92c12483429787 0x2c8e5768b228497 0x3c162ca81c30b71)))) (q (q (q (w 0x39c278dca4700e1 0x6744934a5b94b6 0x170c6104e719e96 0x287a556c60f155a) (w 0x1bba78fc1571da6 0x9ac4664be797ce 0x30ac34c8aad1cc6 0x18d431b88ac919b)) (q (w 0x3894007800d0012 0x23345948dcb189a 0x1dcc55685d70d32 0x1b9435e47739856) (w 0x233632b88ad8cba 0x3c00680090efd 0x16cc456860f1442 0x3cce24885449e63))) (q (q (w 0x399c68e807f163d 0x34841c8876713aa 0xa140d48fa10e22 0x84c46686ef0b32) (w 0x7d430786b71412 0x1b2c18a82f51dea 0x3cc434c86c10586 0x1b3451088ad0c1a)) (q (w 0x1ade67980708427 0x262a109c7730425 0x16ac456c9890c8e 0x1c42466c76d14aa) (w 0x11544668d1d871a 0x84c239846f1446 0x1182690c3510ee6 0x1b341c243838706))))) (q (q (q (q (w 0x7dc7888b28870b 0x348417a8383070a 0x3eba1c2c7730426 0x3e8468e871106ae) (w 0x1b3436088cd05ea 0x11540fb8b290d2e 0x1184239846f1446 0x166434b8be688c3)) (q (w 0x3a74466c46b1652 0x1dcc109838508c2 0x2ca434b8b86870b 0xe16109838503e6) (w 0x1b02230cc051215 0x118268ec6990586 0x1cac36684619ed2 0x348622a85ab0f72))) (q (q (w 0x2d6e0778b5b169d 0x10bc1ab86cd1219 0x217c478883b15ba 0xc545ad8d21124e) (w 0x2f9c36084c9064a 0x2ca468e88cd0d96 0x7d40fc8699050a 0x11cc2378a23070a)) (q (w 0x175c74d43858426 0x20ec56e842e8baf 0x39da42fc92711e2 0xb0c5c3838304aa) (w 0x2f9c360846f0d96 0xe1474e855b0bae 0x3edc109c2130ee6 0x67453d43838ee6)))) (q (q (q (w 0x674217438581e6 0x175e53c89ca885f 0x8da3b9cf231241 0x104c466c4051bde) (w 0x1a9c2a4824500a6 0x1c1c3d383450682 0x55c33487d70faa 0x2d6e0ce8b9095bb)) (q (w 0x37aa5c3c19710b1 0x343c0384be78296 0x31542b289229a3b 0x248c76c88ce8acb) (w 0x1594408887d0342 0x216c0ca887c98ab 0x31562b2881118aa 0x315441b819b10f9))) (q (q (w 0x14a22b2c5651022 0x3c82294cde318f2 0x135c0764c5586ee 0x235616188d481db) (w 0x1b12690c3231e5d 0x3daa35ec6bd19f6 0x101c65f4cfb840a 0x32fe236844f08a2)) (q (w 0x22826f5c0d10551 0x123c53a88a18a5e 0x399e366801c9bdf 0x21f273bc20d08ad) (w 0x7f41918923070a 0x1afc7648325106e 0x20de4b886030bde 0x113a74dc2c71d91)))))))) (q (q (q (q (q (q (q (w 0x2ca4764c3a11942 0x3a6c7848ce909a2 0x399c4b388ed106e 0x25b44b886030bde) (w 0xa2477048379db6 0x3acc2fc834f1b36 0x1d2c4f48e770d5e 0x1d9c3b58c55129a)) (q (w 0x31741c8885b0c92 0x9d440889231522 0x1b4c4b0827704e2 0x3b6c4b688ed0aca) (w 0x25cc4b586a9003a 0x1abc2fc8d9a9023 0x2a441c8876b13d2 0x7413a825d1246))) (q (q (w 0x1aa476d896d0aca 0x14a60df852890b7 0x20dc70b885b1021 0x170c73a8e6712de) (w 0x19742fc89ec9023 0x3b144688f08906f 0x204640888ce90b7 0x1d1a467cca108a1)) (q (w 0x18642a347478eee 0x1b4440847778dc2 0x1aac697401d803a 0x1d4c0808d571cb2) (w 0x1e9419b8a810f52 0x2dcc2dc43378922 0x2046210844a8f4b 0x1df2468c45700e1)))) (q (q (q (w 0x3cea476c4f909fa 0x2d024a6c397044a 0x1174452496196ca 0xf945fa496788b6) (w 0x151a4b9c44f08a2 0x156c2bf897f1e02 0x2a463918aa713db 0x28401181330081)) (q (w 0xfdc2fa8451043e 0x18241df85bd0d8a 0x1e4c2a240238a5a 0x2860cb8a2c8083) (w 0x4ce43381971111 0x1e7a10fc20b18e9 0xbc21fbc15b02be 0x954794452d843e))) (q (q (w 0x19ba2fac2c3044a 0x87c11e8265012a 0x201404b866e8f27 0x267c2968295043e) (w 0x14b63c9829f0f3e 0xbca3c9cd3d1589 0x3ca2296c21f0a5a 0x385463a4c55844a)) (q (w 0x7c429682e50da2 0xc747944c5598aa 0x386a62acc55062a 0x2ddc1a783f700ba) (w 0x267c36988050bea 0x7d429682e305ca 0x31d22facc550472 0x19244ac4805958a))))) (q (q (q (q (w 0x391c3cf8805012a 0x26dc2968b770bea 0x201610f82ea8a5b 0x14b62fa852d068e) (w 0xbac714820718e9 0x1b442e18239133e 0x87e10f852d0bea 0x44608781110f3d)) (q (w 0x2564296c649136d 0x124e24884928beb 0x3b2a2d8c5b11249 0x16ec238809312e6) (w 0x15b44324c5588e2 0x3c2c43f4c5d937a 0x240a674c8d309c2 0x1c270ac91b05fe))) (q (q (w 0x3c43a24c5598aa 0x245a70bc8fd1116 0xcfa733c97f02ae 0x34063ae87f31a02) (w 0x3a3474dca651d7d 0x29f472c4eb3851a 0x3b6e07b8ed989c2 0x3b8672c8a7919ed)) (q (w 0x138427184bb0939 0x110622084e08977 0x26e2790c35303cd 0x6ec6d44f238c82) (w 0x120e3aa84829b53 0x1d5617e80f315ad 0x3cbe17e819d0801 0x3cc60808a830e89)))) (q (q (q (w 0x395279ac26700e1 0xb8c14a82a10452 0x25442d866e9e7b 0xe9c1f88e4290b7) (w 0xa541508e550c22 0x2b9445e4e4385c6 0x3cf442d8e4304d6 0x216e17182950542)) (q (w 0x390e138826b1179 0xd2c1324f3d852a 0x30ce61984de9e8b 0x3d2c41d8e711101) (w 0xb9c7a280709ce3 0x2aba171c2e30052 0x2abe63c8c6b0386 0x3e6246ec21f11b9))) (q (q (w 0x22d465542e385c6 0x38344914cab82da 0x339467581149c1b 0x11442da8ae89e93) (w 0x3d2e7b7898c8b6b 0x374e171823d1ba5 0xb8c6e986cd10b5 0x216e26584b685c7)) (q (w 0xe3a171c2e300e1 0x3c426e9c9311dfe 0x36ec44045278a4e 0x35666ac89269b77) (w 0x3952788c5c31a59 0x1efa307c31d0c1e 0xc7430782f11ca2 0xb8c14a82a1117a)))))) (q (q (q (q (q (w 0xa8633d8666852b 0x183e248856107c5 0x372a3dfc26900e1 0x1c2728c1f71daa) (w 0x1a447624ed59526 0x14d46824f53862a 0x14d618a82990d22 0x1382525c31f1495)) (q (w 0x3d5e2808d0581ee 0xaae0318ac50555 0x38ee0958e3b0b69 0x2ae45b881171835) (w 0x82c13082731c76 0x354a5b8c311005a 0x99c7ae4f6189d2 0xbb46ff82030582))) (q (q (w 0xc4418c86a905e2 0x256410589cc85db 0xfc46858610939b 0x35e416086a30d7e) (w 0x1aa41368d6516fa 0x3714064831915ca 0xbb413389cd0622 0x2ae46a98a0c939b)) (q (w 0xc4418c8ae51836 0x2dc47b684c29bff 0x37fc7268e3b1572 0x30c4165869b140a) (w 0x82c6fc825d04c2 0xc64572802d05ce 0xb9e13682730622 0x130e2da802f1c75)))) (q (q (q (w 0x35e4261802703bd 0x3d6c6ef80c9140a 0xc4418c82e71b8a 0x34b471141df84e6) (w 0x4ac1f886110bee 0x3245028d7919fe 0xc646e28f5b1bbe 0x3842173c5c30622)) (q (w 0xb9c6fc82610d32 0xc4418c8ae503be 0x1a4470841df84da 0x2df46e28df904c2) (w 0x2734136826703be 0xc6457286a905da 0x107c22841df8622 0x3a6c5db42e788a6))) (q (q (w 0x77e0ef807085db 0x3e4c2dd88d914e9 0x107e2378a2114de 0xd0435386611da1) (w 0x1c8c3ae8aa70fe6 0x130e2b08a1f02ae 0x1b340efce6903bd 0x99c14a88048c23)) (q (w 0xc4418c8ae500e2 0x30ba0efc1df0c22 0xb8c17842958bd2 0x273618c8dc50c23) (w 0x28820efce6903bd 0x1de443d4a0588de 0x29be11e80708ef3 0xbaa55cc4ff0b51))))) (q (q (q (q (w 0x339410946118c22 0x25c0384b718866 0x30c62ea8f72985f 0x215443b81951019) (w 0x42478b4ddf835a 0x37fe73483829bf3 0x2e4a011c4690045 0x71c62a4b938626)) (q (w 0x1d560ce8754838f 0x2d825d7ca21175d 0x140c6014b619442 0x31567c28f768a07) (w 0x13c2396c1d50e59 0x65c6bd4e2381a2 0xaae02e82aa9af7 0x33a205dc39d0175))) (q (q (w 0xe7424a4ce989b6 0x120e1d38482892b 0x7a71dc02f1ec1 0x3a74128401f8d52) (w 0x388e0648e2284a3 0x120a155c0050555 0x13fc33e44838756 0x2cd659a88729c9b)) (q (w 0xa4e02580190525 0x253655d81bd1299 0x1e3e4e8878f089d 0x20e274dc1c50b71) (w 0xa844464e9d81ea 0x65442e4f1790fe 0xa561f382949ebb 0x3e8a7b0c6a31a15)))) (q (q (q (w 0x1c27b3c1df0866 0xa458f42038406 0x393c68789cd1a1a 0xa618883190416) (w 0x3d9a314c6290f69 0x35e2014c0710052 0x99c6b28b7d1ec2 0x3714178807104da)) (q (w 0x1aa469881df0866 0xa400583110632 0x39a47b38be91ece 0x2c7a48cd88053) (w 0x3d542b0883883bf 0x136c2d685ab0a02 0x6ac7d9883a8623 0x15143d1818a8633))) (q (q (w 0x5ac02b81868f6b 0x296443b405782de 0x5ae43f8875111e 0x21ec4a78157120d) (w 0x87610e8c1682df 0x60e0c881830361 0x223233fc67f1269 0x3854472487b966a)) (q (w 0x24c417f89c0939b 0xbfc67b4a5991f6 0x305e2b0895e96fb 0x24726b2c10701a5) (w 0x2b2e565885306d6 0x253a02bc0570301 0x387c1324c17982e 0x35455d83929b8b))))))) (q (q (q (q (q (w 0x2fe61ac8bf89c2b 0xecc227807f1ca5 0x1e2a70fcb7b08de 0x29f42714f5588de) (w 0xa245494f6185be 0x23dc08088849ecf 0x3db60fe8edc9ed7 0x1fd201fc03f017d)) (q (w 0x7205fc4cf139e 0x288a0b9c1730052 0xc3444647f584da 0x235c5ae4f6f904e) (w 0x359a46bc3bd1652 0x2aba7b8c26904de 0x2b02557cb0508fa 0x22845fa4b0584ee))) (q (q (w 0x3dce6e08ecb091e 0x120e6ce84810905 0x16547828b8316c5 0x2d94238848296c7) (w 0x732241cc6b1bea 0xd8c4b246758cea 0x156c4258e7d12cb 0x2e0e44185b718fa)) (q (w 0x21d2600c7131801 0x1ba45d74b839706 0x9436a4e7d8cba 0x3f0435c86769e0b) (w 0x17142fe8c190546 0x306415184af196e 0x212c0d48ba08bfb 0x30246b346b990ee)))) (q (q (q (w 0x3d4c3018e51017e 0x33ba604c8831582 0x2b0460cc603017e 0x30264418a751812) (w 0x21dc413830d0d71 0x3dd60868d1c99df 0x18840fd8747051d 0x15142a186630172)) (q (w 0x21fc2488f1718f6 0x3dd443e40b9911a 0x176417a83070172 0x1fc43e787a105a2) (w 0x21dc1b5888d0ec6 0x1dbc677838b0052 0xdac58787630ff6 0x223c425802910ee))) (q (q (w 0xa646cf40b9911a 0xbd4038828f9c9e 0x302405c888b1582 0x220c5b98a7518f2) (w 0xc4c6cf43078ab6 0x222c5608071051e 0x29d463c8c090172 0xa3e2ad888316e6)) (q (w 0x186c368889110e9 0x1da43f986e10c32 0x221c183828f0d72 0xdac60480b91116) (w 0x21fc2ad802910ee 0x212c53a888f16e6 0x2e0a05cc88318f2 0xa3e3ad87a10fe6))))) (q (q (q (q (w 0x1d9c3b486d109ee 0x278c0d6838b18e2 0x2dcc43f842d0842 0xdac560807108de) (w 0x31e453a888f1096 0xa3c3b443079106 0x179c5d086d10ece 0x21ec18383b1099e)) (q (w 0x21fc2378b97111a 0x29d44478c791096 0x2e444383891582 0xa3e564888316e6) (w 0xa3c183ce6910ed 0xa34458428f9582 0x1dbc1c58306885b 0x156c44587630ff6))) (q (q (w 0x2b041478c19111a 0x186e4418a75111e 0x7241cb836d0501 0xbd443d8303104e) (w 0xc1a140c88d10e6 0x21d4140861b06d6 0x2b0460c888d085a 0x2e4439828f1116)) (q (w 0x29d44478b7310fe 0x2e64418c791096 0x3b1a140c6431111 0xa04442428f863e) (w 0x2e605c8db08503 0x29d46938643132d 0x2de2183c5910b1a 0x25a441f8c7f0296)))) (q (w 0x10b6442897b10c6 0x210c4f687a318fd 0x2224433896d12fe 0xfe41de842d0c86) (w 0x24c6e088a108a2 0x274c2bf85950ab6 0xef67d1830708d2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(14,14362787926),(15,1035928528602734689),(17,1121523315909451977),(18,1094496220117393614),(20,1581239),(21,118761685377159),(24,8043712753078981705863),(27,76473487377727441545355410),(29,65289410570967669760229511),(31,4381525421720729461004257048363161),(32,104580053358461655569883162),(34,58035080944080237218766879),(35,2535548817783202240660741470543901),(40,1282437145588709876344517400990511179273355296),(43,544759510679549847462585991314),(56,174),(62,40047192331988312521137636160897663115),(68,193138594659002634868287946758),(72,1040445877024596103),(78,571996609764109550677863374870),(79,117659959230615),(80,11806208973589243486237),(81,1139547609419415733),(88,309514329630138465305336471574),(89,708186330525489717430808944659),(90,1026942225236975816),(92,123709890822174),(93,2028471242300489109506482273075206),(95,8892375604000712237256),(106,123155504037921),(117,465519862336850895076083253388),(118,995394484165582994),(120,16241279009),(129,8929309598153411199090),(136,8855405529915917942896),(139,9187568539678377894089),(140,4464548965583463874585),(146,7084391982655930638369),(151,604180330333784201347477020825),(153,1080949679992610849),(163,123615100178952994481725446),(168,122407096840658888262115334),(172,1825580289944514897476308764278790),(177,707150362641645626),(181,623987673341388103006021746718),(182,1026944424327389391),(183,981897980947316763),(185,14362820694),(193,67707963330606158870315041),(211,85772108693537),(212,105563586494497),(213,85772108308513),(214,85771571175457),(215,85771571437601),(216,123158188490785),(227,1026944423991386257),(229,1013428676904624273),(235,626472622171585122908306514120),(236,133053457334386),(237,91819019944070),(238,94018043199622),(239,5050916747324758651723824525041798),(240,124804368777350),(243,14905419600110310195234),(244,92918531571846),(245,95117554827398),(246,99515601338502),(253,194620672491619),(256,1324114368224616454),(257,12282306727),(259,127008761110697),(263,1040455772629557383),(264,69823804979453883109982342),(265,76473745654660274002067534),(266,1035927981531652230),(269,9150666051479267631272),(270,12282306710),(271,1080966727188471920),(272,900811744359817350),(273,74962330121229603585056975),(282,9335174022963675136160),(283,1342130966025822218),(287,102266259734699),(288,95669055742090),(289,102266125508746),(293,1414190210337841178),(296,1121530462130905259),(301,544755278406032920444406988938),(318,132504977006656),(319,106114952863856),(320,16108011550),(321,1135039612752502985),(322,1139547611097038878),(327,1121530462734835865),(328,14564114486),(329,282270278373146871829478203407),(330,131957033328807),(336,111830250545370408986271794),(338,1666430276136091730),(339,1089973376620331187),(340,1089971177462849682),(341,7896138809287613046923),(347,14020088496554242416693),(348,517249969341432039186687935647780430217282),(358,1121523315305160857),(364,11437499272096421175334),(368,1116998273120755879),(369,1121499123834839191),(371,113813212414094),(372,8117553796213210980506),(374,37781108803955435071840278),(387,9335133491666540536008),(389,1441218405574451232),(392,871585958027008451779867836448),(395,869296444452053046),(396,1008892088638775327),(404,136903694753961),(406,9187505471138766872729),(409,1116998273120780440),(410,74960522106096258303393944),(411,859166961513258265664530341919),(434,20771215915288153484462613428554760226),(449,9335174030109896605774),(450,292764214899236889),(457,123155772473377),(458,1974417),(464,1135039612819472587),(465,14794739153262386675778),(470,74962293182698311858643142),(471,1008919579114192929),(474,3579060206902842753046),(475,37222846517228019213326997614924824720),(476,1089973376687399081),(477,12027736546106405347334),(478,9335133491666540535953),(485,1040455773166362759),(487,1876174),(496,127243279833567804797796360),(497,27808651527885493341773846),(501,1094495120404390089),(505,134704738697353),(507,8855279414832968810608),(509,2028466290842674116885172300431366),(511,123158188081185),(512,16926990841650492131713038),(514,12175328513094859710474),(525,9187564041576979857568),(526,127007620407462),(527,1139543211977072800),(535,2398346975798534291481),(536,1135039612819472525),(538,29319845736435318991872026),(544,12617969311018599497743),(555,932341341542989959),(560,86446239720617418101612566),(566,1026937277300465809),(571,68917073721255861844885649),(572,1085492868750647441),(573,1085492869623087313),(575,8929061902373466005673),(577,8412728725735952588945),(580,72544072581561033482879120),(583,1026944424863801489),(585,86744892187379471762055193),(586,2332724718724998253256490438705158),(587,8892357580805170086086),(588,12470404365078758055954),(589,11843327642267988451354),(590,12470512453668838203410),(605,846853145309220564801958363154),(606,8523382168583599734931),(609,2535585955985303143781221217329166),(610,6936754982421794078868),(626,8412692696942356586638),(631,7969961829224621981831),(634,8412710711340798935190),(641,8486466158589753491595),(649,2434136767347830231678982132613144),(653,9187573055923462799541),(659,1139547610023633080),(660,1085492869622636697),(662,16107044943),(666,9187573047676252905653),(667,1008925627905581208),(669,1040445326933483655),(670,9150593986187239162008),(677,8302021240249109840075),(679,133055739748507),(690,14362001441),(696,123314123386407213708361757),(698,15975290212992829071374),(700,168796671290074395025922142542957067337753),(701,188570606698528),(705,26599578080260235488075790),(707,9150688575523980214422),(709,72543814313632103021019278),(711,123159128309793),(715,626470506145563418837789630671),(716,1139536064882999453),(717,1855551770315939896),(718,1135030266232520860),(719,12987016787981636984849),(720,12885549120),(723,1589821252104241226),(728,981890282352754721),(729,1974445),(730,72543555996159725750321294),(737,1982691),(738,1884387),(739,9298086840439994327101),(747,11843201539279130247199),(749,65288783368158364753363089),(752,1013416031648391321),(754,8892118861983949979792),(755,8892344072201887555617),(757,14631419994),(761,1044962122311188519),(762,16107815024),(765,1008912431148367905),(766,1094492920844050579),(768,13282160193960348811304),(770,1876081),(771,29319845736440270149992480),(775,2535585955985303265378411156332566),(776,1121499123901980838),(777,1117020816129196200),(778,1117024664621220008),(782,1085487920612253835),(783,132506185105441),(788,309519165923789306921090285597),(790,1950127362490720288),(791,75264524642109967228846280),(793,13429734148749316948012),(795,1121523315976560841),(797,138554573168812),(798,131957301805228),(799,138554371711148),(806,1819515829223211086),(809,36574175444400737622622240),(810,100067236438150),(819,13651113095329869389874),(821,11584825526706189361181),(822,702645109115854879),(823,1966286),(826,616559126411297644121521619088),(830,36574286124867380446691360),(831,1117015865776078881),(833,1013428676367556761),(834,8892357587952868188320),(835,13724918087124272185396),(836,2515308503280075497729613917339700),(837,4125806661722910743014263376384913609589063714),(838,1139547611231748280),(847,1135043461982863572),(848,1135043461982863540),(849,119310837670039),(850,1135041812513849524),(851,12765561280206010277919),(859,1035927981263011974),(862,75264192533143952200892568),(881,1117019163707097185),(883,9039918025895102906524),(886,102265722617994),(888,14351864145614343323654),(889,8486466158039661658246),(890,14499438098204019736582),(891,16643981415),(892,14315123789751604543522),(893,2312442300355490579888528234397714),(894,14942159955973048975366),(895,15089733908562725388294),(896,15089887040847405711394),(897,3449143),(898,3514655),(899,3547451),(900,1059731987518848873676346228762),(901,120408805597319),(902,837768498281513018),(904,15436611648),(905,75264524637605818181296335),(906,3449113),(907,3547417),(908,188022327369750),(909,29319808829440772280672285),(910,3416349),(911,8412728728487684472985),(912,1292586425543950368),(916,1121530462063755417),(917,3547423),(918,32040223802813787805122570),(919,2434136759790973803798492227059736),(920,14499591248083033849922),(921,963869287847886934),(922,3187043),(923,932341341542989963),(924,3186983),(927,3350823),(928,5050916748228279694518374927663136),(929,3350827),(930,10551929453568162258958),(932,9298276025712023183453),(933,3383607),(935,9187577558973267247304),(937,3547447),(938,292764214429425678),(940,3350841),(941,3383611),(942,3416379),(945,14020088512500852293692),(946,80273610948638),(951,3547457),(952,3187015),(953,9150512907648506642489),(954,7637789816663504404615),(955,940939006552453628518105317402),(956,927825091357057057),(957,14942313105852063088706),(958,15052993570294320398402),(959,126453636219014),(962,1089951383434608754),(964,3481935),(965,114363102224523),(966,3187027),(967,8744783628215493673102),(969,8523413676186657964167),(971,284755528881373903497283764246),(972,3514711),(974,10552217703737335218207),(975,1080944184179867760),(976,3383643),(978,8412728727938734293152),(979,3514715),(981,127005875323022),(982,702641815480746012),(986,27808651527870649867649038),(987,1116972981198831736),(989,80273610948714),(990,1941713),(991,1417361),(992,12618090910408166268950),(996,9187505493131415527581),(997,64685206127272410331078795),(998,1031448022679232632),(999,3383667),(1000,3416435),(1001,287236849089221411937397956634),(1004,9335151503315935133856),(1006,1085491220019650705),(1007,26296350451642499535708185),(1010,1022601344229814078840305811543),(1011,29319808829436374502596625),(1014,819754099772031030),(1015,1013423729370775712),(1017,3416445),(1018,1008902535140999201),(1019,113808983597131),(1022,968388282986643591),(1024,240188176272882659873069162527),(1026,1080965077921054895),(1027,2332704912893443004169322554933273),(1032,995409880751382726),(1044,684627416971264024),(1045,34758831188952051053969430),(1051,596758433233301089616807788576),(1062,76171477306276165937881288),(1063,1121528813870399686),(1069,1103514964244193426),(1071,37222805922695227471906260298668179487),(1079,16107913306),(1085,1116998272918429726),(1097,80273879416966),(1099,819735405792378934),(1101,837749804301860922),(1103,864771402066083904),(1104,123708548259985),(1105,117570471193471488694116358),(1106,14315123807345938333762),(1108,981864992377716826),(1109,1008886590141939808),(1110,15436873824),(1114,9187505493132019638479),(1116,9335137992516986142927),(1118,1026919683100868776),(1120,819750800968704143),(1121,1135006073687965820),(1123,623997044361322215168565248160),(1126,32039412254177978139107338),(1127,936862535235584167),(1128,113810863341703),(1129,12618090910408166268998),(1130,136904768463029),(1131,72846193315469501341966475),(1132,119861331747017),(1133,111611974123661),(1134,131953946189936),(1136,12765561280206010277917),(1137,116009685147786),(1142,123314123386405015691821122),(1156,9150593984536695742522),(1160,927847086018904097),(1190,8412584595705207955609),(1194,73450656270314461604733078),(1197,16242032754),(1200,72846193360509896199102668),(1201,103916131229862),(1202,63145348290970494991996903881921765402),(1203,117269494288329120636485649),(1209,8412710712440176369806),(1237,16107814942),(1240,16242229362),(1242,16913318012),(1253,11437373169657520111647),(1254,9150449853955188408377),(1255,125359158403281),(1256,113813011112078),(1257,16108011694),(1258,3383583),(1259,2629919),(1260,15034073184),(1261,68917073721254765286047891),(1262,1013430876330262673),(1263,9150666047626010296409),(1264,10551947470165694996502),(1265,932357836364963985),(1266,238048629948448),(1267,157784281120800),(1268,3449209),(1269,3088705),(1271,1026940026482163865),(1272,26599578134303431016497166),(1273,1044962121035858055),(1274,4462605538603907146411177665495180),(1275,117570471175457090184601610),(1276,8486484160886587252763),(1277,2892063),(1278,3088695),(1279,455617246170867498827846516767),(1280,1080943081916342302),(1281,114857140314784724117061689),(1282,132506520920271),(1283,74962256293719262832951494),(1284,972895730972352647),(1285,8523422700980246069390),(1286,8412692695292820635790),(1287,8412670174545636294795),(1288,309521584070549424160954171448),(1289,86441553801713007995387935),(1290,708131022280062442320593084447),(1291,8855301932278463569979),(1292,1040455771153162409),(1293,12987016787981636935697),(1294,16108011627),(1295,10551947470165694996494),(1296,16175112400),(1297,123158188392481),(1298,7637848342013284106256),(1299,1013423728900579470),(1300,282280554095039643588122443794),(1301,11437526296992653131814),(1302,11806208973589243494429),(1303,9187564043226314367183),(1304,1441220604597854264),(1305,16926990787607296603275286),(1306,8043748804420351656137),(1307,65289927079803932852248712),(1308,10551974489564368805902),(1309,7121280982050149761170),(1310,2629947),(1311,1445688469694595114),(1312,309514328670813196232205615135),(1313,8154325639884241059904),(1314,1085497268139466959),(1315,1044962122311065775),(1316,68311392898444387619962934),(1317,1121523865665069209),(1318,2398346963154150539278),(1319,309521584070576447957808676896),(1320,1085491219751624864),(1321,963850593868234838),(1322,3514721),(1323,2892097),(1324,9150666030035837517881),(1325,9335137994166656237728),(1326,37783396492986988710068253),(1327,44131105699797611298676765),(1328,1008906376451637281),(1329,75264044999739703767072925),(1330,2580767),(1331,3579082725450198769693),(1332,1134987379708313724),(1333,8412728729038447321295),(1334,9335079445721964486863),(1335,12550758539),(1336,1040449725382910154),(1337,9335079445721024561305),(1338,1139536065151606984),(1339,309521584070535900715876286496),(1340,2629943),(1341,2398324448454615703574),(1342,2810167),(1343,596758433233301074223644991520),(1344,3449175),(1345,1292580927314640918),(1346,26599578080260235488083990),(1347,3383639),(1348,309521584070549423609117614102),(1349,2547999),(1350,1292563332980850710),(1351,963870386218524806),(1352,5821678026451759021184166929186847),(1353,1040432131183337622),(1354,9150593984536427307062),(1355,2892119),(1356,9150593972441799458873),(1357,1139547611231617208),(1358,3579082729848245288992),(1359,11807033199947460124704),(1360,824241204979908742),(1361,297140974714950986839901093940),(1362,819690869933482013),(1363,3416411),(1364,2842967),(1365,1544785255830536218),(1366,9335174030110903435433),(1367,9187505493128194007185),(1368,972895730905047175),(1369,8929264583050610270409),(1370,13825916982),(1371,9150666051479267909830),(1372,12987052816778924843040),(1373,106115020071065),(1374,9298280541963484373200),(1375,27808651491859996736749594),(1376,1966110),(1377,1044962120432017583),(1378,1040432130981970062),(1379,4464634531228745654297),(1380,1687582),(1381,1135009371148263485),(1382,8486340029205837258813),(1383,8929061886975671803965),(1384,864793938631483456),(1385,563003285641371677),(1386,1134992875118403645),(1387,2398328948755641057294),(1388,8523368657784717525126),(1389,68917073739273562312286415),(1390,2332739577330310856690096788619295),(1391,972895731307700371),(1392,118211795427475),(1393,1966183),(1394,16711983288),(1395,842274297670213779),(1396,72543814295617704243101838),(1397,1966254),(1398,1116992773347090489),(1399,1135030266030686301),(1400,1080987070167130256),(1401,1040445877024571527),(1402,8043712772873949134986),(1403,981898531508961418),(1404,37783211921949166198521888),(1405,9297978754048064987190),(1406,3039543),(1407,65289669010057027776749704),(1408,113808983597127),(1409,138554371571884),(1410,11745239070),(1411,4685689757393953241241532473016346),(1412,58337054090517623562469515),(1413,213862125977699),(1414,13872496542212319518776),(1415,1135043453391888414),(1416,3088755),(1417,455612715245090992391564951686),(1418,157784281153568),(1419,1116998267818156087),(1420,936862532081139847),(1421,13651153631026661179442),(1422,571996609764109550677930729494),(1423,837765749099577482),(1424,11585073225236054728730),(1425,1116998272919207993),(1426,1013428127618302105),(1427,614086269606646240061766762648),(1428,1085492868750647503),(1429,1121523314097250473),(1430,73148535509391543813988509),(1431,1441218405574565920),(1432,569521335145023207765188395208),(1433,96216797241383),(1434,864791192133902366),(1435,1103514963975757970),(1436,8486488679886492393677),(1437,65894168840374084862853258),(1438,9298276038911934242894),(1439,16643981391),(1440,1085491220020134095),(1441,113812742193227),(1442,16644685944),(1443,8929264587446643253417),(1444,83568722632727),(1445,68917073739274662092333259),(1446,64986515114354248252702858),(1447,117659959230487),(1448,9335115471767989592245),(1449,1040449725315760270),(1450,106115087081526),(1451,7084252354570109820987),(1452,990910679236739102),(1453,10551929459065653248025),(1454,1085485721589465289),(1455,1080969475833266320),(1456,9150670557827942711496),(1457,626471714997582534824546246801),(1458,1026944424662982860),(1459,864795044787683484),(1460,8412683685340961161351),(1461,1121521666642092236),(1462,1116998273120706712),(1463,68916926151810173283926151),(1464,626472924403031012219519860928),(1465,1026944424931451080),(1466,1040455772025577647),(1467,824254950485975175),(1469,1085491219147604166),(1470,96718677800160054364004384),(1471,123709555318944),(1472,9150598488137598763160),(1474,977398780709625990),(1475,7600761162795520892959),(1476,118211594494102),(1477,1089990971155439762),(1478,12765709898993713274909),(1479,1040449725517127703),(1480,10551929440923711389721),(1481,100617461899411),(1482,27808651491856696322809878),(1484,309504657042854804172140847118),(1485,86441553801710807428620317),(1486,1121520016703504534),(1487,16926990841650492131688462),(1488,11806479192865420607517),(1489,262466865186225991416331452422),(1490,29319698144468883111936022),(1491,869298094524833945),(1492,1026944424662892697),(1493,8523391177432659263695),(1494,26599578080259685329543182),(1495,1135039612819579088),(1496,1292586425275514912),(1497,29319698112917294823981070),(1498,76171514199763214113824972),(1499,10551803340134145040406),(1500,36574286156395326617550880),(1501,74961665921321318558793817),(1502,1040449725517127830),(1503,12765709902292852490266),(1504,96218677321870),(1505,616563661211444419718603727052),(1506,114363102093451),(1507,74962256293718157952106630),(1508,35063091961364546388115530),(1509,8523377664984039940300),(1510,7084198277837396107289),(1511,26296202859679909463449626),(1512,16926990841650492131721238),(1513,29319698112917294823981078),(1514,26599578080272879938953242),(1515,66499000698578623949652111),(1516,544759813907237043329574289551),(1517,1085494518957400233),(1518,12987052816778052313120),(1519,1139516820946133145),(1520,4888645085047202395536500210270233),(1521,10201391128),(1522,9335079445721024831641),(1523,10551947467966604615705),(1524,15503646887),(1525,284744042757759830836367278102),(1526,963853886832238615),(1527,114363102478471),(1528,1121530462130856089),(1529,932356186828890247),(1530,1026942225639629000),(1531,981899081869263046),(1532,4612172457769041354784),(1533,1085491219147604103),(1534,1013416031648415897),(1535,1544764912113598486),(1536,5050916747929848845424482691178696),(1537,8486466158589753508040),(1538,86445058993852977741291542),(1539,109413756493959),(1541,1121520017039089872),(1542,123709823778905),(1543,1558357077675171922),(1544,1040449725315375251),(1545,10551929453568162258970),(1546,10551893412126692392977),(1547,9298140911124588765262),(1548,623997044361412295409798979784),(1549,576949579437753854169768378502),(1550,8486479672687237652682),(1551,8523382168583667310797),(1552,1121523315976634537),(1553,7969822186296535220247),(1554,1121523315976364201),(1555,8560329705974331457736),(1556,1040455772629491847),(1557,1121530463808970968),(1558,123709555343393),(1559,13892706439),(1560,130304208887976),(1561,35063091916325800731099158),(1562,12765561280205473407007),(1563,29319845722928921377816598),(1564,284753715345052483775252078606),(1565,123615100291544634567647238),(1566,1121530461929537689),(1567,11437373169657520209951),(1568,73752592536779443454320793),(1569,1697892797673570336),(1570,986402681496641678),(1571,74961702814824861019668632),(1572,8523368657784717566090),(1573,1040450275608510671),(1574,1121528814205984976),(1575,10551893412126692425745),(1576,76171514204273961841918163),(1577,1135039612819472588),(1578,86447051503473951885164656),(1579,66496823744058005491163275),(1580,9187573055923462873301),(1581,9187573055923462799573),(1582,1134992875118633051),(1583,8560329705972183711912),(1584,8117409665079062012051),(1585,8966158070098450620623),(1586,27808651550416138681237526),(1587,6490985149463174725240367836741664),(1588,75264524642109967430238414),(1589,123708816728209),(1590,114859759342597481028821024),(1591,127558852821161),(1592,596758433233301074223644999712),(1593,7121294492848293650486),(1594,1966310),(1595,41875225666765077449196669880588877850),(1596,1026944424931295389),(1597,37783396492986989851140125),(1598,8412728726288929980573),(1600,3579078226248617910301),(1601,1121515068766748853),(1602,37782879880561336984756250),(1603,1292583676697788442),(1604,9187564043226314096814),(1605,8117414157133615882380),(1606,1139525068826968235),(1607,1080966175620202523),(1608,13651153631026661310546),(1609,36573216146123571549315086),(1610,517249969260297448407461202620828797698114),(1611,14462751814677760114728),(1612,128106460790951),(1613,10551929440373620023313),(1614,1855549571292463129),(1615,1292599617871151129),(1616,12215181455),(1617,282280555275775397087943393298),(1618,127008760471591),(1619,931039717331005828323848421448),(1620,1117015867454570701),(1621,626472924366146538419389079759),(1622,8929206035155875692742),(1623,12214657078),(1624,1085494518957547718),(1625,1121502422637977753),(1626,29319808829438023770046493),(1627,8966158069548157690003),(1628,132506990485703),(1629,10551947455322220896270),(1630,819708462119526425),(1631,69823878784447326914224270),(1632,9187564043225576104141),(1633,1094498969097773234),(1634,1819510327235371014),(1635,8412584596254762442891),(1636,69520134529876093897367686),(1637,932356186829086859),(1638,16107618358),(1639,127008761258150),(1640,131951864963100),(1641,29319845686869884500394006),(1642,981904030141407378),(1643,8892357587952868163744),(1644,75264524628593670587252920),(1645,68916852369334729495330955),(1646,8855450582408893153424),(1647,11585037204685372932122),(1648,1026942225773822109),(1649,8929061901822569136274),(1650,1121521666105204940),(1651,1103514961828012178),(1652,103371201177185291808202822),(1653,1121521666105114777),(1654,819708462119526417),(1656,9298280542513911234761),(1657,8486322025257252274310),(1658,846849518089030855946956030024),(1659,11806479192865622130720),(1660,15436529718),(1661,127008761045161),(1662,1441220604597854240),(1663,1139547610493149365),(1664,126035128903319903525101618),(1665,842273746773524627),(1666,12617969311017995788313),(1667,5050894460773731803735194545209366),(1668,972895730300936330),(1669,133056410730662),(1670,98416425255046),(1671,1040432681274695830),(1672,8080619775119255486618),(1673,788210208669253766),(1674,63140865388219903370051416335550390344),(1675,8117553796212875042955),(1676,5050916748228279694518374927654944),(1677,1135039612752437449),(1678,127005942538390),(1679,86441553675610017862246425),(1680,1121529913448865973),(1681,1044962122311327951),(1682,113809252556943),(1683,1080980472493310064),(1684,12482895930),(1685,1441187618846122001),(1686,1040455773166624934),(1687,111829918476942290041921591),(1688,15369437304),(1689,9150404801458388541468),(1690,125908511481958),(1691,936862535705018507),(1692,1044962121573064870),(1693,73146838206245638688153714),(1694,127008760782983),(1695,13825949754),(1696,1121528813870080169),(1697,1135039611141693582),(1698,1121528813870399654),(1699,8412728729037776216221),(1700,68917073748281311054004381),(1701,1396207697397170198),(1702,5132021626939096211228068603879628),(1703,121510666264714),(1704,1049465171377447046),(1705,1035947225669755014),(1706,1121528814205788361),(1707,12617969311018801094687),(1708,8265006121920630620221),(1709,9335174030110903509197),(1710,26296202859679909463449614),(1711,309512515282083774287235506190),(1712,1089970077414260850),(1713,1026926829993582727),(1714,64987511238522682488291475),(1715,98967590600734),(1716,73146875099735434166681735),(1717,56826413423925238221193362),(1718,842269349062525062),(1719,864790096045736000),(1720,58035339234529919429312576),(1721,8523413693231168536710),(1722,127008760971335),(1723,995415378779332754),(1724,1121515066753458342),(1725,2398342459004633096206),(1726,113262583439424),(1727,8265123232005697019962),(1728,8301958174457740894356),(1729,13825998912),(1730,1121514518809747640),(1731,37782510941183411468107802),(1732,936862535235281035),(1733,9187577554024525258919),(1734,968375087236817043),(1735,56826413423925238221193367),(1736,869297544769216672),(1737,842269348727054478),(1738,995390085313699978),(1739,1135028616763613340),(1740,8855378513267365576845),(1741,127558852501670),(1742,1026944424327389329),(1743,132503232176158),(1744,10551803340134145040398),(1745,8357145076113027251948350610014240),(1746,6899906537418346700947),(1747,828762948696924331),(1748,65289410557456870878118033),(1749,16174710814),(1750,8892357587952868196564),(1751,136905372663977),(1752,1884190),(1753,8412728729038312677529),(1754,9187564043223428407462),(1755,9335174027362191507637),(1756,131957033476281),(1757,1135030266030170142),(1758,1121523315976298665),(1759,117657945956491),(1760,1013423729169260689),(1761,569519219266552935536223912070),(1762,7637758287067730985106),(1763,34760011924705551143452694),(1764,9150404799260976144438),(1765,1121528813870252205),(1766,1117024664621293736),(1767,1117015863091470423),(1768,1117015867252736089),(1769,96723363809152957745594400),(1770,128108541386920),(1771,1013420430030217361),(1772,10588822942266880737311),(1773,1008923974476578905),(1774,8929233021562488823895),(1775,105563586428961),(1776,4564077006535383658608659358941318),(1777,1085491218744606873),(1778,34760233285634986286137366),(1779,131957301805227),(1780,981898531710288010),(1781,1089987120515678387),(1782,7651147806),(1783,1139536065151049873),(1784,684613670927802423),(1785,68917073743778261719703712),(1786,8412728725739174199456),(1787,9187491977930661314694),(1788,824242854582894622),(1789,4929100957977402469016370397888576),(1790,569518312424582741825109966982),(1791,1139547611097399374),(1792,4219253764885110406635521900691482),(1793,9150666051479267508390),(1794,1040432130981437511),(1795,1026944420635943057),(1796,932341339932188702),(1797,828762948898177171),(1798,846816881224440323224990384150),(1799,8412526041763293757582),(1800,1026926829993582734),(1801,1116991675178483832),(1802,1008912431550955553),(1803,10552627581334896435214),(1804,8043618171433854951451),(1805,981870491076845706),(1806,37783211917454912755327005),(1807,4888617850067095034816080254287894),(1808,8412728729038313152669),(1809,118761685672083),(1810,124806650757288),(1811,74962256293718160435437736),(1812,8412557571359201657000),(1813,1026919682631073959),(1814,7084234306634415071249),(1815,9298249016208954138736),(1816,9150566931049000927325),(1817,9150404784419448447030),(1818,69521536640073127620591777),(1819,6899906541816393212058),(1820,981898527750832199),(1821,126458401448087),(1822,85222285762590),(1823,842273747109200022),(1824,9187564043226247192749),(1825,1085492866602918063),(1826,65894095012852750739628170),(1827,6936818046012461760659),(1828,968374535332282392),(1829,1117024664487215270),(1830,36574286124867380379582496),(1831,1040432681274720431),(1832,9187573055923462873261),(1833,26297162157915291007500302),(1834,9298280542513306992820),(1835,9187577554575019221164),(1836,11437499272096421175318),(1837,1121521114201645228),(1838,810742502202212376),(1839,98967590600810),(1840,1026919682631098536),(1841,927840490828922958),(1842,981870484633411611),(1843,8855419042361449373723),(1844,1974465),(1845,1292601816894627872),(1846,3039519),(1847,1974441),(1848,123158188458017),(1849,284752505349182113926925770781),(1850,15436791894),(1851,1040445325121503367),(1852,1008905284121591904),(1853,544755279439118145865691332752),(1854,132506722214096),(1855,284752505349182113926925770778),(1856,1400667868462891030),(1857,963872585039691799),(1858,963870386016215063),(1859,15827824379233628250182),(1860,810742502202146832),(1861,1035926881885814886),(1862,10551803352778528759833),(1863,16913121404),(1864,11806208974138932191257),(1865,1121498024188764299),(1866,131956428595296),(1867,16107962464),(1868,41875225666782005104206695762565955729),(1869,1013430876934512797),(1870,8043465012764586795031),(1871,11807051219840440688696),(1872,1035911484024561697),(1873,1013430876330533009),(1874,6973711533059362496566),(1875,14905473674646081077292),(1876,122408351372412926619615298),(1877,123315045737123898500644930),(1878,6863017558368784269427),(1879,1441187618577784864),(1880,123617129618052973334986786),(1881,37783174879836731571675161),(1882,12766061180315008196639),(1883,12765664862997775466522),(1884,932341341543014539),(1885,2535581004225145997741678519263246),(1886,7637789812264853913735),(1887,11585118260681968443421),(1888,1139543208419590174),(1889,1121530462734917785),(1890,1121530463808970936),(1891,1121530462734844057),(1892,76171219011314642662637735),(1893,1013428677307007121),(1894,8412728726285708402833),(1895,12618662935181008764995),(1896,14020088509750865256508),(1897,1292583126337929242),(1898,127005875388566),(1899,537320986753730234229943689230),(1900,284752808613717738307371589654),(1901,284752808613717738307371589657),(1902,11409866894),(1903,16107815019),(1904,309519768837001462063827255318),(1905,1049431081818857606),(1906,8412728726838752960665),(1907,8412728728488490205391),(1908,15369683150),(1909,13892706443),(1910,309519770017737215563647942678),(1911,10201194520),(1912,13825671192),(1913,1121530462130839705),(1914,1139547609419391129),(1915,12618469225971206258775),(1916,9150404794861318774800),(1917,828762946549137542),(1918,16644882552),(1919,9298239962829606625341),(1920,8855419025868774957083),(1921,139104327958586),(1922,9298154428528460415162),(1923,206716307021912),(1924,1121528813870317752),(1925,8043744286519219970071),(1926,76167713706561583562072155),(1927,66498483964537087903039633),(1928,1089998117846769830),(1929,1094492919233421465),(1930,8264983604474263158880),(1931,916150590515340939752727003166),(1932,1121529912375025817),(1933,127558852821175),(1934,851283145185796126),(1935,27506087995559712257204238),(1936,1000285777286429109445917474850),(1937,16241279089),(1938,74960116241692341310070841),(1939,810742502202245148),(1940,1080962878159519856),(1941,111829881506892948957519927),(1942,1135026959979126877),(1943,2398324455051618361358),(1944,26297162157928485549760526),(1945,12765664863547799822362),(1946,1581229),(1947,12765628834200420605963),(1948,207262304370720),(1949,125356406562984),(1950,8892357567059663937711),(1951,12802450232314786193422),(1952,12952928362),(1953,10551974491763392094230),(1954,842271548354379918),(1955,8966158076143683952815),(1956,75264044963701557141061766),(1957,8855446079355061403737),(1958,83569393803297),(1959,9150512885652569923662),(1960,1139547609419407541),(1961,9187573055923462529205),(1962,1085491219147350155),(1963,12618009843414642122777),(1964,8486186877131357364311),(1965,8929075414271926919334),(1966,8043483027159472398353),(1967,284753715345052498618726211606),(1968,26297162157928486757777430),(1969,1040450275608486038),(1970,69823878775441777262977166),(1971,1040432130981806131),(1972,86446239585456102966550550),(1973,1035927976699158551),(1974,11409670183),(1975,1116976274834137118),(1976,98967791738910),(1977,68917073685208373128274065),(1981,8117553800061904306330),(1982,68010194907120753219731610),(1983,981868291314892833),(1984,9150666047630171045977),(1986,1080949682677350433),(1987,9150454359204419666040),(1988,8929093430319905046642),(1989,8412728721890614706329),(1990,188030850195478),(1991,963853891262038105),(1992,8486484144393913065499),(1994,1581225),(1995,136355549855864),(1996,842273747645841542),(1997,16643981425),(1998,16644964472),(1999,131956832206944),(2000,15436562490),(2001,16108011726),(2002,136354877866091),(2004,9298167937122211668057),(2005,648580475862655057),(2006,12987070831177367224352),(2007,15436316700),(2008,15436824666),(2010,8375691108107611865245),(2011,1884366),(2012,119857236893723),(2013,1884353),(2017,131956831944768),(2018,1080925489730166817),(2020,8929174493463661822102),(2021,16108011632),(2022,55616380669045303061651592),(2023,63475689917244338323857497),(2024,56825306493165181198278796),(2025,194068164837408),(2028,1035933474257379361),(2029,7084207325725359611937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288453a86e91971 0x10b67db8c7508de 0x22140a58f3f0a8d 0x2fda30dc97b10c6) (w 0x15fc2c88fb708de 0x2a4465d46b9885a 0x190c433897f1112 0x15fc2ca855b0c36)) (q (w 0x114403f844b07f2 0x3e8c216830708d2 0x29cc0d3442d8d72 0xef41d4842d0322) (w 0x165435c8fa3060e 0xea652f87ac860f 0x21840cb82731255 0x6a21dec5951106))) (q (q (w 0xef42ca82731bde 0xdee1bd85e0877b 0x359c74481951e4d 0x377c133826d06f6) (w 0xdee2ca83bd034e 0xc9c5d4803f14e9 0x16342ca81f103e6 0xdec038403f8b22)) (q (w 0x245c320891486f7 0x23e459789ba877b 0xbfc41b442d925e 0x4fc16281388c37) (w 0x1d1e0cb83908d73 0x29d23d1c92b14e9 0x38623d6c59510c2 0x65443248919cca)))) (q (q (q (w 0x321c0c448b19036 0x28862988f0893db 0x297e47381a11011 0x2a4649281a11025) (w 0x209a5bcc6491cbd 0x1c3a5c1c88d0a0e 0xcc06b83bb0ee2 0x48409184c10562)) (q (w 0x324c39280bd0e2a 0x48a019c507031a 0xcc39280150e2a 0x141c0798401031a) (w 0x13dc7d640158606 0x11440308ad88067 0x248206bca0914e2 0xd5c58a41218ef2))) (q (q (w 0x1f0455488e08563 0x1b3c01244018922 0x1c3e32f8cf08983 0x288a3bcc3231b21) (w 0x2a4a470c1910b76 0x2202554c2a3018e 0x227a58ac8f1179e 0x35ba5cbc1070216)) (q (w 0x22845b94c098626 0x321e1178ee298ff 0x24c440e81a11111 0x297e52f88729927) (w 0x24ac40685291c59 0x1ffc40b85289977 0x32ee65d819d0342 0xcde24883370d4d))))) (q (q (q (q (w 0xa4353c641125d 0x1a9e353893099df 0x1244678c1570a91 0x227c3ba80709b23) (w 0xc4c79d4e198052 0x170c10787109c5b 0x227c70c86d10052 0x191c41f4e198052)) (q (w 0x13fc26e4e659082 0x208415088229dc7 0x2a4443f42a19026 0xbc7a282f29523) (w 0x1c404b820915ee 0x38a2793c6d3000a 0x174c17882f3045a 0x211c0ce888c9e7f))) (q (q (w 0x3dd636885c29e8b 0x3dde05580a702f9 0x141048f271d79 0x3c9e2108bee8413) (w 0x3c9a7bcc20900e1 0x2d6c4214f27884e 0x27827c1c8891cce 0x35a27c9ccf713ae)) (q (w 0x143ba4d69800e 0x2c627d3c0710eeb 0x2ca41d64b19804e 0x3ef615580709f67) (w 0x33227dfcccb00e1 0x2182664c005012a 0x2e44958fc1832e 0x22842de85b908ee)))) (q (q (q (w 0x6a428f8ddf0322 0x3f0444144778362 0x24c0384fc19256 0x6c40e38dde9f8f) (w 0xa47eacfc10352 0x1bc3c580689faf 0x1be0468bc50812 0x21623d2c8a10f49)) (q (w 0x6b40c88ecb19a2 0x179e1c481b10bce 0x21840c88f7300e1 0x6c433681ad10b2) (w 0x2d7a336c84b0712 0x33240384b5f83e2 0x3f76324885899a3 0x380a7efc20d1c95))) (q (q (w 0x18527f0c5ef045a 0x368a117c3f5045e 0xfd63cd8a870ede 0x16e26d1c64110c9) (w 0x33da772c5bb1dca 0x38946a24fe394ae 0x196c4674e259c56 0x233e1e28d231a5a)) (q (w 0x927f2c2e70761 0x273c6314bab9756 0x2eae0128bab1652 0x3f92631c51d0b79) (w 0x3a7f2c3c51a6a 0x338a7f3c37906fa 0x35cc003802f1c7e 0x262271fc5c31a16)))))) (q (q (q (q (q (w 0xf147224f599eb2 0x20c4514e459a5a 0x1eda7f4c18d0312 0x70c2414feb812a) (w 0x3d1470388208907 0x19044df467f8cfe 0x3fb636589c69e8b 0x25ba0ecc36b03b1)) (q (w 0x14443294fef9ec6 0x26fc467811a9fe3 0x237c4d88641158a 0x3fce04a89b90b86) (w 0x237c11e800b000a 0xe3c4994ff592b6 0x2ae417f8fd29fef 0x41c082896f11fa))) (q (q (w 0x1d044e28119108a 0x271c4c089330ac2 0x1b3436983511f12 0x343413880c7069e) (w 0x190473b89bf0f0a 0x26e446f895b1362 0x138403f8e388233 0x1ebc3958a87031a)) (q (w 0x38e627f8ab90f72 0x27147fcc25d1a89 0x39142b0896f1c72 0x1b344e386d31302) (w 0x256c4d88641137e 0x4644dc85c301de 0x3fd446f80f11116 0x17c432d89be8233)))) (q (q (q (w 0x256c4d886411632 0xb401789b90b86 0x2c7f9895a9633 0xe8271cc8df047a) (w 0x2bdc7f9c44f0bd2 0x1fc5264ff584ca 0x24cc4458ff51ff7 0x33ec4df8f8908de)) (q (w 0xd444ad89b10c82 0x237c1a786cd0da6 0x4644c780ef01e2 0x31c68689b90b86) (w 0x14e27c4ce390f0a 0x180c66b8ee70256 0x10341d083ab0842 0x11bc141825f089e))) (q (q (w 0x26c43208e45137e 0x4644c789a312b6 0x3e2471c89b90b86 0x46636986cd11be) (w 0x251c0c682930311 0x46658c81188527 0x40a58cc30305b9 0x26e432089bf04e2)) (q (w 0x3c8c4df410391be 0x18cc3a187c699af 0x9d47fb4237846e 0x12403588cc8e87) (w 0x5d41a18547048e 0x12638e875d154e 0xb3a035c5071a09 0x7247724247864a))))) (q (q (q (q (w 0x23364b985bc8f8f 0x1bba3a1c74311bd 0x11ac59485990d3a 0x35844d1865912b6) (w 0x196646f827104d6 0x393c4e2861b11f9 0x19e416386990582 0x186e46f86ef1362)) (q (w 0xb6a34ec5990ddd 0xc6c69d42938526 0x40442288fd1a1e 0xc6e46f80ef01ea) (w 0x13fc4e283251e11 0x34162d184f71bba 0x2bda69dc2bb1525 0x340a6b0c45300ce))) (q (q (w 0x13fc5d84d038416 0x385c04181509763 0x233c757896f03ce 0xe4417a8d0f11fa) (w 0x1ee41b4876f0e56 0x251c45d8fad153a 0x170c44580f11342 0x26c408182ad12b6)) (q (w 0x9dc40f82751266 0x237c4dc8641137e 0x34147f741518ac2 0x26c4081895b09ee) (w 0xda64dc8641137e 0x377650582611a59 0x1c945408d7509c1 0x3c403f8261031a)))) (q (q (q (w 0x37744b7831b06d2 0x237c2e1895b0232 0x222c08181f51346 0x2c042d64d759362) (w 0x275454087af09c2 0x5444e34b018e4a 0x62436986cd1302 0x25bc18d8d751602)) (q (w 0x268c08c83691bba 0x170c44580f111be 0x26c408181f512b6 0x15bc4b385ac8233) (w 0xd643b68a9d14aa 0x26047f6815199fa 0x22ec58089e11fd2 0x256c07889a1128e))) (q (q (w 0x9dc40f82751266 0x341408c891911be 0xc6c4dc8641137e 0x26c4445810303ea) (w 0x186c32b85f086d3 0x16a432c83b30ab6 0x2a043d789c709c2 0x27541a88359159e)) (q (w 0x9840c68a4d0e4a 0x341418d836900fe 0x7d42e1888b01e2 0x9d449989b10206) (w 0x237c4dc8641137e 0x233a08cc1191232 0x4644b783c516ea 0x256c4d88641137e))))))) (q (q (q (q (q (q (w 0x46646f85c31372 0x25bc5ba88cf12b5 0x357a1b4c5c311be 0xf144ad461b810a) (w 0xda666b896f06d2 0x9240298415046d 0x1d9c3d08bf90a8e 0x14a4434423799fa)) (q (w 0x27547918bb7137e 0x4644c780f11346 0x237c13a8f448493 0x76449946599372) (w 0x12ea0ecc8690cb2 0xecc0a281470f22 0x2a1c22881891736 0x1d9c03f808313aa))) (q (q (w 0x21a40ec838f149a 0x24cc07889471176 0x4644c7846f0cb2 0x40c0fa831b12b6) (w 0x9dc40f888b06d2 0x237c4dc8641137e 0x27543a58292828b 0xe1417e83910ece)) (q (w 0xcec0a281bf108a 0x24cc08c898f01e2 0x7d418d82ad0cb2 0x51644583690206) (w 0x7f41328f55163d 0x51e3aa838500fe 0x6fc3b38acf0e85 0x24640a388450492)))) (q (q (q (w 0x4644c780f1028a 0x256c32c893311be 0xc6c4dc8641137e 0x222c1b4810303ea) (w 0xbd45f08844828b 0x1f2c3c28e0b1726 0x36d46678657138a 0x23f41058a47041e)) (q (w 0x256c4df846f028a 0x263c07886410206 0xda426d88df0232 0x196449989b90b86) (w 0x11bc6a28c46828b 0x136c08c898f1e8a 0x333c0a289b906d2 0x51e46f85c30416))) (q (q (w 0x2e4c23787cb0f09 0x51c3208103137e 0x82c667895b041e 0x136c46f8119131e) (w 0x51e4dc85c306d2 0x306431f8a7f1389 0x107c2dd84f71a36 0x26fc0fa846f14a2)) (q (w 0x268c320810312b6 0x26e408c898f01e2 0x23f40a286591266 0x7247c540f1828e) (w 0x3c607889b08207 0x4661d2863516c1 0x29220a2ca111249 0x23220a3c6a90c82))))) (q (q (q (q (w 0x51a0ecc02904be 0x170c49785d905a2 0x66c60a42498052 0xc6e2278d828527) (w 0x19c1248e030cb6 0x82c5a381d9163e 0xa446485c3148e 0x51449b41d98696)) (q (w 0x20c436686d30a0e 0xc541898923126a 0xa411e8d71169a 0x4145b6414585ea) (w 0x8f6014824303d6 0x19c32d805f0635 0x5145238fe1047a 0x2a4c727802f1432))) (q (q (w 0x170c5ba83b303b2 0xa4464820b01e2 0x2546be405f8492 0x232402f8ac5125e) (w 0x141c5d641458052 0x414491883110ee 0x35bc0a281ed021e 0x380c13b826b101a)) (q (w 0x82c5ba83b3126a 0x1fc2e1879319f6 0xa4464805f158a 0x24bc2ec82d1028e) (w 0x24c202fc0290b86 0xaec72181458c82 0x24ac02f8d0f1526 0x17e014892f1192)))) (q (q (q (w 0x38946e584471585 0x51e7a98603063a 0x141c3598e0509c1 0x33bc4988147126a) (w 0x63439289e91502 0x41417a88310336 0x2a4c727892301de 0x21dc44f82a30bfa)) (q (w 0x23244958097012a 0x390a0a3c05f0052 0x360a0ecce4f0532 0x51e014880d028e) (w 0xa1c10382251e8d 0x51c562824f00be 0x45211ec0291192 0x19c005800516a6))) (q (q (w 0x1cac0c688768493 0x14440da85ad0f72 0x1a120dac02908b2 0xa449584c113ea) (w 0x24840da8927022a 0x2c03180590492 0xb144b1880d000a 0xc4c4188f53126a)) (q (w 0x2a4c077892b03b2 0x8f41388d6f0532 0x82c0a38ac5049e 0x6d601488c900be) (w 0x6d411ec6d1163d 0x17c464820b028e 0x21449041478052 0x8f603f823c836b)))))) (q (q (q (q (q (w 0xc6e01482251811 0x393c6fd8673040d 0x1412781150636 0x82c02f823d0016) (w 0x23240a3807f158a 0x8746fd431b8052 0x2324562805f1526 0x8f4002831b0052)) (q (w 0x82c0a3807f00be 0x6d210ec0291192 0x8a45618877078a 0x21443b41b58052) (w 0x2a4c5a682491242 0x6d46b782991e26 0x1fc562824f043a 0x2324105880d028e))) (q (q (w 0x5120a3c05f0052 0xa449788c904ee 0x9541c34147828e 0x8761308070836b) (w 0x8f603887751051 0x197c2e1821d1a59 0x20d428a8e651eca 0x32dc11e4249907a)) (q (w 0x31c211ec8350da2 0x9d40c888311646 0x190403888430d0a 0x108c12480f1047a) (w 0x399453884090842 0x211c5b284f71082 0x20f441a816d0a3a 0x926777823d8a2a)))) (q (q (q (w 0x1bba127c6cf01e1 0x2afa18dc3510cf2 0xda61ac856d029a 0x235a260c6d101e1) (w 0x1714661463f874e 0x1a161e280d68cb3 0x9247328ef108de 0x1b3e1448e4e8493)) (q (w 0x21021f5c3eb16e5 0x16542dc47438c82 0x1d0e3a188428f0b 0x280c67b42498492) (w 0xfac012481f86b2 0x15742af88a487d7 0x21a67a6883a908b 0x222e404808511d5))) (q (q (w 0x22ee410808512b9 0x260a464c57f1a99 0x138c24888390a0e 0x18d437748d789c2) (w 0x3cc12448df8b22 0x2466079882e91fb 0x3eca491c46f089d 0xf9e30983a707ce)) (q (w 0x3d82309c6c901e1 0xa2c1a046c98922 0x39b40c7428b86b6 0xd6e08081571e56) (w 0x7247ec8fd17d9 0x24ae27b851d0f82 0x2702499c2751f39 0x19466549478c82))))) (q (q (q (q (w 0x256e60883c50f6e 0x211c4c88f731041 0x6440c98199032a 0x26424b7c86b134e) (w 0x27b41fc85631c3e 0x270426084911d6e 0x1c8c55389bb0c82 0x25c447f81011826)) (q (w 0x1bdc4d98c111526 0x2234435898312de 0x31c066815b02ca 0xd9c37d49818286) (w 0xbec17b8491017a 0x24d416f84e3071e 0x24cc3818a810ece 0x304c519872513aa))) (q (q (w 0x23fc0fe83b30202 0x260c435826508a6 0x194155897112de 0x22340b3815f012a) (w 0x269473b87b712b6 0x2f619d8143117e 0x1b8433086190a85 0x38c43d087f30dbe)) (q (w 0xe3c1b987670ed2 0x24d41a882551e4a 0x1b4407889831f0e 0xb7c16e89bb0da6) (w 0xdd43b389c90e96 0x9540fe8e13071e 0x3e1c49a835104ca 0x2934446437591fe)))) (q (q (q (w 0xd441ba893380fe 0x3bf21bacf87126a 0xdd4499895b958a 0xdd61a88f87126a) (w 0x1edc4c0829f069d 0xdd44ad8095012e 0x190413589c09267 0xd3c4dd829b1c26)) (q (w 0x18842a1495b86ea 0x124433386690db2 0x233c49a8971071e 0x1d9c32089c104ea) (w 0x1d343a587a70fa2 0x33240fe82df0ea2 0x23fc4ad87b71b8a 0x3c42e189bb1266))) (q (q (w 0x27241a782890da2 0xdd436989830d9a 0x25c018845686eb 0x1b4c1ba80050ccf) (w 0x33cc73b8efc86eb 0x26044998261017a 0x3fac132493386ea 0xdd44c0893308ae)) (q (w 0x366c1388f9686eb 0x115e5e082610452 0x25c44b7810106e9 0x2bdc70983c506e6) (w 0x24ce369845704aa 0x3bc0808ddd12e1 0x24c41081a106ea 0x24d472788ff1266)))))))) (q (q (q (q (q (q (q (w 0x115c4d38f87068e 0x26cc36885c30016 0x19fc4b749338dee 0x40449a83750342) (w 0x2ef4709897104ce 0x23fc68680d10536 0x26cc4998e47069e 0x1c22b89a70dee)) (q (w 0xcc233fc9810016 0xa7c14d8e1304ce 0xb0c12a8e12853f 0x115c33f829f069e) (w 0x1eda14fc88d1302 0x2f477e43318cce 0x196c6e640bd853e 0x2232333c5ed08a2))) (q (q (w 0x26440dc83750202 0x9d42378821126a 0x190403489c1014e 0x25c410588ff088a) (w 0x115c2e18667078a 0x25413280bd1f4a 0x1b444dd829f0662 0xe844a340a78da6)) (q (w 0x199c64c80a7089e 0x2541328fa50416 0x1b444dd85c30662 0x115c14f86cd0da6) (w 0x2f65a2825f014f 0x37c0be8d9518c1 0xa7e0fa815b06e6 0x123a198c5911191)))) (q (q (q (w 0x147c76587a5004a 0x3f040e38d8286eb 0x115e0d881a91bbe 0x146e6e5851b1c49) (w 0x179e22b81970bcd 0x8bc30a822d0281 0x8be5c38920845b 0x64476585e71355)) (q (w 0x123a2f3c1b11bbe 0x14bc6ef8fc10172 0x179e0d481b10bce 0x115c0cb8da30265) (w 0x179e6ef83950bce 0x1cac54384410e89 0x110608087b90f5e 0x185655387f30eed))) (q (q (w 0x199e72782991ee1 0x9a413780451ee1 0x20640d0892c808b 0x223c51888748cff) (w 0x3e0c49846d190ee 0x61c2158e7a8def 0x1ffa215c2c50586 0x209a3bbc803033a)) (q (w 0x6ce3bb81b30342 0xd023bbc4911c39 0x345a1a0c15706b2 0x3c23d2c40b19c2) (w 0xa6407844ab8956 0xa7614e80f08533 0x3c2348c69101e1 0x1a4c07846958d2a))))) (q (q (q (q (w 0x19de33b80f08d27 0x1a9234fc65f0d3d 0x197c2e146a58cbe 0x19c633880f08b87) (w 0xaa2339c67301e1 0x197c25b42a98cbe 0x128625080f0896f 0x3c2252c4a501e1)) (q (w 0x197c25844a98952 0x12d632f84b48963 0x3c225cc65f0971 0x197c36a44af895e) (w 0x1a8632f86a08dab 0x3c2153c65f054d 0xa8c078468f8d1e 0x1ffe32f8b368547))) (q (q (w 0x3c2401c65f1959 0x3164078493398b6 0x256e32f8ab2928f 0x231a08bc65f022d) (w 0x197c67148c78cbe 0x153e32f854e9303 0x3c24c7c65f1c5d 0x2a6c078468d8d1a)) (q (w 0x88e32f82229343 0x3d6a2c3c65f0b0d 0x197c76749a38cbe 0x11fe32f847e934f) (w 0x3c24d8c65f1f91 0x197c01b495592aa 0x26ce32f8b46806f 0x2cf2012c02501e1)))) (q (q (q (w 0x197c62849b98cbe 0xee632f83b8937f 0x3c24e2c65f19cd 0x3d4c07849c79a42) (w 0x280e32f8e5493eb 0x2e2a508ce5101e1 0x197c7884a198cbe 0x216e32f885a9467)) (q (w 0x3c229ac53501e1 0x17f40784a49996e 0x29fe5d580f08bfb 0x35a254dc65f1831) (w 0x2aa40784ab38cbe 0x2afe32f8dea9553 0x2cb2567c65f1c7d 0x197c02f4b2d8cbe))) (q (q (w 0x7660ec80f080bf 0x3c232cc65901e1 0x197c68543eb87d6 0xdd61ba80f08cbf) (w 0x3c228dc51b01e1 0x199c0784b379e32 0x199e77c880c81e3 0x245a59ecc7f091d)) (q (w 0x339456c4a17942e 0x12da5a3c00b000e 0x19044214b6199ba 0x29ec54f88411d8a) (w 0x5342b6896494f7 0x9bc134800c92cb 0x2db63a58e58953f 0x260a567c20b159d)))))) (q (q (q (q (q (w 0x19ba5c3c97509fe 0x37c0c24b8b84ea 0x2eb632b85ee9757 0x195c5f0c25d0bdd) (w 0x2fe6074818497db 0x8fc7db85c317d9 0x3026537866f04a6 0x3edc2e18bed0481)) (q (w 0x302412186cd0c76 0x3f7462e4bed84a6 0xa646d34c098ada 0x130411f82711862) (w 0x306612986130c76 0x311e5f6824f0bd5 0x248213ec35904f9 0x3a7c324895f1462))) (q (q (w 0x1d9c13a8a319a7e 0x184c31d84c1047e 0xd0a628cbed04a6 0x34fc118816f04fa) (w 0x94c31d823f0c92 0x184c74784c1049e 0x55c443427d97da 0x9d46c183590686)) (q (w 0x94c31d823f0462 0x184c74784c11a7e 0x9f63ad827d17da 0x1dca623cc4718a2) (w 0x2ad417f82750b42 0x184c129863b047e 0x311c17a8c190982 0x14d22d0cb4517da)))) (q (q (q (w 0x1d9a29ac9f50b8a 0x395c17a8a3104fa 0x1a447fc86031d8a 0x168411f82711862) (w 0x130430982530c76 0x93c2f58fb717da 0x2a4c785423f97da 0x97c120427d81de)) (q (w 0x1194211878b089e 0x90611f82531606 0x13fc55c8a9711a5 0x1ef43c545a18ac6) (w 0x94c12086cd0486 0x10a46464241847e 0x8fc1208de70c76 0xb643f6423f84a6))) (q (q (w 0x3bd438682f5063e 0x184c3668c210d82 0xb7c17a8c228483 0x278c14682d90086) (w 0x2e4c06d88c1152a 0xe945dd8e0303da 0xc5c2fd425389ee 0x238408085bb072e)) (q (w 0x55c50f818f0322 0x184c12082528c77 0xc54687424189ee 0x9045a78e5d1ba2) (w 0x2a0446984f70b6e 0x1c9407780f50e06 0x12440ab863b1ca6 0x278c67d8ac110de))))) (q (q (q (q (w 0x29c40b98aeb077a 0x1bac36586cd18ea 0x184c2e186e50dd2 0x1e3c03f8bef0c72) (w 0x112c1d985d50756 0x1b02120c4290846 0x3a14080832b0522 0x55c01484911ca6)) (q (w 0x2b04701828702e6 0x21bc4f18cfb14e2 0x170c5758c75077a 0x7f422583b300fe) (w 0x18e4214878f0482 0x1b342ea83ab0846 0x90630986e50d96 0x18f2129c6cb10dd))) (q (q (w 0x1bba120c24104b2 0x2bac3e587bd139e 0x268c60386a31a1a 0x17dc66782f105d6) (w 0x96636686130b86 0x156c2cc8fb90a89 0x2c840ab8ac085e3 0x1b341de861304a6)) (q (w 0x8fc39b82408853 0xbc421483510dde 0x2bac1de866f0522 0x96412986cb0d9a) (w 0x1e6c3ca8707154e 0x333c35a83b311a6 0x13dc2e185ef0bee 0x94c36681730922)))) (q (q (q (w 0x31d43548d310c26 0x36e42f78c748483 0x90630985c30482 0x35bc73c81b710d1) (w 0x9663228906836f 0x90463a8d2d0cdd 0x2e42120c6130b86 0xe9429e42f18926)) (q (w 0x124e6f788088853 0x202229ec1c9169d 0x64c439454596aa 0x23c42ca863990a2) (w 0x23c231dc82d197a 0x23d40cc81950926 0x23c2249c63b10e6 0x21442ca863d99da))) (q (q (w 0x9e418b46a38926 0x2984473837f072e 0x21442ca86a31012 0x124e0c8863b0926) (w 0x18ee5308b5511cd 0x20b2351c8f51bde 0x1f6231cc6a30c72 0x239c635837f16c6)) (q (w 0x21cc0cf819d11e2 0x23d4351882d0c72 0x360231cc4930322 0x16e41cb8ba90262) (w 0x68c1bf882d11e2 0x23d44398a5f0336 0x18e440484930322 0x124e13688c486ff))))))) (q (q (q (q (q (q (w 0xdfc428819510e5 0x15121bfc6391012 0x15164288873032a 0x21442a28aa511cd) (w 0x18ec47a8e070a8b 0xe5c2498c728c73 0x18ee2a281910927 0x21cc0d1871f11e1)) (q (w 0xc5c1be818700f2 0x15140c888f50c76 0x18e452f86391012 0x61e31c8a5e80f3) (w 0x18ee18b82671189 0x64424383ef0282 0x23d44e78639030e 0xc5a243c079084e))) (q (q (w 0x12141f7814104f6 0x15140c884870a52 0x23d44e781870c72 0x202218bc079084e) (w 0x23d418b8d470c7a 0xc5e03c86390a8a 0xc5c31e85930205 0x151447a8079030e)) (q (w 0xe5a03cc6391012 0x6442dc817b0c76 0x21cc0d188f114be 0x151403c86391012) (w 0x5ec098849282f7 0x1e431c819114be 0x14c459b40798a8a 0x20240cd88728263)))) (q (q (q (w 0x16e42de8c7908fa 0x20b42a2819111ea 0x23c20bdc29100f2 0x1e4416817b197a) (w 0x5ee0e18ecc80f3 0x3a6a0c3c07918cd 0x37d218bc1c51be6 0xc5c63c859308d2)) (q (w 0x2a242604317838a 0x20b451a801d169e 0x3ad44e8442791de 0x357c3b3807f0f42) (w 0x21cc21388e5030e 0x1604480846911de 0x156c2ca8c790b26 0x239c47f807911ea))) (q (q (w 0x2d0466641879646 0x7142de44278522 0x109c63c818708d2 0x16e20c3c8f50522) (w 0x8c0c344279a92 0x23d42de8c7d037e 0x2ad42378cf90522 0x22d42134485999a)) (q (w 0x92243c1c50f92 0x36cc21344938b02 0x23d40c381bf1dca 0x151665c8cb0830f) (w 0x53451683570935 0x25f4432892f122a 0x18ee62186ae8c73 0x18c4370463d85fe))))) (q (q (q (q (w 0x1a8e7ec89888c63 0x1ad61c48191083e 0x184a372c0f31109 0x1b9648986e51cb2) (w 0x1b2c1a889ff12f5 0x195c37788850dd3 0x1b9447b8cff062a 0x16a42ad86cd1226)) (q (w 0x1d9c3b6874b14aa 0x19246ff84f70722 0x3a2c34c8fb70d6a 0x39a4496826b04e2) (w 0x1bba372c9ad00e2 0x2b3454e46e98dd2 0x156c18385991312 0x1b3444289130dd2))) (q (q (w 0x23dc67f86570c1a 0x13dc4cb82f505fa 0x3edc35a86491bfe 0x9ac1388e8b0d32) (w 0x1c463a8e69125a 0x3e4475b46e9935a 0x184c1fc89130702 0x1b3446f897b12d2)) (q (w 0x2dac389851d1c6a 0x1d9c4c487a1083e 0x265c37483910dca 0x3edc35a86491bfe) (w 0x9ac1388e8b0d32 0x1c463a8e69125a 0xe0434e46b5935a 0x244c4bd8c8110c6)))) (q (q (q (w 0x2ca44c486351672 0x14cc67585250d9a 0x1ad441f852b0a62 0x9c41358e8b0d32) (w 0x39a46ff892d09ee 0x192463a8fb7132e 0x2d42299c9ad00e2 0x2eb46cf8e0b12c6)) (q (w 0x184c2e18e090416 0x13dc27f8b588d3b 0x21dc59a865b18e2 0x98413a81730bde) (w 0x16cc76086cd119e 0x170c6508bac8d6b 0x385451146e58c26 0x1ad40c8841f0dd3))) (q (q (w 0x1a742d98d670dca 0x184c2e182710126 0x6c41c081828d3b 0xc84193800c8307) (w 0x22ac0d180108703 0x17ee2fd80708d6b 0x359a372c10b1155 0x1ba413386eb84da)) (q (w 0x195238fc87104e6 0xcdc43546558052 0x20e239bc85d10a6 0x1cdc0c9882f0802) (w 0x11f40e5823509ee 0xdfc47e81a70322 0x1b342b283190052 0x15fc2ad8a750352)))))) (q (q (q (q (q (w 0x64c43041cb8632 0x36746fa4235907a 0x16342c882350396 0x72e0c881a70632) (w 0x72c2ca85fb1ce1 0x39c42ca871f0397 0x1c7e0d482358b2a 0x3dc403811f0801)) (q (w 0x15943668875029a 0x69c425847d1bea 0x2e4441882710fe 0x156c0c8857f0b22) (w 0xa41bf82350396 0x6ac440411f8e3e 0x47e0e58235023e 0x349a0a6c37b0725))) (q (q (w 0x16f44a984810c8a 0xcdc2b2851f1d96 0x1f344bc86cd0e1a 0xfc6f781f903ee) (w 0x15fc2c8858d0ab6 0x1e8c014837f0322 0x47c45087ad032e 0x53408f88a10172)) (q (w 0x124455587c0807f 0x38cc3e18ca6823f 0x23fc47488f31d52 0x8a470741ab93d2) (w 0x8d615e82a68397 0x12c215ec67b158d 0xa345ff437b8992 0xdfe27b82910f82)))) (q (q (q (w 0x3c2461582c71c49 0x1af2163c27104d6 0x1d244c84401955a 0x9c45bc8e6288fb) (w 0xbfc1c6457f8cde 0x376c3208f4a8b1b 0xe3c3b38a8709c2 0x1cde1d5869e8e3f)) (q (w 0x1d2633d85f90d5d 0x171a3c7cc091d1d 0x1c3a3d1cad50c92 0x24da317c62f18d2) (w 0x3cca3d6cacb16ae 0x29144a947bd8ada 0x1f3613a899e8f93 0x2ae23ecca05133d))) (q (q (w 0x266a403c58d14ae 0x2186745883d8c8e 0x190c32587c9133d 0x1f622eac5d50ba6) (w 0x3c923e4c99b0c82 0x3ba23ecc2f515ca 0x34d41e747c98f92 0x1ab21e7c7c90baa)) (q (w 0x18144cf45d589ee 0x359c0fe89ca8c0b 0x348c3a585ef0e66 0x20f42bf8767132e) (w 0x9dc40b81b90722 0x7e40f98d6f0ba6 0x17441e7898703ee 0x7cc6b782d10fb2))))) (q (q (q (q (w 0x21820dcc1f703f2 0x17440dc88f5148e 0x7e40fb81f30ba6 0x13fc32941b980e2) (w 0x6e430241f385fe 0x19043e680708373 0x37bc0dcc1b91336 0x377c08181a683ef)) (q (w 0x3f6c45541038372 0xf3e511808d03f3 0x32c2e8ce0900e1 0x130436984b88ba7) (w 0xeac0ef8af08c0b 0x42418f80f10372 0x60c02240f19bf2 0x30dc5d28dbb1446))) (q (q (w 0xecc078888d09fe 0x2b1422a8d6100b2 0xa407782ab0f96 0x35dc4408df910fa) (w 0x32c25c84b3074e 0x37e403880951b62 0x190432d8888808b 0x221c12785c30bde)) (q (w 0x2b146fc80450f16 0x36c40658e090416 0x1141048114808b 0x3de408a40458196) (w 0x3d5456040f18196 0x60e0388e09158a 0x32c6d880f11bf2 0x77c022807083bf)))) (q (q (q (w 0x18fc05c8dac808b 0x2ac43b28ac10372 0x77e02284e70196 0xa02155c40b1f7d) (w 0x77c2648b410306 0x1142738ab10eca 0xb9451941838196 0x3fc20efc74f0d82)) (q (w 0x22240ef888d1ede 0x39c44408e4910ee 0x1284265810d0052 0x1142738183074e) (w 0x158c2d385aa83bf 0x19422a817f1096 0x114c22883f900b6 0x13ac24585d303a2))) (q (q (w 0x32c2738ab10eca 0xa40c18e711102 0x21fc26484cd021a 0x36220c1c045093e) (w 0x1d94275818308e6 0x32c02284e71562 0x283c24b418383be 0x2b040efc1b90c7e)) (q (w 0x139c55887650306 0x11602284eb0196 0x60e0658d2508a5 0xa060c8817f1bbd) (w 0x169e77d82f515ad 0x1fc7df889f0366 0x2ac401480cb01de 0x1140c1810d09ce))))))))) (q (q (q (q (q (q (q (q (w 0x55c769418388a6 0x6cc5e682488ba7 0x174c4f047339446 0x1d3e37188ac8ba7) (w 0xb9463a846f19b2 0x344c0338265158a 0x60c22882e700e2 0x6e406584e71562)) (q (w 0x1842d3889e8f93 0x3bc39987c900fe 0x2ac402280290196 0x169e0c1810d09ce) (w 0x32c2738ab11125 0x1cce2d380cb1a4a 0x3b723e4c5bd1ce1 0x1ccc2d3808d05ca))) (q (q (w 0x1cce0c1873300ce 0x114423987ab18e9 0x60c03385a7011a 0x139c55887331df6) (w 0x3c607881838196 0x32c07881090efd 0x17dc7bc81e081e3 0x3c647180cb01e2)) (q (w 0x4260dc85811dc9 0x3f5c08483cf08a5 0x64400280290816 0x1b47de817e8213) (w 0xa42f381911446 0x17402a8280879f 0x16c032817e80ab 0x6442dc83ce8503)))) (q (q (q (w 0x33546bb84b3099a 0x174c48641098212 0x2d0463a43cf92ea 0xb9436186e3079e) (w 0x2b141328eb91baa 0x1424580ef0f96 0x33540228dbf0212 0x12cc26583a71aee)) (q (w 0xfe406581830c0a 0x186078806100ce 0x1c2084c1bf0501 0xaac0788fbf00c2) (w 0x196c713406181e2 0x2fc44d98071148e 0x63403f844f0b86 0x288a078c40b01de))) (q (q (w 0xa407881910b72 0x60e4d98e2681e3 0x18742e18aeb17e2 0xf443cd872b01e2) (w 0xe9c26384c909c6 0x5cc12784b50ffe 0x11424580ef0c0a 0x32c01781150766)) (q (w 0x315a078c06109d6 0x130423042ab8376 0xb960c481430556 0x1eaa2d3c4c102e5) (w 0xb942f382ab00c6 0xa4271879b0e56 0x122c1d984cd011a 0x12cc1d383d10b4e))))) (q (q (q (q (w 0x206a172cd770972 0x6840a345a78c82 0x169e0148c930b4e 0x6fc0bf80591589) (w 0x11840a1807f00e2 0x169c5418189031a 0x122c5a0860502e6 0x12cc2668d7719aa)) (q (w 0x18163e580708b4f 0x762361c3a715e2 0x25456282711c5a 0x169c0dc86c300e2) (w 0x12e41d383d105ca 0x11407780f10966 0x32c01781150766 0x1182078c06109d6))) (q (q (w 0x2eec03f85e71602 0x2d0472980571156 0x3bec1c38e030252 0x226c309815717e2) (w 0x133426584c107a2 0x12cc25c88a9074e 0x122c0778cd51aee 0x4541d980450052)) (q (w 0x294c0f081e911c6 0x3c40f681eb09d6 0x15e0658061005e 0x7c4f8807f0f55) (w 0x7a40ee87b71776 0x6940f681eb14a6 0x3bea0eece191156 0x77624581dd063e)))) (q (q (q (w 0x18242658b731dcd 0x37dc525828f1aa2 0x454078805703ba 0x11403084eb005e) (w 0xa3e0dc80ef0196 0x2dcc5a0812b1dc9 0x1dfc0dc83bf1c06 0x78402b81dd051e)) (q (w 0x45407888e303d2 0x11403084eb005e 0x114a022c0cb01de 0x46c013802f0aaa) (w 0x272202bc0450196 0x2b2c48140619f52 0x103422940f18f5a 0x46c013802f000a))) (q (q (w 0x15c25983ab008a 0x224466940578196 0xbf47704115879e 0x77635a87648257) (w 0x170c4718d2d18e9 0x13ac24f84970956 0x13ac7df81b900ae 0x2bda0f4c55500ae)) (q (w 0x3584132428f804e 0x312420e8fe485cb 0x139c06b85d911c6 0x2ca4560438789d6) (w 0x13ac27380d70942 0x35e0dc80571b62 0x35c2e188cf1581 0x35e02b80451b62)))))) (q (q (q (q (q (w 0x3ec21e7c5c3119d 0x33ca20ecfa10ba6 0xf3c10a80951ac2 0x174c43744ab9a12) (w 0x85208ac1151afe 0x3a4c39442118422 0x8141348223001a 0x6e401682111992)) (q (w 0x45413981b0840b 0x1941558211040a 0x2bc4046845307f2 0x44c5fb84550956) (w 0x122c0778d09005a 0x32c42d80d7008a 0x132426683ab0b86 0x15c27384eb1006))) (q (q (w 0x254172402d83d2 0xb40f484eb00e2 0x2fcc3bf408d80ae 0xeac065808d081a) (w 0x7a427384eb1006 0x170c02b802d1a5a 0x2363428c74805b 0x3f941f686711a45)) (q (w 0x77c63a85d9012a 0x139c04680710942 0x13ac01684a103be 0xa3c3bf408d80ae) (w 0xe1c0f484eb0196 0x15c01684a1011a 0x9c624877e805b 0x9e02b84e70196)))) (q (q (q (w 0x9c57b8adb08a1 0x6e4016805709d6 0x5b42a5844c804f 0x114a046c1b9093e) (w 0x15602a8ddf0212 0x88c5608cc90839 0x1542dc81290e52 0x133426587c70b86)) (q (w 0x5b423780b50942 0x11441fc846908e2 0x1c404a8ccb011a 0xb401380050226) (w 0x11402b84e709d6 0x6e4065848b01de 0x12cc25a824e804f 0x240c3148936805b))) (q (q (w 0x2154493892f1262 0x13a428c8a0c808b 0x171433b40558372 0x2aec708807080af) (w 0x32046c1b900ba 0xde41be80d79f2a 0x27bc03981bd02fa 0x46c093808d0372)) (q (w 0x1ce01480050226 0x92046c1b9198d 0x2345d34109896e 0x14089812d044e) (w 0x2c241c041158052 0x44c0de81150282 0x6e40398029000a 0x38c79a80d6822b))))) (q (q (q (q (w 0xa40028113022a 0x89c0a040d78372 0xdf404681770702 0x2e9a046c1b9037a) (w 0x1c40dc82670702 0x44c03980d7011a 0x120a039c029000a 0x19ec030408d8372)) (q (w 0x14206bc6af0d66 0x25f44a188b31e5a 0x49e0dc83b0822b 0x29d2094c1b914e5) (w 0x6e44f7412d8372 0x5b60dc816c82ef 0x281a0efc1b916c9 0x6e423d41e98372))) (q (q (w 0x8460dc8a0c840b 0x2ea210ac1b916d5 0x6e400742278372 0x360dc800c801f) (w 0x2ed2004c1b90011 0x6e4672428f8372 0xe1e0dc89ce8557 0x33aa1d8c1b919c1)) (q (w 0x6e463e441d8372 0x11ee0dc88b4889b 0x336a241c1b90b31 0x6e45b444ab8372) (w 0x12d60dc8a0a8967 0x2f92265c1b91179 0x6e46b144cd8372 0x13960dc84e489cf)))) (q (q (q (w 0x36b2274c1b91b39 0x6e453544eb8372 0x15560dc8b288a97 0x2d22ccc1b917e9) (w 0x6e470840b58372 0x17160dc8e288b4f 0x2dba27ac1b909e9 0x6e453146298372)) (q (w 0x123e0dc848e8ce3 0x398233bc1b91c0d 0x6e47b246858372 0x125e0dc84968d6b) (w 0x75a2cbc1b90b2d 0x6e44aa41d78372 0x1b8e0dc89da8d87 0x2dca399c1b91695))) (q (q (w 0x6e471047ad8372 0x1f660dc8c788f9b 0x11e2196c1b90659 0x6e470744798372) (w 0x200e0dc8bc28fff 0x296a40bc1b91661 0x6e4294483d8372 0x216e0dc89728a53)) (q (w 0x71a430c1b91be9 0x6e479d41c78372 0x11b60dc846c90d3 0x3cf2438c1b91c55) (w 0x6e4655487d8372 0x22160dc894c9107 0x2dc2450c1b91e91 0x6e460048b58372))))))) (q (q (q (q (q (q (w 0x2fe0dc80be917b 0x390a460c1b9155d 0x6e465f48c58372 0x23860dc8f7291bf) (w 0x2332471c1b914fd 0x6e454d48cd8372 0x23de0dc8e2491eb 0x3f9a489c1b91dcd)) (q (w 0x6e4772492d8372 0x1f1e0dc87c6929b 0x2cf220dc1b90835 0x6e41f349538372) (w 0xdd60dc837487cf 0xfaa4aac1b91659 0x6e40ec43eb8372 0x146e0dc851a83b3))) (q (q (w 0xcc23d2c1b90f49 0x6e446443318372 0x18fe0dc863e9193 0x2a7a4b9c1b9168d) (w 0x6e453649798372 0x5ee0dc817a92f7 0x109a18bc1b9062d 0x6e424344278372)) (q (w 0x25860dc8960890f 0x72a1c0c1b90701 0x6e416341cb8372 0xb1e071817c8373) (w 0x3a524c3c0f71631 0x2eda4c4c98b04ea 0x65c08080a113ae 0x99c55d86ea8143)))) (q (q (q (w 0x3ee41b180488dd7 0x6b24cbc56d12ca 0xe7c64841ad960a 0x192449c499b873a) (w 0x268e0808878933f 0x273e62580271ec5 0x27be66089db8556 0x14a436c8e911065)) (q (w 0x1f4442b893f0cc6 0x1e542b685610ede 0x40438c8c650f36 0xe741cf839b0732) (w 0x1304734891f10f2 0x1b4c49e86cd1296 0x266c58886b28db3 0x13dc2fc894905fe))) (q (q (w 0x24ec4e78d23145e 0x247c366894b0db2 0x13042e1899f1cd2 0x1e644d187188db3) (w 0xe7c14686690faa 0xcf461f49a3873a 0x27d617e8e9116b6 0x694609833d0719)) (q (w 0x30fc42b8529127e 0x247c4fa88330142 0x252c0d28cfc867b 0x180c510868d127e) (w 0xcf417a82ff1292 0x1cac3a989f51066 0x40438c879b0ede 0x39a448f89a310f2))))) (q (q (q (q (w 0x24f219ec6d9120a 0x69460f807f1e3e 0x5dc49f846505ce 0xf141ce839b0a3e) (w 0x1fc3aa468d939e 0xcf449d868d1066 0x247c4cf86d9120a 0x96c42b47199cd2)) (q (w 0x2f4c0e881430292 0x133c269845508e6 0x84417384510956 0xf1449f871909ca) (w 0x174c49e89cf09ee 0x6741ce839b01e6 0xcf449d868d1066 0x247c4cf86d9120a))) (q (q (w 0x1ccc5bd44ab9cd2 0x3cc2e9893d0956 0xe6c3468833033a 0x2414734891f073a) (w 0x24ec4e783c50db2 0xcf643c899f067a 0x12ae1d8815d0301 0x33c219ec33d1285)) (q (w 0x269a346c39d0736 0xe4448f46d989ee 0x13743cd876f04ea 0x1c661ce839909fe) (w 0x1b02346c68d10f1 0x191c4a147338d1e 0xcf619e87559282 0x3b8a42bc51d139d)))) (q (q (q (w 0x8424a0c39d0732 0x12ca4cfc097078e 0x1e9c34644b3812e 0x251432089428f4f) (w 0x16da19ec33d1347 0x1e8434649a78662 0x76417a838b0ece 0x130448283591196)) (q (w 0xcf44748029123e 0x184c127893d1296 0xcc40f468d8eaa 0x1a3634689a28067) (w 0x20cc18f8d0f1195 0x250407785011292 0xe6449d8f8d09ba 0xe6619e88e9073a))) (q (q (w 0x29c2335c3570cd5 0x393a419c9cf070e 0x1e5417a87d1054a 0x252449d83990e32) (w 0x251449c86031a5a 0x170c52386410c92 0x694346839d073e 0x24fc014891f10f2)) (q (w 0x23a43aa88cb0416 0x1fc56b42a5867a 0xa9615289428733 0xf144e785150421) (w 0x1c663d68b408a2b 0x1e641e286d91681 0x1f544a289390ab6 0x266c32086491792)))))) (q (q (q (q (q (w 0x24f44a58b750cf6 0x1b4c36689430b86 0xa941ce839f0736 0xcf4474868d1292) (w 0x1f521cdc7551196 0x17545a046d98f4e 0x291c49c89450bf2 0x250c2e186490c82)) (q (w 0x1f843f886df0ab6 0x19ec4cd83590f9e 0x1a341528029123e 0x175619e88e91196) (w 0x1b6636586d91279 0x258c19c852916cd 0x19e414486ef1c9e 0x2eb436c86630cd2))) (q (q (w 0x333c4d9812d1c4e 0x24142ea894b0b86 0x25243aa820b0736 0x1a34014839d073e) (w 0xcf447488cb054a 0x35143208944854b 0x82c34689430b86 0xa94465833d11d2)) (q (w 0x27ec7d642a58eaa 0x6244eb838c867b 0xe764f3818a8737 0x16da10fc21f122d) (w 0x66c43b439f89d2 0x17560d98831101a 0x1b6a0b5ca0102d5 0x1574344468d8fe6)))) (q (q (q (w 0x348a344c2a50abe 0x12f21f8c9cf07e2 0x361c49246d9821e 0x1a1c64a46df924e) (w 0x16ac7d683dd09f2 0x1c8c4ea87f30f5e 0x270a343c2a50ac2 0x26c42ac47558c26)) (q (w 0x1f563098f2c8f4f 0x16b2406cf5912d1 0x14042d6487989fe 0x15dc1b18a4e8a03) (w 0x232e7058eac86c7 0x2ada474caf516a5 0x19dc4c64905878a 0x24c44448c93034a))) (q (q (w 0x273c2928222923f 0x28dc115813a9273 0x8ae06c851f037e 0x13c12686fd1d4d) (w 0x1b8405b8017082a 0x6245c6854702ea 0x27543d0871d0fe6 0xa942b687670ed2)) (q (w 0x19bc25e8c74802f 0x24c450b842e816f 0x93636589c282eb 0x245c43388891d66) (w 0x256425e896c882b 0x20740ca8c4f1826 0x26343b0870512a6 0x1b2c4e180471d7e))))) (q (q (q (q (w 0x2224063899d116e 0x210c48b828d10ce 0x50c0b2815d082a 0x207238ec8fb054a) (w 0x6640ca898d12a6 0x24ee43388891f0a 0x3340638a930e39 0x336127807118ea)) (q (w 0x1c761528fe912cd 0x1ac249ec9fb1571 0x3f4249fcc3f13fa 0xbb4433494180ee) (w 0xbb24a1c1910376 0x12ac4a2c8671276 0xa244a18137007a 0x1c0058d0d0186))) (q (q (w 0x343405b403d9112 0x222205bc0070016 0x2c1c47d4943928a 0x24ec4a1810118ea) (w 0x1c0058d0d191e 0x245c498835900e2 0x2f5a4a2c8890512 0x18244a4cb1f0762)) (q (w 0x291c1058b751c4e 0x252e2e1800b1366 0x31d24b3c19d1085 0x2514127894b9296) (w 0x14fc12989c300e2 0x3342fa80b712da 0x24c5af494581a2 0xe1401e884292d3)))) (q (q (q (w 0x25a458f81fd050e 0x4040f881f50576 0x251447d8235054e 0x93c49880711112) (w 0x25b42fa89170016 0x14fc12989c3016e 0x14041ea83ba807b 0x1e6452a87831eae)) (q (w 0xb7c04187511876 0x17640fe8b910e8a 0x10cc67982651602 0xe1615281010052) (w 0x31d43c1c3b30cbd 0xe1403f8ca10b06 0x714421898d1e96 0x20740808943174e))) (q (q (w 0x22dc00382731112 0x94c4e1896d049e 0x64401488fb0a7e 0xaec1218071072e) (w 0xa411a82a703ea 0x245c2fa80b7007a 0xf60058289049e 0x2dd41058449163d)) (q (w 0x7f42f889ae816f 0xb7c64385c10bbe 0x1f44381813d0cd2 0x1c8c39283b309ee) (w 0x4043a28f3113e2 0x68c3e3898c846b 0x1c11a82a79926 0x25b4062848b049e)))))))) (q (q (q (q (q (q (w 0x20740658889095a 0x13dc4898f4a846b 0x25b4421819b13e2 0xbd41538d5c870b) (w 0x122c40e8385046a 0x25b44448101094e 0x237c63a4235895a 0x153411a42a78126)) (q (w 0x3d8211ac4a7054e 0x1b4c1d98b1f03fa 0xfb42f9438588a6 0xefc1dd84511ec2) (w 0xe14203812707a6 0x170c63a8ae30f02 0x1fc04180810dea 0x2c153881d046a))) (q (q (w 0x10cc12788b7015e 0x222408084a70916 0x8d615284ad12da 0x3f2a153ca9318e9) (w 0x32e06580d11526 0x93c48b828d0469 0x1c436980cb11f6 0x18dc4a485f68197)) (q (w 0x396463a81fd14b2 0x170c005874d05be 0xb4403880cd0196 0x3bc1278917051a) (w 0x101c20e86c0846b 0x18dc33c83b10ab2 0xbd452c8c751a02 0x24c41ac82d1136e)))) (q (q (q (w 0xe1648b86cb1386 0x170c1c2891f1dc1 0x1b2c4e18931051a 0x6740954385922e) (w 0x3bc11a83851086 0x270c4988889049e 0x245c06680cb0d96 0x3cc0ce8ee08257)) (q (w 0x364421823585fa 0x93c498812b01a6 0x270c01e8889122e 0x4ae06680cb0d96) (w 0x37c133826d1e51 0xf406580cd01a6 0x33ca01ec0710256 0xaac4b984ed0892))) (q (q (w 0xec41218559080e 0xc0c4e08d8504ce 0x2c0038843013e 0x4ac16880cd0196) (w 0x90e17a803d00e2 0xe165d3826d1259 0x4ac03882f50486 0xeee2c087c68487)) (q (w 0x27047c0898f0d61 0xf4c195838487a7 0x1b2c12781070776 0xec417482aa87a7) (w 0x27c1f88ad90446 0x1d2c63a87e107a6 0xf407782431cb2 0x170c00580070256))))) (q (q (q (q (w 0x245c12780cd0196 0x93201ec2d100e2 0x24e44b6810105da 0x245c14685c318ea) (w 0x24ec20a884310ce 0xf61278889007a 0x32417582f50735 0x31d4583820b01de)) (q (w 0x1c4444893b191e 0x14fc12989c306b2 0xf447d80291262 0xf447d894b122e) (w 0x93c06680cb00e2 0x32648f8966807b 0xf2065c10709e9 0x3b547d1403d8da6))) (q (q (w 0x4ae1c28070819b 0x90e7a18a650cd5 0x93619383211e51 0x19ba174c2a700e1) (w 0x14bc3ec42eb807a 0xf4e52a8708870b 0x184c4e18965136d 0x12bc28f84f087db)) (q (w 0x1d121f8c96d020e 0xe4220ac58d13ae 0x279c68f44498ece 0x210c17e897f122e) (w 0x261c4e389c089eb 0x2bdc0fe82950b4e 0xc5c381896d163e 0x13d468f89310e4a)))) (q (q (q (w 0x2bac337897f0016 0x210c17584c1122e 0x216c75142959112 0x24c440e817b08e2) (w 0x210c14a819d0336 0x233214ac8890cde 0xa544a68427070e 0xe144a642958cde)) (q (w 0x261c2f18014870b 0x564e0896d00d6 0x10cc0b886710f9a 0x77c00a44f58336) (w 0x13d42dd846308f6 0x63439287031502 0xe1442188fd0336 0x1fc049881d084e))) (q (q (w 0x19bc2198aeb052a 0x2baa00ac1711112 0x134412d80571552 0x118c0b684a901c2) (w 0x23ec151800b0b76 0x3d41cd4057802a 0x27044b68359061a 0x165433887cd1386)) (q (w 0xa4498819d00ae 0x23ec2608e67122e 0x15e1758889002a 0x16541cd83591385) (w 0x27042dd80f5061a 0x234460847112da 0x245c733842700ae 0x22240ce82eb0982)))))) (q (q (q (q (q (w 0x5447d80291262 0x109a02bc8430cde 0x2144ac8295870a 0x19dc48b881d1abe) (w 0x2224175897f0982 0x5447d80291262 0x8821c2c9c300ae 0x4dc17786770a5e)) (q (w 0x36415180070276 0x184c1c24221820a 0x88417a8029123e 0x5602b801511f6) (w 0x256407a85fd12d9 0x25fc1ac861b0736 0x399c3aa888905d6 0x222417584c1122e))) (q (q (w 0x24c40df88430322 0x540e1881d038a 0xd64217405785ea 0x1304110c9171cce) (w 0xbbe47d86131386 0x210c44482eb00ae 0x540e28931037e 0xe161ac875480af)) (q (w 0xa8c02b880500e1 0x12a6571820080af 0x210c498805705dd 0xbac00a81bf038a) (w 0xbac36a80159112 0xa560df829480af 0x15e46e86d700ad 0xa5c1128b9d0671)))) (q (q (q (w 0xa40388a9301a2 0x44468e800b0222 0x15e2177cc750016 0x2a0420984df09f6) (w 0x3d439283e30ba6 0x25fc4ce84910dee 0xa9442189171112 0x104c177896c8827)) (q (w 0x540b885a305d6 0x15c4e186cd0052 0x6fc09485f485df 0x15e02b89c305de) (w 0x67442186771925 0xa4498888900ae 0xbbe3e88d2e80af 0x21404086211745))) (q (q (w 0x3cac0c78eb70106 0x25fc45b89171cce 0x296435844138202 0x1b340c0898f06e2) (w 0x1f443f0841302b6 0x1e54543872b154e 0x164c2488d570f36 0x89c4b689c1081e)) (q (w 0x2bc27b851f0a62 0x23ec44482eb12fe 0x6fc06c801500ae 0x2562209c677103a) (w 0x14b40df8413084e 0xe941f78860837f 0x8ae51b822b0086 0x1f342dd84630be9))))) (q (q (q (w 0x25547d141df83be 0x540ef85b9084e 0x270433885f483bf 0x23ec2ca89c3057a) (w 0x12440df884300ae 0x25fc00a81df12da 0x38412d43a585d6 0x118c0b6814301c3)) (q (w 0x256439585bb1936 0x30e43e080850f36 0x25b41d285b909ee 0x2c40e819b03be) (w 0x210c00a82eb12fe 0x23ec44481bf11fa 0x216c4ee41df80ae 0x30e403f866f08e2))) (q (q (w 0x96e27b897f1112 0x19544e98db91b35 0x399c1b88273072e 0xe9644482eb000e) (w 0x156c21f89dd12b1 0xe9408f818f1d6e 0x2a9c12d819d1262 0x1f043cd87950e56)) (w 0x77c44488fd09ee 0x6fc421805711f6 0x5ec175897f002a 0x11f83be)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,8855450551618271854704),(11,3579439764158967585178246059538173872339894287),(14,14362787926),(15,1035928528602734689),(17,1121523315909451977),(18,995415378846400626),(19,14161666199),(20,1581239),(21,118761685377159),(22,117661972979858),(24,8043712753078981705863),(25,517287690242628605853346771535619414253600),(27,76473265944722270825103475),(29,65289410570967669760229511),(30,1080984320984899696),(31,9335065932719696273441),(32,104580053358461655569883162),(34,5111761499046008215265495122182176),(35,2535548817783202240660741470543901),(36,567608602161276519391595796357003050434577),(40,1282437145588709876344517400990511179273355296),(42,8006855315719552426126),(43,8855450565912594374768),(47,127005874872384),(48,9298276029016866521177),(53,12618117929805699014681),(55,936862535705043083),(56,174),(57,869281049879920779),(60,12214255649),(62,40047192331988312521137636160897663115),(68,193138594659002634868287946758),(70,123709487816849),(72,1040445877024596103),(78,571996609764109550677863374870),(79,117659959230615),(80,26296534919090934823247901),(81,1139547609419415733),(83,9150517408498885935224),(88,309514329630138465305336471574),(89,708186330525489717430808944659),(90,121510196502728),(91,571996610096520293058740609162),(92,123709890822174),(93,2028471242300489109506482273075206),(94,1116995523670302840),(95,1085495068377948360),(100,72542633433728773460860959),(101,8154429269961918849171),(102,1080977172548960406),(106,123155504037921),(107,7626810007714493832351594782195768),(112,4462657536921223530864991035064458),(117,465519862336850895076083253388),(118,995394484165582994),(120,1135012671697158205),(129,8301971694052447485985),(132,66801195282514881545879698),(136,8855405529915917942896),(138,41875103717276695394052282384493690912),(139,9187460451637516640371),(140,9335169526511208890573),(143,72543850932373181688578135),(144,927847086555775009),(146,7084391982655930638369),(147,14228750536),(148,1139534414675706009),(149,869295893689606291),(150,139103322218696),(151,604180330333784201347477020825),(152,1121520014421336178),(153,1080949679992610849),(162,131954281111616),(163,15503646784),(166,1139532212229767201),(168,64470093344386203849763575853694058513),(172,1825580289944514897476308764278790),(177,707150362641645626),(181,5111761497232619485836955430944798),(182,123709286916303),(183,981897980947316763),(185,14362820694),(186,4868253730072292988437552492134425),(187,119311441690777),(193,614090803558139171936910303347),(195,9150598484287764537398),(211,85772108693537),(212,105563586494497),(213,4694644454641154232316379653527020616353906742),(214,788215701059149854),(215,85771571437601),(216,123158188490785),(217,83572547919905),(218,1135012671898730676),(219,67706930258886040453578785),(220,1121528813870317743),(223,8855450551618674778224),(227,123708950913169),(229,1049437680969285774),(235,76473708761179823164465352),(236,8892371076209278574706),(237,91819019944070),(238,8264798949741574537249),(239,72543850932373181688840304),(240,124804368777350),(243,14905419600110310195234),(244,9150666051479267770566),(245,95117554827398),(246,99515601338502),(249,36574175444400187866800160),(251,139103321661585),(252,8265006116423945207841),(253,194620672491619),(256,1324114368224616454),(257,12282306727),(258,132506252378321),(259,127008761110697),(260,113811735830663),(263,1040455772629557383),(264,977397681265098894),(265,76473745654660274002067534),(266,136904298930380),(269,9150666051479267631272),(270,1368207),(271,1080964527627829306),(272,4868318102953192130084776423186457),(273,74962256293718162583183475),(275,123709622419609),(277,37388918914287727404696021911299293318),(278,614090803631881119930512515220),(279,7600923335263932129311),(282,37783174906860529969782809),(283,20771459326486016481161409988053434394),(286,8302012232496138797080),(287,1941675),(288,1139547611030298790),(289,29318849468124207614500886),(291,75264635128894884081246356),(292,123709487775768),(293,1414190210337841178),(294,8855306451825036828784),(295,1794162),(296,1121530462130905259),(297,16980508762),(300,113262180835386),(318,571994192503022884788084400151),(319,106114952863856),(320,8117481711128026448011),(321,1135039612752502985),(322,1139547611097038878),(325,11585073224685896048666),(327,9298280541962209190092),(328,14564114486),(329,10551893411576533925905),(330,123708950945945),(332,100617462112370),(334,99517816004722),(335,56523960509000858683441290),(336,7505115550092362133623752429551632),(337,100617327632498),(338,67),(339,1080964527829672086),(340,819754100241612915),(341,136903762043084),(344,1292568831142920221),(347,14020088496554242416693),(348,517249969341432039186687935647780430217282),(350,37783396492984790827851801),(355,56826191963904516446953612),(358,1121523315305160857),(364,11437499272096421175334),(368,1116998273120755879),(369,1121499123834839191),(370,8043712770123626758286),(371,113813212414094),(372,131953677713558),(373,131956093378672),(374,37781108803955435071840278),(375,126034796857414182844719159),(376,299616249482075199291347124249),(387,139103657795805),(389,1441218405574451232),(392,871585958027008451779867836448),(395,1013428127551463581),(396,1008892088638775327),(397,1139540462861721661),(404,136903694753961),(406,1121498023584948377),(408,9335092956520846590159),(409,1116998273120780440),(410,74960522106096258303393944),(411,299616249518986732075724759071),(414,10588994101595125514272),(416,94905288935630121780789279),(429,284755831075917288663582760974),(433,309521584070576445756839034909),(434,20771215915288153484462613428554760226),(436,37782289503680687360966685),(442,8302003195060381950066),(445,995415378779332723),(447,537320987417808517285672173590),(448,869296444452053131),(449,9335174030109896605774),(450,8854950627315118743611),(451,14832836817),(457,123155772473377),(458,1974417),(460,5276061569845184159766),(461,19647258430245742634549270),(462,2398328948755641090062),(463,1013430876934668433),(464,1135039612819472587),(465,14794739153262386675778),(468,47153494062834282639138847),(470,74962293182698311858643142),(471,1008919579114192929),(472,121510733349021),(474,3579060206902842753046),(475,37222846517228019213326997614924824720),(476,837770147750289523),(477,8302021235300099137689),(478,16107651130),(485,1040455773166362759),(487,8892371093253319475315),(489,874040981626041832441477595162),(496,127243279833567804797796360),(497,27808651527885493341773846),(499,74962293196215708481609896),(501,8302030246898474532978),(502,7708172398804352034625892760641565),(504,72543850900842484524253270),(505,134704738697353),(506,849264650346164774728439889952),(507,8855279414832968810608),(509,2028466290842674116885172300431366),(511,123158188081185),(512,5132066196709777698117437411999896),(514,12175328513094859710474),(522,299607786041985620508739362830),(525,1121528813467697312),(526,136903761952921),(527,1139543211977072800),(531,1013428677307007133),(532,1117015867454496920),(533,544756790485752738703819907216),(534,11807033205447031865376),(535,2398346975798534291481),(536,1135039612819472525),(538,29319845736435318991872026),(544,106690950599804599530684447),(548,226503757856800),(550,1013428677374443677),(555,105563585773601),(560,86446239720617418101612566),(566,116562259992721),(571,968379483471134753),(572,132505379938449),(573,1121520016837714127),(574,9298276029017134923869),(575,6863017558368448749683),(577,139103053611165),(578,123707273224246),(579,1121520016166494365),(580,72544072581561033482879120),(583,123709823328401),(585,8302030246898272804978),(586,2332724718724998253256490438705158),(587,1085484072322023622),(588,12470404365078758055954),(589,11843327642267988451354),(590,12470512453668838203410),(592,118211795902578),(594,120410819158130),(596,1324190234526932998),(597,66196068168295132548989075),(599,118211661160562),(600,981902380739747955),(601,968387731083411591),(602,1040449725315334286),(603,981901281160478835),(604,981902380672106611),(605,846853145309220564801958363154),(606,8523382168583599734931),(608,1532018),(609,2535585955985303143781221217329166),(610,6936754982421794078868),(613,98968060395688),(614,1139534414675976345),(626,977399330801049742),(627,106114953109639),(628,123709286916241),(629,1085491220020134100),(631,7969961829224621981831),(640,12986944724889504055321),(641,8486466158589753491595),(649,2434136767347830231678982132613144),(650,1040455223410811022),(653,75264524642104469267742834),(659,1139547610023633080),(660,132506251927705),(665,139104932905062),(666,9187564036076602826866),(667,1008925627905581208),(669,1040445326933483655),(670,8301998709604642725911),(674,1085497268072366281),(677,1013431426891784399),(679,121510196109427),(682,132505379938511),(690,14362001441),(696,123314123386407213708361757),(698,15975290212992829071374),(701,188570606698528),(703,113261778690220),(705,26599578080260235488075790),(707,9150688560678224183411),(709,72543814313632103021019278),(710,11806461178467179749408),(711,123159128309793),(715,76473450457220447221768399),(716,121510599155912),(717,1855551770315939896),(718,1135030266232520860),(719,12987016787981636984849),(720,299616249703454172813558284317),(723,106114953109646),(728,981890282352754721),(729,1974445),(730,72543555996159725750321294),(737,1859699),(738,842273747646120104),(739,9298086840439994327101),(744,113809252540446),(745,27506087995559712257204246),(746,105563317993505),(747,11843201539279130247199),(749,65288783368158364753363089),(752,1013416031648391321),(754,8892118861983949979792),(755,12886179873),(757,14631419994),(762,16107815024),(765,123158255566881),(768,13282160193960348811304),(770,7896143326083057901707),(771,29319845736440270149992480),(775,2535585955985303265378411156332566),(776,1121499123901980838),(777,2072690),(778,126035128862779262621941786),(782,1085487920612253835),(783,132506185105441),(788,8154433776310325674119),(790,1950127362490720288),(791,623997044324473768516387455091),(792,14020088496555383291949),(793,13429734148749316948012),(795,1121523315976560841),(796,4422040718791956252649551070421024),(797,36574286156377732552261664),(798,36574286156377732552253472),(799,1085485721589457035),(806,1819515829223211086),(809,36574175444400737622622240),(812,1035949424625729650),(815,127006881923187),(819,9150449851753615007760),(821,11584848044704326213661),(822,702604427185627164),(823,1966286),(824,9187491980133442781341),(825,15235178610),(826,616559126411297644121521619088),(827,123705595469969),(830,36574286124867380446691360),(831,8486367044206531452959),(833,1013428676367556761),(834,98967590625448),(835,33983113395040606185534513631320925081841414078496),(836,2515308503280075556285756197109812),(837,4125806661722910743014263376384913609589063714),(838,1878069771875745884),(839,136905641074802),(840,136905640812658),(841,139104664068210),(842,134704470073458),(846,626470506182420868289765957662),(847,1135043461982617715),(848,1135043461982355571),(849,1035951072483262497),(850,1135041810500321395),(851,16107700288),(858,8523373161384681005198),(859,1035927981263011974),(860,7969808679346279465096),(862,75264192533143952200892568),(865,8302003222002040750194),(868,284753715308082447079826571286),(871,1040432681274695731),(872,11807051219845809373214),(874,138553096355955),(876,8523382168583600005267),(879,4543799551108154024646519560601626),(881,8302003220902327795859),(882,67707778687504694805348448),(883,9039918025895102906524),(884,123157450194977),(885,869290945887281182),(886,102265722617994),(888,14351864145614343323654),(889,8486466158039661658246),(890,14499438098204019736582),(892,14315123789751604543522),(893,2312442300355490579888528234397714),(894,14942159955973048975366),(895,15089733908562725388294),(896,15089887040847405711394),(897,3449143),(898,3514655),(899,3547451),(901,120408805597319),(902,837768498281513018),(903,9298280541962477576307),(904,15436611648),(905,75264524637605818181296335),(906,3449113),(907,3547417),(908,8892344073855182692552),(909,29319808829440772280672285),(910,389299645075102643614248539636182877913105),(911,39881383663182973366626046095695020054),(912,1292586425543950368),(916,1121530462063755417),(917,3547423),(918,32040223802813787805122570),(919,2434136759790973803798492227059736),(920,14499591248083033849922),(921,1121515068766748786),(922,3187043),(923,1135043461982560371),(924,3186983),(927,3350823),(928,5050916748228279694518374927663136),(929,16107372568),(930,10551929453568162258958),(931,1441187618644811805),(932,13873000950870357991480),(933,3383607),(935,1117019166458962054),(937,3547447),(938,131949717766256),(940,3350841),(941,3383611),(942,3416379),(945,14020088512500852293692),(946,80273610948638),(951,3547457),(952,3187015),(953,9150512907648506642489),(954,932347389729431687),(955,309520072913274905323253260317),(956,1121502422638174368),(957,14942313105852063088706),(958,15052993570294320398402),(959,126453636219014),(961,127004734021703),(962,1139534415279685789),(964,3481935),(965,114363102224523),(966,3187027),(967,1135020366264770651),(969,8523413676186657964167),(971,284755528881373903497283764246),(972,3514711),(974,10552217703737335218207),(975,1080944184179867760),(976,3383643),(977,1135020366264541245),(978,8080619774019407945867),(979,4462672391598191393412995985096819),(981,127005875323022),(982,123709890977992),(986,27808651527870649867649038),(987,1116972981198831736),(989,80273610948714),(990,104576695600647841765367834),(991,1417361),(992,12618090910408166268950),(995,1013430876330533017),(996,7969930294128874291233),(997,64685206127272410331078795),(999,3383667),(1000,3416435),(1001,287236849089221411937397956634),(1002,981847398043885661),(1004,123709890822301),(1006,1085491220019650705),(1007,26296350451642499535708185),(1010,1022601344229814078840305811543),(1011,29319808829436374502596625),(1014,819754099772031030),(1015,1013423729370775712),(1017,3416445),(1018,1008902535140999201),(1019,113808983597131),(1022,968388282986643591),(1023,810744151738220686),(1024,240188176272882659873069162527),(1025,75264118755188602257924300),(1027,299610809352780439751368302624),(1030,8486511197880870289497),(1032,995409880751382726),(1035,69521536658088626178605256),(1039,7708108006276379231926934898696224),(1044,684627416971264024),(1045,34758831188952051053969430),(1049,1040453024387555530),(1051,596758433233301089616807788576),(1054,1139543211977146528),(1058,117269494288334069109948482),(1062,76171477306276165937881288),(1063,1121528813870399686),(1067,1121523315909517519),(1071,37222805922695227471906260298668179487),(1076,12080996520),(1079,16107913306),(1080,98967590600871),(1084,12987052816778589241376),(1085,1116998272918429726),(1086,1085470326815875247),(1089,76473745650164372164190415),(1090,869298093652418713),(1093,7600878292668978028559),(1096,981886983817388059),(1097,80273879416966),(1099,819735405792378934),(1101,837749804301860922),(1103,864771402066083904),(1104,9187455941986816770182),(1105,117570471193471488694116358),(1106,14315123807345938333762),(1108,981864992377716826),(1109,1008886590141939808),(1110,15436873824),(1112,702640713820807199),(1114,76473745654659724246352064),(1116,9335137992516986142927),(1117,9150512881256066441231),(1118,616566985831266862540575596744),(1120,1121520013012082833),(1121,1135006073687965820),(1122,132503232209071),(1123,623997043586536433429639331955),(1124,76473081499818775266582732),(1125,6863017558367844589683),(1126,8302030243050049241230),(1127,8892371099301170503862),(1128,113810863341703),(1129,12618090910408166268998),(1130,136904768463029),(1131,846825948315481241548315213846),(1132,119861331747017),(1133,111611974123661),(1134,131953946189936),(1135,8523382166934332252302),(1136,8301967174510170022033),(1137,8892371096552592826482),(1140,69823509831548704830636170),(1142,123314123386405015691821122),(1146,76171514199764863985188979),(1147,9187564043223227007144),(1150,1013393482733314071),(1154,74962256293718162717466831),(1156,9150593984536695742522),(1160,927847086018904097),(1161,1013430876934668495),(1164,6862873374452841963543),(1169,1085491219147604110),(1173,846826250805483333048840445974),(1174,869298643206906003),(1177,9187564043225643262066),(1180,72544072590571531473723507),(1181,1080984317562060833),(1182,10588976087196683132960),(1183,299616551602849651702133833759),(1184,61964384938171274156474513),(1187,9187564043226247241842),(1190,1013430876330262681),(1193,123709756219537),(1197,8523377665534265466995),(1200,8892344074404871397580),(1201,103916131229862),(1202,940939013525403961419945697309),(1207,74961038556369229336289311),(1212,98967791739019),(1213,1139534415615631567),(1216,6863013045421294633075),(1219,11437526309087280939033),(1220,123158255755360),(1223,9298239943588489093232),(1227,38094624035527350563445387791072573259206917070865),(1231,8006855318471955570823),(1232,1139547609419415666),(1235,9335092956520511045839),(1237,16107814942),(1240,7785363769252576936051),(1242,16913318012),(1244,9298276019114752237646),(1247,76171514199764863649734771),(1250,1103481976277581939),(1253,11437373169657520111647),(1254,9150449853955188408377),(1255,127008090284239),(1256,113813011112078),(1258,3383583),(1260,15034073184),(1261,1121523315238363340),(1262,1013430876330262673),(1263,9150666047626010296409),(1264,10551947470165694996502),(1265,932357836364963985),(1266,238048629948448),(1267,157784281120800),(1268,3449209),(1269,3088705),(1270,27808651527870649867649046),(1271,1121528813870309583),(1272,26599578134303431016497166),(1273,1044962121035858055),(1275,117570471175457090184601610),(1276,8486484160886587252763),(1278,3088695),(1281,9298280537012527595635),(1284,972895730972352647),(1288,9187564043226246914162),(1289,86441553801713007995387935),(1290,708131022280062442320593084447),(1291,8855301948774091194429),(1292,981904029939548275),(1293,12987016787981636935697),(1294,16108011627),(1295,10551947470165694996494),(1297,123158188392481),(1298,7637848342013284106256),(1299,1013423728900579470),(1300,282280554095039643588122443794),(1301,11437526296992653131814),(1308,10551974489564368805902),(1309,7121280982050149761170),(1310,2629947),(1311,1445688469694595114),(1312,309514328670813196232205615135),(1313,8154325639884241059904),(1315,1044962122311065775),(1316,8523364149785433104498),(1318,2398346963154150539278),(1319,309521584070576447957808676896),(1320,1085491219751624864),(1322,3514721),(1324,9150666030035837517881),(1326,37783396492986988710068253),(1330,2580767),(1331,3579082725450198769693),(1332,1134987379708313724),(1335,12550758539),(1336,1040449725382910154),(1339,309521584070535900715876286496),(1340,2629943),(1341,435601975798364908556968846929229838024726),(1342,2810167),(1344,3449175),(1345,1292580927314640918),(1346,26599578080260235488083990),(1347,3383639),(1348,309521584070549423609117614102),(1349,2547999),(1350,1292563332980850710),(1351,963870386218524806),(1352,981890281547448353),(1354,9150593984536427307062),(1356,9150593972441799458873),(1358,3579082729848245288992),(1360,824241204979908742),(1361,297140974714950986839901093940),(1363,3416411),(1369,6863013050369096867955),(1370,13825916982),(1371,9150666051479267909830),(1372,12987052816778924843040),(1373,106115020071065),(1374,9298280541963484373200),(1375,950359589014364275),(1376,1966110),(1377,1044962120432017583),(1378,1040432130981970062),(1380,1687582),(1383,69823362217050522825089139),(1384,864793938631483456),(1385,563003285641371677),(1387,2398328948755641057294),(1388,8523368657784717525126),(1390,2332739577330310856690096788619295),(1391,972895731307700371),(1392,118211795427475),(1393,1966183),(1395,842274297670213779),(1396,72543814295617704243101838),(1397,1966254),(1398,1116992773347090489),(1399,1135030266030686301),(1400,1080987070167130256),(1401,1040445877024571527),(1403,981898531508961418),(1404,37783211921949166198521888),(1405,9297978754048064987190),(1406,3039543),(1407,65289669010057027776749704),(1408,710640149700285549333606301718),(1410,11745239070),(1411,4685689757393953241241532473016346),(1413,213862125977699),(1414,13872496542212319518776),(1415,1135043453391888414),(1417,455612715245090992391564951686),(1418,554652147266809534891753209882),(1419,1116998267818156087),(1421,13651153631026661179442),(1422,571996609764109550677930729494),(1423,837765749099577482),(1424,11585073225236054728730),(1425,1116998272919207993),(1426,1013428127618302105),(1427,614086269606646240061766762648),(1429,1121523314097250473),(1431,1441218405574565920),(1433,96216797241383),(1434,864791192133902366),(1436,8486488679886492393677),(1437,65894168840374084862853258),(1439,16643981391),(1440,1085491220020134095),(1441,113812742193227),(1442,16644685944),(1444,83568722632727),(1446,64986515114354248252702858),(1447,117659959230487),(1449,1040449725315760270),(1453,10551929459065653248025),(1454,1085485721589465289),(1455,131954281717904),(1456,594279228978066643760893263987),(1462,15237528551280588808214),(1466,1040455772025577647),(1467,824254950485975175),(1469,1085491219147604166),(1470,96718677800160054364004384),(1471,123709555318944),(1472,9150598488137598763160),(1473,1116976276444995614),(1474,977398780709625990),(1475,9150593986729276547159),(1476,118211594494102),(1477,13826007215),(1479,1040449725517127703),(1480,10551929440923711389721),(1481,100617461899411),(1482,27808651491856696322809878),(1483,7932964726946336424000),(1484,309504657042854804172140847118),(1485,86441553801710807428620317),(1486,1121520016703504534),(1487,16926990841650492131688462),(1488,11806479192865420607517),(1489,262466865186225991416331452422),(1490,29319698144468883111936022),(1493,66497856869814173953056908),(1494,1085497817828180134),(1495,1135039612819579088),(1496,10588976087196347531296),(1497,29319698112917294823981070),(1499,10551803340134145040406),(1500,36574286156395326617550880),(1502,1040449725517127830),(1503,12765709902292852490266),(1504,96218677321870),(1506,114363102093451),(1507,74962256293718157952106630),(1509,8523377664984039940300),(1511,26296202859679909463449626),(1512,16926990841650492131721238),(1513,29319698112917294823981078),(1514,26599578080272879938953242),(1516,544759813907237043329574289551),(1517,1085494518957400233),(1518,12987052816778052313120),(1519,1139516820946133145),(1520,1044962122311000235),(1521,10201391128),(1523,10551947467966604615705),(1524,15503646887),(1525,284744042757759830836367278102),(1528,1121530462130856089),(1531,981899081869263046),(1532,66498779238556251163148428),(1533,1085491219147604103),(1534,1013416031648415897),(1537,8486466158589753508040),(1538,86445058993852977741291542),(1541,1121520017039089872),(1542,123709823778905),(1543,1558357077675171922),(1544,1040449725315375251),(1545,10551929453568162258970),(1546,10551893412126692392977),(1547,9298140911124588765262),(1549,576949579437753854169768378502),(1550,8486479672687237652682),(1551,8523382168583667310797),(1554,1121523315976364201),(1555,8560329705974331457736),(1556,1040455772629491847),(1557,1121530463808970968),(1558,123709555343393),(1559,13892706439),(1561,35063091916325800731099158),(1562,12765561280205473407007),(1565,123615100291544634567647238),(1566,1121530461929537689),(1567,11437373169657520209951),(1568,73752592536779443454320793),(1570,986402681496641678),(1574,1121528814205984976),(1577,1135039612819472588),(1578,86447051503473951885164656),(1583,8560329705972183711912),(1585,1121520016703488160),(1589,123708816728209),(1590,114859759342597481028821024),(1591,127558852821161),(1592,596758433233301074223644999712),(1594,1966310),(1595,41875225666765077449196669880588877850),(1597,37783396492986989851140125),(1601,1121515068766748853),(1602,37782879880561336984756250),(1603,128102769434758),(1604,9187564043226314096814),(1605,8117414157133615882380),(1609,1080969473349779489),(1611,14462751814677760114728),(1613,10551929440373620023313),(1614,1855549571292463129),(1615,1292599617871151129),(1617,282280555275775397087943393298),(1618,127008760471591),(1620,1117015867454570701),(1623,12214657078),(1625,1121502422637977753),(1626,29319808829438023770046493),(1629,72846082531392026856136735),(1634,1819510327235371014),(1636,8486434621845811880075),(1637,932356186829086859),(1638,16107618358),(1639,127008761258150),(1640,1035941726299537547),(1641,29319845686869884500394006),(1647,11585037204685372932122),(1652,103371201177185291808202822),(1657,8486322025257252274310),(1658,846849518089030855946956030024),(1659,11806479192865622130720),(1660,15436529718),(1661,127008761045161),(1662,1441220604597854240),(1663,1139547610493149365),(1664,126035128903319903525101618),(1665,8523238035801190350995),(1667,5050894460773731803735194545209366),(1671,1040432681274695830),(1672,8080619775119255486618),(1673,788210208669253766),(1674,63140865388219903370051416335550390344),(1676,5050916748228279694518374927654944),(1679,86441553675610017862246425),(1681,1044962122311327951),(1684,12482895930),(1685,1441187618846122001),(1686,1040455773166624934),(1689,9150404801458388541468),(1691,936862535705018507),(1692,1044962121573064870),(1693,8523229028602338467990),(1694,127008760782983),(1695,13825949754),(1696,1121528813870080169),(1697,1135039611141693582),(1698,1121528813870399654),(1701,1396207697397170198),(1703,121510666264714),(1705,1035947225669755014),(1706,1121528814205788361),(1707,12617969311018801094687),(1708,8265006121920630620221),(1709,9335174030110903509197),(1710,26296202859679909463449614),(1711,309512515282083774287235506190),(1712,981898531509198990),(1714,64987511238522682488291475),(1717,56826413423925238221193362),(1718,842269349062525062),(1719,864790096045736000),(1721,8523413693231168536710),(1723,995415378779332754),(1724,1121515066753458342),(1725,2398342459004633096206),(1729,13825998912),(1733,9187577554024525258919),(1734,968375087236817043),(1735,56826413423925238221193367),(1736,104576326557677776622018591),(1737,842269348727054478),(1739,1135028616763613340),(1740,8855378513267365576845),(1741,127558852501670),(1744,10551803340134145040398),(1745,10469908508),(1746,6899906537418346700947),(1748,65289410557456870878118033),(1749,16174710814),(1751,136905372663977),(1752,1884190),(1754,9187564043223428407462),(1755,9335174027362191507637),(1757,1135030266030170142),(1758,1121523315976298665),(1759,117657945956491),(1760,1013423729169260689),(1761,569519219266552935536223912070),(1762,7637758287067730985106),(1763,34760011924705551143452694),(1764,9150404799260976144438),(1765,1121528813870252205),(1766,1117024664621293736),(1767,1117015863091470423),(1768,1117015867252736089),(1769,96723363809152957745594400),(1771,1013420430030217361),(1772,10588822942266880737311),(1773,1008923974476578905),(1775,105563586428961),(1776,4564077006535383658608659358941318),(1777,1085491218744606873),(1778,34760233285634986286137366),(1780,981898531710288010),(1782,7651147806),(1784,684613670927802423),(1788,824242854582894622),(1790,569518312424582741825109966982),(1791,1139547611097399374),(1792,4219253764885110406635521900691482),(1793,9150666051479267508390),(1797,828762948898177171),(1798,846816881224440323224990384150),(1805,981870491076845706),(1806,37783211917454912755327005),(1809,118761685672083),(1811,74962256293718160435437736),(1816,9150566931049000927325),(1817,9150404784419448447030),(1819,6899906541816393212058),(1821,126458401448087),(1822,85222285762590),(1824,9187564043226247192749),(1829,1117024664487215270),(1830,36574286124867380379582496),(1831,1040432681274720431),(1833,26297162157915291007500302),(1836,11437499272096421175318),(1837,1121521114201645228),(1838,810742502202212376),(1839,98967590600810),(1842,15436283928),(1843,8855419042361449373723),(1844,1974465),(1845,1292601816894627872),(1847,1974441),(1848,123158188458017),(1849,284752505349182113926925770781),(1850,15436791894),(1851,1040445325121503367),(1852,1008905284121591904),(1853,544755279439118145865691332752),(1854,132506722214096),(1855,284752505349182113926925770778),(1856,1400667868462891030),(1857,963872585039691799),(1859,15827824379233628250182),(1860,810742502202146832),(1861,1035926881885814886),(1862,10551803352778528759833),(1863,16913121404),(1866,131956428595296),(1867,16107962464),(1868,41875225666782005104206695762565955729),(1870,8043465012764586795031),(1872,1035911484024561697),(1873,1013430876330533009),(1874,6973711533059362496566),(1877,123315045737123898500644930),(1878,6863017558368784269427),(1879,1441187618577784864),(1880,123617129618052973334986786),(1883,12765664862997775466522),(1885,2535581004225145997741678519263246),(1886,7637789812264853913735),(1889,1121530462734917785),(1890,1121530463808970936),(1891,1121530462734844057),(1892,76171219011314642662637735),(1893,1013428677307007121),(1896,14020088509750865256508),(1898,127005875388566),(1899,537320986753730234229943689230),(1900,284752808613717738307371589654),(1901,284752808613717738307371589657),(1902,11409866894),(1903,16107815019),(1904,309519768837001462063827255318),(1909,13892706443),(1910,309519770017737215563647942678),(1912,13825671192),(1913,1121530462130839705),(1915,12618469225971206258775),(1917,828762946549137542),(1918,16644882552),(1919,9298239962829606625341),(1920,8855419025868774957083),(1921,139104327958586),(1922,9298154428528460415162),(1923,206716307021912),(1924,1121528813870317752),(1925,8043744286519219970071),(1926,76167713706561583562072155),(1927,66498483964537087903039633),(1930,8264983604474263158880),(1931,916150590515340939752727003166),(1933,127558852821175),(1934,851283145185796126),(1935,27506087995559712257204238),(1936,1000285777286429109445917474850),(1939,121509928083591),(1940,1080962878159519856),(1942,1135026959979126877),(1943,2398324455051618361358),(1944,26297162157928485549760526),(1945,12765664863547799822362),(1946,1581229),(1947,12765628834200420605963),(1948,207262304370720),(1951,8597025012095827361942),(1952,12952928362),(1953,10551974491763392094230),(1957,8855446079355061403737),(1959,9150512885652569923662),(1960,1139547609419407541),(1963,12618009843414642122777),(1966,8043483027159472398353),(1967,284753715345052498618726211606),(1968,26297162157928486757777430),(1971,1040432130981806131),(1972,86446239585456102966550550),(1973,1035927976699158551),(1974,11409670183),(1978,1859771),(1979,7711585785862536986769),(1980,13893034119),(1981,8117553800061904306330),(1982,68010194907120753219731610),(1983,981868291314892833),(1984,9150666047630171045977),(1986,1080949682677350433),(1991,963853891262038105),(1993,309512515282083774287235506198),(1994,1581225),(1996,842273747645841542),(1997,16643981425),(1998,16644964472),(1999,131956832206944),(2000,15436562490),(2001,16108011726),(2003,113811937222791),(2005,648580475862655057),(2006,12987070831177367224352),(2007,15436316700),(2008,15436824666),(2010,8375691108107611865245),(2011,1884366),(2012,119857236893723),(2013,1884353),(2014,963884131992952971),(2015,113813011087499),(2017,131956831944768),(2018,1080925489730166817),(2019,13892722831),(2022,55616380669045303061651592),(2023,63475689917244338323857497),(2025,194068164837408),(2026,113812339654689),(2031,9150666051479267565703),(2033,13023964301730452537376),(2034,69823399137573463825432678),(2036,7890565457472423925014783756255249),(2041,623994626103796064546050072718),(2044,9187564043226314039467),(2045,5276061572044207415318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c08f808d12d9 0x25644e78c74823f 0x2faa0bdc9b70c92 0x19ba0efc9171cce) (w 0x3dd428e8c750446 0x24c417e81df02f6 0x47c0c88843038a 0x15c47d81bf11fa)) (q (w 0x5ee1758889002a 0x371a12dc57b0f81 0xecc452856907fa 0x1fc0418af70de2) (w 0x1d140aa8959136e 0x2bc0058c9b0526 0xbac4bf899d116e 0x1e0a0aac2a51112))) (q (q (w 0x272c2718c7503fa 0x55439287031502 0x96c28284fb0922 0x24c40e1881d05fa) (w 0x23f408f8191038a 0x222400a805711f6 0x6fc42182eb12fe 0x270a0aac17b12da)) (q (w 0xbf40ef81550d9a 0x47c0c881c51262 0x23ec0df884311fa 0x2224175801500ae) (w 0x18842ef864c802b 0xd6c7814057887a 0x2564229807f00ae 0xecc1eb843d0ef6)))) (q (q (q (w 0x270c2b3856b07f2 0x3ccc75b87c109c6 0x25fc4ce84910f7a 0x2a043918aa710ce) (w 0x5478081890e4a 0x15e152888905d6 0x19ba08fc8831f45 0x302c08f815595b2)) (q (w 0x47e00580070a3a 0xd7c31280530e59 0xa2c5908301068a 0x267448b81df051a) (w 0x624391875d10ce 0x47c4e086cd1e02 0x25fc4f685490ab6 0x3c040c48723154e))) (q (q (w 0x25b444482eb002a 0x2ff4421405380ae 0xbd41818a5906a2 0x1b3448b81df1642) (w 0x1c8c3ae82d10d52 0xbac00a8f010312 0xf04096417b9112 0x147408f84ed060e)) (q (w 0x14c245817b1382 0x552029c05712da 0x47e00580070a3a 0x31d20aac619136d) (w 0x1b6c4c789c1023e 0x270c2b6854702aa 0x2a9c433897f00a6 0x3c040c487230fe6))))) (q (q (q (q (w 0x25b444482eb002a 0x9cc038405380ae 0x654498881d00af 0x5443380530266) (w 0x2b6463a40539112 0x2c47e851f0cde 0x2224029810112da 0xbac36a4053800e)) (q (w 0x47e02988fb11ba 0x1c40aacd2b043d 0x1dbc42181f7103a 0x3ccc4f687a901ea) (w 0x24c409988671112 0x31d20bdc4910052 0x245c50b8071160e 0x23ec01489310266))) (q (q (w 0xbac00a8f0100a6 0x23ec46e888901de 0x55404c41bf80a6 0x25642388453103a) (w 0x13dc1d9843d0b6e 0x3adc3e084e307f2 0x27545538a810ece 0x6fc0c487230e4a)) (q (w 0x1c248817b0ab6 0x3c04433897f0016 0x24c409982eb1112 0x5402988fb0052) (w 0x241463a4099823e 0x14742e181558cde 0x3320bdc09912da 0x13c406885910dc6)))) (q (q (q (w 0x2644b6800b0222 0x47e08f805311f6 0x23ec0bd8adf073e 0x6fe04c896d00a6) (w 0x5ec0e6811f0b71 0x14c47d8029002a 0x344066417b837e 0x2b84278811f1226)) (q (w 0x25b4088817b0a3e 0x2c02988fb0132 0x1bea066c6130133 0xabc1b387671d5e) (w 0x2845e8839b13aa 0x23ec52c81011736 0x19bc39989128143 0x4041cd82f514b2))) (q (q (w 0x24c42dc819111f6 0xa8c08282a681a3 0x33477f807101a2 0xfc42dc81c91262) (w 0xbac44480151e02 0x1f1c33740cd8132 0x267445b80a081a3 0xba2050c931032a)) (q (w 0x284088c2a3020a 0x25b4247881d01a2 0x2bc066851f0a62 0x54780886712fe) (w 0x28604c82eb1112 0x374a066c6150e45 0x270c4db86150ed2 0x3c044bf89311dfe)))))) (q (q (q (q (q (w 0x2322068c5e71112 0x3442c8830712f6 0x284175855b0cde 0x4041cd40a1802a) (w 0x1fcc1f6891681a3 0x1c8c260875d154e 0x20740ca8b9b023f 0xa447d886712fe)) (q (w 0x5404c83f10142 0x17d20bdc2eb1112 0x7242de817b08e2 0xecc3f7417b8142) (w 0x2baa0dfcbd50cde 0x65440e866f11c2 0x5ec27b8227037e 0x28401481c911f6))) (q (q (w 0x54780886707e2 0x28604c82eb1112 0xa447d811f17cd 0x5d208fc84312fe) (w 0x5d678088fb0982 0xc241828a290cd5 0x1c8c1cd82330eba 0x25b462a80f50fbe)) (q (w 0x13045248917142e 0x31d44db817505a2 0x3e1408f89310cde 0x267405780a11086) (w 0x222400a8f0110ce 0x34200ac09905d6 0x26649888fb14b2 0x286151810f05d1)))) (q (q (q (w 0x27543d78fad0ea9 0x25b47a58b5b01a3 0x69408888430142 0xbac4bf80291262) (w 0x28600a898d1112 0x25fc087c5610ea9 0x18cc0f286868223 0x1dec30c87c50fb6)) (q (w 0x270c5df84110572 0x334c27e84f90c26 0x1fcc3d781110b52 0x304c39189d5154e) (w 0x4044c6897f133a 0x44615286a912da 0x210c433832b0255 0x6940cf81991262))) (q (q (w 0x544c682eb0222 0x44644480a111f6 0x304a08fc1f104fd 0x4ae40e81a301a2) (w 0x3f3409d8ca907e5 0x1a4c34a8e99018e 0x24b4794829d059e 0x6f406c812b023e)) (q (w 0x4447c0871b10ce 0xbac4bf8015131a 0x22244b680a111f6 0x2c4c06384c48257) (w 0x4ac0f7827906fa 0x219c0de80d9000e 0x26340888f810e36 0x23ec175897f002a))))) (q (q (q (q (w 0x31e444896d0142 0x16a47d682b30d11 0xf544f487af0d62 0x2f4c5e7872513aa) (w 0x4ae0808c1317aa 0x4ac0d182791039 0x267406382f5049a 0x26340888f811382)) (q (w 0x23ec175897f002a 0x31e444896d0142 0x24c452c81a50255 0x5d64e088fb133a) (w 0x210c0cf83030255 0x27047c08175018e 0x25fc4ce896d0222 0x544c6888905d6))) (q (q (w 0x1a22063c0a111f6 0x16a47d682b307be 0x27a43d786b10d66 0x2f4c5e8872513aa) (w 0x43c4c641118312 0x43e175897f002a 0x28743c3840f0809 0x2ef442186ff02ee)) (q (w 0x3cc07e804f09e2 0x6240c5854701de 0x10d439587a112b2 0x2bc2d487b90f5e) (w 0x2634444897f116e 0x43c15282eb002a 0x28406384af11f6 0x4ae4f18070821f)))) (q (q (q (w 0x2e2464580250b32 0x68c40e807705d6 0x12bc08384f102ee 0x219c0cf8843018e) (w 0x544c688890332 0x24b2012c10f0322 0x20744338025023e 0x6940d181991262)) (q (w 0x544c68889021e 0x43e08384f0804b 0x5401284f713be 0x151a012c0c7095e) (w 0x1c8c6518aa70822 0x15840c489ed19a6 0x270c0cf850b0a1e 0x3bc08386131086))) (q (q (w 0x267405784f709e2 0x544c6888912fe 0xbac06384af09b6 0x3cc0688188823f) (w 0x149408740d1833e 0x9408f80d11086 0x28447d80c7095e 0x263444482eb12fe)) (q (w 0xa9437e4025802a 0x31e15286fe8143 0x1dea068c2a50745 0xa94452410f854a) (w 0x5ee152877c823f 0x1bd20cfc2a50e61 0xa9455141bf854a 0x146152805083cb))))))) (q (q (q (q (q (q (w 0x3aaa0f8c2a51875 0xa94023421f854a 0x93615289f6808f 0x15c212dc2a51145) (w 0xa940ac4279854a 0x9fe152851282b3 0x222145c2a511d9 0xa940014089854a)) (q (w 0xa4e1528fe88007 0xd920a8c2a502a1 0xa94422429d854a 0xa9e6b68070854b) (w 0x2634157cfc51261 0x12bc775879e8567 0x1e7a15cc4b5177a 0xcec0b942e9812a))) (q (q (w 0x1ce0058072860b 0xa7a184c0290705 0x4246bb429f8016 0xd6e014853c8213) (w 0x28ea19ac0290669 0x39a445a43658052 0xe0e0fa842a86cf 0x220a1cfc0291f9d)) (q (w 0xc6442f43a388de 0xe961688a7a8633 0xf064e78a191779 0x254523865b089d) (w 0x102c12785c300e2 0x136c77586f287af 0x377a1f6c40b000a 0x299a1f8ca231976)))) (q (q (q (w 0x26d47d788ad0aee 0x127c3d28fa10e22 0x248c22784550aaa 0xfb40b98b5d0052) (w 0x1b4c775840b07ae 0x309411d828687af 0xa4562820b1c96 0xa41dc828687db)) (q (w 0x170c1f68c7487e7 0x3bac1eb8071049e 0x26044508d7887db 0x82c713823b0d0a) (w 0x278c1378c75158a 0x3bac2e183ed00e2 0x93c205800b000a 0xf5e36586d307ae))) (q (q (w 0x6c46ef88e10351 0x18c67943ed8322 0x2542058b53000a 0x299c45643fd87ae) (w 0x156c7d087111f5e 0x9d424f87a50ab2 0x113c22a89d10aaa 0x2d4c1eb83fd1992)) (q (w 0x2d4c63a80950816 0x1562202c0950816 0x27443d6816d093e 0x10142058095089e) (w 0x2a0c60943fd87fa 0x2a1444044058202 0x22042bb8af88823 0x21dc447884b161e))))) (q (q (q (q (w 0x2e94208441390f6 0x3334080882a8823 0x1ae46e7442b877a 0xa4435c443d89ee) (w 0x10f45428bd5169e 0x9ac0e78043001a 0x2744209842b0c3a 0x46c2058ccb0766)) (q (w 0x7f45e080050016 0x3c4031809504ca 0x50c1fe801d0d96 0x59c0b083ed049e) (w 0x10ac560441387ae 0x10745a784108857 0xecc20981b909ee 0x1437984551996))) (q (q (w 0x3c41f6842b08ca 0x9940fe86cb02c2 0x50c0b3824f00c6 0x113c1eb83fd003a) (w 0x10ac491840b012a 0x5840a1840b01e2 0x7412786cb02ce 0x9940fe83d707fa)) (q (w 0x6221f6c063012a 0x2b04666828d151a 0x4046664189877a 0x740c484119582) (w 0x1ba44a681a68313 0x9cc2d381890322 0x9940fe83ed04ea 0x5840b38553049e)))) (q (q (q (w 0x2541eb814300c6 0x3df40b6416187fa 0x58422789d10f5a 0x169a0c4c0950816) (w 0x6440c482730dd2 0xb42ac43ed812a 0x113c0058af10b16 0x5841fe840b012a)) (q (w 0x2edc6d1402d84e6 0x2b043cd872b18aa 0x71424584e3077a 0x1f1c0c48559169e) (w 0xecc4e8802d0f5a 0x102c0b086d31996 0xf5c1fe801d012a 0x239a016c27507da))) (q (q (w 0x1d4c1c886d11396 0x2c6c44641898ede 0x24240308101051a 0x1f5c26e84e3152a) (w 0x2c8a1f6c01d0f36 0xfb40c482f5027a 0x122c01384c7137e 0x1f40fe87a501d2)) (q (w 0x3432d8be10bde 0xf5c00e8ccb0766 0x93c2e186d30d96 0x9c4021844f0aaa) (w 0x144e883fd0de6 0x187401689231446 0x9ac04a840b02c2 0x8ec12b806880fb)))))) (q (q (q (q (q (w 0x1a45e08d9881d3 0x3dea034c09501d2 0x1c7c0224189870e 0x2d3c0be81a901e2) (w 0x94436086b9058a 0x2a434d811b0312 0xa1c6e0846d0156 0x17bc725860b0396)) (q (w 0x3a4034805904ba 0x115466583b30016 0x1b2c00286f3089e 0xf5c1fe801d0da6) (w 0x584205824f0b86 0xb603e802d012a 0x24bc48a8b7d1375 0x40a022c9bd11f2))) (q (q (w 0x1662c0854b0afa 0x1c2034c48b1e61 0x23c038407d805a 0x3a61058db4811f) (w 0x40e2dc854b0b79 0xbfc358866105b5 0x5ec39f82008237 0x5ee46685ba82c3)) (q (w 0x4ca0c4ca3f19f9 0x32649888890192 0xe3a0e5ca790721 0x3cc0ef42518936) (w 0x1d7466f42c585fa 0x12441c3c7230ba6 0x24e400e81011826 0xa3416889b70b86)))) (q (q (q (w 0x3bc25a817287af 0xa340ef8bcf07db 0x1cb21fece67122e 0x24e4337404d809a) (w 0xb1442185c318ea 0xa347338bcf02e6 0x20412642c5922e 0xd8412586e08817)) (q (w 0x2cc00981588497 0x3a22009c04b0246 0x68c55d826704da 0x1bac03885a301aa) (w 0x2ce2d180d500e2 0x3561be83791d11 0x288c059c0b3035d 0x1c8450f41598b46))) (q (q (w 0x3294359437d8ac2 0x2a1c3a987e1130e 0x2741d984e10f36 0x104e18180f70b86) (w 0x10ae72c86d31a7d 0x1f84358867b1d1d 0x2741e2842b0e96 0x104c00e86cb0606)) (q (w 0x76a04ec5c30052 0x2b240168d2d097a 0xf2c04e80ef01e6 0xa4209801d0b86) (w 0x253c322897e805b 0xc0c0798bd0813b 0x10f669d8d0e8857 0xa345158b330689))))) (q (q (q (q (w 0x62c03f88bb1116 0x11244ea874b0eb6 0xe7221fc9210ee6 0xbd4562844980fe) (w 0x82c1dc8ead10d2 0x10ae146842a8773 0x118e5908a3d0b19 0x1c2247c1b900e1)) (q (w 0x55c481449b9586 0x99c51144af924a 0x41c372426984d2 0x42c01c86b8898b) (w 0x13462b08762898f 0x20ea26ec5a30bf5 0xaec26544ed8492 0x35613680d489eb))) (q (q (w 0x203c13a86451039 0x137427683170336 0x26aa27dc273034e 0x69c27d831704ea) (w 0x1c426e898904e6 0x124c4ad8fa289bb 0x160418b85290fb2 0x219a249c51f0b72)) (q (w 0x190445844fb9b46 0x13ec0ca8505903a 0xfc6cb80b90a17 0x1374249851f0b72) (w 0x1914407450f8322 0x24ec27d89ab032a 0x147c2dc850f00b2 0x1660c884dd0926)))) (q (q (q (w 0x32c6f083810751 0x2dfc13d86830c52 0x135c2648de30172 0x16e42de8493040a) (w 0x1640c884dd0a3e 0x1964260836480b3 0x1b0c0b689cf020e 0x147c2de85b907d6)) (q (w 0x1660c884dd00b2 0xa47ba827318bd 0x205c4a986831e0a 0x1354761822d1d96) (w 0x12042dc84e909ae 0xfc6eb851f0b7a 0x147c02c83750b72 0x16433b819109ba))) (q (q (w 0x22c038403f89ba 0x22e320898a80b3 0x273a065c98900e1 0x137202ac4b500aa) (w 0xfc02b83931576 0x6443fa8b12845b 0x41c03981dc84f7 0xfc02b839309ba)) (q (w 0x15c13d84dc80e7 0xea13dc073007e 0x13ca01dc5230216 0x1c21b2c52307d2) (w 0xd94021832704f6 0x9ee039805709ba 0x39e4134c26900e1 0x1cc13d8137064e)))))))) (q (q (q (q (q (q (q (w 0xfc11684dd0322 0x1c2039c0570166 0x1ce039822d09ce 0x4de004800d03b9) (w 0x1cc06c822d04d2 0xfc02b84dd0726 0x23c056403f9f2a 0xf0c57f407380ee)) (q (w 0x1dc03a81270012 0xe401580ac80eb 0x16f4511402b8322 0x1f2401f81910056) (w 0x1f22015c03f0322 0xea047c03f0322 0xee2df87d902f2 0x4fc09c80e500e9))) (q (q (w 0xec5118039098e 0x644015808f0216 0x16f40d8402b807e 0xae01f81910056) (w 0x6c4511803900e5 0xfc0c8851f02ee 0x2342ea402b8056 0x1ce738803b8352)) (q (w 0x16e2015c03f0056 0x288c6ef851f0fb2 0xfbc01f81910baa 0x2340d440758056) (w 0x1d401c808f9ce2 0x8a46e64039807e 0xee01f803a80eb 0x2b6132822510d1)))) (q (q (q (w 0x424277417980e2 0x5b42dc85810fb2 0x4e4015800701ca 0x64401d851f0216) (w 0x3b42dc41098072 0x147c35c81390212 0x1c0c8803b0216 0x9a400440078072)) (q (w 0x42c263813f044a 0xfc5118e710072 0x1c2004c0070322 0x1914064403984de) (w 0x11e4236803b875e 0x39c451180090a32 0x1e01f802b000e 0x322004c64107fd))) (q (q (w 0x13dc4e7402b8c82 0x26ac322822e81db 0xfc04684570266 0x14c3cf41098902) (w 0x14a43228c928217 0x42448885d51bbe 0x68440d4109807e 0x19241ff4133910e)) (q (w 0xfc084858e8273 0x4fe01f858e8213 0xaba0eec2170e5d 0xfc4e786a30c86) (w 0x8a4321898c8453 0x11cc0bb89cf0d46 0xfc7388a2308ce 0xa546ef42298212))))) (q (q (q (q (w 0x8a4238822d8baa 0x288a084c03f0212 0xfc0c885d5164a 0x9960848c2c8453) (w 0x8a432183950191 0xfc13286a30212 0xffc13b802a84d3 0x147c084822900e2)) (q (w 0x8a4047803f04d2 0x3c3a015c109007e 0x2b842788127019e 0xffa047c10701b2) (w 0x4fa067c6a30c8e 0x1f6409384211066 0x36a2084c02b15c2 0xfc09c413f8a46))) (q (q (w 0x30442c74139875e 0x1dc047817f0a3e 0x64409f81270212 0xac5708107007e) (w 0x147c115407781b2 0xfc0c880771446 0x41c23b8107000e 0x99401d4077807e)) (q (w 0xee01589cf007e 0xea047c645075d 0xfc1328a23072a 0x1dc02c81f88077) (w 0xec28f8a23000e 0x3f9409c4007807e 0x147c28c8523000e 0xac2ec803f0076)))) (q (q (q (w 0xc340a38b22800f 0xfc00380728057 0x38c1b9817c800f 0xfe00482b28077) (w 0x16633381a110f5 0x2cea039cb0500e1 0x1600280910792 0x255a03bc5a307fd)) (q (w 0x15c03b40918c8a 0x206c0d1888680ef 0xb2c72f407780ee 0x38e1cb86c10652) (w 0x242084ce690cdd 0x39a42e189b71272 0x39a457140919f76 0x3eac1be4139935a))) (q (q (w 0x184c03f8093137a 0x26dc575866f00aa 0x4e4048888700ee 0x244127897d1cd2) (w 0x24604884c1122a 0x27543d787d50b51 0x1dc26089151426 0xa447c809112d6)) (q (w 0x1a3209cc97d110e 0x284c05887230ca2 0x130448a413f8202 0x26dc4de813f02fb) (w 0x1f5478489a10cf2 0x13fc4dd832b0d82 0x23e403b813909ee 0x2444b588870052)))))) (q (q (q (q (q (w 0x219209ccfbb12fa 0x13fc0a589bb1966 0x1b34796879713da 0xa447c810100ee) (w 0x25f409c8491110e 0x219209fc09112d6 0x3cb42b182f517be 0xa340ab83e3179e)) (q (w 0x4e4248813f122a 0x25ac080807712fa 0x221c01488f90122 0x77209fc6cb0273) (w 0x92c16f8ab906ba 0x1fcc38187af1642 0x1c8c39289d50eba 0xa340808c13179e))) (q (q (w 0xd8431880d082ff 0x346187872f0eae 0x34606882b5056d 0x16a410b84f909fa) (w 0x1ebc72c82df1572 0x1c944ea87f30e06 0x30ca0d1c28d0e46 0x776246868109f2)) (q (w 0x1d4c16f81fd0dd9 0x16a44ab87b900fa 0x40403b84fd076a 0xa447c809112d6) (w 0x8a603f8139110e 0x6421d871d0111 0x1d4c52a82df0b56 0x206a115c7fb0ff2)))) (q (q (q (w 0x16ac38e824b80ae 0xb7c132c75114aa 0x8ac11480d1042e 0x53c0a981a30e8a) (w 0x7741c4811d02fe 0x2454146813f137a 0x221c048896b0202 0x266403b802911f2)) (q (w 0x6405040d19166 0xd843a981e705be 0xc0417c87630f72 0x1d1411580d11572) (w 0x5fc0a781530346 0x26f40ee8389023a 0x40448a828d027e 0x23e4443809112d6))) (q (q (w 0x22cc4cc80770052 0x3441328c3e81a3 0x1dc4cc88b30346 0x26f40ee811d0712) (w 0x40448a828d027e 0x25ac443802911f2 0xecc76c40d18122 0x68e22a85a508a2)) (q (w 0x13f408f82930495 0x40403b89991166 0xa447c809112d6 0x6c05d41e7910e) (w 0x355c114c5ad07aa 0x357402581011db2 0x1d4452a8799179e 0x1c140f3828d187e))))) (q (q (q (q (w 0x26644598c3f0ea2 0x245414681dd00ee 0x221c01488f90202 0x3442b9809112d6) (w 0x169a115c13f137a 0x85c1878071055a 0x79c392870305be 0x266427f828b0eb2)) (q (w 0xa340ee811d0712 0xa447c8101122a 0x15cc048896b110e 0x8ac09f89bd01a2) (w 0x11444ab411d80fe 0x16b41d9843908aa 0x275454087af09c2 0x77603f80770e4a))) (q (q (w 0x6fc13a873b0951 0xb7c10b801900e2 0x8a427041bf8ea2 0x6fc3cc8a551aae) (w 0x774609814f02a6 0x25ac0808077023a 0x266445988870122 0xa447c8915051a)) (q (w 0x4fc4de80d10ae6 0xf542d6411d8456 0x15cc10f828b09c2 0x26ec13380e2837f) (w 0x138403884f709fe 0x2444b581010042 0x6f4443802911f2 0xd841ae870081c7)))) (q (q (q (w 0x6fc07181f11642 0x2a043d782df042e 0x1c944ea875d0e06 0xbd408e87450e46) (w 0x11c43280d10456 0x2454146813f137a 0x40403b89991166 0xa447c809112d6)) (q (w 0x6416f4091910e 0x4044ea874b0e8a 0x4e4369809081a3 0x38e1068ebc8123) (w 0x24609c8091049d 0x273c08ec27518e9 0x24409ccddb1716 0x26da09fc4f70b46))) (q (q (w 0x77632281bd84ea 0x197a0f3c07d12ae 0x1ee41d987531a96 0x206c22f8a1b174a) (w 0x47413a89b704e6 0x1dc3698915051a 0x21044b580f7027e 0x93c01488f90122)) (q (w 0x12b46088d108453 0x276c3dd8c1f080e 0x19144ab8c751852 0x93c2e181e7136e) (w 0x221a0f3c2750452 0x472114c07f1472 0x26ec09f824f005a 0x23e4048884103ce))))))) (q (q (q (q (q (q (w 0x10ec2c1402d8052 0x4762208501086e 0x221a09fc2731035 0x21044b58077023a) (w 0x47601488f90122 0x5f20f3c64f1e81 0x1ee439588871a3e 0x1dc36b8fad022a)) (q (w 0x244420802911f2 0x79c571802d12fa 0x117c09f411592d6 0x25f403b815717a6) (w 0x24442080f7005a 0x2454443802911f2 0x26dc08a89bd0d9a 0x45608e896b03ce))) (q (q (w 0x9cc40d845f0379 0xa411488f8823b 0xa0209fc0911082 0x133c2698af70382) (w 0xf145a9821115d2 0x4fc13a8c75139e 0x4742d687b90e56 0x45401680770b46)) (q (w 0x2f9c443411592ae 0x158c2d487b90e56 0x23e403b811510ca 0x25f404888410052) (w 0x4e2016c1dd005a 0x2442d1802d09ee 0x12b41e387ba805b 0x24603e84f109e6)))) (q (q (q (w 0x10b2016c02d00e1 0xb4472c874b0ece 0x45601680770d52 0xb6410c85dd0c01) (w 0x43c3e186cd122a 0x19ec1ef8417137a 0x1ac43598b0d0b5a 0x1db43a589e914aa)) (q (w 0x194c4cc87670ed6 0x43e016892f00ee 0x43c35482d10859 0xb7a087c02d00ee) (w 0x2b4c4ba411d851a 0x4e642e8925130a 0x1c209fc23900e1 0x1f044c1417d9656))) (q (q (w 0x70622a8c70837b 0xbc20eec35914ed 0x1d120f3c925095e 0x3eb2009cc130026) (w 0x3f7c03842199fc6 0x8ae4f486b28453 0x1c9408889e91e0d 0x21da11cc9e102ae)) (q (w 0x3ee417841e783ce 0x1214477887311ca 0x1c920f3c1e70052 0x137a115c5f90456) (w 0x27a43818a810236 0x92e72780708237 0x9964858eed1239 0x240c3b782fd0721))))) (q (q (q (q (w 0x1f047af879b11ca 0x72c72c426981ea 0x2494477890b05fa 0x262a134c0f504d2) (w 0x28439e426f805a 0x52c4f6427b8402 0x2a0408d81bc8503 0x3e6a0deca811c1a)) (q (w 0x27b2157cf8109fe 0x12440ab89a5054a 0x2e1c27f84fd0202 0xb62159c305152a) (w 0xade2fc86b313fa 0x3d7a08ec1010239 0x40465742f18202 0x2452182cdb11ed6))) (q (q (w 0x25f447c892f142a 0x2404509891c861f 0x2dd40384329930a 0xd963ec85be86bb) (w 0x31ec231848510a1 0xd643e9437586b2 0x4de007813686fb 0x442056c0ad1a1d)) (q (w 0x284a088c10105fe 0x2ea1c0c561127a 0xb742d683d50042 0x1d2c52a84e11aae) (w 0x1db41fa857302a6 0x2df4403839b0ece 0x26f205dc2ff06b2 0x2ea1c9c9c30c82)))) (q (q (q (w 0x2ec460a40bb89fe 0xecc58e43a988b2 0xf0e6ec8744876b 0x26921f1c60d0fb1) (w 0x10f405643e99e0e 0xd6459040ad8416 0xfae49a88ff1392 0x1aba1f7c0ef160d)) (q (w 0xfbc230431b8636 0x4347b343f59122 0x5cc2a088410cd2 0x2141d484430a22) (w 0x1f4403884590fce 0x7ec39387890e46 0x1ebc5ee811f0e6a 0x26642ae89e113aa))) (q (q (w 0x17640ab84350abe 0x26c41cf40858c92 0x1f9c04280ef03f7 0x17dc1d982771036) (w 0x10cc2e189d9168a 0x192403889150416 0x7ee08681fa810b 0x3e4c1a082f50d9d)) (q (w 0xe7e4f087230eba 0xea64ec8f2d0869 0x93424580871e3d 0x14341fd82a509e2) (w 0x3e407e817309ee 0x2f445e7810f01de 0x10d414682ff0aba 0x27644598999156a)))))) (q (q (q (q (q (w 0x360c0ab86490866 0x2146948433167e 0x21e1ac8462810b 0x21407cc27707e1) (w 0xc6c1cd408580e2 0x3ab470580368637 0xc6a01bc20b1c9e 0x1bba18dc9e50fd6)) (q (w 0x10f46b983510b0e 0xc6c0778ab3160e 0x17e4096803705ea 0x2d145238ccf175a) (w 0xe7a18dc20b0b86 0xe7e0ab835907de 0x24540ab831b0da9 0x1c4324843300be))) (q (q (w 0x14a4420431b810a 0x2ad458b842b0c72 0x55c3248433168a 0x3e4042831b1a52) (w 0xe7c747408580e2 0x1c40a386131a7e 0xfbe04286128637 0xea632484330751)) (q (w 0xfbe694815707de 0x23f400b852910c9 0x1141ac8f931abe 0x2c5c0ab86131d1e) (w 0x360c69f88b3156a 0x10cc327831b07de 0x1c407c80850c92 0x1c200bc4330bd6)))) (q (q (q (w 0x3b40b94045873e 0x23ac5be895e810b 0x3b6490890712ba 0x3e64ae81fb1e9d) (w 0x20d41dc810d0879 0x7ee4838a1f193e 0x4344f08c9f1069 0x7ec03f80ad01de)) (q (w 0x2aca0fdc95d120e 0x7ec6b98acf16ee 0x24842e180710416 0x1aca0fdc01702de) (w 0x120c3f0803705ea 0x16844698853150e 0x2eb42fc81731212 0x291c6968ccf0766))) (q (q (w 0x2434038820b16ea 0xd7218dc5c31236 0x196c3c543ef878a 0xfee1058ac5163e) (w 0x394c077843d0771 0x17c1d983fb00fe 0x10b62e18b75148e 0x11545408ef70895)) (q (w 0x3c7c5d9872507f2 0x10d62488157143e 0x5cc248842d00e1 0x170c18d815707de) (w 0x31c4423431b83f6 0x1fc17a81350b06 0xecc1fd8173006e 0x291c02f8d2d175a))))) (q (q (q (q (w 0xcc42e1820b16ea 0x1c423789a709ee 0xde0fd831b083e 0x5bc0388277087d) (w 0x30120fdc017120e 0x1dac1c8431b8a52 0x40448d89090236 0xc6c417433182e6)) (q (w 0x13dc08d82690e4a 0x404198846f134e 0x23944e688cf02e6 0xdc0fd89031236) (w 0x4041c342698b86 0x23fc4dd8a15051a 0x12440ab8991126a 0xa3417f8b148637))) (q (q (w 0x1142198ca9509fe 0xd5479043879c02 0x1dbc050838f0616 0x21e440487b90102) (w 0x1fc1c3845508e6 0x225407d80ff086a 0xbc47af88f111e6 0xfbe24881570662)) (q (w 0x249c216c4ff05e1 0xc6e18d83ef11ce 0x269c27b82f10521 0xf3c0b9831b08de) (w 0x1b5401b81fb04d2 0x7ee0568070806f 0x284c134c07f07d9 0x1d843828a1f13c2)))) (q (q (q (w 0xc6e0ab88ff07d6 0x2f521f5c81117ed 0x26ec47c898b09fe 0xfbe01b861287db) (w 0x10de490804512bd 0x216460b852912a1 0x1fcc4ab89650c2a 0x1da441a875b0f42)) (q (w 0x23ac076842f0ece 0x5bc4af8359086e 0xfbc00b8921120e 0x2546b08ac481db) (w 0x1c43ba889b02df 0xdc07683c51492 0x24344848fac886f 0x1f2c1cc8b1e8873))) (q (q (w 0xc4c741846f0733 0x10e4141826b0e1a 0xbd411289e50f72 0x1c448e820b03b2) (w 0xfbc0768903086e 0x5bc0f04437806e 0x1c40b7c77516ea 0x3b421dc3c51492)) (q (w 0x78c64b443f806e 0x157c22e8689033e 0x1acc2d488790aba 0x272403089930d62) (w 0x3bc21e419f9352 0x9ac1cc88c303c7 0x1fac0cf846f0506 0xe7c4f288230f72))))))))) (q (q (q (q (q (q (q (q (w 0x7640a382f5044a 0x193c2ec82770416 0x10dc21f807102e6 0x67e01b83ef01da) (w 0x89627b8fd31f59 0x25845bd842318e1 0x2734112890d08de 0x13dc481891b123a)) (q (w 0x13147868c34844b 0x1c8c5de8aa7020e 0x25c78f8a1f0916 0x10a420483f900fe) (w 0x273c5e58a7108a2 0x3e4c4c9439f878a 0x2c8c5de80ef17a6 0x11942aa81770942))) (q (q (w 0x273c27b839f08aa 0x2c8c1ce442982ae 0x10a428a851f00fe 0x334a214c157139e) (w 0x15842458455171e 0x13dc49386df073e 0xe7e49b8157139e 0x2c8c1d0822b1a3d)) (q (w 0x11bc28f8b7b09da 0x239c49a839f0b46 0x238c27b82250852 0xfbc01b89cf078a) (w 0x10e2112c19f01da 0x13dc638422b9fa6 0x2dec5fb8b410846 0xe6a1cfc46f07d6)))) (q (q (q (w 0x1aa1f5c89101e2 0x14a44178c9d150e 0x8ac1cf83b307d6 0x247447289cd0202) (w 0x3b41f789031236 0x2402115c19f02e6 0x26a403089930222 0x357c5df8a9880c3)) (q (w 0x2a9c61a847d00c2 0x1fc1fc8a1f0e46 0x4460ab84510896 0x284a030c0611391) (w 0x55c47f847d019a 0x3eb430a87b08847 0x55c54a88f10ac2 0xbfc0808f928853))) (q (q (w 0x1841ac84230852 0x55c08883b307da 0x24d41c089268223 0x44608888e7126e) (w 0x32741f585291091 0x24044ea82ff0202 0xda2194c9c90652 0x1214428856d190a)) (q (w 0x38c21b4c35911f2 0xbfc5768615052a 0x4043918f93162e 0xca41ac83691426) (w 0xecc5fb432982ae 0x20c429c806b0756 0x259442a8529089a 0x1d7455387f31502))))) (q (q (q (q (w 0x24bc50987230e4a 0xca44738937126a 0x5cc1f781110506 0x3b4112822b033e) (w 0x10a447c4111806e 0x3e4c0588a988653 0x1841ac83290202 0x13fc5e9406182ae)) (q (w 0x239c49a89270202 0x44422a846f00c2 0x8940b9822b02ae 0x67c07683ef006e) (w 0x170c1ae403780e2 0x9f41cc4061878a 0x232c00782f5052e 0x111c04a88a904d6))) (q (q (w 0x2dd45238ccf07f6 0x82c10485c317b6 0x253c492807100c2 0x1863098017006e) (w 0x17e467e89eb0d59 0x1fea076c67b0cba 0x189c36e81118c5a 0x3b633d835901da)) (q (w 0x5be1e28a4902dd 0x1e3407d849d19e9 0x15bc08f871d0ee2 0x21e455c845b08ba) (w 0x25dc4538975170e 0x3a741cc411f9306 0x47c23782830a52 0x27541fa816f02e6)))) (q (q (q (w 0xe343cd87b90ece 0x76440982f513ca 0xd642ec82770416 0x253c36a890b130a) (w 0x249400b806100e2 0x7f415b4061806e 0x273c6968d2309ee 0x5cc0e58c3e823f)) (q (w 0x5c4a785c3023e 0xa34492898305fe 0xdc485806111de 0x11420cfc61302df) (w 0x16b469c845504c2 0x1acc4ba85f900e2 0x273c1e284f7073e 0x1e441d984ba8413))) (q (q (w 0x644ba81f1073e 0x304c4e580bb029e 0x8240b98f0b082a 0x1d2c54389e914aa) (w 0x1d9c3b5876d13aa 0x67c4c2835916fa 0x18447782ff02de 0x253c48589251306)) (q (w 0x5c01b88a712ee 0xebc294822e802f 0xe541f840378242 0x60a00bc01700c3) (w 0x2ee00b80710b86 0x5c47d8a590589 0x67e00b866e82df 0x7c627b89cf1211)))))) (q (q (q (q (q (w 0x2b2104c0170779 0x1d9c03f89d50f3a 0x8960ab8391073a 0x13dc27f89cf02e5) (w 0x5ba117c6530457 0x194c486416f8176 0x9860f8891b139a 0x1cac50f840b13c1)) (q (w 0xa3437c868b0fae 0x2f44134839c852f 0xd4c14b82fb179e 0x55c2ec825106aa) (w 0x2c2c1594269851a 0x5cc24882f115ba 0xa5e47f828d1322 0x3ada159cf9b02dd))) (q (q (w 0x3ec2af87a11746 0x1443d780830102 0x2a5443c84351ebe 0xa4422f89cf02e6) (w 0xbfc54c8667112a 0x9840ab84330bb2 0x216042865280a3 0xade404881503e6)) (q (w 0xcc4080859f11e1 0x278407784b502e6 0x1db403f89d514aa 0xadc1c8839d0ece) (w 0x146130815700a2 0x11b442880e50bb5 0x3d7c1c38cb501de 0x1540b98a950922)))) (q (q (q (w 0xbfc5768a990522 0x2faa15bc15705ea 0x273c25a829101de 0xbc432988f0858b) (w 0xadc16281730662 0x55c15980510126 0x5bc320807104c2 0x212028c0bb033e)) (q (w 0x25d447781f305fe 0x5c028898312fe 0x9a2028c0bb033e 0x246c45f89a50c82) (w 0x23f45e8408591fe 0x20840fb8b2304c3 0x55c14686d7010a 0x21648d88ff0636))) (q (q (w 0x214159c2ff1999 0x147c1468260856f 0x2e8a130c9cf0522 0x1e840248eb70ad6) (w 0x2043b3876901f6 0x35ec3a3839b0106 0x1214404885106ae 0x5cc73f8157112a)) (q (w 0x10cc32082b704c2 0x7dc480404982ae 0xe1c20283751b92 0x289c0b983b30922) (w 0x11c403880930a2a 0x21410481570092 0x2ec0cf801702de 0x12600b886f00a2))))) (q (q (q (q (w 0x14602480170191 0x20e028808f0091 0x393c3b782f50715 0x198c1ac82890fae) (w 0x17044dc895f15ba 0x484488818303ee 0x9643228edf00e2 0x1c2b280170922)) (q (w 0x21604180510092 0x16c454886771071 0x20c024819d010a 0x26e41be895e810b) (w 0x1914090891103ee 0x1c2b2825902ae 0x20c0428079013a 0x146024801700a2))) (q (q (w 0x260d280091319 0x20ba041c049002e 0xa82042c80b038e 0x1640948e5915fa) (w 0x1c2b281910baa 0xd9202cc079051a 0xe1c22884f7077e 0x1c402c84710126)) (q (w 0x404336808502ae 0x64424880bb00f2 0x6740cb81a10aca 0x1442198049000e) (w 0x71c41c40598106 0x14404180591522 0xbba024c049033a 0x284c5e787230d56)))) (q (q (q (w 0x1a9a028c17305e2 0x273a024c0170092 0x184c1c94059920a 0x12400b8209008a) (w 0x44a041c01710de 0x12d402a88e90016 0xa2a002c093000a 0x2a5432940558e02)) (q (w 0x25c15c408591e2 0x1411c8ae901de 0x27044e783c509ee 0x23e03888fb131a) (w 0x23c0b98f8102e9 0x12400b898d14b2 0x8240ab8083033e 0xacc329808a811f))) (q (q (w 0x22a04ec9cf09ee 0xacc04280bb83e6 0x23c7cd809d02e6 0x216041819f002e) (w 0x262047c09705d1 0x23c28a8173070a 0x12400b802500e2 0x8240ab8083033e)) (q (w 0xacc2244049810a 0x284a04bc1570a2a 0x5cc1598ccd13ce 0x2140248f9b012e) (w 0x20c0cf80170412 0x5c353801710de 0x36fc4b182c68093 0x2b44bc806300da))))))) (q (q (q (q (q (q (w 0x24c1058b1f158a 0x1c0c88a2300e2 0x4cc0e3884080c7 0x67c00480c90c82) (w 0x1a9c0248017033a 0x9341494009802e 0x172c063821e802f 0x53c0ea80fd0a1a)) (q (w 0x29dc31e8af902a6 0x1260438a411dc2 0x5ca041c3590cf6 0x2164ae84ff01f2) (w 0x2402043c18300e1 0x25e27f8a4f100e 0x264c04cc1011dc1 0x2b6080811a813b))) (q (q (w 0x21b2063c53b00e1 0x2664288d330132 0x160452182ed10a9 0x16ea07cc5a30a7e) (w 0x46e0c883f10902 0x2eda090c6cb0011 0x52458382b101de 0x18b43f5412986b2)) (q (w 0x210408681728267 0xbd418684ff1a1e 0x192409986af0d5a 0x19ec2e18a470bf2) (w 0x393c1448d008267 0x77435682f50fc6 0x19ec0998957010a 0x1b2c2fc8e8f06b2)))) (q (q (q (w 0x2d142e18a470416 0x3a3a042c0711a7e 0xa3417f86cb0106 0x276469f8085156a) (w 0x360c2c78009168a 0x34b436c81da8107 0x47a042c20f00fa 0x4ce4e7829105fe)) (q (w 0x11743b7830b0539 0x2ee453b8e4d0fd6 0x232c33d82f50d5a 0x1b2c40585f9123a) (w 0x1c413b8a470416 0x246c48681f11136 0x83c03e890f1132 0x9c3d3416f8b86))) (q (q (w 0x21ac0ae83b10ab2 0x2dc1df89c90252 0x1c45ba820b0d96 0x5bc107807d0f6e) (w 0x9e2e1808502e6 0x82c05bc8cb1df5 0xbd40b7c0710253 0x5d62e1820f00fa)) (q (w 0x1b2c2fc8f3901ad 0x1c42e18085148e 0x170c043802702ea 0x2c8c77089c8804f) (w 0x12f407781070d96 0x1f469683cb03b6 0x331408e417591fe 0x54c3a580d10142))))) (q (q (q (q (w 0xa341c782510ece 0x106431580548143 0x1fec3dc85ab0dc2 0x9440a780a080ab) (w 0xd6447f88bf05f6 0x1b2c4e48ee11392 0x1c40ba81730202 0x170c2ec891b11fe)) (q (w 0x5d60048083004e 0xf140bb89191639 0x1ac20bbcc1f139e 0x1b2c48e867b1e72) (w 0x20c01381f1139a 0x4520c1c1750012 0x4564c588f90202 0x1fc55c81a310f1))) (q (q (w 0x4040568d5d0f66 0xf640d5419f851a 0x21e45d28bb90f66 0x19ec32780ed08aa) (w 0x9c402141a189fe 0x4ec0dd80ed08d6 0x3640d080ef027a 0xa4403e85d9112e)) (q (w 0xd8c4288359012e 0x1c407184ff1202 0xbd45768a9905fe 0x60c099817300fa) (w 0x20c0ba8009004e 0x240204bc1210b86 0x4ee27f81dd033e 0x25c09d809d11e1)))) (q (q (q (w 0x60c09981730242 0x20c01385c302ea 0xf43cf40978012 0xbfc08a809d8c82) (w 0x2bac0b980e31f3a 0x25c6668223077a 0x20c03e85c3004e 0x18c0d840278012)) (q (w 0x3a5430f802680c7 0x9e01383ff034a 0x47c25e8b971645 0x25e473893500fa) (w 0x2ae41af8eb104f1 0xf543ae87af1642 0x2f545e9872313aa 0x13fc0a48e731e86))) (q (q (w 0x34412d41158202 0xa342d4817f0f5e 0x6ec135807a81a3 0x3442ad81850302) (w 0x1f41a883610df2 0xbe4180815d09fe 0x45442a80d90606 0x1252068c89d1252)) (q (w 0x13840a9801b07be 0x304c3a288791aae 0x1ec43ca85730d5a 0x340452787e30e46) (w 0x19ec08084ff051a 0xecc03f806881b3 0x162424b844f0ab2 0x1a61d5840708ca)))))) (q (q (q (q (q (w 0x57403480d11645 0x24a449a811510aa 0x36449f88e7113a 0x13fc36589370cf6) (w 0x38c44f809702e6 0x17c473828d00e2 0x24041807d0b86 0x24d44818929113a)) (q (w 0x187c0138927125e 0x9e013892f028a 0x9e013824f0011 0x20e08082b11e85) (w 0x812068c1d900e1 0x4342db84f1093e 0xac31d40d98a3e 0xd6433d80d90492))) (q (q (w 0x3a3c6b985f90f5a 0x1b2c3858a47199e 0x2d1469f80710416 0x170c01380090cde) (w 0xae004824f00be 0x17e08d82830f59 0x170c06cc6cb010e 0x93c01580270012)) (q (w 0x78c1cc402b8012 0x4a417a81350672 0x2f6c107807d0416 0x16ec5a085c3010a) (w 0x2409082830f5a 0x1c4015802708de 0x3642e18087028e 0x93c00480270b86)))) (q (q (q (w 0x3404432402b8012 0x118c33d87690292 0x2ad4747828d0b1a 0x4840788b451a7e) (w 0x3b8474740858056 0x2c8c47e86cb1a7e 0x2404284850a52 0x93c337802b004e)) (q (w 0x237a042cd830012 0x1c5c00940878126 0x14a43f58725105e 0xdac35880ad0202) (w 0x29dc33d817301e2 0x246c4e6891d02ee 0x11bc2e1853f1132 0x1eb45a0829109ee))) (q (q (w 0x21400481210506 0xe32009c02b004e 0x2c8c47e82db14f2 0xecc0a48bd4815b) (w 0x101c0b9844b0132 0x3c405682270a3e 0x4c14684f708de 0xa0c3d68b410522)) (q (w 0x9c04280090242 0x327442440998056 0xb6c770874b1392 0x2642948b2311fa) (w 0x2d041488013051a 0x9c00482830f5a 0x4e0158121010a 0x266009802b1999))))) (q (q (q (q (w 0x3e6a056c0130779 0xe4a06cca5905fe 0x40405680d91dc2 0x4c11181730132) (w 0x484042802b0b86 0x13ea009c009049e 0x3c41cd83bd0292 0x2c8c1da8ed88133)) (q (w 0x170c5a0852909ee 0xbb442a81450202 0x25c0b9810101f2 0x24dc03880e3113e) (w 0x9c2e1828d0242 0x240c004808500fa 0x4c473892f126a 0x4e004824f0056))) (q (q (w 0x39641c9874b0b35 0x159408080d9077a 0x17c0158079000e 0x2401380130d96) (w 0x24365805f0d4e 0x1752009c013004e 0x9e0c8829513ba 0x260048013049d)) (q (w 0x3e9c00f40139f6e 0xae0048fa0803f 0x7c02fc0091df9 0x22b467c80130012) (w 0xbfc22440858012 0xe72056c157012f 0x1434152824d0102 0x11cc400881b021e)))) (q (q (q (w 0x2f44056844f08aa 0x22cc4cc828d05fe 0x7fc02640f982ae 0x1d2c3ad8a2b068a) (w 0x1940728184809b 0x120c206812700b6 0x18fc6f4406583ae 0x3e4056806580ca)) (q (w 0x118c1a8842b1082 0xf843b540ad82ae 0x143401a830b0bfe 0x20412682a50df2) (w 0x11cc1d98801144a 0x1fc227845308aa 0x22bc1ce807f00ca 0x2b4323883f132a))) (q (q (w 0xbfc5e8842b085a 0xd541a98351051a 0x55c23183571f5e 0x55c1ce40359f62) (w 0x93418586f880cb 0x194026804f0ece 0xa344cc88b3135a 0x118c1aa835305fe)) (q (w 0x1d9c185404d82ae 0xd14126875b0df2 0x18942018995115e 0xd5401a804d0c8e) (w 0x118c5e8817306a6 0xbfc7d88157085a 0xa34009800900be 0x24456802b010a)))))))) (q (q (q (q (q (w 0xb9403840358d96 0x2401a8c74809b 0x10627b8040806b 0xd600480351369) (w 0x122032c01f1f6d 0x19467c828d05fe 0xd41ac805f0cf6 0x2445680091f42)) (q (w 0x218c294883e806b 0x3ec2042cbe30093 0x327c5c881570d96 0x165c11381731cca) (w 0xc1c2378b410232 0xd40048fb71f42 0x31d400489b500be 0x303407640ad8012))) (q (q (w 0x156c088876281cb 0xd647db846f01ca 0xd4004805f1f42 0xd60048c75015a) (w 0x16ac2d483dd1a29 0x2401a871080bf 0x2b62598070806b 0x248a072c0350c25)) (q (w 0xfe46e040ed909a 0x11bc6a180ec81f3 0x173c2e686dc81db 0x2407289b4821b) (w 0x1e84077804081cb 0xbfc3b38f930432 0x15840328cf916fa 0x3bf47d888ad02ae)))) (q (q (q (w 0x10601580e50012 0x1584032880719f1 0x5cc77e8fb1115a 0x3941ac80090082) (w 0x39ac50f40418056 0x1047d880ed00fe 0xac07286d70026 0x93c0048c750012)) (q (w 0x1fdc5ca4013806a 0x1c42015c5610162 0x3e7a009c0090026 0x6940048a23072a) (w 0x192c02440358026 0x6740cb8fa3006e 0x19fc0e38ea0806f 0x9dc4214041806e))) (q (q (w 0x71c1f840498baa 0x1940e38c9280cb 0x10432180710092 0x6740048035006e) (w 0x1847e140358026 0x4e0048013006a 0x1afa01acdaf0a35 0x49a01bc691064a)) (q (w 0xee403840418d2e 0x18618a8d8c8093 0x1962d580ef07a5 0x11fa072c5210e1d) (w 0xa440dc410f863a 0x45633c87288223 0x9ea08cc6411165 0x53c16f821703a6))))) (q (q (q (q (w 0x6408dc28d1cb2 0x15dc669404b8096 0x10940c2411f8292 0x273c28b8fe48243) (w 0x72408141298bb2 0x5163478c3c8277 0x5d60148e691999 0xf54010841702c1)) (q (w 0x13842d685a9091a 0xaba0b0c9f107d2 0x5cc038816104ea 0x1ebc08e82170b46) (w 0x27544f487031502 0x17643a28d5d0e4a 0x5d414681730202 0x344c13a803c82eb))) (q (q (w 0xb4038864101c6 0x5d60ba807f00fa 0x333445c82830e31 0x5de01488f10522) (w 0x42a0bfcdf11375 0x1f1c5a0817f0c82 0xefc27087ad09ee 0x7f432f83b30792)) (q (w 0x1c943818a81023a 0x40403e87451aba 0x32c0b98177051a 0x11bc0f4417f82ea) (w 0x13841d9845108d2 0x7f408e87510f32 0x40403e8071163e 0x1fc06585c302ee)))) (w 0x6060bf817502e6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,143617366974359995321851920390),(2,571994192540046989975256162449),(3,1761313),(4,1117019714067316767),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(9,136352328269855),(10,131956496031856),(11,7890565455356656166736593024065546),(14,14362787926),(15,8486434621296122732641),(17,1121523315909451977),(18,1080944732324888602),(19,8302025738899659399201),(20,1581239),(21,4198810400709563766922617561538582),(22,12952879201),(24,8043712753078981705863),(25,517287690242628605853346771535619414253600),(26,9187564043225643221106),(27,1121523862712033394),(28,1384593),(29,56523960509000859153277068),(30,1080984320984899696),(31,131956429291553),(32,1139547611365736648),(34,571983611118188938019704406047),(35,309515236545769524621889232925),(36,4685697187453147622579591125917722),(37,51509917566327511716495674917269979151),(38,981898531509158030),(40,291312613089681639774820795995570206662682),(41,8855450546118566215735),(42,39461938150166757315176349699717342854711643226144),(43,1581201),(44,9150666051479267893455),(47,517287686287229437162144291390661566562336),(48,1121514516997644435),(49,69823731156440545184112673),(50,30408058025116652947954950549845262359),(52,40047435733292929892423957012279459871),(53,12618117929805699014681),(55,936862535705043083),(56,174),(57,1187870),(58,136355549880529),(59,7114334241),(60,12214255649),(62,14698537099),(65,240186664156282863713954029597),(66,8892366595147557994520),(67,8523382166934332498065),(68,23575307942155871548686342),(69,15033311328),(70,123709487816849),(71,8855369496720516964464),(72,8080646800015688384618),(75,43223562456053045203820570),(76,41875550120954922289246691318659538966),(78,8855423557507694510187),(79,117659959230615),(80,1282431698577887532887232733330530855119216658),(81,1139547609419415733),(83,9150517408498885935224),(86,118211392749703),(88,309514329630138465305336471574),(89,106112536551457),(90,121510196502728),(91,56221839838149382274859123),(92,123709890822174),(93,67704310519439662506237984),(94,1116995523670302840),(95,1085495068377948360),(99,127007486197895),(100,131954281152545),(101,15033966688),(102,86745039725303814443991066),(103,126458871152673),(104,1085494516138827890),(106,7121294488999264649232),(107,7626810007714493832351594782195768),(108,74962256118053577792364599),(112,4462657536921223530864991035064458),(113,8523328109443005104263),(114,9298280541962410467443),(116,9187564043223428407471),(117,465519862336850895076083253388),(118,76171477306276167078764686),(120,1135012671697158205),(124,1013423727357075531),(129,1013430327178813600),(132,1687745),(133,72543850833281343355224119),(134,208915598712892),(135,9187316318855106994291),(136,9187564043223361249334),(138,1121514517064523893),(139,9187460451637516640371),(140,925731),(141,51509917566327511716459643920892116998),(142,93695994163116321102151711),(143,309514329224215505248077455382),(144,66498484158208914511577236),(146,7084391982655930638369),(147,14228750536),(148,9187518998432672448654),(149,113813212446865),(150,139103322218696),(151,604180330333784201347477020825),(152,1121520014421336178),(153,4685796232328693435870563699007547),(155,8264952087524081270817),(156,76170591758956942238367832),(157,8302021240248841281689),(159,12550774955),(162,1121513417552896114),(163,15503646784),(166,1139532212229767201),(168,7869884441453394024628792596889617),(170,1117024664151597271),(172,9664471073),(176,2305136722375746114517990351792256367200468864481682964494),(177,707150362641645626),(181,5111761497232619485836955430944798),(182,123709286916303),(183,69822329100303200804716659),(185,14362820694),(186,2765606861916789549523436499808709140810039327),(187,8523382164184613257270),(188,101716906524814),(189,1013424279260496014),(190,136904701427881),(191,2765606861916789549523436499808688248277164046),(192,2765606861916789549523436499808704193007714335),(195,9150598484287764537398),(196,37781330209935160542314528),(211,85772108693537),(212,105563586494497),(214,788215701059149854),(215,85771571437601),(216,123158188490785),(217,83572547919905),(218,1135012671898730676),(219,67706930258886040453578785),(222,69955653855569445169670854628402978838),(223,67797768039999964398932169738355474454),(224,596758430023418982762189094944),(229,170978420654112),(237,91819019944070),(238,309521584070535900715809177632),(239,39881261899389527615064919489227513878),(240,124804368777350),(242,36272091640008665385730100),(243,37388959407294623852919784174948450329),(244,9150666051479267770566),(245,95117554827398),(246,99515601338502),(252,8265006116423945207841),(253,127005875159182),(256,1324114368224616454),(257,12282306727),(258,132506252378321),(259,127008761110697),(264,977397681265098894),(265,76473745654660274002067534),(266,136904298930380),(268,309514329630174497402702463008),(269,9150666051479267631272),(270,1368207),(272,4868318102953192130084776423186457),(273,74962256293718162583183475),(274,4685689757391776525440284788785183),(275,123709622419609),(276,1117024664487215239),(277,8523328109439380889689),(278,1013423728497917985),(279,4685749181839315248471806189174816),(282,37783174906860529969782809),(283,20771459326486016481161409988053434394),(286,8302012232496138797080),(287,1941675),(288,1139547611030298790),(289,29318849468124207614500886),(291,75264635128894884081246356),(293,127005942538418),(294,14351814606019314769930),(295,1794162),(296,34759015660898587941011482),(297,16980508762),(301,14351832620417824284678),(306,41875103893066900871162440650368221206),(308,11601353052495474909730380184336071160222908066262509599055889),(311,15033966698),(318,571994192503022884788084400151),(319,297135835857889432578000748568),(320,27808651527870649867673622),(321,1135039612752502985),(322,1139547611097038878),(327,9298280541962209190092),(328,14564114486),(329,963203790936997240536834424849),(330,123708950945945),(331,1520403213154090195655481592596785783224400352205605175327),(332,100617462112370),(335,6899897523071393882256),(337,100617327632498),(339,102815814008966),(340,819754100241612915),(341,136903762043084),(343,74962256262186360202010711),(344,1292568831142920221),(350,37783396492984790827851801),(358,1121523315305160857),(364,11437499272096421175334),(368,1116998273120755879),(369,1121499123834839191),(371,113813212414094),(373,131956093378672),(374,37781108803955435071840278),(376,284753715345052498620269723679),(386,126456051720215),(388,9335174030109896532046),(391,5801308946536808517059803033034783),(392,871585958027008451779867836448),(395,1013428127551463581),(396,4543799551110257259754182165364767),(406,1121498023584948377),(409,1116998273120780440),(410,9150454358654194024600),(411,299616249518986732075724759071),(414,10588994101595125514272),(416,94905288935630121780789279),(429,1013427576855863319),(430,127008761233591),(435,9335174030109829619916),(445,995415378779332723),(447,537320987417808517285672173590),(449,66498631651092862805975184),(457,16913399932),(458,1974417),(462,2398328948755641090062),(463,4888617853391826006118048977059872),(464,1135039612819472587),(465,9335174024063186772175),(466,53174069311323840269386648108562382870),(468,623989487688920364919254409242),(470,74962293182698311858643142),(472,121510733349021),(475,37222846517228019213326997614924824720),(477,8302021235300099137689),(478,16107651130),(480,69823509831548701609443443),(481,26296202859673312393682958),(485,1040455773166362759),(487,8892371093253319475315),(491,2676403879127587608488645583975778824306810906),(497,9187564044325758935197),(499,74962293196215708481609896),(504,1085473072976502815),(505,72542412189928121055707251),(507,8855279414832968810608),(510,2676403880956371528608055507274922307856105503),(512,5132066196709777698117437411999896),(514,26297162157928485549760538),(520,131953609859095),(521,69819930712773014048923673),(522,299607786041985620508739362830),(525,1121528813467697312),(526,136903761952921),(527,1139543211977072800),(531,1013428677307007133),(534,2454456317570696583682623694700575),(535,2398346975798534291481),(536,1135039612819472525),(541,69823509831548704025665650),(550,1013428677374443677),(566,116562259992721),(573,1121520016837714127),(578,123707273224246),(579,1121520016166494365),(580,72544072581561033482879120),(583,136905372786904),(588,12470404365078758055954),(589,127558852591799),(594,120410819158130),(597,66196068168295132548989075),(600,981902380739747955),(603,981901281160478835),(604,981902380672106611),(608,1532018),(609,2535585955985303143781221217329166),(613,98968060395688),(614,1139534414675976345),(616,114852565094406982325723196),(626,977399330801049742),(629,1085491220020134100),(634,101716839465128),(637,16107405340),(641,8486466158589753491595),(642,8855139796089506619408),(645,1080949682139832351),(659,1139547610023633080),(660,132506251927705),(665,139104932905062),(666,9187564036076602826866),(667,1008925627905581208),(674,1085497268072366281),(679,121510196109427),(682,132505379938511),(690,14362001441),(698,15975290212992829071374),(701,188570606698528),(703,113261778690220),(709,72543814313632103021019278),(710,11806461178467179749408),(716,121510599155912),(718,1135030266232520860),(719,12987016787981636984849),(729,1974445),(730,72543555996159725750321294),(737,1859699),(738,842273747646120104),(739,9298086840439994327101),(744,113809252540446),(745,27506087995559712257204246),(746,105563317993505),(747,11843201539279130247199),(752,1013416031648391321),(754,8892118861983949979792),(755,12886179873),(757,14631419994),(765,123158255566881),(770,7896143326083057901707),(771,29319845736440270149992480),(775,2535585955985303265378411156332566),(776,1121499123901980838),(777,2072690),(778,126035128862779262621941786),(783,132506185105441),(791,623997044324473768516387455091),(795,1121523315976560841),(797,36574286156377732552261664),(821,11584848044704326213661),(823,1966286),(824,9187491980133442781341),(825,15235178610),(826,616559126411297644121521619088),(830,36574286124867380446691360),(834,98967590625448),(837,4125806661722910743014263376384913609589063714),(839,136905641074802),(840,136905640812658),(846,626470506182420868289765957662),(847,1135043461982617715),(848,1135043461982355571),(850,1135041810500321395),(851,16107700288),(858,8523373161384681005198),(859,1035927981263011974),(860,7969808679346279465096),(862,75264192533143952200892568),(868,284753715308082447079826571286),(872,11807051219845809373214),(874,138553096355955),(883,9039918025895102906524),(884,123157450194977),(886,102265722617994),(889,8486466158039661658246),(892,14315123789751604543522),(896,15089887040847405711394),(897,3449143),(898,3514655),(899,3547451),(903,9298280541962477576307),(904,15436611648),(905,75264524637605818181296335),(906,3449113),(917,3547423),(918,32040223802813787805122570),(923,1135043461982560371),(924,3186983),(928,5050916748228279694518374927663136),(929,16107372568),(930,10551929453568162258958),(932,13873000950870357991480),(933,3383607),(935,1117019166458962054),(937,3547447),(941,3383611),(942,3416379),(945,14020088512500852293692),(946,80273610948638),(951,3547457),(955,309520072913274905323253260317),(956,1121502422638174368),(959,126453636219014),(962,1139534415279685789),(965,114363102224523),(966,3187027),(967,1135020366264770651),(969,8523413676186657964167),(971,284755528881373903497283764246),(972,3514711),(975,1080944184179867760),(976,3383643),(977,1135020366264541245),(981,127005875323022),(982,123709890977992),(986,27808651527870649867649038),(989,80273610948714),(990,104576695600647841765367834),(991,1417361),(992,12618090910408166268950),(995,1013430876330533017),(999,3383667),(1000,3416435),(1004,123709890822301),(1006,1085491220019650705),(1010,1022601344229814078840305811543),(1014,819754099772031030),(1017,3416445),(1022,968388282986643591),(1023,810744151738220686),(1025,75264118755188602257924300),(1030,8486511197880870289497),(1039,7708108006276379231926934898696224),(1044,684627416971264024),(1051,596758433233301089616807788576),(1054,1139543211977146528),(1063,1121528813870399686),(1067,1121523315909517519),(1076,12080996520),(1079,16107913306),(1080,98967590600871),(1084,12987052816778589241376),(1085,1116998272918429726),(1086,1085470326815875247),(1090,869298093652418713),(1097,80273879416966),(1101,837749804301860922),(1108,981864992377716826),(1109,1008886590141939808),(1110,15436873824),(1112,702640713820807199),(1118,616566985831266862540575596744),(1120,1121520013012082833),(1122,132503232209071),(1123,623997043586536433429639331955),(1126,8302030243050049241230),(1127,8892371099301170503862),(1128,113810863341703),(1130,136904768463029),(1131,846825948315481241548315213846),(1132,119861331747017),(1133,111611974123661),(1146,76171514199764863985188979),(1147,9187564043223227007144),(1150,1013393482733314071),(1161,1013430876934668495),(1169,1085491219147604110),(1173,846826250805483333048840445974),(1177,9187564043225643262066),(1180,72544072590571531473723507),(1184,61964384938171274156474513),(1187,9187564043226247241842),(1193,123709756219537),(1202,940939013525403961419945697309),(1207,74961038556369229336289311),(1220,123158255755360),(1227,38094624035527350563445387791072573259206917070865),(1231,8006855318471955570823),(1235,9335092956520511045839),(1237,16107814942),(1242,16913318012),(1250,1103481976277581939),(1253,11437373169657520111647),(1255,127008090284239),(1258,3383583),(1260,15034073184),(1261,1121523315238363340),(1264,10551947470165694996502),(1266,238048629948448),(1268,3449209),(1270,27808651527870649867649046),(1271,1121528813870309583),(1273,1044962121035858055),(1276,8486484160886587252763),(1281,9298280537012527595635),(1284,972895730972352647),(1288,9187564043226246914162),(1289,86441553801713007995387935),(1295,10551947470165694996494),(1297,123158188392481),(1299,1013423728900579470),(1308,10551974489564368805902),(1312,309514328670813196232205615135),(1318,2398346963154150539278),(1320,1085491219751624864),(1322,3514721),(1326,37783396492986988710068253),(1330,2580767),(1332,1134987379708313724),(1335,12550758539),(1340,2629943),(1342,2810167),(1344,3449175),(1347,3383639),(1348,309521584070549423609117614102),(1349,2547999),(1351,963870386218524806),(1354,9150593984536427307062),(1358,3579082729848245288992),(1360,824241204979908742),(1363,3416411),(1370,13825916982),(1371,9150666051479267909830),(1374,9298280541963484373200),(1375,950359589014364275),(1376,1966110),(1380,1687582),(1384,864793938631483456),(1385,563003285641371677),(1387,2398328948755641057294),(1391,972895731307700371),(1395,842274297670213779),(1396,72543814295617704243101838),(1397,1966254),(1399,1135030266030686301),(1401,1040445877024571527),(1403,981898531508961418),(1404,37783211921949166198521888),(1405,9297978754048064987190),(1408,710640149700285549333606301718),(1415,1135043453391888414),(1421,13651153631026661179442),(1423,837765749099577482),(1424,11585073225236054728730),(1425,1116998272919207993),(1427,614086269606646240061766762648),(1431,1441218405574565920),(1434,864791192133902366),(1436,8486488679886492393677),(1440,1085491220020134095),(1441,113812742193227),(1442,16644685944),(1444,83568722632727),(1446,64986515114354248252702858),(1447,117659959230487),(1455,131954281717904),(1456,594279228978066643760893263987),(1462,15237528551280588808214),(1469,1085491219147604166),(1472,9150598488137598763160),(1473,1116976276444995614),(1474,977398780709625990),(1475,9150593986729276547159),(1481,100617461899411),(1482,27808651491856696322809878),(1484,309504657042854804172140847118),(1485,86441553801710807428620317),(1486,1121520016703504534),(1487,16926990841650492131688462),(1488,11806479192865420607517),(1493,66497856869814173953056908),(1494,1085497817828180134),(1495,1135039612819579088),(1499,10551803340134145040406),(1502,1040449725517127830),(1503,12765709902292852490266),(1504,96218677321870),(1506,114363102093451),(1507,74962256293718157952106630),(1511,26296202859679909463449626),(1514,26599578080272879938953242),(1516,544759813907237043329574289551),(1517,1085494518957400233),(1524,15503646887),(1528,1121530462130856089),(1531,981899081869263046),(1532,66498779238556251163148428),(1533,1085491219147604103),(1537,8486466158589753508040),(1541,1121520017039089872),(1543,1558357077675171922),(1544,1040449725315375251),(1545,10551929453568162258970),(1549,576949579437753854169768378502),(1550,8486479672687237652682),(1555,8560329705974331457736),(1556,1040455772629491847),(1557,1121530463808970968),(1559,13892706439),(1567,11437373169657520209951),(1568,73752592536779443454320793),(1570,986402681496641678),(1574,1121528814205984976),(1577,1135039612819472588),(1585,1121520016703488160),(1589,123708816728209),(1590,114859759342597481028821024),(1591,127558852821161),(1592,596758433233301074223644999712),(1594,1966310),(1595,41875225666765077449196669880588877850),(1597,37783396492986989851140125),(1601,1121515068766748853),(1603,128102769434758),(1604,9187564043226314096814),(1614,1855549571292463129),(1620,1117015867454570701),(1625,1121502422637977753),(1638,16107618358),(1639,127008761258150),(1640,1035941726299537547),(1652,103371201177185291808202822),(1659,11806479192865622130720),(1660,15436529718),(1661,127008761045161),(1662,1441220604597854240),(1663,1139547610493149365),(1665,8523238035801190350995),(1667,5050894460773731803735194545209366),(1673,788210208669253766),(1676,5050916748228279694518374927654944),(1679,86441553675610017862246425),(1686,1040455773166624934),(1691,936862535705018507),(1694,127008760782983),(1695,13825949754),(1696,1121528813870080169),(1697,1135039611141693582),(1698,1121528813870399654),(1703,121510666264714),(1705,1035947225669755014),(1706,1121528814205788361),(1708,8265006121920630620221),(1709,9335174030110903509197),(1712,981898531509198990),(1714,64987511238522682488291475),(1717,56826413423925238221193362),(1719,864790096045736000),(1721,8523413693231168536710),(1729,13825998912),(1733,9187577554024525258919),(1735,56826413423925238221193367),(1736,104576326557677776622018591),(1737,842269348727054478),(1741,127558852501670),(1744,10551803340134145040398),(1746,6899906537418346700947),(1749,16174710814),(1752,1884190),(1755,9335174027362191507637),(1757,1135030266030170142),(1758,1121523315976298665),(1759,117657945956491),(1761,569519219266552935536223912070),(1762,7637758287067730985106),(1763,34760011924705551143452694),(1765,1121528813870252205),(1768,1117015867252736089),(1773,1008923974476578905),(1775,105563586428961),(1778,34760233285634986286137366),(1782,7651147806),(1788,824242854582894622),(1790,569518312424582741825109966982),(1791,1139547611097399374),(1793,9150666051479267508390),(1805,981870491076845706),(1806,37783211917454912755327005),(1809,118761685672083),(1817,9150404784419448447030),(1819,6899906541816393212058),(1821,126458401448087),(1822,85222285762590),(1824,9187564043226247192749),(1830,36574286124867380379582496),(1836,11437499272096421175318),(1837,1121521114201645228),(1838,810742502202212376),(1839,98967590600810),(1843,8855419042361449373723),(1844,1974465),(1845,1292601816894627872),(1847,1974441),(1848,123158188458017),(1850,15436791894),(1851,1040445325121503367),(1853,544755279439118145865691332752),(1854,132506722214096),(1856,1400667868462891030),(1859,15827824379233628250182),(1861,1035926881885814886),(1862,10551803352778528759833),(1863,16913121404),(1867,16107962464),(1868,41875225666782005104206695762565955729),(1870,8043465012764586795031),(1873,1013430876330533009),(1874,6973711533059362496566),(1879,1441187618577784864),(1885,2535581004225145997741678519263246),(1890,1121530463808970936),(1891,1121530462734844057),(1892,76171219011314642662637735),(1896,14020088509750865256508),(1898,127005875388566),(1899,537320986753730234229943689230),(1901,284752808613717738307371589657),(1902,11409866894),(1904,309519768837001462063827255318),(1909,13892706443),(1910,309519770017737215563647942678),(1912,13825671192),(1913,1121530462130839705),(1917,828762946549137542),(1918,16644882552),(1924,1121528813870317752),(1930,8264983604474263158880),(1931,916150590515340939752727003166),(1933,127558852821175),(1934,851283145185796126),(1939,121509928083591),(1940,1080962878159519856),(1942,1135026959979126877),(1943,2398324455051618361358),(1944,26297162157928485549760526),(1945,12765664863547799822362),(1946,1581229),(1947,12765628834200420605963),(1951,8597025012095827361942),(1957,8855446079355061403737),(1960,1139547609419407541),(1963,12618009843414642122777),(1966,8043483027159472398353),(1968,26297162157928486757777430),(1972,86446239585456102966550550),(1974,11409670183),(1978,1859771),(1979,7711585785862536986769),(1980,13893034119),(1983,981868291314892833),(1984,9150666047630171045977),(1991,963853891262038105),(1993,309512515282083774287235506198),(1994,1581225),(1996,842273747645841542),(1997,16643981425),(1998,16644964472),(2000,15436562490),(2003,113811937222791),(2006,12987070831177367224352),(2007,15436316700),(2008,15436824666),(2010,8375691108107611865245),(2011,1884366),(2013,1884353),(2014,963884131992952971),(2015,113813011087499),(2019,13892722831),(2025,194068164837408),(2026,113812339654689),(2041,623994626103796064546050072718),(2044,9187564043226314039467),(2045,5276061572044207415318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2edc43585071049 0x7f408e87510e0a 0x40c03881c5163e 0x1fc0c084f70276) (w 0x40403e80cb02fe 0x5d60b9817502ee 0x262c27b813b1f1d 0x5d4127413b805a)) (q (w 0x5d473483bc82eb 0x170c467815482eb 0x93c0148175139e 0x85c0b041098212) (w 0x1c0c54087af023a 0x2e7c39289d513d2 0x55614681010e8a 0x2243a88a550b3d))) (q (q (w 0x2260a781530236 0x6400d8e8105bd 0x46e0148ccc8037 0x53e4bf842d1381) (w 0x229c58080891825 0x554178807f0036 0x6e14681010866 0x6c5c384ff052d)) (q (w 0x5cc08d814f0c82 0x6e21985a30052 0x176400d85c30445 0x284a00dc3bd0212) (w 0x21bc1c982af067a 0x5cc08d86130b46 0x23a044c01b0212 0x1904574811b804a)))) (q (q (q (w 0x21bc016800502ae 0x2244e783c515d6 0x6c2d181090052 0x9d43378e69077a) (w 0x1334480400580e2 0x2144248882d18f6 0x273c0c3817303ce 0x239447f88f111de)) (q (w 0x6e01483890522 0x55c111828d00a1 0x21bc2e183bd1f3a 0x9d408480050036) (w 0x14065401b80e2 0x39ec7da8ab6805b 0x16bc5ea84d30766 0x2c9c27b826d02da))) (q (q (w 0x109c5c0826704e6 0xa466681c5052a 0x146038810902e6 0x25945ca80f91035) (w 0x10cc27d89970ada 0x1fcc553875d10de 0x14407cc7230113 0x21bc1c981571426)) (q (w 0x184c0b9802d0202 0xa40848ccd00e2 0x3e4746402d8036 0x147c27d88fd047a) (w 0x273c4c48393062e 0x1c43098433005a 0xa40848005199a 0x1c413a83bd0036))))) (q (q (q (q (w 0x272002ce690cde 0x1f4038826f01c6 0x1f1c47e82ec8037 0xa3424387ad09f6) (w 0x1b2c1de8ccd0726 0x14014801b0046 0x7f4120401b8cde 0x1c0c79482df0146)) (q (w 0x77c39282f504ce 0xf5c42180f31a3e 0x55c6de8641051a 0x9bc1de8ccd0daa) (w 0x6c038886f0b86 0x244a016c0050052 0x21c42fb40518a4e 0xbd413383b30146))) (q (q (w 0xbc45e7840509ee 0xa346de81570922 0x21bc2e18ccd0daa 0x5cc038801b0052) (w 0xef4002802d10ae 0x9d4644401b8cde 0x1400d80290b86 0x190408d802a8037)) (q (w 0xb60ab826f1312 0x1c8c01684870111 0x93c43784111426 0xe4c0148ccd077a) (w 0x6c00280710c26 0x1904012879e805b 0x1ad4137899f012a 0x5cc4e788570a2e)))) (q (q (q (w 0x21bc1de8157005a 0x6c002824f00e2 0x16ea002ce690cde 0x6e08187ad08f6) (w 0x9cc13386e9026d 0xf4689402584da 0x2cc03b80930c82 0x1403e898901c6)) (q (w 0x18dc00d402d80e2 0xeec20988408037 0x64c4a98840807b 0x4ec01e84fb1162) (w 0x3e74071810b0c82 0xa403c80070aca 0x14016807d00e2 0x64401685c30036))) (q (q (w 0x94002401b800a 0x11c4466402d80e2 0x13ea01ec0931d46 0x3dfc4098295032a) (w 0x914311872c8127 0x36440278217056a 0x63c72c8b21068a 0x1cac3a98707154e)) (q (w 0x37943cd87950b92 0x40427b837f0f82 0x1e414680070aca 0x644213404f82ae) (w 0x156c19b896e812b 0x64402785b9012a 0xa403c80070aca 0x20bc14a8852813b)))))) (q (q (q (q (q (w 0x28e405819b032a 0x28c00d809d0125 0xb40c88071007a 0x121c7ae4093800a) (w 0xcac463409d9026 0x16e404a814d034e 0x28c049809d009e 0x1c400d802d007a)) (q (w 0x19bc00280290322 0x1dc4c5401b9cd2 0x960128070809f 0xde406a819b1cb9) (w 0x16bc1c1407784ce 0xe5c2438b27066a 0xa5404a826d00ee 0x1c0c8803d0a16))) (q (q (w 0xb4038824f000a 0x16734866f0036 0x19a433284bf0931 0x9d40028c748037) (w 0xf4038400580e2 0x147348ac0805b 0xf6071879e800b 0x2eba03bc07f1ed9)) (q (w 0x1c4c45e85b70c1a 0x7845e3409388de 0x2761068070812b 0x1c2051c26300e1) (w 0x97403840b384be 0x38e11d807081ab 0x1c207ccbc100e1 0x306c03841039b26)))) (q (q (q (w 0x46e6de80708213 0x1c209bc3cb00e1 0x1ffc038413b969a 0x53e3c98070829b) (w 0x1c20aace7700e1 0x3714038416190fa 0x5de462807082eb 0x1c20bfccfb00e1)) (q (w 0x2f403841819a06 0x29e0538070817b 0x1c20c1c5e500e1 0x1a74038418784fa) (w 0x64e6148070831f 0x1c20cdc57f00e1 0x6b4038419d9ff2 0x6864cf8070833f))) (q (q (w 0x1c20d1c3f300e1 0x23c03840e981d2 0x43e0878070811f 0x1c201ec03d00e1) (w 0x21c03841118222 0x2260448070810f 0x1b02038c22500e1 0x21e2020c6090082)) (q (w 0x179a0d5c4ff0382 0x3db20d6c1910f0a 0x172433241b98462 0x31ac0d441bb8b9e) (w 0x6b429882150baa 0x7060e188c0835b 0x179c0c88671004d 0x1fc1d98b428387))))) (q (q (q (q (w 0x1e840c684e30a86 0x1ee43d7872b150e 0x249c3078924838b 0x284c5328340838f) (w 0x21dc08081c683a7 0x1d9c3f88032838f 0xce3b0875b14aa 0x13dc20e8b4f0f2d)) (q (w 0xf8c35e41d5803a 0x3dc77041d7839a 0x29e461f41d985fa 0x40417641df871a) (w 0x79e294882683c7 0xb720f8c3950365 0x3abc34541f394fa 0x107402086c483ef))) (q (q (w 0x7fe09685b68083 0x2202104c41d1de5 0x3cc20b5c00502d6 0x158468c420b8922) (w 0xb3419288f6841b 0x1dfa107c41d1e12 0x4c5874217895a 0x12c609421f800a)) (q (w 0x12e08e81010e8a 0x4aa112c0050d4d 0x24560412b87f2 0x1d0a004cc75000a) (w 0x4a403f8ac11e5e 0x170c33786371272 0x1f443b381f68253 0x1d343a5835306aa)))) (q (q (q (w 0x7de1468c3f03be 0x9a42e9812b1035 0x1b5c365886f0922 0x104456086a90cde) (w 0xa340048129003a 0xb4463a8225077a 0x4ae32088b31332 0x4ac17e80411081)) (q (w 0x266445981f705ea 0x1aa436b85d90c82 0xa340048129003a 0xb4463a8225077a) (w 0xf5c7a540419582 0x1b2c4378e6705e2 0x743378ac10082 0xef414680090252))) (q (q (w 0x4ae1688c75044a 0xbc417a84f700a1 0x23c03e886f07fa 0x104029810b025a) (w 0x19bc0c986371582 0x24094801d0b86 0x31d411283bd051a 0x3a5a020c12b05a2)) (q (w 0x2b0400981a5035a 0x1061128041000a 0x19043dd80af0141 0xd640ef82fb0232) (w 0xbac01e4051851a 0xa54420403d80fa 0x1f4028803c80a7 0x4a400e81d310de))))))) (q (q (q (q (q (q (w 0xb4456080130326 0x19bc63a85d90b86 0xef414680410726 0x4a020c0050d4e) (w 0xfc3378ac10386 0x1060208051800a 0x286002801310e9 0x276a057c0410c25)) (q (w 0x2222085c3c505ce 0x4c43b41198026 0x1408c4129800a 0x4ae29289ce8233) (w 0x4647cd822f0115 0x14168812901b2 0x13a045c66f18ea 0x22c064808b0c82))) (q (q (w 0x1294620408b800a 0x21c34785850a56 0x3260578392810f 0xbf40798f9310dd) (w 0x4ac420824f110e 0x39ac18740d98cde 0x93c32082d1000a 0x32432080d9003a)) (q (w 0xef4045822518ea 0x190444382d10082 0x21c203848881b3 0x13ec063809d15e6) (w 0x1f4041808f0f3e 0x19bc095801d05d6 0x1584066408385a2 0x20c4378e671426)))) (q (q (q (w 0x104168812b003a 0x3241ac8c750116 0x26dc3378225077a 0xf4110408381b2) (w 0x31d411280831086 0x222406c866f0192 0x1401f8e9701b2 0x21e12789248107)) (q (w 0x51404487ad1225 0x2645db82f50e46 0x14298829509f6 0x31d433780230726) (w 0x3e4c127886e8113 0xe4c320884105fa 0x210c12782208117 0x104404483930116))) (q (q (w 0x31d43378857003a 0x2bc0048ac105a2 0x1041de8083044a 0xefc093404180a2) (w 0x115431a8bf68107 0x33a42d681ab0766 0x1d9c3b68a8714aa 0xe5451186cb0722)) (q (w 0x36c4099822b003a 0x220443d888d1592 0x4a4002801305a2 0x22605085c30082) (w 0x209c5a78b6d1939 0x13dc6388635044e 0x36c42378133134e 0x170c02081291592))))) (q (q (q (q (w 0xb4443d80890142 0x22e0028013111a 0x22c0c8841f1591 0x22402080050026) (w 0xbd476240898c26 0x23dc0fe869905b2 0x16cc2e1811b0bde 0x1494420408b8c06)) (q (w 0x396461f80f3003a 0x1c440e5828d05a2 0x192c6ff8fa1000a 0x22429986470c26) (w 0x2242d982850082 0xbc414240998082 0x149400e86cb12fa 0x184c04c82fd1082))) (q (q (w 0x192c3238dff09ee 0x1438885331f42 0x22402085b305a2 0x3dc0f98f568133) (w 0x20e2057c90d105e 0x22c76d87511d0e 0x18d4155801d015e 0xc9436580bf1b6e)) (q (w 0x3b1427b83e505ea 0xecc47b86991856 0x17bc2f68c6f03fa 0x180c2d982d10b86) (w 0x184c045c0410112 0x83c20040af8132 0x2643018d5b042a 0x16cc1688005015e)))) (q (q (q (w 0x14ca04cc0890082 0x264044804f0c8e 0x13c00281ac809f 0x2e12027c0890132) (w 0x17b420f883d013a 0x6442e1808b0bde 0x13c3018099000e 0x13e30980410112)) (q (w 0x22600280131b61 0x85c1d88bd91db9 0x2b40fe814300fa 0x3ebc7d8823101ca) (w 0x290400e82d91642 0x1d2c3ad866b0682 0x1d9c0778db1060a 0x1041688cf71dc2))) (q (q (w 0x13c4da83591f6e 0x3e8414680050e22 0x13dc048408b8112 0xb7c0a8801d01de) (w 0x1d2c00b8fb1023a 0x1d9c0a9815713aa 0x3edc1688cfd04a2 0x22cc4cc828d06b2)) (q (w 0xcfc03f81b8802f 0xb5c4ea875b031a 0x206c67e80170ece 0x7200bc28d06b2) (w 0x1fc402586dd022a 0x1d7c3ad87050e06 0x185c311833f0ec2 0x12e323828d05a2)))))) (q (q (q (q (q (w 0x6c0df805509c1 0x1f4454087af0986 0x1cac00080190042 0x804391872513aa) (w 0x1c0439c878d0526 0x8cc0c440018df2 0xb5c000401986b2 0x2045cc4001851a)) (q (w 0x6e07e824d04b6 0x6c16f8a8b0525 0x12c00c86f90002 0x22bc4ca883f1032) (w 0xa341ac80170c8e 0xbec17e82f705ea 0x2241ca808b1b62 0x26d445687111f42))) (q (q (w 0x33c0278041000a 0x156c40f4001800a 0x1d9c3f8851d1816 0xd040e9875b003a) (w 0x24c7d88db105a2 0x1c4402789b50112 0x11bc7d0828d000a 0x602080011f6e)) (q (w 0xe5400083f11b61 0x93c000c041000a 0x155459c828e802f 0x55c11b83428033) (w 0x5c7d88f2d0066 0x13c4da83590c9e 0x22400287111f42 0xb544f0401b8082)))) (q (q (q (w 0x1da4391834119ee 0x27e42b086150066 0x6c32380171f62 0x3e8402789b506b2) (w 0x5e04480050e22 0x4c400dc5b31cbd 0x3a2a010ce6f1082 0x20fc09880338b66)) (q (w 0x55c21780210c8e 0x22b40498e6f1f62 0x26d41ac8fb7002e 0x143888fa1009e) (w 0x36c400080890082 0x5640e188ac8003 0x3edc04483950002 0x377a000c041000a))) (q (q (w 0x1d242f740178a52 0x27a416c81fd111a 0x33dc3b3876b0e96 0x170c00280130002) (w 0x1400982d110f6 0x14009804f111e 0x187c010c0a10252 0x223a025c0050082)) (q (w 0x1560028013009e 0x2b2411582191bd9 0xb4443d888d1102 0x12c00280130002) (w 0x187c09480a100aa 0x79a025c0050082 0x259400e884b00d6 0x1e843f983b3078a))))) (q (q (q (q (w 0x21fc1cf875b150e 0x33dc12787670ed2 0x21dc443888f1592 0x13c168887b111a) (w 0x1400980410002 0x8605080210096 0x7c456485291fa9 0x14009804110ee)) (q (w 0x1562010c0210096 0x122c629804b888a 0x21540ae8f6100d2 0x7f40ed83b311ea) (w 0x17b431b804700fa 0xa340e38d450326 0x24a444e86030b86 0x21dc0808927126e))) (q (q (w 0x11e16889ef003a 0xd202ac09d13e5 0x2c403f84551dae 0x27bc00e85610056) (w 0x249c0808047010e 0x14481893710ee 0xb444f7801d009e 0xae00080410042)) (q (w 0x314c023c4a70095 0x58c44d8069051e 0x27bc00e853f00fa 0x23d430185ed05a2) (w 0x8402785c30c6e 0x341a025c0010082 0x15842488dc70c42 0x12c132890b09ee)))) (q (q (q (w 0x247448688750202 0x27bc00e804f122a 0xecc6a281fd05a2 0x8430185c30bda) (w 0x123a025c0410002 0x1d443cc84e109ee 0x35140fe8101023a 0x180c2e185ed0766)) (q (w 0x11e023855480d3 0x11a035c6031d91 0x21fc03e876502ba 0x1a4440888f041a) (w 0x1544f7801d0096 0x23d430185ed0056 0x170c6a2806b0c6e 0x10402780010042))) (q (q (w 0x15dc3a0404785a2 0x10448e890d10a6 0x13c07880210002 0x404121404b800a) (w 0x1564c9888f10da 0x209417a841d1e11 0x3462034c1e303be 0x1a4440884b0aee)) (q (w 0x12c146805503b2 0x1ac232804701e2 0x13c00285c31a8a 0x10401089ef003a) (w 0x11e01582d10002 0x1554188852b1265 0xdc29b405588aa 0xd47378c5311ee)))))))) (q (q (q (q (q (q (q (w 0xeda01ac6031b96 0xe0c0da832f03de 0x140e8804f05a2 0x1547b48880806f) (w 0x1db44ea8a55049e 0x3c4025838d0ece 0x3b145a482f5006e 0x1a3c267852b09a6)) (q (w 0xd423285551266 0xe5400e802b008e 0x13c168800513de 0xae00080410042) (w 0x18bc7788525091d 0x401085c3046a 0x2b240278e8f0082 0x93c69f80051b06))) (q (q (w 0x276469f820d0bd6 0x140158e8f1b06 0x84000804f0082 0x104002861e8057) (w 0x2f54368402b8056 0x1e6c0a182f50ede 0x23542708bab1d8a 0x23dc5a481e10d22)) (q (w 0x1473781831dd6 0x10c44f7801d1c82 0x14c427b8bfb0322 0x16ec49180a50b6e) (w 0xe845bd83b3157a 0x1ac6a285c30c06 0xb44027802b08de 0xd601080010082)))) (q (q (q (w 0x170c317851d091d 0x12fc1ed81e4806f 0x137c36e812309c2 0x1dac54387f30e2a) (w 0xd6467e87670ed2 0x3bc417e80f70322 0x14c41568627003a 0x16ec20784f70a3a)) (q (w 0x123c0cd8c4d157a 0x28444a38205024e 0x3a3c6c18d3f006e 0x1aa40158283006a) (w 0x10402780010042 0x2202000c00505a2 0x4439888d003e 0x4200fc0050026))) (q (q (w 0x22a453488ab1d76 0x3bac7e3807f011e 0x860008ccc8023 0x2b040a381570091) (w 0x94c1208f51077a 0x31d40108be90012 0x2ac29581408057 0x11b418f80e70152)) (q (w 0x1e2c6df88690346 0x7ec3d586ed01c6 0x2fa42e18d2d021e 0x210407a8a4c806b) (w 0xf41c9864106b2 0xef40b7831f0daa 0xd403f8eeb1582 0xac2e18d2d02e6))))) (q (q (q (q (w 0x847bc8be9028e 0x46a015c00918ea 0x92c14c84cb0ce6 0x1bb40718dbf063e) (w 0x93c21d81fb0f56 0xac63a802117d2 0x33dc1c9403d8012 0x3bc0c689d50ece)) (q (w 0xa8c1258ed505ea 0x1fc7e3816b0022 0x51c7bc83bd007a 0x840158613049e) (w 0x18c03c401198ea 0x31d4015c0050002 0x1f402640118022 0xe8c0ff403d8dda))) (q (q (w 0x2bda020c51d022e 0x287c74e40479bfa 0x7342de4049831a 0x5bc18f86bb089a) (w 0x3c6c7e38eeb088e 0x142e1803506ba 0x2401180211f4e 0x532011cc750022)) (q (w 0x38c0988531059a 0x7ec3d586ed1b7e 0xbd4125403597d2 0x261453482a300e2) (w 0x61c526404b828e 0x1141ac88a90546 0x3bac56081470096 0x184c1de803500fe)))) (q (q (q (w 0x2442b8023049e 0x847d38c750022 0x4c439400980a2 0x860008cf88023) (w 0x1400481110021 0x49a008c0210002 0x8607282ab1906 0x3941558adf024d)) (q (w 0x321c06e813c8047 0x2e4c0828a030d4a 0xd618f841d17e2 0x16cc0848cff10e1) (w 0x11c6a98067007a 0x243658fa70de6 0x10240308aa0807b 0x16cc2278e3b029a))) (q (q (w 0xf41b3846505ce 0x22b201ecfa70012 0x1164ea87af0b5a 0x115402280491b61) (w 0xd9c401841d02e6 0x1fc7d084f70d96 0x240028213007a 0x44044810f0866)) (q (w 0x87435d80b6808b 0x18d423280498cba 0x3e9c01e8eeb008a 0x141098011021e) (w 0x11621980890012 0xf428186350091 0x11423780411006 0x1410986cb11b2)))))) (q (q (q (q (q (w 0x43c0048fa70866 0x47a01ec0110112 0x3ebc0a4857700ca 0x36c445689b50e22) (w 0x7447d080e101e2 0x114422a8473006a 0x1bcc1e885510aae 0x350c002828f0046)) (q (w 0xf436a807d1126 0x447d380090112 0x8c2328c448047 0x8e004803d0daa) (w 0x1b5403e8fa70efd 0x382020c011007a 0x1161d3815d0762 0x1c447d782b11b41))) (q (q (w 0x1147d08db1000a 0x14147803503a2 0x184007403580fa 0xd41d580190b66) (w 0x8c03f8fc70082 0xf436a810f1f4e 0x24c00880090112 0x24044803d0daa)) (q (w 0x39bc2d9800c8033 0x39bc00740238012 0xd612785350b66 0x93c29a80230efe) (w 0x2400c80891ef2 0x2d046dd40198022 0x77457c84f70ab6 0x18ea01ec88f06b2)))) (q (q (q (w 0x87c0b7835905ea 0x51c365807d111e 0x170c78d85f91f4e 0x21d444680190022) (w 0x3742020c0050026 0x36ac638812d1726 0x51c0048bad031e 0x22345f48ccf1a5a)) (q (w 0xd7422380050026 0xf2022c0190022 0x1d9417a8045043e 0x51c00486ed02de) (w 0x445f485c31f4e 0x4c43a888d0032 0x181201ec041000a 0x333c01e80418cb6))) (q (q (w 0x242e18f1b1a5a 0xf6008801917d2 0xf4022c5c31a89 0x4400c8be90012) (w 0x22041d9839e807b 0x37e45c18fad09c2 0x1d941518ed501de 0x223406882f5028e)) (q (w 0x126309888f10fe 0x8c0fd83131b7d 0x2a1c52a80491dd6 0x223c67b87670eda) (w 0x34417a814710ea 0x93c21d81731f4e 0xf400280130c26 0x12600c80110012))))) (q (q (q (q (w 0x126c0bc84471b95 0x180c0748d451cb6 0x2fa401e80d10092 0x4600480110032) (w 0x2e200cc46f02f5 0x29442dd81b30a5e 0x7c43b846f072a 0x4c00881910012)) (q (w 0x2e42dd401f800a 0x1bb4223802b007b 0xd7478d8ccf0082 0x4c00f8be90b86) (w 0x1c0c88009000a 0x106000801100f2 0x10400281c3019d 0x2fa402240498022))) (q (q (w 0x1e400480410092 0xf2020c0010022 0x644015846f0506 0x10400280130c26) (w 0x7e0048011003e 0x8c0e1803503f1 0x7c7bc824f0a6a 0x2400880790082)) (q (w 0x1142004c001000a 0x20a008c1e908d2 0x7e236845100de 0x1c4c45e83090e1d) (w 0x19ba011c46f0866 0x24564402b8012 0x3eda002c0050026 0x3a447b40098012)))) (q (q (q (w 0x16cc2478e6f0522 0x24002802b0002 0x2002c33b0003 0x66403940098d9a) (w 0x1b4c0004013835e 0xd614d80008057 0x201ec36d0001 0x59c000404186e6)) (q (w 0x1260b28000808b 0x2025c15f0001 0xdc4000404d869a 0x1460ad8000809f) (w 0x202ac34f0001 0xd2400040638982 0x19e09f800080cb 0x2034ca6f0001))) (q (q (w 0xd2c000406f86de 0x1ce1a3800080e3 0x203cc3770001 0x2b44000407d95ce) (w 0x20e08180008103 0x2043cd8f0001 0x171400040899b36 0x23e71b80008117)) (q (w 0x2048ccb30001 0x3c5400040939eea 0x28678e80008133 0x2052c1250001) (w 0x369400040a99a82 0x2b675280008157 0x2057c3f70001 0xb8c00040b18c22))))))) (q (q (q (q (q (q (w 0x2e60b08000816f 0x205fcf3f0001 0x1400140c799a2 0x160c080008007) (w 0x2064c29f0001 0x2f400040cd8ef2 0x29e0538000817b 0x2067c2a70001)) (q (w 0xec00040d19f32 0x66b580008077 0x4a06cc0f90299 0x80c05840dd82e2) (w 0xbfc1ce40e1863a 0x35bc04b87ec81c7 0x39bc73480d91b56 0x3960128a22812f))) (q (q (w 0x39e19083270d09 0x20da074c3c70efd 0x1b6c2d5862708aa 0x1da43b687f314aa) (w 0x158438882ff0722 0x3ec44da8e690cf6 0xac0048c751dfa 0x152078c06319f2)) (q (w 0x2eac07440f380a2 0x12447d78e750082 0x150c21081430296 0xfe420688db177e) (w 0x1a140598af7089e 0x1ada074cfb10ac2 0x9fc51c8a0900fe 0x13dc67c86a91cea)))) (q (q (q (w 0x12446078c0281eb 0x10646aa80f509b6 0x1b8408686810c4e 0x11542b080631da2) (w 0x388c07940f587ba 0x152079ca090efe 0x304c61f81430512 0xdac7d780f3003a)) (q (w 0x115407480f506a2 0x1e843f98a550b56 0x1da43b689d50e96 0x31c73783910ece) (w 0x1c4467c8063072a 0x26d42b085b31cd2 0x1b1a07bc4f71f62 0x3a42aa865b0d36))) (q (q (w 0x3e673780630d0a 0x7408084910389 0x3e4362865b01e6 0xe3c1a8836b1f5e) (w 0x1ee43d7876f0f42 0x18c2d98395018e 0x3e67d8856119f2 0xf1c0418bab0efd)) (q (w 0x740808dc68107 0xd441b58faf0106 0x236c3b78421071e 0x1ea41d983f9081a) (w 0x3540748af7089e 0x33e406386850166 0x3d2041cfb10ac2 0x1da44ea87a10fe6))))) (q (q (q (q (w 0x5da074c38f0ece 0x50c02a8185057e 0x103446d89ed0842 0x7460181010922) (w 0x1b147d7860d01e6 0x20c074835106d6 0x39bc07c85ab08aa 0x31c27b80f705ea)) (q (w 0x1c4467c8063072a 0x26d42b085b31cd2 0xaac0ea40839f62 0x3974064882881d3) (w 0x39d429281a103a2 0x3a41d584650fca 0xbd417e8faf01f2 0x1dbc737839115a6))) (q (q (w 0x20c7d687b90f5e 0x3ec44da87110ac2 0x39a40318db119f2 0x16cc1ca80c701e2) (w 0x22b4015800918ea 0x20c7348a228107 0x20e7db8c75072a 0x3260418f790e9d)) (q (w 0x3a6025805103d9 0x2352064c0c91f6d 0x1a47de80550212 0x1efc0a680470116) (w 0x288c7bc80e11f8e 0x6a078c029000e 0x34da00dc0e100c2 0x21c418a802108ca)))) (q (q (q (w 0x240708edd0b66 0x1dfc06780219dd6 0x6e7bc801b01e7 0x21c434d82091bb5) (w 0x3b742d985550c0e 0x1a428183f90812 0x38402386f31a86 0x3cb40788c751ef2)) (q (w 0x25f44b584910012 0x3d601580830192 0x28c34283150161 0x397a07bc0e100ce) (w 0x3ebc07b80ab011e 0x1ed43dd81430296 0x124407a807f1dd6 0x25f4796801b12d6))) (q (q (w 0x247bc80e1110e 0x20c06480f118ea 0x3de4079401b8056 0x23c0308032811f) (w 0xce63a80e10c8e 0x150c00186210cd1 0x3ec07f8c6d1e6e 0x1dbc3d087cf0fe6)) (q (w 0x1ee43d787b1038a 0x1f477d40038922 0x1154387831f0c0a 0x3eb42d584f7101a) (w 0x39d42b088af0006 0x3ec44da87110c8e 0xb4400d80331b62 0x31d40048f790052)))))) (q (q (q (q (q (w 0xac04180c901e2 0x6e0318fb7115a 0x5b448980b5089d 0x235a019c4a309ca) (w 0x234203ec01d169e 0x23f456b40318062 0x147c5918db10e22 0xe845a08291183a)) (q (w 0x3b41f38baf00fe 0x247378fb708de 0xac00d8c751cd2 0x24041b5838e8107) (w 0x23e473848510a2 0x1ada055cc2f0ff9 0x13c2018c0c70062 0x2e8442540b596c2))) (q (q (w 0x223459a8877111e 0x31d405980188193 0x6600d80830322 0x640188fc70459) (w 0x6c041802b1f76 0xa542d78b268033 0x1c0c88027084e 0xe5400b85d4804f)) (q (w 0x6600c8fb6802f 0x19c0668f950d09 0x36c0198d648063 0x2cc34280cf00e2) (w 0x154161813c8067 0x12dc711800f018a 0x1dfa041c4f10992 0x6c0198083020e)))) (q (q (q (w 0x386c5ce4033818e 0x113402180330a9e 0x302c63180ab03ae 0xac7dd851d022e) (w 0x39bc1ca80c70b66 0x31d400c801b08de 0x300c793840c8067 0x11bc3878b411b86)) (q (w 0x24ac17e857a8107 0x4047d88711010a 0x5c46d88531003a 0x3074210841b039a) (w 0x20c1488531042a 0x31c004802b1f76 0x6c2378019072a 0x18c7db803318ea))) (q (q (w 0x6c73480168033 0xa1a00ccc750032 0x38ec179403380f2 0x39f40768b41043a) (w 0xf9c2d9808b0012 0x6401583ad1cde 0x11a042c01b08de 0x33c07b868500c2)) (q (w 0x3847bc806700d2 0x34433a40618032 0x45c0108c63089a 0x11bc7bc80290a3a) (w 0x6c0118061072a 0x2c2010c01900c6 0x30741d0821d0d76 0x11bc7bc80470106))))) (q (q (q (q (w 0x18c00d80230012 0x350c30240238032 0x2401080231dd6 0x6c63a846f010a) (w 0x1efc04540198032 0x647db401b8072 0xe4c1578eec8033 0x24065841110de)) (q (w 0x862e18223003a 0x1e5c2b080090725 0x1a9c05d898d1f02 0x33347ce841110de) (w 0x170c111801d0042 0x13c44285fa8043 0xfc06580dd09f6 0x8600c802b0042))) (q (q (w 0x3e541cb803d0d09 0xaf442081c901ce 0x21bc32083930922 0x240158ccd1f3a) (w 0x64111801d00ce 0x8e01080150b86 0x1a9c5cd858d1305 0x2e6c4924039999a)) (q (w 0x2e6c4c2404791ce 0xe4023836b1202 0x13ea01cc4fb0192 0x19ec70e8a8900a6) (w 0xbfc24880090726 0x104443786a70c82 0xac6668f9d1582 0x64111801d0046)))) (q (q (q (w 0x5601080150b86 0x8601580271fa9 0x30bc22880750be1 0x54067809d0792) (w 0x19bc03180190b86 0xf40378870802b 0x1d2c4e58ac08047 0x163417f801d0ece)) (q (w 0x380c0fe80a700b2 0x21c2013c66f02fe 0x67a023c0790082 0x9c02384fb032e) (w 0x333470180230d4e 0x154049835102fe 0x3332011c019002a 0x21ba013c86f0416))) (q (q (w 0x13fc20883931dda 0x1d4c16f8ccc80a7 0xd6c1d9807d0f36 0x14c06585e10022) (w 0xaa477582bb072e 0x1cc0158289012a 0x380c0fe82290046 0x170c111801d014e)) (q (w 0x5400c80091f2a 0xd479a800e8023 0x19bc0118f950022 0xe5c79a84f48023) (w 0x3e5403980110322 0x297447740118046 0x21ba02cc8e71202 0xecc66684110d92))))))))) (q (q (q (q (q (q (q (w 0x2d7c00f83a703d2 0xa2404a82a91dd6 0x170c00c8223003a 0x263405d88f080c3) (w 0xa541d2406f924e 0x1c143b380390d4e 0x40416f87510e96 0x74560805300de)) (q (w 0x214201cc5c30446 0x1bc01c848500b2 0x18401a86a100a6 0x5fc70181fd05c2) (w 0x88c00e80090056 0xa2400c8155014e 0x170c00880150046 0x8401f40158cde))) (q (q (w 0x18c33780150022 0xe3200ace690023 0x28c6b040238bae 0x4e201cc3c51a5a) (w 0x1ae45a7403f970e 0x2bbc01f8dc701de 0xfe00e8ca9039e 0x13ac29c8135025d)) (q (w 0x1a7c5d5803f02f6 0x103421283ab0842 0xecc32d844f07f2 0x2cc06a8d610112) (w 0x1942a280390086 0x1a4004802b047e 0x39bc3428395002a 0x170c0c980cf00ce)))) (q (q (q (w 0x33c01a80190022 0x6473786850326 0xe62e180670022 0x17ac747878f0ec5) (w 0x360c2c687690fe6 0x17ac2688e8e807f 0x16343b487f313b2 0x1cdc03d40539b06)) (q (w 0x1f641998bab059e 0x16606f808d0a52 0x16aa029c0531569 0x27642f585611fa6) (w 0x3a3c33d883708aa 0x151402c8d8305fe 0x1a140348065047e 0x4dc06780671cde))) (q (q (w 0x442e180090056 0x2d1400a80390032 0xfa02cc039156a 0x1646c180618f46) (w 0x5401c80090056 0x16601c8ab5168a 0x1fa452a81ab13b1 0x1be6c182ff01ae)) (q (w 0x11d4102807b17f1 0x3a3c33d8d83106e 0x14a43ec8b230fba 0x1d40378ab480eb) (w 0x18455a406f803a 0x17e45a2806f1b06 0x1942a28059184e 0x39bc342802b047e))))) (q (q (q (q (w 0x19c00880190012 0xe400a85c300d2 0x5c30f403980e2 0x4401c80599cd2) (w 0x1be1e780188073 0x234006809b1db9 0x3603c80470082 0x14c006803f1569)) (q (w 0x170c00c813706a2 0x39bc734806f168a 0x3b747fd8d6e801b 0x11c05080410202) (w 0xfe1a880ad00f2 0x2494040856d0501 0x11e015893710aa 0xbfc20a80770045))) (q (q (w 0x1dda011c101008e 0x240447788511c66 0x8e015802311ce 0x2c3c425856d15f1) (w 0x21dc43d887f111e 0x8c0538b4480a7 0x3400e803f00a6 0x15401583511cd2)) (q (w 0xe40088e6f0012 0x1be4678018801b 0x1b6c284861700bd 0x295433e81bb0cca) (w 0x158433d87cf0fe6 0x3a3c3b387690eda 0xbfc1c889d90bd6 0x17e6c18ab50c9e)))) (q (q (q (w 0x23f416d81cb1b05 0x1c629484851646 0x2b24038805f1689 0xac03782890012) (w 0x442e1800d002a 0x2ad40308b4480bf 0x1bc02f80619b06 0x5401585c30012)) (q (w 0x1584001405f8022 0xe54a88f11f5a 0x2cbc49b80811635 0x1d343a587d10ece) (w 0x72037c10105be 0x1214001c8950006 0x239c47c890111de 0xd40ba81fd00de))) (q (q (w 0x29c00e828902ee 0x3c5c4f287d680df 0x1bc43b887b111e 0x11a037c01d0512) (w 0xb6a023c8e70202 0x1c608082ff0396 0x8e011804715f6 0x223c425836b00a5)) (q (w 0x29c037802310ee 0x2ad2029c01d0512 0x2d146c18ac900e2 0xac02f801d00a6) (w 0x240068289002a 0x4402c80390022 0x2a9c3de400d80c6 0x1c8c1c9886f0023)))))) (q (q (q (q (q (w 0x13400640159826 0x2a9c7998b868073 0x4043918725037a 0xc47340539826) (w 0x14c47c890111de 0x1e7a001c01d15de 0x12c0aa87bb0c82 0x54666405380a2)) (q (w 0x2402fc4fb1582 0x64111801d00a6 0x170c01c800d0286 0x12c04a40538056) (w 0x19ba037c01900a2 0x26c449405380a6 0x7b40f5809680e3 0x5540a18049008a))) (q (q (w 0x4442840458032 0xf0c391890111de 0x1d9c04740118316 0xc02389d505fe) (w 0x74053818b0022 0x2c3c43d8e4c8023 0x740018aef1102 0x3b747f984508007)) (q (w 0xb4c148813c8093 0x441ce82f51646 0x740538023008e 0x212c52e88768023) (w 0x1fc008887f111e 0x2f140b480c10092 0xc141846f0086 0x25c4678a8f01d2)))) (q (q (q (w 0x1140048e690b66 0x50c0aa80a7072a 0xe40298e6f001a 0x2ad2001c5c30032) (w 0x360c03f80bd01c6 0x12c038809d1dba 0xe54564806100a2 0xc01580091cd2)) (q (w 0x340a1801900a6 0xb428240038072 0x4c56080cb032a 0x5540c8806f09f6) (w 0x3400180390032 0x29401080988023 0x640aa80111faa 0x19bc0018039001a))) (q (q (w 0x4600b8a22801b 0x18c00180590019 0x24c103821a8007 0x25c2006c0190006) (w 0x235c29c84eb01ae 0x2a1c4f483ab0842 0x113c3b3876b081a 0x44059865b0722)) (q (w 0x41417a83950056 0x92c09d80ef1ae6 0x2fc1d9802f03da 0x333c342808b0bf2) (w 0x170c5ed85ef06ba 0x51c014806700d2 0xc006800917d2 0x195c41b40138032))))) (q (q (q (q (w 0x2b5c2f78b0f0cb6 0x4407782f50126 0x2f41ca8ed50496 0x4c3d580b900fe) (w 0x245f481470052 0x18c00c8003001a 0x34c34d84b08007 0x2d7a006c035059e)) (q (w 0x1a6c04881271282 0xd400682cf013e 0x484206400d81be 0x3ddc069844f06f6) (w 0xc8c1968b5f013e 0xac01a80df001a 0x52c00a400d80ca 0x21bc009c4fb0023))) (q (q (w 0x2b04015801d199a 0x13ec0088ac0802b 0x52008cccd10de 0x33c0048069001a) (w 0x333c033811b0d0a 0xc08585c301aa 0x3633780190166 0x170c00c81930cdd)) (q (w 0x3a6434d8246802b 0x288c06f80410956 0x70c31b81b11ce2 0xd400c80030012) (w 0x3546b940178322 0x6440038031002e 0x1a1400a80cf001a 0x6400185c30236)))) (q (q (q (w 0x44a003c04d00ce 0xfa006c3c11272 0x190472f4015809e 0x5fc00082551e52) (w 0x600c80070126 0x84402d859917f1 0x1afc36085e91f7e 0x5402a89c50576)) (q (w 0x3b74049863702fe 0x17a42da40219dd6 0x1544e286bf0d82 0x33401e832300ae) (w 0x13dc54e40239dba 0xd44164831909b2 0xa440098138805b 0x15415f84d909ee))) (q (q (w 0x2bbc5608047005a 0x4e34d801d0b3a 0x4c51382151b15 0x7c1d5869b0412) (w 0x3b740108023050e 0x40fa81ed1dd6 0x5fc006801d0972 0x6400180090126)) (q (w 0x2ef2000c02b000e 0x1e402a8087157e 0x4e1e2817d001e 0x8742fb83b3004d) (w 0x6146a7858b00fe 0x543df8ac104ae 0x7e00e85c302fe 0x7c3ec82570309))))))) (q (q (q (q (q (w 0x3c00a80550186 0x742e1817f0c6e 0x1c00c80030026 0x2e000800b0056) (w 0x21bc27d85750f71 0x356418c40138b52 0x3cd456080131326 0x4ac57784f700fe)) (q (w 0x2442b89cf0216 0x7200ac0190006 0x3c00a80118022 0x6400485c302fe) (w 0x2e000802b0016 0x1fc56080130631 0x215c085812b15de 0x4400c80030012))) (q (q (w 0xb0c16586c109ee 0x1541a88041007a 0x24000800b006a 0x19bc01580070006) (w 0x2bc32087ba8003 0x2e00080510096 0x72006cc110019 0xac005800d00be)) (q (w 0x50c00c80090b86 0x34f2000c66f0002 0x2e04e8edd0126 0x363df8fc701b1) (w 0xcac3e38531118d 0x3940e18487034e 0x6440018009001a 0x3e01281b0801b)))) (q (q (q (w 0x2c000800d0cdd 0xea006c019000e 0x7e47388a2300da 0x33400b81c31faa) (w 0x3433780030322 0x64003800b0002 0x1b9c76340118b86 0x3c0d483250a62)) (q (w 0x334008802b01d2 0x2c0008191001a 0x18c00c8003000e 0x1e2d988f68003) (w 0x3b12005c0190152 0x4e2006c2c10576 0x1ac237801d18ee 0xea42e3400f93de))) (q (q (w 0x2bbc4ec8a9d1592 0xdc6c181390dd2 0x1540a180e9001e 0x123c1ca84f7001a) (w 0x27400588d51cd2 0x213c044819d0766 0x18c30185c30056 0x6400180090002)) (q (w 0xf3405a81d08003 0x1cc0ba825701d6 0x1417980bf0036 0xd740a7831f0052) (w 0x3c6c01586bb199e 0x5e407b80630b86 0xc5f480b1062a 0x2932004c0010032))))) (q (q (q (w 0xcc05081c1036e 0x2dc02a835100f2 0x51c014800901de 0x3dc070807f063e) (w 0x2fa4058831502f2 0x2600080190006 0x1417981750cdd 0x6a45608ad701de)) (q (w 0xbd40a380290012 0x5e407b807f063e 0x2fa400180b1062a 0x26aa004c0010032) (w 0x2e03f839d0ba2 0x2c73881c10365 0xbd40a3802900a2 0x5e40048143063e))) (q (q (w 0x2fa400180b1062a 0x5a2005c0190002 0xe7471e80050056 0x50c02e800b0352) (w 0xbd40a380290012 0xc540bc807f063e 0x45f480030162 0x2c418a80070032)) (q (w 0xc0008be901c2 0x32 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h79 h88 h95 h97 h117 h119 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z940 u23 23),Z1867,Z2670⟩,⟨⟨Z302,(R Z3972 u79 79),Z302,Z302⟩,(R u88 Z1226 88),Z2057,Z2971⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,Z1403,Z2230,Z3328⟩,⟨⟨Z720,Z4130,Z720,Z720⟩,Z1545,Z2359,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),(R u98 Z1936 98),(R u55 Z2712 55)⟩,⟨⟨Z384,Z3994,Z384,Z384⟩,Z1274,Z2093,Z3013⟩,⟨⟨Z588,Z4067,Z588,Z588⟩,Z1432,Z2257,Z3460⟩,⟨⟨Z785,Z4147,Z785,Z785⟩,(R u34 Z1719 34),Z2380,Z3733⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3935 u117 117),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1072 u117 117),(R u55 Z1977 55),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),(R u34 Z2126 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z617,Z4091,Z617,Z617⟩,(R (R Z1470 u31 31) u61 61),Z2281,Z3521⟩,⟨⟨Z817,Z4163,Z817,Z817⟩,Z1780,Z2488,Z3794⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3954,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1161 88),Z2034,Z2922⟩,⟨⟨Z492,(R Z4032 u23 23),Z492,Z492⟩,Z1369,(R (R Z2195 u47 47) u59 59),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z653,Z4114,Z653,Z653⟩,Z1509,Z2332,Z3595⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,(R u55 Z2607 55),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,Z1882,Z2681⟩,⟨⟨(R Z323 u23 23),(R Z3977 u79 79),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1235,Z2063,Z2990⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,Z1411,Z2235,Z3341⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4135,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1606,Z2364,Z3684⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3921,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 (R u82 Z1009 82) 88),(R u98 Z1943 98),Z2755⟩,⟨⟨(R u88 Z398 88),Z3998,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1285,Z2100,Z3071⟩,⟨⟨Z597,Z4071,Z597,Z597⟩,Z1438,Z2262,Z3465⟩,⟨⟨Z789,Z4151,Z789,Z789⟩,(R u98 Z1737 98),(R (R Z2458 u47 47) u64 64),Z3741⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3939,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1083 18),Z1997,(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨(R u65 Z446 65),(R Z4019 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),(R u98 Z2148 98),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z621,Z4099,Z621,Z621⟩,(R u125 Z1482 125),(R (R Z2302 u47 47) u61 61),Z3560⟩,⟨⟨Z822,Z4167,Z822,Z822⟩,Z1791,(R u34 (R u18 Z2551 18) 34),Z3823⟩⟩,⟨⟨⟨Z244,Z3958,Z244,Z244⟩,(R u88 Z1211 88),Z2042,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z504,Z4036,Z504,Z504⟩,(R Z1388 u95 95),Z2205,(R u125 Z3211 125)⟩,⟨⟨(R Z666 u79 79),Z4118,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1515,Z2337,Z3615⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z2630,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3907,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z964,(R u34 Z1906 34),Z2696⟩,⟨⟨Z333,(R Z3981 u23 23),Z333,Z333⟩,Z1259,Z2076,Z2995⟩,⟨⟨Z558,Z4058,Z558,Z558⟩,Z1421,Z2242,Z3417⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2369,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3925,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,(R u98 Z1950 98),Z2773⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1296 18),(R Z2111 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z607,Z4075,Z607,Z607⟩,Z1442,Z2268,Z3491⟩,⟨⟨Z793,Z4155,Z793,Z793⟩,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2474,Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3944,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),(R u55 Z2862 55)⟩,⟨⟨(R u65 Z452 65),(R Z4024 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1341,(R u98 Z2157 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z631,Z4105,Z631,Z631⟩,Z1500,(R u125 Z2310 125),Z3578⟩,⟨(R Z828 u79 79),(R Z1796 u97 97),(R u98 (R u82 Z2577 82) 98),Z3835⟩⟩,⟨⟨⟨Z281,(R (R Z3963 u23 23) u79 79),Z281,Z281⟩,(R u88 Z1215 88),Z2046,(R u125 Z2955 125)⟩,⟨⟨Z513,Z4041,Z513,Z513⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),Z3317⟩,⟨⟨Z671,Z4122,Z671,Z671⟩,Z1529,Z2342,Z3620⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R Z2643 u119 119),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3912,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R u55 Z2703 55)⟩,⟨⟨(R Z347 u79 79),Z3985,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1265,Z2086,Z3004⟩,⟨⟨(R Z563 u79 79),Z4062,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1427,Z2253,Z3445⟩,⟨⟨Z781,(R Z4143 u117 117),Z781,Z781⟩,(R u34 (R u1 Z1663 1) 34),Z2375,Z3722⟩⟩,⟨⟨⟨Z172,Z3930,Z172,Z172⟩,Z1051,Z1965,Z2799⟩,⟨⟨(R u1 Z423 1),Z4010,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),(R Z2116 u97 97),Z3113⟩,⟨⟨Z613,Z4079,Z613,Z613⟩,Z1446,Z2273,Z3498⟩,⟨⟨Z797,(R Z4159 u117 117),Z797,Z797⟩,Z1763,(R (R Z2484 u111 111) u128 128),Z3764⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3949,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2020,(R u88 Z2901 88)⟩,⟨⟨Z486,(R Z4028 u23 23),Z486,Z486⟩,(R (R Z1363 u31 31) u59 59),Z2166,Z3196⟩,⟨⟨Z643,Z4110,Z643,Z643⟩,Z1504,(R Z2324 u111 111),Z3587⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),Z2594,Z3842⟩⟩,⟨⟨⟨Z293,(R Z3967 u79 79),Z293,Z293⟩,(R u88 Z1222 88),Z2053,Z2965⟩,⟨⟨Z524,(R Z4045 u117 117),Z524,Z524⟩,Z1398,Z2224,Z3323⟩,⟨⟨Z715,Z4126,Z715,Z715⟩,Z1538,Z2355,Z3637⟩,⟨(R u82 Z914 82),Z1852,Z2647,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3897 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,Z1872,Z2678⟩,⟨⟨Z305,(R Z3974 u79 79),Z305,Z305⟩,(R u88 Z1228 88),Z2058,Z2977⟩,⟨⟨Z533,Z4050,Z533,Z533⟩,Z1404,Z2231,Z3333⟩,⟨⟨Z721,Z4131,Z721,Z721⟩,Z1546,Z2361,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3917,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),(R u98 Z1937 98),(R u55 Z2713 55)⟩,⟨⟨(R u88 Z385 88),Z3995,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1277,Z2094,Z3015⟩,⟨⟨Z590,Z4068,Z590,Z590⟩,Z1433,Z2258,Z3462⟩,⟨⟨Z786,Z4148,Z786,Z786⟩,(R u34 (R Z1729 u2 2) 34),Z2435,Z3735⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3936,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1074 u117 117),(R Z1980 u47 47),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z440 65),Z4016,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),(R u34 Z2131 34),(R Z3121 u123 123)⟩,⟨⟨Z618,(R Z4093 u117 117),Z618,Z618⟩,(R (R Z1471 u31 31) u61 61),(R (R Z2297 u47 47) u61 61),Z3525⟩,⟨⟨Z818,Z4164,Z818,Z818⟩,Z1781,Z2511,Z3799⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3955,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1167,Z2039,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z497,(R Z4033 u23 23),Z497,Z497⟩,Z1370,(R (R Z2196 u47 47) u59 59),(R Z3202 u61 61)⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,Z1510,Z2333,Z3596⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),(R u55 Z2613 55),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3902,(R u65 Z28 65),(R u65 Z28 65)⟩,Z961,Z1893,Z2682⟩,⟨⟨Z329,(R Z3978 u79 79),Z329,Z329⟩,Z1242,Z2064,Z2991⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,Z1412,Z2236,Z3352⟩,⟨⟨(R (R Z748 u31 31) u47 47),(R Z4136 u117 117),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2365,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3922 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1010 82),(R u98 Z1944 98),Z2762⟩,⟨⟨(R u88 Z399 88),Z4000,(R u88 Z399 88),(R u88 Z399 88)⟩,Z1286,Z2102,Z3087⟩,⟨⟨Z598,Z4072,Z598,Z598⟩,Z1439,Z2265,Z3467⟩,⟨⟨Z790,Z4152,Z790,Z790⟩,(R u98 Z1739 98),(R (R Z2459 u47 47) u64 64),Z3745⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3940 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),(R (R Z2005 u111 111) u119 119),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R u65 Z447 65),(R Z4020 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1332 82),(R u98 Z2151 98),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z622,Z4101,Z622,Z622⟩,(R u125 Z1491 125),Z2307,Z3572⟩,⟨Z823,Z1792,(R u34 (R u18 Z2557 18) 34),Z3824⟩⟩,⟨⟨⟨Z262,Z3959,Z262,Z262⟩,(R u88 Z1212 88),Z2043,(R u125 Z2943 125)⟩,⟨⟨(R Z509 u66 66),Z4038,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1389 u95 95) u123 123),Z2211,(R u125 Z3212 125)⟩,⟨⟨(R Z667 u79 79),(R Z4119 u117 117),(R Z667 u79 79),(R Z667 u79 79)⟩,Z1516,Z2338,Z3616⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2636,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3908,(R u1 Z89 1),(R u1 Z89 1)⟩,Z967,(R u34 Z1910 34),Z2697⟩,⟨⟨Z336,(R Z3982 u23 23),Z336,Z336⟩,Z1260,Z2077,Z2998⟩,⟨⟨(R Z559 u79 79),Z4059,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1423,Z2247,Z3422⟩,⟨⟨Z778,Z4140,Z778,Z778⟩,(R u88 Z1643 88),Z2370,Z3716⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,Z1032,Z1958,Z2776⟩,⟨⟨(R u1 Z411 1),(R Z4007 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1297 18),(R Z2112 u97 97),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z608,Z4076,Z608,Z608⟩,Z1443,Z2269,Z3493⟩,⟨⟨Z794,Z4156,Z794,Z794⟩,Z1746,Z2476,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3945,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),(R u55 Z2865 55)⟩,⟨⟨Z455,(R Z4025 u23 23),Z455,Z455⟩,Z1343,(R u98 Z2158 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z632,Z4107,Z632,Z632⟩,Z1501,(R u125 Z2312 125),Z3579⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u98 (R u82 Z2583 82) 98),Z3837⟩⟩,⟨⟨⟨Z282,(R Z3964 u79 79),Z282,Z282⟩,(R u88 Z1216 88),Z2047,(R u125 Z2956 125)⟩,⟨⟨Z518,Z4042,Z518,Z518⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3318⟩,⟨⟨Z694,Z4123,Z694,Z694⟩,Z1532,Z2343,Z3632⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R Z2644 u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3913 u117 117),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z985 18),(R u34 Z1918 34),(R u55 Z2704 55)⟩,⟨⟨(R Z348 u79 79),Z3986,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1267,Z2088,Z3007⟩,⟨⟨(R Z564 u79 79),Z4063,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1428,Z2254,Z3451⟩,⟨⟨Z782,(R Z4144 u117 117),Z782,Z782⟩,(R u34 (R u1 Z1666 1) 34),Z2376,Z3724⟩⟩,⟨⟨⟨Z176,Z3931,Z176,Z176⟩,Z1052,(R u55 Z1968 55),(R Z2801 u117 117)⟩,⟨⟨(R u1 Z424 1),Z4011,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),(R u34 Z2119 34),Z3117⟩,⟨⟨Z614,Z4081,Z614,Z614⟩,Z1447,Z2274,Z3500⟩,⟨⟨Z814,(R Z4160 u117 117),Z814,Z814⟩,Z1769,(R (R Z2485 u111 111) u128 128),Z3765⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3950,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),Z2026,(R u88 Z2904 88)⟩,⟨⟨Z488,(R (R Z4029 u23 23) u117 117),Z488,Z488⟩,(R (R Z1364 u31 31) u59 59),Z2170,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,Z1506,Z2329,Z3589⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R u55 Z2595 55),Z3848⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3969 u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1223 88),Z2054,Z2966⟩,⟨⟨Z525,Z4046,Z525,Z525⟩,Z1399,Z2227,Z3324⟩,⟨⟨Z716,Z4127,Z716,Z716⟩,Z1539,Z2356,Z3639⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z2655,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3899,(R u65 Z24 65),(R u65 Z24 65)⟩,Z950,Z1875,Z2679⟩,⟨⟨Z309,(R Z3975 u79 79),Z309,Z309⟩,(R u88 Z1229 88),Z2059,Z2978⟩,⟨⟨Z541,Z4051,Z541,Z541⟩,Z1406,Z2232,Z3337⟩,⟨⟨Z722,Z4132,Z722,Z722⟩,Z1547,Z2362,Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 (R u82 Z1007 82) 88),(R u98 Z1938 98),(R u55 Z2716 55)⟩,⟨⟨(R u88 Z387 88),Z3996,(R u88 Z387 88),(R u88 Z387 88)⟩,Z1282,Z2096,Z3016⟩,⟨⟨Z591,Z4069,Z591,Z591⟩,Z1436,Z2259,Z3463⟩,⟨⟨Z787,Z4149,Z787,Z787⟩,(R u98 Z1735 98),Z2446,Z3737⟩⟩,⟨⟨⟨Z194,Z3937,Z194,Z194⟩,(R u18 Z1081 18),Z1985,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R u65 Z441 65),(R Z4017 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),(R u34 Z2137 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z619,Z4095,Z619,Z619⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2299 u47 47) u61 61),Z3553⟩,⟨⟨Z819,Z4165,Z819,Z819⟩,Z1789,(R (R Z2537 u97 97) u117 117),Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3956 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1181 u95 95) u119 119),Z2040,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z498,Z4034,Z498,Z498⟩,Z1375,Z2198,(R u125 Z3208 125)⟩,⟨⟨Z663,Z4116,Z663,Z663⟩,Z1513,Z2335,Z3613⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),Z2623,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3903,(R u65 Z29 65),(R u65 Z29 65)⟩,Z962,(R (R Z1903 u97 97) u117 117),Z2690⟩,⟨⟨Z330,(R Z3979 u79 79),Z330,Z330⟩,Z1248,Z2067,Z2992⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,Z1413,Z2240,Z3385⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4137,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1629 u31 31) u64 64),Z2367,Z3697⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3923,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z2767⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,Z1288,Z2103,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z599,Z4073,Z599,Z599⟩,Z1440,Z2266,Z3488⟩,⟨⟨Z791,(R Z4153 u117 117),Z791,Z791⟩,(R u98 Z1740 98),(R (R Z2460 u47 47) u64 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3942,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1095 18),(R Z2007 u119 119),(R u55 (R Z2829 u23 23) 55)⟩,⟨⟨(R u65 Z449 65),(R Z4022 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1334 82),(R u98 Z2152 98),(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z628,Z4103,Z628,Z628⟩,(R u125 Z1493 125),(R u125 Z2308 125),Z3574⟩,⟨(R Z824 u79 79),(R Z1794 u97 97),(R u34 (R u18 Z2560 18) 34),Z3830⟩⟩,⟨⟨⟨Z275,Z3960,Z275,Z275⟩,(R u88 Z1213 88),Z2044,(R u125 Z2944 125)⟩,⟨⟨(R Z510 u66 66),Z4039,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2217 u111 111) u123 123),Z3222⟩,⟨⟨(R Z668 u79 79),Z4120,(R Z668 u79 79),(R Z668 u79 79)⟩,Z1527,Z2339,Z3618⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),(R (R Z2641 u119 119) u123 123),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R u34 Z1911 34),Z2699⟩,⟨⟨Z342,Z3983,Z342,Z342⟩,Z1262,Z2080,Z3001⟩,⟨⟨(R Z560 u79 79),(R Z4060 u117 117),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1424,Z2250,Z3434⟩,⟨⟨Z779,Z4141,Z779,Z779⟩,(R u88 Z1649 88),Z2371,Z3718⟩⟩,⟨⟨⟨Z160,Z3928,Z160,Z160⟩,Z1043,(R u55 Z1961 55),Z2793⟩,⟨⟨(R u1 Z417 1),(R Z4008 u117 117),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R Z2114 u97 97),Z3111⟩,⟨⟨Z610,Z4077,Z610,Z610⟩,Z1444,Z2270,Z3495⟩,⟨⟨Z795,Z4157,Z795,Z795⟩,Z1751,Z2479,Z3762⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3946,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 (R u82 Z1113 82) 88),Z2011,Z2897⟩,⟨⟨Z459,(R Z4026 u23 23),Z459,Z459⟩,Z1344,(R u98 Z2160 98),(R u125 (R Z3175 u117 117) 125)⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,Z1502,(R u125 Z2319 125),Z3582⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u98 (R u82 Z2586 82) 98),Z3840⟩⟩,⟨⟨⟨Z287,(R Z3965 u79 79),Z287,Z287⟩,(R u88 Z1217 88),Z2051,(R u125 Z2957 125)⟩,⟨⟨Z519,Z4043,Z519,Z519⟩,Z1394,(R (R Z2222 u111 111) u123 123),Z3319⟩,⟨⟨Z695,Z4124,Z695,Z695⟩,Z1533,Z2344,Z3633⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R (R Z2645 u119 119) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 (R u82 Z997 82) 88),(R u34 Z1924 34),Z2706⟩,⟨⟨(R Z350 u79 79),Z3987,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1271,Z2089,Z3010⟩,⟨⟨Z565,Z4064,Z565,Z565⟩,Z1429,Z2255,Z3452⟩,⟨⟨Z783,Z4145,Z783,Z783⟩,(R u34 (R u1 Z1668 1) 34),Z2378,Z3726⟩⟩,⟨⟨⟨Z185,Z3933,Z185,Z185⟩,Z1063,(R u55 Z1970 55),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z426 1),Z4012,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z615,Z4083,Z615,Z615⟩,Z1453,Z2275,Z3505⟩,⟨⟨Z815,(R Z4161 u117 117),Z815,Z815⟩,Z1777,(R (R Z2486 u111 111) u128 128),Z3771⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3951,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1156 88),Z2029,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z489,(R Z4030 u23 23),Z489,Z489⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2191 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,Z1507,Z2330,Z3591⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R u55 Z2601 55),Z3849⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z3970 u79 79),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u88 Z1224 88),Z2055,Z2968⟩,⟨⟨Z529,Z4047,Z529,Z529⟩,Z1400,Z2228,Z3325⟩,⟨⟨Z718,(R Z4128 u117 117),Z718,Z718⟩,Z1540,Z2357,Z3641⟩,⟨Z917,Z1860,Z2656,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3900 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1880,Z2680⟩,⟨⟨Z315,(R (R Z3976 u79 79) u117 117),Z315,Z315⟩,(R u88 Z1234 88),Z2060,Z2989⟩,⟨⟨Z542,Z4053,Z542,Z542⟩,Z1407,Z2233,Z3339⟩,⟨⟨Z723,Z4134,Z723,Z723⟩,Z1548,Z2363,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3919 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 (R u82 Z1008 82) 88),(R u98 Z1942 98),Z2753⟩,⟨⟨(R u88 Z395 88),Z3997,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1283,Z2097,Z3017⟩,⟨⟨Z595,Z4070,Z595,Z595⟩,Z1437,Z2261,Z3464⟩,⟨⟨Z788,Z4150,Z788,Z788⟩,(R u98 Z1736 98),(R (R Z2456 u47 47) u64 64),Z3739⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3938,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1082 18),Z1991,(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z443 65),(R Z4018 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R u98 Z2145 98),(R Z3123 u128 128)⟩,⟨⟨Z620,Z4097,Z620,Z620⟩,(R u125 Z1480 125),(R (R Z2300 u47 47) u61 61),Z3559⟩,⟨⟨Z821,Z4166,Z821,Z821⟩,Z1790,(R (R Z2539 u97 97) u117 117),Z3817⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3957,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1210 88),Z2041,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z501,Z4035,Z501,Z501⟩,Z1381,Z2200,(R u125 Z3209 125)⟩,⟨⟨Z664,Z4117,Z664,Z664⟩,Z1514,Z2336,Z3614⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2624,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,Z963,Z1905,Z2691⟩,⟨⟨Z332,(R Z3980 u79 79),Z332,Z332⟩,Z1256,Z2070,Z2994⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,Z1420,Z2241,Z3412⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4138,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2368,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3924,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),Z2768⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,(R u18 Z1293 18),Z2106,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z604,(R Z4074 u117 117),Z604,Z604⟩,Z1441,Z2267,Z3489⟩,⟨⟨Z792,Z4154,Z792,Z792⟩,(R u98 Z1742 98),Z2472,Z3758⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3943 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u82 Z1103 82) 88),(R (R Z2008 u111 111) u119 119),Z2859⟩,⟨⟨(R u65 Z450 65),(R Z4023 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,(R u98 Z2154 98),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z630,Z4104,Z630,Z630⟩,(R Z1494 u95 95),Z2309,Z3575⟩,⟨(R Z827 u79 79),(R Z1795 u97 97),(R u34 (R u18 Z2561 18) 34),Z3833⟩⟩,⟨⟨⟨Z277,(R Z3962 u79 79),Z277,Z277⟩,(R u88 Z1214 88),Z2045,(R u125 Z2945 125)⟩,⟨⟨Z512,Z4040,Z512,Z512⟩,(R Z1391 u123 123),(R Z2218 u111 111),(R Z3229 u128 128)⟩,⟨⟨(R Z670 u79 79),Z4121,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1528,Z2341,Z3619⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R (R Z2642 u119 119) u123 123),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3911,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),(R u34 Z1916 34),(R u55 Z2701 55)⟩,⟨⟨Z345,Z3984,Z345,Z345⟩,Z1264,Z2083,Z3003⟩,⟨⟨(R Z561 u79 79),Z4061,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1426,Z2252,Z3439⟩,⟨⟨Z780,Z4142,Z780,Z780⟩,(R (R Z1655 u95 95) u128 128),Z2374,Z3719⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3929,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1046 u23 23),(R u55 Z1964 55),Z2795⟩,⟨⟨(R u1 Z421 1),Z4009,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1303 18),(R Z2115 u97 97),Z3112⟩,⟨⟨Z612,Z4078,Z612,Z612⟩,Z1445,Z2271,Z3496⟩,⟨⟨Z796,(R Z4158 u117 117),Z796,Z796⟩,Z1754,(R (R Z2482 u111 111) u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3947,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2016,(R u88 Z2898 88)⟩,⟨⟨(R Z484 u2 2),(R Z4027 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1349,(R u98 Z2161 98),Z3177⟩,⟨⟨Z634,(R Z4109 u117 117),Z634,Z634⟩,Z1503,(R u125 Z2322 125),Z3585⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R u98 (R u82 Z2587 82) 98),Z3841⟩⟩,⟨⟨⟨Z288,(R Z3966 u79 79),Z288,Z288⟩,(R u88 Z1218 88),Z2052,(R Z2962 u123 123)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,Z1395,Z2223,Z3321⟩,⟨⟨Z703,Z4125,Z703,Z703⟩,Z1534,Z2345,Z3635⟩,⟨(R u82 Z912 82),Z1850,(R (R Z2646 u119 119) u123 123),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),(R u98 Z1932 98),Z2710⟩,⟨⟨(R Z351 u79 79),Z3988,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1273,Z2091,Z3012⟩,⟨⟨Z584,Z4065,Z584,Z584⟩,Z1430,Z2256,Z3456⟩,⟨⟨Z784,Z4146,Z784,Z784⟩,(R u34 (R u1 Z1669 1) 34),Z2379,Z3730⟩⟩,⟨⟨⟨Z187,Z3934,Z187,Z187⟩,(R Z1071 u117 117),(R u55 Z1974 55),(R Z2804 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1322 82),(R u34 Z2125 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z616,Z4085,Z616,Z616⟩,(R (R Z1469 u31 31) u61 61),Z2276,Z3506⟩,⟨⟨Z816,Z4162,Z816,Z816⟩,Z1778,(R Z2487 u128 128),Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3952,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1158 88),Z2031,Z2912⟩,⟨⟨Z491,(R Z4031 u23 23),Z491,Z491⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2193 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z652,Z4113,Z652,Z652⟩,Z1508,Z2331,Z3593⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R u55 Z2606 55),Z3854⟩⟩,⟨⟨⟨Z300,(R Z3971 u79 79),Z300,Z300⟩,(R u88 Z1225 88),Z2056,Z2969⟩,⟨⟨Z530,Z4048,Z530,Z530⟩,Z1401,Z2229,Z3327⟩,⟨⟨Z719,Z4129,Z719,Z719⟩,Z1542,Z2358,Z3642⟩,⟨Z926,Z1866,Z2667,Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
