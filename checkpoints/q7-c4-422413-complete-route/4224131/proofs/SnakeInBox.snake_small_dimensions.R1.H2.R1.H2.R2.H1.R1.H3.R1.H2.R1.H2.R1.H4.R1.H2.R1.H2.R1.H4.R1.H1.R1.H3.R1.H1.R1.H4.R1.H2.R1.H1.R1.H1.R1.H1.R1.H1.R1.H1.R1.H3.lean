import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849681) (lf 1117012018962530504) (lf 3309861)) (node (lf 7674638256168252833928) (lf 16711688345) (lf 8781695141208057757862) (lf 3211625)) (node (lf 121508719763613) (lf 178126521466952) (lf 132507057627309) (lf 126454307012636)) (node (lf 96218878664843) (lf 131955422724240) (lf 2039929) (lf 96218878664843))) (node (node (lf 11208351879) (lf 63225878470707) (lf 122060556353690) (lf 3391803)) (node (lf 10182981059645553156114) (lf 103916399648923) (lf 136904835915977) (lf 3309941)) (node (lf 105563922071696) (lf 126458200121478) (lf 62129454063665) (lf 133053121708086)) (node (lf 7315267629) (lf 6241820755) (lf 139104664527037) (lf 7315267629))) (node (node (lf 2885902347) (lf 4094074901) (lf 139103053717661) (lf 3162439)) (node (lf 118207768879251) (lf 35738221977629) (lf 131407546245347) (lf 3473791)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 133053792796736)) (node (lf 1360113478899417126) (lf 48934106587159) (lf 1056889) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 12282290327) (lf 16242262243) (lf 3244381)) (node (lf 1269787) (lf 139101174472877) (lf 68727060930667) (lf 100065759117336)) (node (lf 11342766217) (lf 13758980237) (lf 13724918087124272185396) (lf 128658296356966)) (node (lf 35737416622097) (lf 5973401685) (lf 3547567) (lf 35737416622097)))) (node (node (node (lf 9799024774) (lf 106114751733905) (lf 1117012018828214424) (lf 3309867)) (node (lf 5570224147) (lf 1116992775226982552) (lf 1908841) (lf 3457387)) (node (lf 8117414155484147122316) (lf 14228750536) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 102816082649227) (lf 63227757748243) (lf 1693423836756607064) (lf 102816082649227))) (node (node (lf 13356032135) (lf 102816619602099) (lf 1810525) (lf 3375425)) (node (lf 954862087250813074) (lf 103366643826842) (lf 136904835670185) (lf 3424633)) (node (lf 1482925) (lf 7047028807) (lf 13577380161131920359472) (lf 1523770)) (node (lf 15906218155) (lf 7852499029) (lf 139104597409980) (lf 15906218155))) (node (node (lf 10403045515) (lf 12148170901) (lf 6241853521) (lf 3244363)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 130307900334251) (lf 95667175669776)) (node (lf 127005875298439) (lf 13758980235) (lf 133605898215603) (lf 1884262)) (node (lf 97318524510375) (lf 1540279456911474710) (lf 1056833) (lf 97318524510375))) (node (node (lf 3154239499) (lf 16711606453) (lf 56631493189671) (lf 3408225)) (node (lf 3959644179) (lf 7084401006900703232156) (lf 68727060930605) (lf 117657945423896)) (node (lf 1384585) (lf 14832738445) (lf 136905641320661) (lf 138553901154406)) (node (lf 62126769446957) (lf 66526426882073) (lf 3424537) (lf 62126769446957)))) (node (node (node (lf 1543626759) (lf 7084346957107568115856) (lf 14832787659) (lf 3162419)) (node (lf 12013707411) (lf 33539064487963) (lf 66527500754985) (lf 3342701)) (node (lf 19193348110) (lf 1468220762355195910) (lf 16040943847) (lf 131953073193006)) (node (lf 837765199746654346) (lf 133605092925651) (lf 136905574121688) (lf 837765199746654346))) (node (node (lf 92918464454791) (lf 133603213631667) (lf 6241755165) (lf 3506497)) (node (lf 5838675991) (lf 35738222026805) (lf 1117024664621220008) (lf 3219847)) (node (lf 56628003282983) (lf 14027399367) (lf 1085498367650955440) (lf 133053390143546)) (node (lf 12684992653) (lf 14295916693) (lf 3129472) (lf 12684992653))) (node (node (lf 13624369291) (lf 16443220149) (lf 193522637144144) (lf 3227987)) (node (lf 963870386017198226) (lf 139101174472891) (lf 131407411765419) (lf 1179664)) (node (lf 1035927981128999046) (lf 6241755211) (lf 133605831098546) (lf 2031736)) (node (lf 1071953480082866318) (lf 119311441649815) (lf 3227907) (lf 1071953480082866318))) (node (node (lf 96216999387271) (lf 12282306713) (lf 1612345298024710182) (lf 3539297)) (node (lf 10537361547) (lf 1441222253865304112) (lf 139104396091627) (lf 133051108442136)) (node (lf 58827026571307) (lf 7583965257) (lf 134706483601589) (lf 138554169589866)) (node (lf 106114751783085) (lf 8120901657) (lf 3408159) (lf 106114751783085)))) (node (node (node (lf 4765048839) (lf 63225610018867) (lf 14967005339) (lf 3424567)) (node (lf 12013756563) (lf 1414163272303001626) (lf 13282196226605859799080) (lf 3482023)) (node (lf 106113677893785) (lf 127008023044231) (lf 1974385) (lf 117659958689846)) (node (lf 3288703019) (lf 133605092909203) (lf 14020102025498824900668) (lf 3288703019))) (node (node (lf 756688309946753158) (lf 1089971177462849682) (lf 14832803997) (lf 3195205)) (node (lf 3691175943) (lf 33539064504349) (lf 1630362445917470794) (lf 3359103)) (node (lf 56628003266567) (lf 15638077641) (lf 63228563054643) (lf 117660629778496)) (node (lf 1433647) (lf 14832803989) (lf 8658067569) (lf 1433647))) (node (node (lf 95118293082253) (lf 170427993604118) (lf 194621209362531) (lf 3359063)) (node (lf 1261056275853262856) (lf 139100906021037) (lf 1071986469458493610) (lf 133050571571216)) (node (lf 3288670217) (lf 7315628109) (lf 66528306159669) (lf 131955757547606)) (node (lf 35737416622125) (lf 972895731106496662) (lf 3350935) (lf 35737416622125))) (node (node (lf 114909770817679) (lf 16711688373) (lf 131407143526567) (lf 3424615)) (node (lf 837755303000948874) (lf 12953559217) (lf 139104127639725) (lf 102265050841116)) (node (lf 58827831861259) (lf 132505178546321) (lf 1135043461982863540) (lf 136355683172466)) (node (lf 97318524493969) (lf 119311441666201) (lf 3522847) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 977398781112287384) (lf 3326245)) (node (lf 1812111379) (lf 16711491737) (lf 1044962122311188646) (lf 3309929)) (node (lf 6936696433977169445004) (lf 1679561) (lf 139104127393965) (lf 131951865233436)) (node (lf 129204361732267) (lf 1728595) (lf 66528306077785) (lf 129204361732267))) (node (node (lf 13355835527) (lf 63225610002451) (lf 122060556288154) (lf 3522875)) (node (lf 86321931657363) (lf 103916399583387) (lf 136904835915945) (lf 3342709)) (node (lf 160532187676712) (lf 1646665) (lf 13577380161132188991568) (lf 136351656640566)) (node (lf 11879686315) (lf 7852433491) (lf 139104664395965) (lf 11879686315))) (node (node (lf 5033385995) (lf 7852236853) (lf 139103053652125) (lf 3211591)) (node (lf 100615582834823) (lf 68723839311925) (lf 131407546245323) (lf 3506559)) (node (lf 100617059360903) (lf 1663051) (lf 134706483716307) (lf 136352327729216)) (node (lf 1360113478899417102) (lf 48934106488855) (lf 8658034753) (lf 1360113478899417102))) (node (node (lf 1140973579) (lf 100617260679318) (lf 1892455) (lf 3342685)) (node (lf 1946378259) (lf 139101174472861) (lf 62129722712141) (lf 102264782405656)) (node (lf 15637749927) (lf 14832771277) (lf 13724936101522781667380) (lf 131956831289446)) (node (lf 62126769446959) (lf 5973401673) (lf 3383707) (lf 62126769446959)))) (node (node (node (lf 1105927) (lf 132504104607913) (lf 14967087315) (lf 3359023)) (node (lf 3422773267) (lf 1116998272785121432) (lf 66528037642343) (lf 3539307)) (node (lf 8117414157133615890572) (lf 1630279) (lf 16175194347) (lf 100067235512366)) (node (lf 129205167055019) (lf 1522263958689046546) (lf 1693423836756508760) (lf 129205167055019))) (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 8389369941) (lf 3408193)) (node (lf 1237015) (lf 103366643761306) (lf 1117024664621465768) (lf 3449251)) (node (lf 12081004712) (lf 5973352521) (lf 1085498367919587536) (lf 126456320278586)) (node (lf 12685025453) (lf 14564368595) (lf 139104597278908) (lf 12685025453))) (node (node (lf 11476787339) (lf 16443154611) (lf 1585337443753328720) (lf 3260747)) (node (lf 118209782145159) (lf 106115557187765) (lf 130307900137643) (lf 100065222246416)) (node (lf 819750800968704134) (lf 15772246155) (lf 134156727894226) (lf 1917034)) (node (lf 131403384971407) (lf 1540279456911376406) (lf 3162371) (lf 131403384971407))) (node (node (lf 3154239495) (lf 12953510057) (lf 1612345848116297798) (lf 3440993)) (node (lf 3959644171) (lf 9298010295745849426076) (lf 13429734148749316948012) (lf 126454038577176)) (node (lf 1908905) (lf 1712209) (lf 136905641320629) (lf 131957099724906)) (node (lf 35737416572945) (lf 8120901717) (lf 3490073) (lf 35737416572945)))) (node (node (node (lf 2617368583) (lf 8855234388183685070992) (lf 14832787611) (lf 3277107)) (node (lf 10403111059) (lf 33539064422427) (lf 66528037642313) (lf 3285391)) (node (lf 19193315342) (lf 1468229558448218118) (lf 16040943791) (lf 102266795671606)) (node (lf 1053937981860438154) (lf 16309199059) (lf 2072701) (lf 1053937981860438154))) (node (node (lf 110510650499207) (lf 133602945163411) (lf 8389369885) (lf 3522881)) (node (lf 47832447000599) (lf 35738222026797) (lf 1925227) (lf 3375485)) (node (lf 56628540153895) (lf 14564270279) (lf 1085497268139327664) (lf 136351925076026)) (node (lf 15906349229) (lf 14832836821) (lf 1958111) (lf 15906349229))) (node (node (lf 13624500363) (lf 1499191) (lf 1859683) (lf 3277139)) (node (lf 963870386017198214) (lf 103916399665309) (lf 129207851638955) (lf 126453501706256)) (node (lf 1384489) (lf 7315497035) (lf 2007157) (lf 2064508)) (node (lf 1071953480082833550) (lf 118211661586583) (lf 3260675) (lf 1071953480082833550))) (node (node (lf 79174434898054) (lf 16711606441) (lf 128108608643271) (lf 3162467)) (node (lf 12550643867) (lf 175930450911292) (lf 132507057873101) (lf 136349643374616)) (node (lf 32438747488267) (lf 5436416017) (lf 139104933028053) (lf 133057014022256)) (node (lf 97318524526737) (lf 136903762043093) (lf 3440927) (lf 97318524526737)))) (node (node (node (lf 9597689991) (lf 63225878454323) (lf 14966939803) (lf 3473719)) (node (lf 14161240211) (lf 1414163272302936090) (lf 136905372803303) (lf 3539313)) (node (lf 106113677893777) (lf 126458200129735) (lf 62129722695761) (lf 126456051843126)) (node (lf 4094009387) (lf 16309182611) (lf 14020102025498824769596) (lf 4094009387))) (node (node (lf 1812062219) (lf 1089973376486105234) (lf 16980353229) (lf 3227973)) (node (lf 5838659591) (lf 68723570860085) (lf 1630362445917470762) (lf 3383707)) (node (lf 56628540137479) (lf 15638143177) (lf 1666395641519816786) (lf 126456722931776)) (node (lf 26941189349415) (lf 16443416725) (lf 1056893) (lf 26941189349415))) (node (node (lf 918820095555379338) (lf 1396146124410372118) (lf 133606435250403) (lf 3424599)) (node (lf 10805780631) (lf 139100906021021) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 7046832169) (lf 14027432139) (lf 68727329415221) (lf 133055269191766)) (node (lf 62125695688749) (lf 999917878962077846) (lf 3449251) (lf 62125695688749))) (node (node (lf 6493974569610265067656) (lf 16711590041) (lf 131407143297191) (lf 3457383)) (node (lf 1286173) (lf 12953460897) (lf 130307900154029) (lf 105563585773596)) (node (lf 10994520702001000833034) (lf 131955422757064) (lf 1117027414004367540) (lf 138554706460786)) (node (lf 132503030849705) (lf 136903762043033) (lf 3178789) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 1117012018962530456) (lf 3162411)) (node (lf 1812127763) (lf 864791196094234776) (lf 1071984270166769830) (lf 3342697)) (node (lf 8117414157133615939732) (lf 1745097) (lf 1080994218401956012) (lf 133051376877596)) (node (lf 102815948431499) (lf 63227757764691) (lf 13872528070710125199448) (lf 102815948431499))) (node (node (lf 11208417415) (lf 11289668611578937106450) (lf 120960373571738) (lf 3277117)) (node (lf 99516339658901) (lf 102816351084699) (lf 136905372803273) (lf 3252619)) (node (lf 1417385) (lf 5436416071) (lf 13577380161132188991536) (lf 138550679928886)) (node (lf 12684992683) (lf 5704933397) (lf 139104127525053) (lf 12684992683))) (node (node (lf 11476770955) (lf 1482931) (lf 1135028616360984732) (lf 3342663)) (node (lf 118207768879239) (lf 68723839311917) (lf 131407546245291) (lf 3539327)) (node (lf 127005875364007) (lf 181424519471114) (lf 134706483716275) (lf 138551351017536)) (node (lf 1360113478899384334) (lf 47834326425623) (lf 1056881) (lf 1360113478899384334))) (node (node (lf 1140973575) (lf 12953510069) (lf 57731273482311) (lf 3318163)) (node (lf 1946378251) (lf 139100905971869) (lf 68726792478797) (lf 105563317338136)) (node (lf 1450153) (lf 15906513101) (lf 13724936103172250435636) (lf 133056342933606)) (node (lf 62125695688721) (lf 8120901719) (lf 3244303) (lf 62125695688721)))) (node (node (node (lf 1006706695) (lf 132503030800529) (lf 14967087307) (lf 3457327)) (node (lf 5570256915) (lf 1531963) (lf 62129454243913) (lf 3178861)) (node (lf 1812127759) (lf 56630687899719) (lf 16175194343) (lf 105564793733166)) (node (lf 129204361715851) (lf 1522279351851835410) (lf 16712114409) (lf 129204361715851))) (node (node (lf 40133852274697) (lf 133603213615283) (lf 6241820701) (lf 3440961)) (node (lf 1677910035) (lf 102816283967642) (lf 1080992019110232232) (lf 3539321)) (node (lf 1368103) (lf 7047094345) (lf 1085498367919587504) (lf 128655343566906)) (node (lf 11879686285) (lf 14832804051) (lf 139104060407996) (lf 11879686285))) (node (node (lf 13624270987) (lf 1548469) (lf 193522637176920) (lf 3342667)) (node (lf 819738705199775878) (lf 106115557187757) (lf 131407411962059) (lf 102264245534736)) (node (lf 1035927981531660455) (lf 128656552321162) (lf 134156727894194) (lf 1966192)) (node (lf 792729753094504590) (lf 1540278906820018198) (lf 3187075) (lf 792729753094504590))) (node (node (lf 9961448974183116652550) (lf 12953510041) (lf 1612345848116297766) (lf 3490145)) (node (lf 10404224881745549475850) (lf 9298023808193998979228) (lf 13429788191944845393964) (lf 128653061865496)) (node (lf 1400875) (lf 7583965261) (lf 139104664576213) (lf 133056611369066)) (node (lf 62126769446953) (lf 5973385241) (lf 3277083) (lf 62126769446953)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 14832722075) (lf 3359031)) (node (lf 12013723795) (lf 32439015923739) (lf 66528037642281) (lf 3375473)) (node (lf 157231907782670) (lf 127008023060679) (lf 16040911023) (lf 105565330604086)) (node (lf 1053944578930204810) (lf 16309215443) (lf 68727329235005) (lf 1053944578930204810))) (node (node (lf 92919001391241) (lf 133603213598867) (lf 12839492372788570325020) (lf 3547567)) (node (lf 3691175955) (lf 35738222026781) (lf 59930565173291) (lf 3391869)) (node (lf 30239724199943) (lf 15638012103) (lf 1990771) (lf 138550948364346)) (node (lf 15906218125) (lf 16443449557) (lf 1949918) (lf 15906218125))) (node (node (lf 95117487743115) (lf 170427993702438) (lf 63229100089443) (lf 3293523)) (node (lf 1253401) (lf 139100906021045) (lf 1071986469458690250) (lf 128652524994576)) (node (lf 3288670247) (lf 6241787981) (lf 68727597867123) (lf 126458199326806)) (node (lf 1071952929991475342) (lf 999917878962176198) (lf 3293443) (lf 1071952929991475342))) (node (node (lf 95667109314694) (lf 16711606425) (lf 128108608643239) (lf 3309923)) (node (lf 12550627475) (lf 1441222253865304112) (lf 132507057873069) (lf 138548666662936)) (node (lf 58827831894059) (lf 7583965201) (lf 139104933028021) (lf 136355548954736)) (node (lf 132503030849709) (lf 119311441764505) (lf 3473695) (lf 132503030849709)))) (node (node (node (lf 11208302727) (lf 63225475784723) (lf 14161633435) (lf 3506487)) (node (lf 14161436819) (lf 1414162721943142426) (lf 132506789404873) (lf 3391859)) (node (lf 106113677861009) (lf 117661167575174) (lf 62129722695729) (lf 128655075131446)) (node (lf 7315234859) (lf 1089988771796639890) (lf 14020102025498287898684) (lf 7315234859))) (node (node (lf 2885804043) (lf 4094074931) (lf 14832738461) (lf 3293509)) (node (lf 5838921751) (lf 68723570860077) (lf 1630362445917274154) (lf 3408255)) (node (lf 100617059377319) (lf 14564270217) (lf 1666395641519816754) (lf 128655746220096)) (node (lf 26941189349391) (lf 9003002018649834406036) (lf 8658067521) (lf 26941189349391))) (node (node (lf 918828891648401546) (lf 12282388647) (lf 15705358563) (lf 3490135)) (node (lf 10805780629) (lf 139101174472885) (lf 1071985919098699946) (lf 138548129792016)) (node (lf 11879653543) (lf 14832738507) (lf 68727597867093) (lf 136353804124246)) (node (lf 35737416622121) (lf 999917328870719638) (lf 3482023) (lf 35737416622121))) (node (node (lf 7674638247921714299016) (lf 12953395353) (lf 1071984270166999238) (lf 3539303)) (node (lf 51131384569883) (lf 106115489988768) (lf 139104396091597) (lf 1277980)) (node (lf 10994736881380184383498) (lf 114912656949392) (lf 1135041812513849524) (lf 138555109113976)) (node (lf 106114751783057) (lf 136903762026649) (lf 3227941) (lf 106114751783057))))) (node (node (node (node (lf 1204363) (lf 132503030833297) (lf 1117012018962432152) (lf 3244331)) (node (lf 3422740499) (lf 1116998272919437480) (lf 1071983720075411622) (lf 3391851)) (node (lf 8117414157133615939724) (lf 1745101) (lf 1135037413930401964) (lf 136349911810076)) (node (lf 129205167038635) (lf 63227623530515) (lf 1693423836756607080) (lf 129205167038635))) (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 122059885199514) (lf 3350935)) (node (lf 117108525703317) (lf 103366643826858) (lf 136905372803241) (lf 3375481)) (node (lf 1482921) (lf 5973286983) (lf 13577380161132188794928) (lf 105565599039546)) (node (lf 11611234445) (lf 7852466261) (lf 139104597410012) (lf 11611234445))) (node (node (lf 13624254603) (lf 12685058227) (lf 1827031) (lf 3195211)) (node (lf 118209782161559) (lf 68723839311901) (lf 130307900334283) (lf 83572547584016)) (node (lf 127005338427527) (lf 15772262603) (lf 134706483585203) (lf 1753174)) (node (lf 1360112928808026126) (lf 1540279456911474758) (lf 8657969217) (lf 1360112928808026126))) (node (node (lf 3154255887) (lf 12282405017) (lf 57731273482279) (lf 3375457)) (node (lf 3959660571) (lf 139100905906333) (lf 68727060930637) (lf 1245208)) (node (lf 15637815465) (lf 15906611405) (lf 139104933028083) (lf 136354877866086)) (node (lf 35737416605713) (lf 5973401625) (lf 3178773) (lf 35737416605713)))) (node (node (node (lf 4764803079) (lf 132504104607889) (lf 14967087259) (lf 3522863)) (node (lf 5570453523) (lf 33539064487979) (lf 66527500755017) (lf 3244397)) (node (lf 19193348118) (lf 56630687883271) (lf 16175194287) (lf 1425454)) (node (lf 129205167022219) (lf 14430150867) (lf 16712016089) (lf 129205167022219))) (node (node (lf 84122371432583) (lf 102816619585683) (lf 8389369933) (lf 3473729)) (node (lf 3691192343) (lf 1548349) (lf 1117020816129196200) (lf 3187075)) (node (lf 30239724216359) (lf 7047159881) (lf 1085498367919390896) (lf 131953878499386)) (node (lf 15906250925) (lf 16443416787) (lf 1139544861982818492) (lf 15906250925))) (node (node (lf 11476885643) (lf 2007221) (lf 193522637176912) (lf 3162451)) (node (lf 963853893275631750) (lf 106115557187741) (lf 131407411962027) (lf 105562780467216)) (node (lf 1035923583082487942) (lf 5436448843) (lf 134156727763122) (lf 1982578)) (node (lf 1071953480082866342) (lf 119311441748119) (lf 3195139) (lf 1071953480082866342))) (node (node (lf 96216999387275) (lf 16711688375) (lf 1612345848116068390) (lf 3514795)) (node (lf 10537361555) (lf 1581121) (lf 13429788193594314162220) (lf 131951596797976)) (node (lf 32438747504683) (lf 5436448785) (lf 139104664576181) (lf 136355146301546)) (node (lf 62126769446929) (lf 8120901705) (lf 3359007) (lf 62126769446929)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 14967005387) (lf 3408183)) (node (lf 14161207443) (lf 1414163272303001642) (lf 13282160193960348811304) (lf 3457393)) (node (lf 88521223381137) (lf 118210990497927) (lf 1080995317913796782) (lf 1490998)) (node (lf 1417261) (lf 14430134419) (lf 14020102025498824900700) (lf 1417261))) (node (node (lf 110511187435657) (lf 837769598330101906) (lf 16980353237) (lf 3178821)) (node (lf 5838659603) (lf 68723839311931) (lf 59930564976683) (lf 3416479)) (node (lf 56628540203047) (lf 14564335817) (lf 64329148424243) (lf 1572928)) (node (lf 8707709976289488486540) (lf 16443482325) (lf 8658067577) (lf 8707709976289488486540))) (node (node (lf 95118293049483) (lf 170427993702422) (lf 194620672491619) (lf 3342675)) (node (lf 1261056275853262868) (lf 103916399599773) (lf 1071986469458690218) (lf 131951059927056)) (node (lf 7046766631) (lf 7315529805) (lf 66528306159701) (lf 128657222615126)) (node (lf 1450033) (lf 999917878962176150) (lf 3326211) (lf 1450033))) (node (node (lf 1187857) (lf 12953493657) (lf 131407143526599) (lf 3342691)) (node (lf 12550627467) (lf 175930450911280) (lf 139104127639757) (lf 100066027552796)) (node (lf 58827026554891) (lf 132505178579089) (lf 136905641074869) (lf 138554572243056)) (node (lf 106114751783081) (lf 136903762043081) (lf 3490079) (lf 106114751783081)))) (node (node (node (lf 10134610055) (lf 32439284424723) (lf 122060556353738) (lf 3522871)) (node (lf 7748434236364146507923) (lf 103916399648939) (lf 132506789404841) (lf 3424627)) (node (lf 88521156264080) (lf 126457260597382) (lf 62129722499121) (lf 131953610063926)) (node (lf 4094042157) (lf 5973385299) (lf 139104664527069) (lf 4094042157))) (node (node (lf 5033287691) (lf 3557187605) (lf 16980353181) (lf 3342661)) (node (lf 100615582834835) (lf 68723570860061) (lf 1630361895557480490) (lf 3441023)) (node (lf 96218610196615) (lf 15638012041) (lf 1666395641519685682) (lf 131954281152576)) (node (lf 26941189316623) (lf 1761367) (lf 8658034801) (lf 26941189316623))) (node (node (lf 918828892453707914) (lf 12282388631) (lf 16242229475) (lf 3539287)) (node (lf 14563942553) (lf 106115557073053) (lf 1941613) (lf 85772107743256)) (node (lf 1384615) (lf 15906480331) (lf 68727597867061) (lf 138552827412566)) (node (lf 62125695688745) (lf 1777753) (lf 3514795) (lf 62125695688745))) (node (node (lf 7674638256168252850316) (lf 16711688361) (lf 1071984270166999206) (lf 3178857)) (node (lf 121506840682651) (lf 696397) (lf 139104396091565) (lf 117658213859356)) (node (lf 102816082665643) (lf 131955422757008) (lf 1135043461982617780) (lf 102816082665643)) (node (lf 132504104607919) (lf 136903761928345) (lf 3260709) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c323bfc39507a9 0x1b3a386c1e503de 0x1b2638686c903c6 0x70a386c3370611) (w 0x1aec2f7478180ce 0x1baa3c1c6290bdf 0x1aec314478587e2 0x1dd41f886ee8f0f)) (q (w 0x18ce2f086328f13 0x1e143b3478b85ee 0xbdc2ef86308f0b 0x1aac354478d8bee) (w 0x10223c8c62d0f1f 0x116c23e4793866e 0xfe61fc83088f2b 0x19aa305c6bb0c15))) (q (q (w 0x1612354c6a90d56 0x17bc33347978916 0x16c23cdc1130f33 0x1a9a2f1c5e30d72) (w 0x1aec35c479d8d76 0x1e862d886670f3f 0xdd436947a388a2 0x177433d47a58ec6)) (q (w 0x1a9a3d3c4710cf7 0x1ea62d8879f8f3e 0x18523d5c6a70b0d 0x1aec34a479d8f3a) (w 0x1aa42c447ad8d72 0x1ec62f085f88f5f 0x13b431d86a50d1d 0x62c0ea44ed8602)))) (q (q (q (w 0x1ed609b81c08f67 0x16c23dbc231054d 0x178436247b98d86 0x17d22fcc5f90b62) (w 0x1c0a3ddc60d0d32 0x3141ed47bd856a 0x1f060ba81c28f7f 0x223e1c62905ed)) (q (w 0x1abc30847c5846a 0x1f1e15b82f08c23 0xf6a3e4c24f0afd 0x13623e5c331066e) (w 0x8da3e6c1d1009a 0x6a42d447cf848a 0x13c429547d1834a 0x1f560a2847e8fa7))) (q (q (w 0x4aa3ebc4f109a9 0x1adc33447d984ee 0x12942c846698d6a 0x1f76337866c8fb7) (w 0x176c30c47df8c62 0x1ad435b862a8bb7 0x3bc07880088c33 0x188635b86208fc3)) (q (w 0x176431f45f18be2 0x16c23f1c6030602 0x6bc17e46bf8d7e 0x1f623f2c2e10b5a) (w 0xfd41fc47e784fa 0x1fa60a281ce87f3 0x18323f5c7df05e9 0x18bc0e287ed8bba))))) (q (q (q (q (w 0x185635d86148fdf 0x16223f8c79d04b1 0x185431447f38f22 0x18723fbc2590feb) (w 0x17dc12c87f98bbe 0x196e355865a8ff7 0x1ffe1e587fd8be6 0x17ca32cc6bb0cb1)) (q (w 0x1a6436046bb8bb6 0x714306c5b10c1a 0x183e2f0860e9003 0xb84401c1f105f9) (w 0x201e0a28262900b 0x1c8a404c43b0611 0x199a405c71907ca 0x1adc35a480d8cb2))) (q (q (w 0x17de2ef85f6901f 0x177e2ef866d089d 0x1c4c336c2cd0fcd 0x204e31b83009023) (w 0x180a40ac27d0255 0xaa22ecc1230bb2 0xe5c1eb460385a2 0x20660c581ce902f)) (q (w 0xbd240dc5670a99 0x159c2c847ef8fde 0x17242e08742903b 0x20862e08722903f) (w 0x44a411c20505f9 0x145424247ff8ffe 0xad43844825828a 0x1e1c35c4827856e)))) (q (q (q (w 0x1c0235cc5b105ea 0x11ba3c3c72b056a 0x1e3408948298916 0x20ae2e087668f1b) (w 0x14bc2968339095d 0x1cac0738700905b 0x1b0e33786c2905f 0x1dd2418c5f90225)) (q (w 0xa9a419c5c50b82 0x14c241ac2cb0452 0x1a5a41bc3370676 0x6cc26c48398bba) (w 0x5d414d483b834a 0x4a4144483d857e 0x78417b483f824a 0x1a7e355869e9083))) (q (q (w 0xa1a421c0f3023d 0x842422c1250252 0x57c0a6484782ca 0x212630c82f2829b) (w 0x162a425c24d05d5 0x934154484d8d4e 0x1abc2e5484f848a 0x48c00085fb10a3)) (q (w 0x21560b8817710a7 0x1a7242bc5570b11 0x5d40e3469d8d6e 0x17342e5800090b3) (w 0x17362aa853e8b97 0x1e7612c879d0b15 0x111242dc1a30329 0xabc179485d875a)))))) (q (q (q (q (q (w 0x17862f0862290bf 0x1372311c13708e1 0xdf2430c04f00a2 0x218e296852f0672) (w 0x18ba432c4f109ad 0x154c2d345dd8bba 0x17762ee869690cf 0xabc2d5469785ee)) (q (w 0x13c42d348698aa6 0x202621b880890d7 0xe5c213486d883e 0xed42bd486f81ea) (w 0x21ce3fa825690e3 0x219e29d84df10cd 0x16aa43ac4130555 0x1a2243bc4290aa6))) (q (q (w 0x6ac0e846898d32 0x1adc3434699834a 0x12fa43cc6170d0f 0x178414b487b88aa) (w 0x21fe24e852a90fb 0x16b2440c1d70a61 0x1abc3274883876e 0x22162aa87528c9f)) (q (w 0x1b5a443c2d10b55 0x1c46364871103c2 0x109a444c4e10b39 0x1384293488b872a) (w 0x19e63558678911b 0x161a447c2bf0df5 0xa41ee47f18fe2 0xecc1844891804a)))) (q (q (q (w 0xed419e83089127 0x22561af834c867b 0x98a44bc0510699 0x4941454899842a) (w 0x1644127857c8517 0x1cec22a873c9137 0x227e43384b8913b 0x12b2142c2450509)) (q (w 0x53a256c59102d6 0x228e13188a182be 0x18da452c24d05f9 0x18de180800110a2) (w 0x214628a851308b9 0x229e10b821f10a5 0x22a62d182510afd 0x22ae17e81650511))) (q (q (w 0xab2456c23104c5 0xb3415548af8462 0x1f8e3f181229163 0x1642459c1d70a65) (w 0x17243a244a98952 0x1fac22648b58b76 0x22de1ba84508fd7 0x1efa45cc39507ad)) (q (w 0xedc2a547bf87f2 0x22f60b585909177 0x22fe1ee833307ad 0x1c2e38580670d95) (w 0xda61b1836900f9 0x43c460c7990899 0x230e20f80e10852 0x2316213835d0841))))) (q (q (q (q (w 0x1542463c0b1021d 0x17c408848c98462 0x16222f8c2b70532 0x15543cfc5b10f3e) (w 0x23363d0844c9197 0x233e19c83310909 0x107a468c45b0a95 0x44a44bc421112e)) (q (w 0xbca469c2570d76 0x15ea46ac5bd058e 0xbca46bc24b0a8e 0x15023f9c5c30fe6) (w 0x161246cc4bf052a 0x12e246dc4890aa6 0x126c29848dd89c2 0x92c12882a691bf))) (q (q (w 0x238e3cc845091c3 0x1532472c0e7021d 0xdc429148e78462 0xd2c26e448d891a) (w 0x95c3fc865c91d3 0x1aee35d82568ff3 0x1ff408948eb821e 0x238c08747fd8792)) (q (w 0x23b60c788ae91c7 0x1972477c4291199 0x1b0e1e585b10d86 0x2332478c6bd0b61) (w 0x1adc35e48f38866 0x165c35ac5b10d6a 0x18fe31f83008d6f 0x166235ec0bd0d85)))) (q (q (q (w 0x19bc32e48f58d66 0x23de2f086c48cbb 0xf5214ec5b1053a 0x18cc46a48f9863e) (w 0x18d430f48fb8ce2 0x16c412b86c50c3f 0xf5401383d68c6b 0x43a47cc8f9004f)) (q (w 0x1eb42d848fd817a 0x23fe1c983088f5b 0xf22480c48b08d5 0x11fa481c66b0cb6) (w 0x1532251c4a302be 0xc02482c56b0456 0xa418e463b8c76 0x1642483c47d08fe))) (q (q (w 0x159c2d349098936 0xc02486c8091217 0xd1c20f463d8c7a 0x1544125857e921f) (w 0x68427649118a96 0x11c40ab849889db 0x1b042d8415788d6 0x244e28585b48d83)) (q (w 0x109a48ac3b3083d 0x23dc2d8491781ee 0x246605e825691ef 0xef248dc4cd083d) (w 0x10dc2d343bd814e 0x23ee47d844c923b 0xaa247bc8f70531 0x126c295491f859e))))))) (q (q (q (q (q (q (w 0x222e223888a9243 0x22a2388c2ef0e21 0x16fc3cb48a9876e 0x248e2e484508f2f) (w 0x22da408c26d1021 0x17243f548b78b8a 0x1f0e2e187c28fd7 0x22eac5d50001)) (q (w 0x173c00045d78bae 0x17462e880008b9f 0x48a000c5d30001 0x17f409145d38bf6) (w 0x17f62ff81228bf7 0xc02091c6010245 0x1b142d843018c72 0x17a635585e88b63))) (q (q (w 0x19ca2f5c66f0bd5 0x1abc32045ff8d5e 0x181635786048c03 0x173a31cc6b10c8d) (w 0x1ac418045cf8d62 0x190635286508603 0x17ea2e8c6a50ba1 0x1a9431d45fb8d4a)) (q (w 0x191e349864a8c77 0x17f2000c6930001 0x199432a45fd8d26 0x175633285d48c97) (w 0x175a31ec6650c79 0xebc46b45d78c4e 0x19462de87c68c4f 0x53a32ac5e30f55)))) (q (q (q (w 0x84131401d803a 0x19be15a82f28ccb 0x19ce24784910fc5 0x228a349c04f0325) (w 0x64a352c005012e 0xab4355c2a9034a 0x18a2357c0070136 0x1eb429346b18bc6)) (q (w 0x17cc3c7858a8d8b 0x22ee1d688ba8f57 0x235e2a683af0aa1 0x141a492c50d0b69) (w 0x249e2958531035e 0x24a62d581b30a09 0x44c05d80b70bad 0xb1616285d89257))) (q (q (w 0x211a496c2df05f9 0x15fc2a74847835e 0x19de2eb8676925f 0x16b2498c6b105ed) (w 0x1384362493385a2 0x24d61c184208d8b 0x22ba49bc3c901c2 0xf72355c2310d56)) (q (w 0x17dc08749398632 0x9fc095493b8f72 0xbca49fc279127b 0x2cc1e449418d62) (w 0x251601080089287 0x1a0a4a3c5530a75 0x2c43fe46838c7a 0x139c3f147fd87d2))))) (q (q (q (q (w 0x85429e494989d2 0x81416682fc9297 0x1eb63d68522929b 0x169a423c8470a55) (w 0x253e2b989299252 0x1a924a8c5730b4d 0x9442bd46a5813a 0x255610a82a892a7)) (q (w 0x16b24abc02307b9 0xc224a9c5a712a6 0xef24acc4410886 0x175a1dec56d0722) (w 0x1764348495b811a 0x257e270859692bb 0xbf2275c68f09d5 0xce42964961841e))) (q (q (w 0x14443ca49638a5e 0x259622d89108f2b 0x259e2b683910a95 0xe324b4c56f0a99) (w 0x25ae1e383cb0112 0x198631d86610869 0x14f429d808f0715 0x13cc1a384d492db)) (q (w 0x1f4e28587d289e7 0x13b249cc0cb1271 0x122c291852906b2 0x11ac18583da89db) (w 0xd641a884b892df 0x25c6223892486a3 0x25ce17987df0899 0x257a4bac4470b69)))) (q (q (q (w 0x177c3dc495f8aaa 0x25de06388b88bbf 0x11fa4bcc5110b69 0x64a4bdc487066a) (w 0xaaa4bec2ad05b2 0x240c226497f85a2 0x260607982a89207 0x8e24c1c31907b5)) (q (w 0x261615682ab048e 0x261e19b833b0fa5 0xe7204fc0a3013d 0x1ae24c4c4230136) (w 0x274357498b856e 0xb340c382aa8d5f 0x263e2738522931b 0xc0c286849d124d))) (q (q (w 0x8541c1853e924f 0x264e1a684229323 0x225c1ce80070136 0x1e7c43482f2932b) (w 0x10f421c830890d3 0x2666014814a932f 0x227a4cdc4fd0b4d 0x108421183830686)) (q (w 0x11fc4cc847c913f 0x98c122823a9333 0x267e2528308933b 0xfce1fb83f30611) (w 0xc224c1c0cb1305 0x1c321fec3ff07fa 0x226a1b1c3b306c6 0x107a386c305094a)))))) (q (q (q (q (q (w 0xadc17949899312 0x57c130814a9343 0x268e1ed8483004a 0x268a4d2c2e30b59) (w 0xb642d649a7862a 0xb542d549a989f2 0x26411c49ab8aea 0x26be15389ad8556)) (q (w 0x26c635f869f0a75 0x8bc13149b388aa 0x1644244846e936b 0xb4c11482a888df) (w 0x26de070893a85a7 0x13e44dcc2e70b59 0x129c0b2852c9377 0x26fe278850b137b))) (q (q (w 0xa9a424c8490b35 0x26624e0c231030e 0xe6c2a849c38946 0x271e1038532938b) (w 0x43a4e4c1b30b55 0xd7c20f49cb815e 0x10ec48549cd86ce 0x111c4e683f2939f)) (q (w 0x8c415449d1872a 0xfcc4e889ce93a7 0x274616182f2939f 0x16a24eac05900f5) (w 0x13f448549d789fe 0x27661c988090612 0x16a24edc0030199 0xf9c4a149dd89f2)))) (q (q (q (w 0x270e13a89c29287 0xc224a7c94f0611 0x24aa4a8c80912a2 0xaa2495c11101ca) (w 0x189c2d749df84a2 0x278e2aa859a93c3 0x190a354c6a90899 0xb7409543018602)) (q (w 0x7b42ec49e585c2 0x4cc23641e983d2 0x14dc12b41338922 0x279e05e81128a6f) (w 0x15824f4c30b08d5 0x1f9a350c63d0d42 0x27ae16882fd0406 0x1a8612183a70d41))) (q (q (w 0x27b61cc80c907ad 0x165a4f7c5690a95 0x8da350c59d0d42 0x8d415649f1848e) (w 0x27d6309822493e7 0x270e2d9849b1385 0x254a4fbc6a70b09 0x141227ec30709fa)) (q (w 0x148417b4953860e 0x1e3c31484510b16 0x1ee435f85e30fba 0x27e62aa87f28a43) (w 0x16424fdc4ff127d 0x234a1b1c5a706c6 0x178414d49fd815e 0x27fe30f82588537))))) (q (q (q (q (w 0x172500c16d0975 0x25c004436186c2 0x6241554a03804a 0x23ee21988fa940b) (w 0x1c7a503c18b0559 0x1f7445b4a0983de 0x124c24a89489417 0x17762ee888c9293)) (q (w 0x175a446c3f11199 0x174a506c0e901d6 0x48a507c1d903ba 0xab2508c1d903ba) (w 0xaaa509c2ab048e 0xeac2a54a1581e6 0x1c40e943ab876a 0x286622d83aa942f))) (q (q (w 0x16aa50dc1f503a1 0x20344914a1d848e 0x74c42d81d4901b 0x1ffe05887fe90b7) (w 0x101a491c22d054d 0x24b2202c405060a 0x15ac2a644078406 0xb2c095456b845a)) (q (w 0x264153492d859a 0x6ac2974a1f8556 0x288e40484209443 0x8e2512c4df0975) (w 0x280c1ed4a278496 0x7d44164a0387aa 0x183c0e14a29824a 0x28b61ad837c9457)))) (q (q (q (w 0x28be18483b30841 0x8da3fbc7f705ed 0x28c62a8854b0496 0xf741eb8333063d) (w 0x1542519c397063f 0x92c2a84a35872a 0x214a51bc3950a96 0x8dc2a84a398336)) (q (w 0x261251dc395146e 0x23145174a3d8312 0x7bc2ee87c6945f 0x1f1e0d4852c8bbb) (w 0x11f424381630295 0x28fe18a83088297 0x214a520c8a11339 0x14ea521c1390262))) (q (q (w 0xc041884a4588aa 0x291e34e853e8603 0x952524c60f0381 0x92c2d44a4b8442) (w 0xcec19a83da949b 0x840118486949f 0x294e2aa858694a3 0xf741eb8315145d)) (q (w 0x295618a83da945f 0x108a4bec97d0551 0x295e48b839d075a 0x288a52cc3ad0739) (w 0xa5a52dc3090726 0x226252ec2170576 0x211c2984899825a 0x297e22a853c908f)))))))) (q (q (q (q (q (q (q (w 0x136a295c4a50a55 0x169c2d48411053e 0x21d62d288748823 0x298626e85b30845) (w 0x130e26184170b69 0x21d42d582a114c1 0x16d420585aa90eb 0x130c43a84c5053e)) (q (w 0x152c04e87cf0822 0x1372208c5670a9a 0x1b4243ac4d706be 0xdd43684a6180ce) (w 0xf22294c8b50a52 0x61c26d4a63817a 0x100c141812b09f6 0xc241228303068e))) (q (q (w 0x250a201c09d0f9e 0x1d1c37380b30ff2 0x100c1ff87f98e2e 0xeac1c18215072a) (w 0x24f2201c54d0a96 0x1bf24a1c245131a 0x1c0a532c72901ce 0x1132533c72f01ce)) (q (w 0x13d426b4a698866 0x279c3ac4a6b8a16 0x17bc41c85250e3e 0x29b617b86290c5e) (w 0x152a537c0bd11a5 0x1b2429444c38986 0x171c3bb45298e7e 0x14a4388878d0b7a)))) (q (q (q (w 0x14a608985f51072 0x61c26e84c309ad 0x22f4122812b0f9e 0x15342a5809d0806) (w 0x1b262dc85228987 0xaaa3c6c3950a95 0x6d40d884db083a 0x29842944a71830e)) (q (w 0x14a6055801f00fa 0x44c38a80bd0e71 0x16c431987b105e6 0x14a40158061116a) (w 0x2415781ab0e1e 0x10741a589430556 0x91409581870912 0x5360a6809d0f9e))) (q (q (w 0x1cda294ca6f0e3d 0x29ce292894383c6 0x1a6c53ac7b10221 0x14a645a852914e6) (w 0x1d6439c81e314d9 0x1fe2294c8b50a52 0x14a638785290502 0x14a4030807d14c1)) (q (w 0x6bc15580e10e1e 0x53426d84df0366 0xcfc19c878d14e2 0x144c28884ad066a) (w 0x4ac0c38a6b0986 0x16443e782450912 0x8542088403117a 0x15342a5809d0706))))) (q (q (q (q (w 0xcfe43e85b0829b 0x17543044403856e 0x7c409544c382f6 0x6940ca452983ee) (w 0x140c44b469b839e 0x73c02489448ff3 0xaac50f804983a2 0x1224a2c17f10fb)) (q (w 0xedc2bd4a6d81ea 0x29ce2d68a718b52 0x98a53bc17f0255 0x1f2253cc1430186) (w 0x73a53dc54d11ae 0xd942834a7d8a1e 0x1622283c52d0a62 0x97414346a98d52))) (q (q (w 0xc7253fc15f048a 0x116c2434a8192f6 0x2a1622d847e9507 0x73a543c24d054d) (w 0x26a2544c16502be 0x29c616c84f914e2 0x15ea545c2d9135d 0x143c28248839106)) (q (w 0x16ac2d4819306ce 0x143c0c94a8d8fa2 0xedc2d681a90a0a 0x169a546ca8d060e) (w 0x189c20989c99392 0x7540c1885a951f 0x28a62878a289523 0x13e426b4a9389fe)))) (q (q (q (w 0xaaa54ac5130306 0x2a1a54bc17f0d32 0x220c2bc4a87848a 0x220e1ba874c8af3) (w 0x1b7a54cc8510a99 0x12ba54dc70707e2 0x143441b44af949e 0x293e278852c906f)) (q (w 0xd3254ec399063d 0x98a54fc427118a 0x14442424aa18286 0x213c11c82a89547) (w 0x2a9e442874e954b 0x1b623b6c5550ed9 0x1172554c6dd0aaa 0x16a2555c50b0a1a))) (q (q (w 0x115438d4aad8ace 0x2ac61b38504955f 0x2ace2d585a90316 0xa9a55ac24f150e) (w 0x144c3d94ab785aa 0x2ae60c584dc8f67 0x2ac62d48ab10b55 0x62c2834abb849e)) (q (w 0x2ad255eca7d0a1e 0x9c0664ab58596 0x51c0e94abf87ae 0x4fc50b4ac194a2) (w 0x1c403780089587 0x2b1e03881cc958b 0x16b2564c1f9027e 0x6940d48acb9012)))))) (q (q (q (q (q (w 0x2b3e0c18a6a959b 0xdf6182830706f9 0xdfe1bf83030701 0x73a1c0c5c91261) (w 0x2b462d981a9035e 0x2b4e0e9804b0329 0x5940af81251512 0x2b5e245852495ab)) (q (w 0xb6c50a4ad983c6 0x21fe286887e95b7 0x2b7624d850d0a59 0x250256fc43f023d) (w 0x14407c4ae18b92 0x15d416a85a895c7 0x2b9e252880895cb 0x16aa574c36b0bbd))) (q (q (w 0x9342d54aeb9012 0x2022577c57515db 0x103c2da4af186f2 0x2bd61bc830895e7) (w 0x1eb257bc0f30841 0x16aa3d6c5b909c2 0xcec2584af985ca 0x12ea2c7c58f02d6)) (q (w 0xccc3ca4afb82ea 0x111c51747958676 0x2bf621485ac945f 0x2bfe2dd85c10ef9) (w 0x1e9e22a87a70d81 0x1bca19cc3390961 0x1ba2580c3e507ce 0x27411d4b0387e2)))) (q (q (q (w 0x1d7211dc24b0a8e 0x1d1a580cb011606 0x23e2581c6e707ce 0x73a582c3d5066a) (w 0x144c2da4b078096 0x2c2e22383da9613 0x74a3e6c18d0f99 0x58c0e94b07960e)) (q (w 0x129c283416782ce 0x2c3e28a85b4961b 0x1e5a588c4290841 0x82409547a98f52) (w 0x11c1b04b138406 0x1dfe223877e86c3 0x2482279c50b09e5 0x15b448e49218a1a))) (q (q (w 0x278e2db89e2923b 0x293a58ac5b91111 0x32c5504a4f8a16 0xef61fa83bc9543) (w 0x29c21fac5b713a1 0x16fc56c49d18252 0x1f3628987cc94e3 0x177256cc5c905e5)) (q (w 0x4a455a45dd8b8e 0x2c360928b0c956b 0x232a3d4c5bf0f51 0x16f442448cb8b6e) (w 0x19562db86549093 0x346068800501a5 0xef2069c5c50919 0x16fc4af43bd8882))))) (q (q (q (q (w 0x257e0038a3c891b 0x100a4c5c5bd1315 0x16fc27644038b7a 0x28f615a86b889db) (w 0x2c5e2e885e500d9 0x2c6646b857f0a99 0x26724abc01f12ad 0x1407c4b1b8286)) (q (w 0x115423640f98006 0x2c7e0d9812a963b 0x9ac590c2650255 0x51409e882c9647) (w 0x13c0244b258a1e 0x11fc4bd84b0964f 0x1da4245877c8963 0x135402981909653))) (q (q (w 0x21d4284419189ae 0x122c3bc450989ae 0x122c3b74b2b8eca 0xba42d54b2d8ec2) (w 0x5940f88b2085d3 0x2a065408486965f 0x2cc63ad85550ebd 0x332599c3af07ad)) (q (w 0x9741534b358126 0x2ce604982a8966f 0x20d459dc6930551 0x29ea59ec2cb0252) (w 0x13fc2d64b3f8462 0x13fc2bc89d69683 0x2d160d482a69687 0x73202dc05b036d)))) (q (q (q (w 0x8a40954b37966e 0xebe1d7857c968f 0x15f63bb85550ee5 0xd322fec5fd0c49) (w 0x122c2c3434d860e 0x62c289887c8c4b 0x28561678a149693 0x175a5a5c395004d)) (q (w 0x108a071c0e501c6 0x3dc15640e581e6 0x2d3e1a58916969b 0xab45a382d70555) (w 0x2d4e04982ac96a3 0xf725aac1e90c7d 0x4a455d4b57888e 0x189c20985aa9577))) (q (q (w 0xf74199889296b3 0xccc204489387ae 0x29cc4a9857a96b7 0x144c26e49539562) (w 0x254c0d78a7296bb 0x14240d784d696bf 0x2d861a184268a13 0x278a588c3831621)) (q (w 0x1e7235ac5b70d6a 0x95a059c3e90166 0x9cc095479d8442 0x64a5b1c26913c7) (w 0x2d960d48515098a 0x239a5b3c2d50551 0x14c44549df93be 0x16cc5604b69809e))))))) (q (q (q (q (q (q (w 0x2dae0bf8a1e9583 0x98c126815f0255 0x2dbe135812a96db 0x2dc63a481370e2d) (w 0x4dc57d887904a9 0x266243cc22108aa 0xb4415349998a1a 0xd4c1d1868296e7)) (q (w 0x14f4194815b0932 0x11b423884bf0a82 0x11540ba88790382 0x186c344867b0fda) (w 0x88412a86170d3a 0x142c4324617826e 0x1a0e16885a88c37 0x1ba2432c49b1331))) (q (q (w 0x2b7a374c0bd015e 0x163429982fd15e2 0xb8410282810b52 0xb842d689fb127e) (w 0x177a43cc9fb127e 0x170444649998b82 0x17043d1488d8de2 0x1b84058871893f7)) (q (w 0xd0c25e46e18dd2 0x29242d846e989be 0x1c8c09b87668e33 0x2b7e286847e9493) (w 0xe5446288930841 0xcec3bf4af1888e 0xcdc3bf4335866a 0x2f412c43378662)))) (q (q (q (w 0x70401e8a3896eb 0x1a5c5384a39838a 0x8b44b4469783c6 0x2dde0f182f494e3) (w 0x73a5bcc4e115f5 0x1eda5bdc2a704ba 0x4aa5bec2cd030a 0x2e0613d8b7f8506)) (q (w 0x64a5c1c2310a9d 0xbf25c2c851099e 0x4a41454b878406 0x2e260a28ad08517) (w 0xb125c5c42b0c79 0xdb44c742c58586 0x158c0f486a2931f 0x162c2c383eb0486))) (q (q (w 0x10bc339456385e6 0x2e3e01e817c971b 0x2e46217842b0c7d 0x2e3e0e08b8f0389) (w 0x12c25c5c42f1715 0x220b3c47f02ce 0x6340e84b938696 0x121c528831c972b)) (q (w 0x1a2425d431d92f6 0x2e5e07585ca890f 0x2e6615b85bd1281 0x141a275c5fb09d5) (w 0x16c22fdcadd0352 0x7d4095429b8536 0x2e7615b89409737 0x9dc17e82df1029))))) (q (q (q (q (w 0x74a5d0c119173f 0x143c2da4ba380c2 0x2e8413b8528974b 0x2e9e09681cc9743) (w 0x172a5d4c4330bbd 0x127c5274bab8172 0x16b44b18958975b 0xdb45aa4baf89fe)) (q (w 0x28f62e48a3c9763 0x17245d9c2af1281 0x2ede580879e976b 0x15925dcc2910c69) (w 0x75c1c045658746 0x2ef607382989777 0x16425dfc5670b55 0x293c56a4bc18b3e))) (q (q (w 0x189256ac16b0a1e 0x78c4c54bc38b7e 0x11c41948498978b 0x4bc12a4bc788da) (w 0x3a410f829c9793 0x71c086825a9797 0x4d40978852979b 0xa5c07582bd179a)) (q (w 0x183c52e8bcb053a 0xa5e2d885e10c3e 0x2eaa15ec0e9172d 0x5d419f4a5d816a) (w 0x14f42b28540867f 0x104622d84108acb 0x21fa5cbc0890715 0x14f243fc50d119e)))) (q (q (q (w 0x19d409184570ab2 0x2eae04e87ce919f 0x2f2e03580690ba9 0x19d25e7c09d046d) (w 0x1b825e8c4591796 0x142c2974bd38502 0x116c5404bd589e2 0x2f665c58a1097af)) (q (w 0x2f6e0d181af09b1 0x14bc2988501133d 0xdde1bb8af48a03 0x81c09545018a02) (w 0x75c35c499f841a 0x2f7612685a895eb 0x29f256ac1fb15a9 0x93c5ee4a7d964a))) (q (q (w 0x2f7e4b18aca97bb 0x1f0a2b1c56305ed 0x2f8e2e48be18bc6 0x13ba115c22b12d1) (w 0x78c3e1495d92ba 0x2f9e1a984ee97cb 0x127624e83790a61 0xe025f4c1e30d71)) (q (w 0x1a1c25f4beb83c6 0x1a145e34bed91e2 0x27125f8c5d917df 0x155438449c58466) (w 0xabc4b947058e0a 0x25cc4aa825492e7 0x19c430f81d3025a 0xaa24aac737089a)))))) (q (q (q (q (q (w 0x16542c449739766 0x18a45f9c6a705e6 0x25cc10a82550c2a 0x1d4c39b81d3025a) (w 0x3cc3a8871712aa 0x25ce0f786b892ab 0x1ec45fac9e70e2d 0x12243d54bf78ce2)) (q (w 0x220c38b853113ce 0x22d45fb845106d6 0x279a3d5c75100c2 0x1cda5fbc6290bde) (w 0x1c5c5308bf71082 0x256c5314bf9916a 0x18fc031806511fa 0x11441d4842f06e6))) (q (q (w 0x1e3c3ee8589089a 0x18c45fb85ef0cb2 0x19617b86290c5a 0x1cda3cdc79b08a1) (w 0x1d4c0eb871700ca 0x68c5a840658ea2 0xc2c24242118422 0xbcc2ca844c890b)) (q (w 0x18a433385958b12 0x256e2f985ef0f1e 0x1f7431486a70b29 0x89a2cac61d0c2a) (w 0x184c4fc87f30abe 0x22c1548001055e 0x38401d8013042a 0x279c47e8b7504ae)))) (q (q (q (w 0x1b2c4ad8595017a 0x1b3c36e88b5051a 0x1eac4aa422787ca 0x22d40328bf90e1e) (w 0x16561f2875080cb 0x1b6a032c12100ca 0x73a032c065044e 0xb5c5b6422794ee)) (q (w 0x3cc113825d0552 0x4ac0fa8772844f 0x1f8415646cf915a 0x1b3c12e81430392) (w 0x1f742c488b70aaa 0xbdc31686310f1e 0x1d320e4c22703ae 0x1144244836b108e))) (q (q (w 0x1e3c3ee858b116e 0x78417b862d0c62 0x48445a81c90e1e 0x5fc16b8b7a8393) (w 0x282c31842278256 0x75c0fa82f70eee 0x8442984227844e 0x384244877706d6)) (q (w 0x4442c588b708a2 0x18c42f7878f0fba 0x19c17b86290c5a 0x4ac113870f03c2) (w 0x48445a83e50392 0x8460798b508393 0x69c084422782fe 0x4ac07982d716a2))))) (q (q (q (q (w 0x165422646cf8242 0x9c406e86ce8f57 0xbca032c06504ce 0x18a447e844d01fa) (w 0x187430a85f70fba 0xab40d282ec8d9f 0xf9447942ed8552 0x211e3a287430df6)) (q (w 0x1eee08987bb038d 0x2e0a4aac5d51421 0x6a4155495b8706 0x282e07b800893f3) (w 0xf9445a88fb0df9 0xbb2423c8b5108e 0x211c3a948fb909e 0x1ac635888d4908f))) (q (q (w 0x211c3a1877d0e0e 0x19645a8065022e 0x4b40df81d30e1d 0x2f3446ac1d700c2) (w 0x183c05e893b1062 0x20c25b6c5b10c3e 0x29844184bf7817a 0x78451585b097f7)) (q (w 0x5fc387870b1457 0x7ae0f582f697fb 0x1aee05e86bb11f9 0x4aa5ffc2d70255) (w 0x2ffc1558109034e 0x9ec14180dd01e6 0x17f416440dd80ca 0x17f616386fc8593)))) (q (q (q (w 0x2b825ffc0bd1275 0x300e37b8c01858e 0x37407088b517fe 0x3845ff8724980b) (w 0x1c3a5ffc8b5180a 0xaac54b816d16da 0xbcc17b82af0256 0x95c03086150c52)) (q (w 0x2db610a80bd14de 0x2db4358c6b10ded 0x22d413d828305da 0x3765ff80dd00ca) (w 0x2ffe0d981ab15b9 0x19413a80dd0ea5 0x2f438b40658e6e 0x2662602c83101bb))) (q (q (w 0xf9436d4c078866 0x1bf421987529813 0x1e843d5c7ab1817 0x30361408aff0232) (w 0x192441c8830da1 0x19c5154065981a 0x23544f34a2b8e1e 0x40407f82a8981f)) (q (w 0x6a429787109823 0xdac0eb812b02fe 0x1f74314844f05ee 0x2f412b861d0c2a) (w 0x2ff40954711842a 0xaac0b687110d96 0x48439b810101fe 0x9ec03288b50852))))))))) (q (q (q (q (q (q (q (q (w 0x2db439b47118506 0x2db4358871496db 0x1c4408b840f0ea6 0xa0c13d8065116a) (w 0x304420782ec8d63 0x1ac6032827b0d62 0x1c3c22680671811 0x18430e81d30fba)) (q (w 0x1c4605e8a6f04ae 0x18cc55e8a0905ed 0x11345fc86710e1e 0x1c4438a86cb1016) (w 0x22d421483bf022e 0x29fc10a884500ca 0x914143816b02ca 0x211c3a847118d62))) (q (q (w 0x1ac63588711108b 0x1c46608840f11f5 0x9d4358c0650d62 0x4ac1138a2a91f7) (w 0x89e0b682290db6 0x7242268aa90f5d 0x22d4214822707ca 0x40415581170452)) (q (w 0x9c406d806501fe 0x36e35888fb0462 0x36c3a183e51199 0x23ec03288b50852) (w 0x19438888fb108a 0x18a44204065981a 0x7cc0e840db8bc6 0x42427b805c8203)))) (q (q (q (w 0x6a400380a30326 0x1765df85ad0472 0x20c20e4c1371001 0x89e2d9893111aa) (w 0x18cc3d88c0f05ed 0x99c09544f78b66 0xb645a246b184e2 0x26ac02e82a88e23)) (q (w 0x2b6c21f82db01e6 0x103c155405d8242 0x2e0416c81a91392 0x6a44d647af8ace) (w 0x64c50f48018252 0x2ac42ba8239000e 0x27421248459002 0x1694282823906be))) (q (q (w 0x211416c82d50542 0x169427f8b808b4b 0x16962d980650f5e 0x1942d284f91701) (w 0xb645c045a58b66 0x2ba403e47af955a 0x20240d181a7006e 0xb642d682ab0852)) (q (w 0x1c07a80751702 0x2b943d78239000a 0x16cc032805d0b4a 0x1ebe59d82a68b4b) (w 0x16cc03287111701 0x103c15448458b4a 0x83429648b58b5a 0x1d3409585b3094e))))) (q (q (q (q (w 0x22d415782d917d2 0x1742d2884515ca 0x1cdc2d980650e1e 0x169616c880080bb) (w 0x2f7a422c2d913f1 0xb6442282ab0346 0xb645a048fb8b66 0x23ee47d840f1357)) (q (w 0xa0c47d827b0255 0x1742e485c50e7e 0x64a02ec5b300ca 0x211421280530996) (w 0x16ac15485ad0c4e 0x2b6c21f82db01e6 0x1b3c113825891f7 0x1d4437e80bd07ca))) (q (q (w 0xf943cf42278e2e 0x1e7c43b88cc8d9f 0x1cdc47d822690ef 0x16cc032805d103e) (w 0x14c265889480bb 0x132e13a805c844f 0x4ac118884514e5 0x1a5c3a448458552)) (q (w 0x1a5e39b87510e9a 0x1a5a44ac3e510ed 0x1edc12e84610962 0x26a426f81a90e22) (w 0x4ac20785ad1356 0x1a5e40f85b3108a 0x1a5c422c2d90255 0x174265827104ce)))) (q (q (q (w 0x1762d980650e1e 0x174265c4470e8d 0x26b62e5868c80bb 0x18fa4fcc5b317bd) (w 0x2fda216c431085a 0x1724218c71714c2 0x24ea504c70f0e8e 0x28ae38b80bd14ca)) (q (w 0x1d1c50485c9022e 0x1d4a504c73700ba 0xb9c5a04abd856e 0x2d0613a8a089677) (w 0xa6a4b5c32512d5 0x2af435c4b4582ea 0x154c367875096db 0x10fc35c82af0b56))) (q (q (w 0xabc43b46cf96da 0x2e6436e8b6d9282 0x1b3c0f086db07ca 0x2d0439487470242) (w 0x1c1a090c05d0e1e 0xabc41382b5112a 0x1ca409081171282 0x1765a0805d0e8e)) (q (w 0x282402e8275103d 0x258c516405d8e6e 0x16cc27884d917aa 0x176223805c8243) (w 0x4aa367c5c901b5 0x200409547118e22 0x8b43d7481f8e22 0x282630f8b74912b)))))) (q (q (q (q (q (w 0x16c427b85c90b62 0x1d1c38b84f78b92 0x2f5602c81069683 0x2f7e0958b4716cd) (w 0x41a5fbc36b0101 0xf940d281a711de 0x9c43a88b510256 0xb4c3a385c904ea)) (q (w 0xb6434b42d381e6 0x9d41338751108e 0x2234bc2710d62 0x211e07b86b181ea) (w 0x2d043a382d30d2d 0x2e42169c70f00ba 0xb544224697858a 0x2d06125812a908b))) (q (q (w 0x1d4a0dbc2af036d 0x2d462e48729173a 0xb9c5ea4bf985a6 0x10c405e89b71702) (w 0x1745fc8717087e 0x1763a385c90e1e 0xb9c22185030b59 0x29417281048863)) (q (w 0x17613a805c85cb 0xb4c3a385c91455 0x2db202ec27500ba 0x9c409544438b92) (w 0xadc43b87529457 0xf9457085c9055e 0x1d1c02e87290ea2 0x15e202ec44705a6)))) (q (q (q (w 0x171c5f442d3849e 0x23de11088f697ab 0x29ca18ec5b30639 0x20041534a4d949a) (w 0x16cc29685070352 0x2fa61f2858a9003 0x1d325fcc22d0551 0x725fec74b09c2)) (q (w 0x6940c8401d82c2 0x15320b0c5b309ae 0x15325d5c54b1756 0x16a25e7c54b179e) (w 0x6cc26b42d385a6 0x17602e87369813 0x3036153821504b5 0x18da607c3830849))) (q (q (w 0x10342d64385870a 0x304e0d1812a9823 0x132a60ac1371639 0x4dc12c8c17817a) (w 0x1e7260dc7171833 0x306c395871b182e 0x305e35f85db0e9e 0x207e168881f14e5)) (q (w 0x1dbc3bc86170e65 0x306e1708b428c2f 0x171441585c10c2d 0x9dc40f8c171042) (w 0x1c3c02e828104fa 0x1afc2ed8c188c2f 0x200438f481f8e1e 0x161c0d184890916))))) (q (q (q (q (w 0x1c944088555135e 0x185c40f87230fce 0xa0460b828d04ee 0x1c3c2f186a700ba) (w 0xf9422387549003 0x20043b387691196 0x200602e82810c2e 0x96422380bd0eb5)) (q (w 0x1d9409b86bf0bb6 0x1c8638788010e42 0x1c84400c28115fd 0x1e7230bc05d0c2e) (w 0x1ca438b8747017a 0x1c8635f85db088e 0x9dc3f38b4316bd 0x204616882fd0502))) (q (q (w 0xaa452685a50fcd 0x38408845a585a2 0x16c43d882810b4a 0x174408811d14c2) (w 0x26ba2d2c7210e1e 0xbf413e82771826 0x207e16781191023 0xb2c166893d0ea1)) (q (w 0x194466881107ca 0x1d4c37e87470866 0x17440f85b3088e 0x16963a787210b4a) (w 0x1743a688790ea1 0x1c862d285c10b8a 0x171457f89c30eed 0x185c23087210b76)))) (q (q (q (w 0x2fd43a345a58b4a 0x29842d887b1088e 0x1dba390c11d0c2f 0x20463b0876b0c4a) (w 0x1d4240fc2050255 0x208c09548218b82 0x208e13e827713ca 0x20ae387805d0e42)) (q (w 0xb8416e881500b9 0x220c2ef49c380ba 0x4ac3f282030852 0x270c17e827d04ee) (w 0x174387882b0e42 0x4a416e8ab09057 0x170414087509387 0x207a415c05d1056))) (q (q (w 0x81444a8a4d8416 0x1c4638888b4912b 0x91c128c2510a99 0x305e30b870e916b) (w 0x1df438380e71079 0x18843a58be90e66 0x1d1c2f188f10d4e 0x6cc2968489088e)) (q (w 0x4ac10282fd05be 0x16cc140827d04ee 0x1886415870f00ba 0x20f63a988f30df9) (w 0x18825f4c28100b9 0x2004387805d0e42 0x1dda310c82b00ba 0x42a390c5c50b76))))))) (q (q (q (q (q (q (w 0x41a085c103081e 0x8dc49784190816 0x6b408580a70146 0x2e7c13e812b05f2) (w 0xa6a053c05d04ee 0x1d2c394817514ca 0xbf415787210e1e 0x42c10187d88217)) (q (w 0x1740538c1704fa 0x18843908be90b4a 0x220c3d140a79056 0x29843908c048217) (w 0x29c08e84470e8e 0x20ac387805d0c42 0x22941658894814f 0x106602e894d102a))) (q (q (w 0x16cc310c0650995 0x29c41585a50832 0x169633682fc8833 0x16c2336c7e700b9) (w 0xaac070872114ea 0xb3410181a314c2 0x1c3c02e85a50cda 0x18844158419014e)) (q (w 0x9b42d9882b014e 0x258c56640a780ba 0x47417d812b0242 0x9f42d984f11046) (w 0xb7c095412184ee 0x299447b874e8833 0x20b422d87290e2e 0x212c27a81a514d6)))) (q (q (q (w 0x16cc13e8281173e 0x47410782fd055e 0xa0457f8616841f 0x1c3c1408aff041e) (w 0x48602e80a70242 0x1ec1ad803706f5 0xc14497407f80fe 0x2a8c1bd845f082e)) (q (w 0x8dc040833906b6 0x14010801b0046 0x58403f804d00ea 0x4ac0d981b11076) (w 0x16cc08e82fd13ca 0x48413b827d014e 0x1bf200dc05d0502 0x220c3a88753180e))) (q (q (w 0x6c419861680eb 0x17414081210e1e 0x103420d81068037 0x2f6c0d682f905f6) (w 0x48413b8b130426 0x16cc00d805d04fa 0x10343f2407f814e 0x84c5ed807f00ea)) (q (w 0x48400d82fb1626 0x16cc140827d04ee 0x1d1a00dc05d014e 0x26a45ed82fd00ca) (w 0x2634223840f0836 0x29c2d9892d0fb2 0x17413e801b00ba 0x19630681c68037))))) (q (q (q (q (w 0x6e02e826d0035 0x176094856f1561 0x27e203ac2cd170d 0x21dc3a8407f89fe) (w 0x27940dc801b1602 0x1d42040c26f04d6 0x48637380a787e2 0x2e1a040c4470101)) (q (w 0xfc439941618236 0x83e090844c835b 0x1df2040c0810e6d 0x1b8a109c6f507e2) (w 0x5845fd41ad835a 0x132c373812b0162 0x58613281b90036 0x231a13bc4471601))) (q (q (w 0x1c1a17cc6e714ca 0x302c22643398866 0x9dc0b0883c86f7 0x9ac13781b90036) (w 0x1bd41f3875e82c3 0xce619c877c8b4b 0x6e400d827706f5 0x99413784190f42)) (q (w 0x1d4a0b0c26b02c2 0x2ff42ce437b97fa 0x58439b44198ea6 0x196c49b40818102) (w 0x58605886bf1276 0x1e6a306c11b12c1 0x1aaa30bca611106 0x24c4f988c9099e)))) (q (q (q (w 0x188606780070d4a 0xf9c466842902c1 0x19b6177808102c3 0x642352c1291835) (w 0x27020c8c50b09e2 0x1e6410746ab859a 0x107c0708429021e 0xeac488420f884e)) (q (w 0x1f241db841e8f33 0x1e6e53d854f099a 0x10244cb891b0755 0xf5c18f80f9062e) (w 0x1e6c12f8af107ba 0xeae1ca85b512f2 0x1f2418383b7112d 0xeae13783aa876f))) (q (q (w 0xc5402889150811 0x2bc41ee83d70012 0x1174119825f1272 0xeac1db854b0a9e) (w 0x2041378747072a 0xeae33680d505de 0x1e6e0d688e51535 0x1e8616f80570211)) (q (w 0x1022203c11b080d 0x1aac5914801860e 0x240658746902b 0xb345be82a90126) (w 0x8c440a8b3d0256 0x2cfc23c845c9047 0x16d441188ad04de 0x32c0044815902a)))))) (q (q (q (q (q (w 0x9ac40a48238192 0xbbc04081b90756 0xd2446143ab8cda 0x232c3b94815918a) (w 0x274517482b8eee 0x98c04c899d04c6 0x10cc594483b933a 0x1e3c3cf858b0e0a)) (q (w 0x5d43b847058d7e 0x1c14415484b8e6a 0x18fa382c44d0672 0xfb61b6837107da) (w 0x1d4431fcaa70f3d 0x101c605487784de 0xeae1d58876880f 0x120a43bc2291679))) (q (q (w 0x20ac3ba458f8b1e 0x1b5c5548796912b 0x29a36bc6db0f4a 0xeae1d580a784de) (w 0x2aac3a3825f1469 0x230e17780810b6a 0x81429987cb1595 0x4ac25787cb89fe)) (q (w 0x231e43c89e50eba 0x4ac5db855313ad 0x1f2a48ac87913ca 0x2aac115812b05c2) (w 0x16d42868879095e 0x143446188c7122a 0x2042da8aab0456 0x2132257c26b05de)))) (q (q (q (w 0x1a9409547cb8bc6 0x12bc132826b10f2 0x12be06a866d0756 0x296c19e833700f9) (w 0x80c02a8051009a 0x83c40a83d50a9e 0xe5423b88230256 0x185c05585b5146a)) (q (w 0x204055825f0e8e 0x9ac137826505de 0x11dc4b3840880ab 0xe541eb83dd0666) (w 0x35413780550e8e 0x2042da84af0cda 0x83a02ac3ab05de 0x1d1c1ca8a35099a))) (q (q (w 0x2ac06a81b90a2e 0x12bc336826f04be 0x15417780810b6a 0x185e17089dc8407) (w 0x20561eb8b5b07b9 0xccc07c88091375 0xf5c1ee8af10256 0x16d428b8395063e)) (q (w 0x80c0dc82ef0102 0x1d1c1d5826b04ca 0x15633684af00aa 0x482101c48b0f95) (w 0x15606a805504de 0xf3c4d184890f95 0x163a199c1b907a6 0x14451143cf87a2))))) (q (q (q (q (w 0xf3c1ea83150012 0x14442308333041e 0x1d1c06a85b50ea2 0x32413782610156) (w 0xbbc04087470196 0x15425783ab0cda 0xbbc04085b4841f 0xb8447785aa84c3)) (q (w 0xcce1c7857b0256 0xccc1ee847b1075 0x9ac13082ef0102 0x19b43a3826504de) (w 0x29c10783ab00aa 0x83e28b85b4814f 0xb8427c85790c2d 0x9ac095820f04c3))) (q (q (w 0xbbc040826504de 0x15425783ab0372 0x2ccc2bd4055814e 0x1abc40a40a790e2) (w 0x22b43a381490012 0x19c43d8810f0156 0x24cc5568429089a 0x6e44bc8b65151a)) (q (w 0x38417780810b6a 0x1edc11882a9009e 0x8ac5b7420f85a2 0x1edc28b86ab099e) (w 0x260c004433385a2 0x2ab41ef8b0113da 0x6e41998b65041e 0xbbc04085b501aa)))) (q (q (q (w 0x1edc11882a9009e 0x154257866d05a2 0x224c2d540d58756 0x97c5ac8747014e) (w 0x140c0d482a712fe 0xb44137895314e6 0xbbc040897910ee 0x274459140a78372)) (q (w 0x2040dc85b50a2e 0x19b4053826f05de 0x3541d58055095e 0x82c24f850680ab) (w 0xa40a74081824a 0x29e270876c8053 0x15602a826d0dcd 0x227a06ac2bf1689))) (q (q (w 0x138435b414f88aa 0xe0c2148af68417 0xafe219848c841f 0xcce36f83e70dfd) (w 0xeae1ca83b70f19 0x1f521dbc4471695 0x93455d43cf8a2a 0xf9e286849c87a7)) (q (w 0x98223dc8790d49 0x25459c42618252 0x127e11489de893b 0x2b5a257c5b9131d) (w 0x4a45a145798b7e 0x19b62dd88cc8b1f 0x1402352c5b90d89 0xb9c5d74501840e)))))))) (q (q (q (q (q (q (q (w 0x1b1641a812a8d57 0x1d343a48aa70f2d 0x1b5e1ba86d68dbf 0xe741d683071325) (w 0x6a409546ff953e 0x1f560d181928edb 0x247a411c26d1601 0x14e425f483581e6)) (q (w 0x107c1198ae29077 0x2392426c5510842 0x232c59448718162 0x25c54f48778f96) (w 0x4f428988189187 0x23be1178008918f 0x1e8c41586a70dad 0x1c12415cb010bc6))) (q (q (w 0x20ac08d85e30cce 0x47a382c26d1602 0x3dc079800900e2 0x5fc5b58b370556) (w 0xce408d86d69057 0x178c46687a30d4e 0x9b458087050eea 0x51428a84b08daf)) (q (w 0x1c3c13584610dae 0x62c36244b180aa 0x1c3c58484b08d8b 0x44fa44b180aa) (w 0x1f2c43b8b2a8daf 0x1bbc43887028e0b 0x21de5d2870e90e3 0x12c6258891580aa)))) (q (q (q (w 0x229417e82cd16dd 0x154258870f165e 0x1dbc19c88889237 0x225435987050efa) (w 0x144c26b48898bc6 0x6cc157845f1112 0x73a444cb01034a 0x69444481450a2a)) (q (w 0x229417e82eb04da 0xb7c5b742eb965e 0xbac59788a505fa 0x12c402a870f1236) (w 0x1c16382889485d7 0x1c3c0ff88a50255 0x69453e488984d6 0x81417e870f0366))) (q (q (w 0x15425882eb1112 0x12c64288b3e85d7 0x1c02444c5b50e1e 0x1e8c47987a50236) (w 0x2c043e5848b1652 0x65c5c688cc8f4b 0x1d8c095855f0aba 0x1f2c3cf87a50eee)) (q (w 0x46c36d455d9602 0x1dd446688b70672 0x2c042f186670aba 0x1d64438872e8673) (w 0x9b413583388abb 0x23cc37c433984ca 0x58437747a58e6a 0xf943af41618eb2))))) (q (q (q (q (w 0x1c3c58783388ebf 0x65c091433980aa 0x124c4668b8b0256 0x2edc2c5855f092a) (w 0x178c353826504d6 0x1da2249c7511602 0x124c3be855f8406 0x200a0b0c1611602)) (q (w 0x2c1c34d42df85be 0x2cbc0a2851505fa 0x124c13681608927 0x22243878b090672) (w 0x58648a82eb00aa 0xbae23680190601 0x1b9a19cc0550e1d 0x1bc2249c70507e2))) (q (q (w 0x161c382855507e2 0x122c10985e30d4e 0x1e143c4870504da 0x1a6e3a8826d0e0a) (w 0x1b1e1f883750d8d 0x1a6c22e83ab02c1 0x584584833882c3 0xeae1ca841e82c3)) (q (w 0x58434dcb0f0671 0x213445d891082c3 0x24540b04705872a 0x9ac415812a82c3) (w 0xb4417d826504da 0x231a17dc33902c2 0x98613086c503ee 0xbec17e826516bd)))) (q (q (q (w 0x58419c826105a2 0x9ac5498b2084c3 0x25a40bf8b6e85f7 0x2c2411887b708ba) (w 0xb4419c82fb04c2 0x2b4c0e7426182c2 0x10b403185d685f7 0x80c45b86d280c7)) (q (w 0x1b1658087b90fba 0x1d62401c8b70db5 0x200a3acc77507ca 0x17dc17c811b0d8a) (w 0x42a362c7b90fba 0x1d52362c6c5023a 0x1b16362875d0406 0x17dc08d811d0ab9))) (q (q (w 0x1b143d187b91106 0x2dba2aec2611046 0x99419c86c5900a 0x1f8a2aec1610aba) (w 0x125459585590aae 0x4ac0cb87cb0f3e 0x23343d1835506e2 0x1d763a8826b04ca)) (q (w 0x1e7c42b85590ce5 0xd5459081970f96 0x178c46687a30d4e 0x1d743ba87630ee6) (w 0x80c3a4467384d6 0x46c1ca884c8ebb 0x23343d184291106 0x2c2422e82610ce6)))))) (q (q (q (q (q (w 0x1b12339c3390aba 0xce433986c584ca 0x9b4371467382c2 0x1154055896e8dc7) (w 0x2a6c37886ed11ca 0x4b4414480387be 0xd4418048058616 0x11b436380191332)) (q (w 0x200c22a811b08d6 0x122c13686f10dda 0xfbc1f583f1077e 0x23c434387b90bee) (w 0x1e12180c6bf0cf2 0xfc4371830104da 0xce42ae8b090ce6 0x10fc44f430184c2))) (q (q (w 0x226423843bf81c2 0xf6c1c1830b0a82 0xefc3cd46c787ae 0x1b1c05580c71276) (w 0x17dc343869d0cf2 0x11543dc88f10d7e 0xc043b387790ede 0xce42ae8b0904c2)) (q (w 0x98633983df02c2 0xe5451a825f07ad 0x1574584845d04c2 0x97e33983df0672) (w 0x1b12130c26d0f11 0xce4339826104be 0x2e1a0b0c91502c2 0x1a6c0b0425f85c2)))) (q (q (q (w 0x98622a86c682c3 0x294a037c06f1729 0xed440a43018916 0x27b411980c90a9e) (w 0x32440b43bf8732 0x19ce0648a328abb 0x2c6234dc9430381 0x8c4476845d093e)) (q (w 0x1b1645088ac893f 0x124c2da84b10c42 0x1b8e15b8ad88c43 0x1cdc39487798ea6) (w 0x200e2f187898c52 0x228a310c1610c42 0x127a411c22f0192 0xefc415c00901ee))) (q (q (w 0x200a1dfc6210926 0x26d21dfc3bf02c2 0x1a9c36f44939142 0x2fc24946218bc6) (w 0xb1450886b88927 0x1b7e4668b911716 0x31c1eb89911145 0x1d0439c85551007)) (q (w 0xf7c5f2884d8e8a 0x1a742f1870f07ca 0xf7c426485791e2 0x58442b484d87ca) (w 0x1dcc401875890af 0x23c434e88570afa 0x200e31083df077e 0x1cec3a283010e81))))) (q (q (q (q (w 0x1d945aa85788603 0x160c2aa80a7095e 0x1952053c3ef07d6 0x2e4424644af9656) (w 0x12bc17b881103d2 0x18a41f783f5014e 0x178c35986a70d2a 0x7a60638260814f)) (q (w 0x1da43bd875f0ee2 0x5845848301014e 0x1a742f186a707be 0x29e35f867911e2) (w 0xf5c3b583831365 0x1dcc3ac8b09018e 0x200c05387630afa 0x29e1df862107be))) (q (q (w 0x16d425884931055 0x1cc2130c3bf014e 0xc062aa82f3056e 0x1236131809d1339) (w 0x1ca2249c2030e75 0x984249855f173a 0x2e74397449382c2 0x584249873f0eee)) (q (w 0x25dc3a3426184c2 0x29c13083df07ca 0x168c21140a7877e 0xab422e805311ce) (w 0x2f7a130c8ed0552 0x2d321dfc2ab05b2 0x8c413044938312 0xefc0c28bde84c3)))) (q (q (q (w 0x23bc15443bf84e2 0xe0c2148902895f 0x2f82258c4270846 0x1c3c0b0873703c6) (w 0xf941eb87468abf 0x157c3a6457d87be 0xabc4a087368abf 0x18860b081890556)) (q (w 0x195605580c70f35 0x4b44ce85350ac5 0x23622b1c48b1052 0xe5437686f108aa) (w 0x10841a1834b0706 0x6b421f893b0846 0x17dc05580c70caa 0x23c434e86870f72))) (q (q (w 0xf6c18585628de3 0x18a400385930de2 0x1afc33c85e30d4e 0xf943a383f107be) (w 0x58439b875d0e92 0x63447446218c42 0x1884053418d8a26 0x19e42b1455f8abe)) (q (w 0x178c35f86290d4e 0x1886055893a8ac7 0x18841ed830b0ac5 0x80c1ef83e50e8e) (w 0x3c43c38ae08ac7 0x1c07087370ac6 0x29c2c980f702c2 0x217c25740a78abe))))))) (q (q (q (q (q (q (w 0x5842f186290e6e 0xf6c402848c8abf 0x2406489ed0afa 0x80c1ef83e50e8e) (w 0x1d24064c6bf0cf2 0xab2246c0a70abe 0x1ac22afc18b045e 0x25022b1c48d014e)) (q (w 0x123400480ef0f0e 0x58405380c90e76 0x10fc21040a78ac6 0x29e053874c8193) (w 0x1d42246c2b515c1 0x144c03740a7814e 0x158e0b68a2480df 0x1d0439e81e90dc9))) (q (q (w 0x4f45cd41e98e76 0x20c403081d503a2 0x1b9209ec50f0156 0x1f23acc3f1109a) (w 0x208c0044035806a 0x157e2af80088ebb 0xdac43588db0fa5 0x23344fd878f0852)) (q (w 0x6942c747658d7e 0x28a23b9c1910c36 0xfbc5ec44f589ea 0x232c4c583f50d6a) (w 0x1e1e2f18629056e 0x284436f864b12d5 0x262c21583f503ba 0x18a41f287a3119a)))) (q (q (q (w 0x1b7e3dc865d0bc6 0x1e6e2f1862910d1 0x6423e9c9130e79 0x295a401c61b034a) (w 0x12ba402c053000e 0x83c37d4811940a 0x83e47988cd1362 0x1d0439d873d08aa)) (q (w 0x11941e3482382c2 0x197457b85850706 0x83c37d84290d4e 0x23cc46685e30f72) (w 0x25d43a085550e72 0x1cec05388230a16 0x83e0b087410aaa 0x244c39d89b30e79))) (q (q (w 0x1b9406383d70706 0xf7c1f283f10e72 0x1d043a28555041e 0xaaa107c0a702c2) (w 0x742411c0531766 0x2014155482b95ea 0x20165d984af895e 0x208c211484d841e)) (q (w 0x83c3ae88cd0852 0x1344154823909a 0x108c1cb80090312 0xabc46684290842) (w 0x29c411850f1022 0x1ae21cbc84d041e 0xfd4157859b17b2 0xf943af84af1662))))) (q (q (q (q (w 0x178c359862907de 0xd61068034895f 0x83609586d9111a 0x4ac55480350425) (w 0x36c106853f0b9a 0xe0c21485df06d6 0x85411484270846 0x61402980450096)) (q (w 0x1a7c05382ab0552 0x217c10783970d7e 0x178c31484af0eba 0xd61cb820f0e1e) (w 0x115421489351361 0x1d6c59887570d6a 0x1d3a022c75f0eaa 0x13421184290d6a))) (q (q (w 0x12e28781891056 0x115433c869f0d8d 0x8a435f813d030b 0xab43b4877b0ee2) (w 0x157400481890096 0xd440882af008a 0xf941ef820f014e 0xd2c5ae4045872e)) (q (w 0x11401a855f0316 0x53c39e403588be 0x1d94214869f0d0e 0x1d0446686bf11e2) (w 0xd4022cb6d0e76 0x1afa025c161014e 0x1b943e980c7030a 0xf7c39d87410e72)))) (q (q (q (w 0x115413886ec827b 0x163c10a8b470a82 0x178c314885f0552 0x22320a7c6bf0d3e) (w 0x1e120c2c429077e 0xe0c0c2814f077e 0x244c1f884270846 0x14c42f82aa829f)) (q (w 0x1d742f18629029e 0xf941f8813d100a 0x29c01a81610096 0x232a01ac0a7174a) (w 0x1a7c3a087450eb2 0xfd45ec404b8d7e 0x4f639587690ca2 0x1cac3988a450e59))) (q (q (w 0x53e180859b056e 0x26c41ed858313d1 0x1dc437a8455018e 0x10a40a787690ef6) (w 0xf7c21384230706 0x19e42f186b30c52 0x1cb20c2c6bf0d3e 0x83629d84550f0e)) (q (w 0x4f2107cb9d0e61 0xc040a7820f041a 0x178c359862907de 0x1dc209ec6bf0d3e) (w 0x1da43bd884b10f6 0x1ad415b81ac829f 0x10842be8429018e 0x53c107813d0706)))))) (q (q (q (q (q (w 0x23c434381850686 0x53e1f2874707e2 0x1d1c2ae8b93084d 0x165a0c2c3df07ca) (w 0x1d4c35986290602 0x135421184df0852 0x241a585e30a16 0xf943a3855d029e)) (q (w 0x1c3c22f863f07be 0x58405380350096 0x1ca2025c0a7174a 0x14c0e881d71316) (w 0x2872029c50f009a 0x114025414f8496 0x1e12022c161014e 0x2452080c70de2))) (q (q (w 0x1952106c3df0aba 0x1d1c210857d087e 0x8343a3420f87ca 0xd402283e507e2) (w 0xd60538ba50096 0x22022c0e70cc1 0x1b7c394404b893e 0x1c3c3a387530e6e)) (q (w 0x1d4c0298736841b 0x584053804b0012 0xe6c1ca804b041a 0x14d40b084210846) (w 0x22a45c14053806a 0x8c402582a90736 0x117421c89108097 0xe541eb81850caa)))) (q (q (q (w 0xf7c1f285f70e8e 0xd402588cd0f72 0x25f2025c0530852 0x14e118891304c2) (w 0x6160b0879b0e6d 0x10841ca874707ca 0x83a106c0350096 0x17dc1f28747072a)) (q (w 0x83421487b9119a 0xd402580a700a6 0x1bea01ac0a7174a 0x20f2025c7450866) (w 0x209c179405381e2 0x1e9446686290096 0x83600480ef0bc6 0x1bea107c84700a6))) (q (q (w 0x1c9c3a2873d01aa 0x212c413829a81ab 0x35606a813d0e6a 0x7a402481d705ed) (w 0xe0c06a870f0a1e 0x18a433c869f0afa 0x3842f186bf0c42 0xf943a383f107be)) (q (w 0x15740788161009e 0x241ef83e50e8e 0xf7c1f287470aba 0x29c0b08847041e) (w 0x2184358404f806a 0x13c285845f006a 0x218410640d5814e 0x1574004413d88be))))) (q (q (q (q (w 0x4f41ef83e50e8e 0x13c28580d510c2 0x117c01a80a702c2 0x3564238034809f) (w 0x61209ec50f1145 0x13e02788cd0852 0x15745d286211481 0x13c1ef83e50e8e)) (q (w 0x354053803501c2 0x3565058034809f 0x14e1f280530011 0x4f43138a8f05d1) (w 0x107c1c183c90156 0x10a4004805101e2 0xf9435f88cd0cb6 0x29c01a80530456))) (q (q (w 0x16d422e804f02c2 0x1542029c0d50e8e 0x1b9204dc0990136 0xfc40d68a9b147a) (w 0x14cc06381d7119a 0x167c4498335066e 0x1c14214843b1012 0x2402880f1083e)) (q (w 0x14c1ca878d1192 0x117404d80a702c2 0x23e201ac035009e 0x244c053404f8766) (w 0xe241c24035806a 0x14e31882f280a3 0x107a054c0a90211 0xd7c4c440c78692)))) (q (q (q (w 0x31c44b40d5860e 0x3c610c8254818f 0x1dfa09ec2c71629 0xa142a64185947e) (w 0x57458641ad917a 0x7a6432849b15be 0x7e011801f07b5 0x152a032c13700c9)) (q (w 0x1efa106c59108e6 0x1fec087420f862e 0x98610083e68457 0xa16278850b12c5) (w 0x1cfa174c2050a65 0x13fc17443018f7a 0xc5e2fe875285d3 0x1b2a1a4c61916ed))) (q (q (w 0x285a1a5c6d3026e 0x16ec3a94385828e 0x1d2c5fe84ba8713 0xd2458a43978ea6) (w 0xece0c480088693 0xbcc0eb82af10f9 0x13e1d6804e877f 0xeb63b181370e3d)) (q (w 0x1a2a1dfc3bf05ed 0x20fc55843db8f62 0x13c456543e785a2 0x11ce553875087e3) (w 0x1c5a24fc65d0795 0x542257c74714de 0x9e44d740218042 0x9e453b415185a2)))))))))) (q (q (q (q (q (w 0x2c3a0a8c27f02a2 0x60c230453b888e 0x7cc1c281cf1502 0xd64293455d8a2a) (w 0xdb43338695089e 0x157e2148b148a4f 0x4222bec44707ad 0x39c08841b5836a)) (q (w 0x166e22386728b07 0x33a2fec50f1435 0x18da067c003000e 0x237a30cc3a1011a) (w 0x13fc51046218a1a 0x18de2b989088c4f 0x18fe49081af0c41 0x2b406b8083021d))) (q (q (w 0x4562fc81148107 0xa722fcc007164d 0x176c5ba465182ea 0x7943c046558be6) (w 0x2f6c0d58c108ce7 0x228a345c5b309f2 0x8bc5a946658cca 0x1ac607a88c2845f)) (q (w 0x1d122afc2af0abd 0x154c4ad46c78aaa 0x1b6650089ae8da7 0x1b7e11080e70d75) (w 0x17f2372c9ad09dd 0x17f2376c12b0306 0x26ba378c1f50f8e 0x172439b4705950e)))) (q (q (q (w 0x1ce6110825a8e63 0x14ca3aacb050b21 0x26fc23047579782 0x129c40e850d0946) (w 0x1f7457e844e8eb3 0x7d438788410c62 0x2ffc56e836b0da2 0x4ac27f863f0a02)) (q (w 0x143431b87310e6e 0x18de48485750eb2 0x169a3acc0670221 0x4ac27f859115ce) (w 0x1b423adc27304d2 0x1404387875d81b6 0x1c62280c50b159e 0xd4c4ae81dd0262))) (q (q (w 0x1a1c0ba8afb097e 0x19bc37e413191e2 0x1c3c28781f50d56 0x115429e821b0262) (w 0x18a434f85010e96 0x14642c985e30d7e 0x7d44a24131832e 0x16343ab45018a1e)) (q (w 0x36c368820706ee 0x140438784ff0b5a 0x1d3c098872905b2 0x154c2b9856708be) (w 0x9a409587490eb6 0x18dc398873704e6 0x14f434f86be81b7 0x81e13a86e68263))))) (q (q (q (w 0x2ac1e283d90e8d 0x122423586350616 0xe0c35f86790b22 0x88429e85410aa6) (w 0x1c5c35f869f0e92 0x19be398863701b6 0x177c1b588811261 0x1cc42148809094a)) (q (w 0x26f409547578e6e 0x1b623adc5ad05b2 0x1ae236cc4df0b42 0x225c253835b1166) (w 0xb642d9812b083e 0x1b642d6875b055e 0x1ca425988f10d0e 0x26c41c185750cde))) (w 0x1cdc06d87310aa6 0x6d98e9e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(13,14966702233),(14,126455515504777),(15,999917878961627271),(16,1035927981128999055),(19,999917878962176135),(20,1035937327380496551),(26,74961887318280646809354361),(34,37480131880795369365790747),(36,8781442908838840983698),(37,1135012669683376192),(39,8486502194534135013576),(40,34759827421229969580310534),(41,235304078811196),(42,106115154051119),(45,4787153802823830210221431613161610),(46,9335147007963584495797),(49,28110181767801028426719238),(50,4722830383870988599310),(55,1058442681200550027),(58,869297544030847121),(63,9335137991415393812653),(64,76171219038350535688724649),(65,1288183430961635347),(77,133605830647955),(79,63475173277808086433841299),(83,74962256289212361784475776),(84,4462655056206179551408873255616652),(89,38690090808156164995727385),(99,1053964373361049739),(100,1139532765609566362),(103,117657945956491),(104,117659959230615),(105,1657386792527913033),(106,8929291606847666176205),(109,9335174030109896605879),(110,12214525975),(113,224852074258438),(114,999920077112828061),(120,1396179110094872614),(124,102265051635847),(128,8781438404139701903502),(133,131951060058200),(138,70370489188366),(144,16644243545),(145,222104838832168),(152,576524531696156722),(153,13208413748962376736809),(158,114852565058373786924490781),(165,71939609680754869359984774),(166,9187577560622870315190),(167,139102986346675),(168,76473745659151227903459503),(171,891425031574052344718489616454),(176,1117014766332076160),(179,614090803816416128956676489358),(194,8966158070098450612428),(198,129207784300683),(200,76473450479738993033724076),(214,616567893005251421378190950552),(218,71636972226331059042861204),(219,8707655931444491026493),(228,4722830383871055749134),(244,5111783787106347402141422176354478),(245,1441222253865148433),(257,576527280341049432),(259,16711606296),(261,4722929496602325114972),(262,75264635376620353927921863),(263,8191322754810601742471),(264,842273747042107549),(265,1135043455740772441),(275,15906463915),(277,30239120113686),(279,842273747041968275),(285,134704335896755),(296,1094498966950027442),(303,1139516820207960209),(304,1085494517279613073),(315,136354408366169),(322,1139543212648112304),(325,136352328163480),(331,38690238179429178918953002),(333,576493741612023834),(334,576493191252230170),(350,213858971246598),(351,114852565094406983399596061),(354,1842040971433844776),(356,37478951172067865624117276),(361,1139547061408858300),(367,869290946961080477),(370,76472675473257231524511897),(372,9335137996364538454189),(373,7261360160768925175141195842125895),(374,76169411027718040785748122),(380,1288131758479573079),(381,71939720181063231424790694),(384,8855301932278463569979),(395,138548934615101),(398,8523413698179507732623),(399,8486502191235264069766),(409,963856092365529116),(410,133606300901577),(411,133605092892873),(412,106115154428032),(414,134704738697353),(415,4722848401019082522671),(420,316950433158366403936270123055),(421,8486322008206566809616),(422,128657156300938),(424,1630361895557636173),(432,111611974123661),(433,9335174031760506552529),(436,8154384215269987958920),(443,132505379938449),(445,138554573144173),(446,14295900304),(447,16107839632),(448,532528),(450,8781690607368437637255),(452,2064513),(459,13356577748428912345130),(469,1094496770007425226),(470,8855473083357954695207),(471,1135041812513841332),(473,842269349062525062),(475,133605160050823),(478,9335146994218279608473),(479,96722847061618768718331969),(487,1044962122311065775),(489,139104328958133),(493,2973983),(499,5132063721736688653471193010454680),(502,1837530776347484185),(504,1139543212648104124),(505,136903762043084),(506,1441220608355999797),(508,119311441690777),(510,136903761952921),(513,562985691509047338),(514,136354006220952),(515,1135013220580466781),(520,9335174031210683621558),(524,114857251103395483231158332),(534,224306613780509),(536,139101979648157),(545,139096341807169),(567,108208048433055081739894822),(569,138555110080629),(573,1139543762806513837),(578,1071984270166507591),(579,1914089222441812010),(582,4362559517),(585,102816284008587),(590,103366643605651),(591,1932092624492609558),(593,1121527164602957993),(596,1121530462131003561),(598,9187577558973267247304),(599,117659958394894),(600,67102836166842415120572438),(609,17531121683048928624328710),(613,1826902),(629,33853944816841031007174696),(630,61147003124512628533347499552801423432),(633,132506923581645),(634,9150670557278186627245),(635,122601385500727),(638,9335169527061703000269),(640,1085470876840091821),(643,76171219038350535755694252),(644,76171182144862937689759914),(656,576527280340926529),(659,1855553422804754480),(660,106114953126063),(661,9187564047075276095689),(667,11437508310083813433366),(669,15503909039),(686,73148535446313658018480273),(687,14020520895449146466411),(689,1630433368712503394),(690,921139219441970303187357696050),(693,1121529913046163637),(700,13577348635934797389872),(702,118761685926038),(705,157234122432526),(711,9335169527061702738093),(714,16643727447),(717,1035946124077326470),(722,1135024764043100249),(728,3539072),(741,213856219643910),(742,13651153631026661179442),(743,216055242899462),(744,218254266155014),(745,213308745809960),(746,222652312666118),(747,224851335921670),(748,224853617901608),(749,3449143),(750,37783101309046965024546833),(751,8590688336),(752,3547451),(753,3383424),(756,3449113),(757,3514649),(759,3383583),(760,4611978784842115661838),(763,3514655),(764,1071953480082743435),(765,5111783787106347402141972267663531),(766,1085463729074946190),(767,3187043),(768,3187015),(769,1139516821147631770),(770,3186987),(773,3383599),(774,1085473625686122641),(775,3547439),(776,3186995),(778,3383607),(779,1139544861915488429),(780,28110587807869520008265734),(781,1139543212648317098),(783,3547447),(784,1121528813870252208),(785,13208332681418425950255),(786,13872528070710125273191),(787,9335137999663073304749),(793,3547457),(794,70372435574806),(795,9335174030110903435456),(796,3219787),(797,218258695880776),(798,222656742391880),(799,1121528813870252205),(800,3252563),(803,3285323),(805,3318099),(807,3187027),(808,4722848400468722704410),(810,157785757507622),(812,3383639),(813,3449175),(814,3514711),(816,4575211411229903487004),(818,8486326530506415587471),(820,3121505),(822,8389361752),(823,626472924402976956373432811579),(825,1360149213027319825),(827,195164521971718),(828,3449191),(829,3481959),(833,1139544861982597307),(835,3416427),(836,3481963),(837,1139539913307725997),(841,1053937981860438171),(843,4612104892779514535976),(844,1071960626908471438),(845,11142698173774585741350),(846,3416435),(847,3449203),(848,63140926257734053179022696360545189960),(850,563012083009585200),(852,576527280542285912),(853,9335137999660925690013),(855,1053958323832209555),(856,8634076128427818246282),(858,563016481593065532),(859,576529479565672540),(860,70373106745392),(861,47832447205402),(862,576509136654090295),(863,3440768),(864,3473536),(865,576509136654090262),(866,73450729886136376067539078),(867,9298023770806375309376),(868,13577366650333306880080),(871,4362461201),(873,1094477526070108243),(875,17531416866987303042629638),(876,42041886293353041900763035118743674978),(879,517961789863288861),(880,117659959230487),(881,175930249584699),(882,307042983687456023622700843014),(884,1630433370859986986),(886,8892389088408227872910),(888,8892402627794412347534),(895,73148646162828336496263306),(898,1089974476467519658),(901,819750799357165583),(902,9298280542513911234761),(904,76472786185261716124090536),(908,576487143736950822),(912,16913399937),(920,1572993),(924,11437499272096353927190),(938,75264635318068610969821394),(939,9335174030111373238464),(940,157233317101585),(942,79173427666991),(943,1135024762164027481),(950,130304208887976),(953,626472622208528154501192302766),(956,175938772410427),(961,2629919),(964,226516308328634),(965,238052857880624),(966,134156727894231),(967,3449209),(968,3088705),(969,1117012018828288152),(970,1094503917571219657),(971,13872496542763753201752),(972,9298276039463033053394),(974,1396179110363324438),(975,70376865300568),(976,66498041301226114029617291),(977,8590655568),(979,4722884455657577693222),(980,544999334170386520),(981,12987642871347533578327),(982,563012083009781840),(983,8633923006042299809964),(984,3547423),(985,1058448728514674830),(986,11142297321521979711530),(987,1094478076094898346),(988,3506304),(989,211692274780913678),(992,11142315338119512449038),(993,226507516026928),(994,1094477525801844870),(996,138555110105300),(997,70376865202264),(998,1062978716488294539),(999,102266796662930),(1000,139104596893867),(1002,1053939631262097546),(1003,9335137999664885547210),(1004,106114416181401),(1005,1121530463808848073),(1006,3514721),(1007,2892097),(1008,10537361542),(1009,3099395317540793450536),(1010,1139531664957218976),(1011,12953419929),(1012,8781690611216795689130),(1013,414379548592275504),(1014,3481903),(1015,38688024574640084908032014),(1016,38690090862208706373009430),(1017,544999332492353596),(1018,2629943),(1019,4722659247085215596566),(1020,76473302901280606988681389),(1022,544983389170769934),(1023,396364600662237198),(1024,1117012018358452376),(1025,76473450479738993235148974),(1027,1040432131183337622),(1028,16980353224),(1029,1117010367546597430),(1030,188572150399041),(1031,3416445),(1033,213310893555784),(1034,74961592138866218084008086),(1035,999917878961684627),(1036,8781708627814328426662),(1037,1139547611231699122),(1038,1139547611231748312),(1039,1085473625149415592),(1040,2031745),(1042,1044962120432017583),(1043,1134992872366907451),(1044,13208413754460270542886),(1046,74962293218737005958398120),(1047,1035930179346415643),(1048,8590114830),(1049,16644964481),(1050,106115422896285),(1051,1085494518353567920),(1052,3481969),(1053,109412029908191688335450154),(1055,136351657074840),(1057,842261651407437968),(1058,139100906021032),(1059,12550627462),(1060,563013731270271036),(1063,12550840474),(1064,16040878255),(1065,1918659564040838266886),(1066,32340684347767820887670790),(1068,11142315338119445266446),(1069,71939720181062681064751242),(1070,1135028616293875868),(1071,175934545068097),(1073,8892402629995381784720),(1074,75264524642109965081100456),(1075,111834973357709642949214290),(1077,1139544862318485724),(1078,1139532765609935048),(1079,999917328333758611),(1081,176475307655190),(1082,1071985919098724522),(1083,16175054894),(1084,139104932995265),(1086,8781496958631842013354),(1087,1085497268072161446),(1089,16107307089),(1090,138546586230899),(1091,1139544860908855483),(1093,133605092835482),(1095,7084252354570109820987),(1096,999917328870465671),(1097,8191349782456284315798),(1099,1053964373361049804),(1100,100615380688935),(1101,9298280542513307254996),(1102,8634112159971199967296),(1104,126455515504774),(1106,106115020226720),(1107,17833685210871661313736710),(1108,136355885326525),(1109,74960522106096258303393944),(1111,1094477526070542490),(1112,869297544030929050),(1114,133605830926517),(1116,1094496769738989718),(1117,133605831188693),(1118,136905573990569),(1119,999917328870744214),(1120,157788509274200),(1122,122059885224090),(1124,1094498968359362743),(1125,68727597850712),(1126,8590688344),(1127,8195009592078595304595239553302568),(1128,1099011915513651410),(1129,30239925387278),(1130,130845172359183),(1131,133605831123122),(1132,7505387856700126030729720984199195),(1134,13356005721448725102666),(1136,134702725243050),(1137,576509136183967766),(1138,157234122432534),(1141,30239925420054),(1142,8966176068551893532811),(1143,842273747645841542),(1144,3408000),(1145,70377133506589),(1146,15200693646216236204092),(1147,4722884429816101527578),(1148,8486502191785355919560),(1149,1139547057717362845),(1150,157236001693722),(1151,133604824416456),(1152,13208413754460270772294),(1154,1121529913046130869),(1155,8781695141208057888968),(1156,1121530463808970968),(1157,1139547611231781084),(1158,1139547611231781064),(1159,1058467972988420301),(1161,16175161566),(1163,999914579554689163),(1164,170430141227058),(1166,139104530301141),(1167,869297544366366874),(1169,1094478076094881962),(1170,16175128798),(1171,9298244509318174605513),(1172,9335151511563212128460),(1173,1842129483596013582),(1177,1139540462862344379),(1181,8590147606),(1182,136902151143596),(1183,16711688364),(1184,8590467132),(1187,1666466560019808338),(1188,37783396483989687744757812),(1189,1666430276203339874),(1191,76473745650166570851860680),(1192,1139547610761756872),(1193,626472622208523650349258932396),(1194,19646963250823611354791942),(1195,999917328870269063),(1196,139103053611165),(1198,37480832969660159670714408),(1199,8929066404873044705419),(1201,1085498367919333552),(1202,76171477315286115515269330),(1203,1139544311555875029),(1206,111838108835827811588161620),(1208,16175128791),(1209,576522879072960529),(1210,1949911),(1213,1071983720075436198),(1215,1139516821147566234),(1216,103366643826845),(1218,8929066404872709161106),(1219,1139543212648243401),(1220,8929224051753341321418),(1221,68723839295536),(1222,1058452027854921882),(1226,73148646162831639058219212),(1227,14832697501),(1229,1139544862318362829),(1231,132503232192657),(1232,1441222257891876923),(1234,1139540462862344349),(1235,574474002033427431583712354478),(1237,1139543211641364653),(1239,8929070911221921120426),(1240,576524531696156754),(1243,10402922518),(1244,1139540462862180509),(1245,1139539913106366621),(1248,8966176069101918019757),(1249,9335151511563211907253),(1250,133605830877331),(1251,8892393620597372199057),(1252,139104597278893),(1253,157233853972505),(1254,130307027779789),(1255,1139547611231625431),(1257,1094478076094898330),(1258,53199119357155448965939336),(1259,1139544862318100653),(1260,9335174031211086110920),(1261,819738705199775883),(1264,76473708738656327737770163),(1265,136901480054956),(1267,157236001693710),(1269,9334921798840191492241),(1271,1121529913046376658),(1272,851282596369686674),(1275,15200693644017212915800),(1277,8120893520),(1278,30239925411854),(1279,238047958712342),(1281,8191327264457341853834),(1283,1058448728716075162),(1284,238050106335270),(1285,102814740267142),(1286,224854087524358),(1287,1747432393037717551),(1288,1819489987075645487),(1289,102816485294234),(1290,106115422830749),(1292,1094503917571219669),(1295,103366643761299),(1297,1139532765609918618),(1299,1103514961828012178),(1300,9150670557827942441133),(1301,100617394946201),(1302,114912589840528),(1304,8966135548799832473746),(1306,133605831139506),(1307,133605831139509),(1308,6125438744705404038538038238920710),(1309,8966135551548611543186),(1313,31131758528153741401669642),(1315,1878064824006098994),(1316,9150620988537844391975),(1317,1396179110363324454),(1318,132504104632497),(1319,1139543212648366256),(1320,1071983720074961031),(1322,8523395679932774949014),(1324,1089992620221554834),(1326,213858702778378),(1327,13651113095330943262770),(1328,9664061455),(1329,1540279456911474743),(1330,12483526683),(1331,1080966175620202523),(1332,1585337445967921181),(1334,8781492448984833540251),(1336,1139544311555645621),(1337,9335169527061367193780),(1338,29058351118),(1340,824256600088977543),(1343,136352328212647),(1344,8781690634858845749382),(1345,8966189605742276296870),(1346,8966189605742343676070),(1347,12550840490),(1348,130853629149353),(1349,76473487157030168680571050),(1352,71937949244090909535092874),(1353,9335169526511208620205),(1354,1139539913509036205),(1355,8781492448434943377550),(1356,1099011915781652655),(1358,73450730043779953600913542),(1359,1053964372689502346),(1360,968374537145409671),(1362,8929070911221920907410),(1365,16175194339),(1366,1139547611231781052),(1367,8486321992267675230262),(1368,9335151511563211866284),(1369,626471413208682846405227020459),(1370,9335133471323024957615),(1371,1139513522210095274),(1372,8781708649256550097071),(1374,138542827675707),(1375,67103352950441142543122578),(1376,8523413698176957669511),(1377,8781442908838773792903),(1378,96217066512527),(1379,6494042137350181625991),(1380,788223404620783751),(1383,1085496717980590253),(1384,1067475718978773158),(1386,1139543209359564969),(1388,21475369020),(1389,139100771664029),(1390,1121528814205984944),(1392,532540),(1393,914332989407846546),(1394,1139547610761617589),(1396,14026801244),(1397,139104597115068),(1398,139104597278901),(1399,139104932823221),(1400,133605092442262),(1401,15973720219),(1402,97315369525308),(1403,999920077649698973),(1404,1139544860908757149),(1405,13355929156955920621615),(1407,16913465473),(1408,136353804386393),(1409,14362542169),(1411,1071953480082833547),(1412,15772401839),(1413,118761685827734),(1415,15503966383),(1416,122056126210131),(1419,1697181528371671154694),(1420,9298276039463032750258),(1421,73146875099735434166681735),(1422,13208386729564038815782),(1423,130304812941480),(1424,106115154411688),(1425,12953510060),(1426,74962293209700666021634215),(1430,9150639029324163661929),(1434,819740354534367366),(1437,1139543211641249949),(1440,134702188298408),(1442,4722848401019082498074),(1443,842273747646120104),(1444,1058449279075877039),(1447,1058467972317143179),(1448,16912957505),(1451,118211594469526),(1455,626472622208523650349258932401),(1456,122059884806219),(1457,16711606444),(1459,1139513522210095258),(1460,133605092581515),(1463,106115154477228),(1464,126456051392551),(1465,1139516821147631786),(1466,170430141227046),(1467,11806492730053185994799),(1468,109412398870107956040917039),(1469,71938023085115898131243178),(1471,136901278662809),(1472,16711516313),(1474,1076485117055426698),(1476,8744797145060078903469),(1477,222659493994568),(1479,747805852612901954708832616486),(1480,224308761436232),(1481,129206240559238),(1483,1522263958689046551),(1484,8389140539),(1488,106114617417881),(1489,1071953480082833423),(1490,16175055023),(1491,792729753094307879),(1492,70377133441053),(1493,1099011914909302966),(1494,9335137998015349260457),(1496,34155253821948813988233265),(1497,12684623937),(1498,1548353),(1500,4722641234886199042070),(1501,1450049),(1502,1414163272303001629),(1503,1139547611231649980),(1505,1693419988130340967),(1506,563012080190840879),(1507,891425031574052344718489354278),(1508,1396146124410445865),(1509,222654258888719),(1510,767614100285683728870908674075),(1511,9003105606937009897652),(1512,4206317070396749398031),(1513,1121513967912927255),(1514,62126769537071),(1515,73451025250240728497700998),(1518,16980476085),(1521,8120705072),(1523,13429788193594314154028),(1525,7583834159),(1526,576519582752784426),(1527,1010267275345448851108805279782),(1528,7261399777570449922909246547361830),(1529,1020159311159652016200616706113),(1530,157242377297934),(1531,6493974569610130817105),(1532,1094478076094881946),(1535,1121528813870096557),(1536,8389140509),(1537,819740902477537334),(1540,8781708649255677567146),(1541,16912711773),(1542,93698687838172068329078806),(1543,120959836307539),(1545,98967926169768),(1546,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2024295cae90a55 0x1b642cf84290e62 0x5401f89548eb7 0x19425f81c10f4e) (w 0x26bc387816d16e2 0x1b642d1875b0a1e 0x15d429e82230432 0x1afc34f87490aa6)) (q (w 0x1b043f688f10d0e 0x36c39b87170e62 0x1d3c33787290c6e 0xefc2b185a8897f) (w 0x1c3c179850f055e 0x1644244846d16e2 0x1d3c3378729097e 0x1a1c35f86790e92))) (q (q (w 0x1cdc2f1862911e2 0xefe398863701b6 0x2744eb82d9046d 0x152c2a6827b1702) (w 0x6b606d8567035a 0x6b43a78455077d 0x18dc3a484b308ba 0x142c3ab886a835b)) (q (w 0xc221dfc1ad0e96 0x1cc4214835d0a56 0x129c57a8a4e897f 0x16b415781a50256) (w 0xefc2ba8573097e 0x1cc439b861b09aa 0x6b43a5850b09e2 0x117c42f8aac877f)))) (q (q (q (w 0x6b43a584f1077e 0x18dc39b85e30c52 0x2bc3fb41ad8e62 0x241c198847c877f) (w 0xfa405883c88663 0x4060c1810088fb 0x129e2d9852903a5 0x25ea25fc65d0799)) (q (w 0x23c2295c5b304ba 0x60c6044563948e 0x7c443e46378b66 0x23d2337c17f059a) (w 0x1b6627085b90bc6 0x860e88021039d 0x8e21dfc1e3077d 0xdd4227409d813a))) (q (q (w 0x1f9c08e807486eb 0x6bc55687048eaf 0x213c095475b8346 0x4a42ba8ab08ecb) (w 0xb5447085a88ef7 0x1e063988bb28eff 0x2a1c42784f10d25 0x104c2a7469397ba)) (q (w 0x15bc5b38785910e 0xaa420985508f0f 0x1e961bb85328f37 0x142c55582510f5d) (w 0x304a128c22d0252 0x2ea20b2c2fd02ca 0x90442947bd8b76 0x35c0ac800d033e))))) (q (q (q (q (w 0x44c06c82f70106 0x20e2aa86b6801b 0x56620f8ae30841 0x582120c24d0255) (w 0x184088416184de 0xf4e1e98952883f 0x23c2006c00d05e5 0x11ec41946b78e62)) (q (w 0xa723dfc73115fe 0x78c0e0429d8442 0x5fc1668b7a8383 0x26823e3c5b303e2) (w 0xe323e9c79d0fea 0xe361e583cd073e 0x2a7a1cfc3270621 0xf3600380f50d5e))) (q (q (w 0x83a072c43f01c9 0x5743d9420f8606 0x5760c5851303a2 0x109a357c24502c9) (w 0x2ae23d9c42310ba 0x115409847f58a26 0x1fde398893a8263 0xf223fdc1b90a2d)) (q (w 0x1afc32d88cd1622 0x1f40d38192900b 0x204639887b8834f 0x208e3bb81e30e89) (w 0x1f1c13787bf0671 0x23ec08f43398462 0xce41148b6e8f7f 0x9ac3e38b208673)))) (q (q (q (w 0x9ac13287108f8f 0x2bfc19c8b23059a 0x1f1c387826f00aa 0xce62d9897484cb) (w 0x154c354c5c10d51 0x10a413683391602 0x152a19cc5a90b5a 0xb745b747118816)) (q (w 0x27ea16ec33905c2 0xea4022433984ee 0xd542c48111065a 0x1ec409087cb119a) (w 0x1afc2d883390f1e 0x74403087290b82 0x2c8c0f881a904da 0x164c13285b305ba))) (q (q (w 0x9b413b40458ea2 0x4860228aff119a 0x24c3e4834d0849 0xe6c11982630a9e) (w 0xdac297888284cb 0x162c3c7866b08a2 0x1c401188250912 0x9942ae40238b66)) (q (w 0x8c0048073088e 0x60c5838b890852 0x129c0f885b3039e 0x9b413b8129028a) (w 0x13ec47f84248047 0x17e43e6804d0682 0x16cc039837f0072 0x117c2148405080e)))))) (q (q (q (q (q (w 0xc8413584f50956 0x11740c181cf0286 0x8c22381f10b66 0x11457f87510242) (w 0x20b4085403984da 0x99657f85b30217 0x2c643d083b10739 0x6cc17e825d023e)) (q (w 0x17e4026842504ca 0x9ac2d98007160e 0x111c21481f10252 0x42a12ec04504da) (w 0x974039814315a2 0x9dc0f8826b0b66 0x484011803904da 0x8e0228aff0ea2))) (q (q (w 0xe60228aff0f71 0x129c0e881a91649 0x4a42d980231106 0x9b413b845103e2) (w 0x11401c87dd15fe 0x114090840704de 0xb8403f402384de 0x8e0118b228073)) (q (w 0x1c3c137883300a9 0x81401c40458046 0x1540228b2315fe 0x8e13780230e1e) (w 0xe641088790711 0x2a42022c15f0ec9 0x1454540800314a2 0x264004407f828a)))) (q (q (q (w 0x42e2e2874c8133 0xe402a412182c2 0x4845d281210e1e 0x1e6c2d640238046) (w 0x15611882d909fe 0x304c29983770eb9 0x1c3c39887b70352 0x163446b80230e6e)) (q (w 0x2aac02a8b190a9a 0x2e94118812504a2 0x302c42441218b6a 0x1d4c09082af05ae) (w 0x154c011873700aa 0x8c42da8aab0a9a 0x244c3c087ae80ab 0x1cdc1188ba500aa))) (q (q (w 0x69424e40558046 0xfa43f94121845e 0x33e5b480ce82c3 0x74645781a50089) (w 0x25c0908b851191 0x274a04bc007045e 0x486118826303a2 0x26c42884790d89)) (q (w 0x1404b82630242 0x37c50140978462 0x2b405b86e70e8e 0x1744530810f00f6) (w 0x7045c7803d0c0e 0x6ac31485ef0c16 0x1fbc17881970362 0x2a1c0f182af0256))))) (q (q (q (q (w 0x133c3a687370f6e 0x1994001800b0966 0x228422e801d0052 0x1cc442884790e1e) (w 0x16d402a828d0046 0x8c4131815f025a 0x145a00ec12101c2 0xa8c0d9841d09b6)) (q (w 0x4ac0a488c90242 0x98c0af854d049e 0x270428b40298462 0x16d40a4812b0052) (w 0x1534127826302be 0x25c02a8a0b0462 0x7600e81210b6a 0x48400e8143108d))) (q (q (w 0x217a00ec23104c6 0x1cdc08785ef0c52 0xb5c17680e10e62 0x8c09482d90462) (w 0x25c00440298156 0x145a03dc5b501ee 0x22bc00488ed0312 0x16d402a809700f6)) (q (w 0x38406788ae80f7 0xbc431485ef021e 0x4ac00481e304e2 0x1454387874d0e6e) (w 0x8c398824d00f6 0xa415780ab012e 0x1ee02a85b5003a 0x19643f986d308f9)))) (q (q (q (w 0xbc43a8862907d2 0x1b9c3a381e304e6 0x1cc43a687370256 0x1d4204bc70f0046) (w 0x1d1c2a9827302c2 0x2a6439b812b0dce 0x30c065824d012e 0x8c157802900f6)) (q (w 0x742da80550462 0x2ac01187f68053 0x7401489d301c2 0x1cec0988740803b) (w 0x16b2014c7310e7a 0x4a4545405586be 0x25e21d84fc80f7 0x2b628a814712f5))) (q (q (w 0x33e182857315d5 0x1b5206fc3e50899 0x78c0f0876b0f4a 0xc141c78a228263) (w 0x50e0a1870e8293 0x26020b0c4471029 0x111c1d5419785b6 0x7462b3854a8383)) (q (w 0x2a120d6c8790359 0x143c128422f8a22 0xe601c8730849b 0x202128c5bb14d1) (w 0x142cd40818a1a 0x9962e38b7684bb 0xdd2135c5150709 0x170401a426d8b8a))))))) (q (q (q (q (q (q (w 0x3561b380d4806b 0x1ac2137c5c50a4d 0x170c0f54277800e 0x13e182804e83d7) (w 0x1a4a16ec5b90691 0x171c1df42ed8252 0xc862de87d285e3 0x1062196c1ab0eb5)) (q (w 0x16e410543398e42 0xd062dd88f28417 0x14821a4c5c705e5 0x75c098434d8b92) (w 0xbbc39882f48263 0x44c2f7862905eb 0xd62c0803486cf 0x80a0a4c4470291))) (q (q (w 0x16dc04142038b7e 0x7a628681e88107 0xaa21bac3fb076d 0x1aa21bfc2d10f0a) (w 0x2c3c387438587ca 0xe760eb8ba28713 0xeae0f8869905f9 0x1e8c2d287bd0665)) (q (w 0x8362b4820c8667 0xb7a0a7c14f0255 0x60c01042df8232 0xe6411a85508763) (w 0x216c0c081d4846b 0xe662d986f08303 0x1ca0c0c5b30301 0x242a1dfc005000e)))) (q (q (q (w 0x242a202cbbf163e 0x1ba203cbbf0366 0x16cc561441983e6 0xb1c39a441d83f2) (w 0x2be2163c8270df2 0xdec292447d8ade 0x108c52c8426893b 0x12ae300867e894f)) (q (w 0x133e26a876d09b9 0x127e30e830b093d 0x133a26ac0bd0e35 0x1c5a26dc45b0946) (w 0xedc3a344dd94c6 0x275227dc3df07ca 0x1b22017c071005e 0x159c45e407189c2))) (q (q (w 0x1bf415a873689fb 0x148606e893a8a2f 0x179a293c4fd0255 0xb405083130c02) (w 0x35c06c83a5047e 0x1ff42f9808f0bd2 0x362016c3e90226 0xb42f9800f0bd2)) (q (w 0xfa405789fd0226 0xb6175846a801f 0x1d0a050c24f15d9 0x1d0c15a802315c2) (w 0x35e38387330046 0x35c39188fd0995 0x35e383873301ce 0x36600284471539))))) (q (q (q (q (w 0x59211fc5350e19 0x8b615482ab045a 0xbae1a783570971 0xc4e56e83650c41) (w 0x9065df84fd0481 0x1caa040c081103d 0x1c721a7c72d08aa 0xf943d14365955e)) (q (w 0x16cc010801a874b 0x13f60ba87b487d3 0x2a0a24cc6850931 0x18240be455d8a22) (w 0x111c1ca89568b17 0x90620382408b1b 0x248a2cdc2cb17f1 0x1e5418442cb8596))) (q (q (w 0x1f540d345a59432 0x4f6219813c834f 0x6da2dbc0051635 0x6de17b82f303ae) (w 0x59a013c799004d 0x2fca0b3ca51028e 0x16e632f86590c66 0x16da2ddc3830b99)) (q (w 0x146c04140c38186 0x112e2f186670896 0x95a2dec8cb0e0d 0x8f437b85cd172e) (w 0x67c37d85d90046 0x115c36c86a5058a 0x1afc30f869f12da 0x161c31284950b62)))) (q (q (q (w 0x19d432785e30d4e 0x11245c88b8b1026 0x10bc2de83e507de 0x1c1c2aa85bf0856) (w 0x252411e88ce8893 0x16fc2c38625092a 0x139c31e84e90aaa 0x1afc35a80830d3e)) (q (w 0x1a9c2aa820b0b7e 0x16fc1f583ef0bc6 0x27da273c4490e0e 0x112427385e30896) (w 0x112638385550b7e 0x5d43e087b517a1 0x2f2c03284588897 0x77c2e981230bfe))) (q (q (w 0x5d45bc844b03b6 0x27c4454854e8897 0xc2410683d488b3 0x1b8a106c44707e6) (w 0x111c48943d58c66 0x13a61f2825089cf 0x95a2dec2cf0c19 0x187c057893b0522)) (q (w 0x75c1b345bf8b62 0x105620a85ac86cf 0xbea1f8c28507e1 0xcc20b1c12502c6) (w 0x201a198c63f0936 0x126c2fd45c3848a 0xeee1dd81b48b8b 0xcac1f582430fc5)))))) (q (q (q (q (q (w 0xbcc3e58587033e 0x178c31486bf0f1e 0x18f41f588cc8487 0xdcc1b781231716) (w 0x18a41fa81eb03ce 0x2ee44a041e78bc6 0x7ae17787311276 0xa2a179c0230e6d)) (q (w 0x8c0ca8009017e 0xa2e2888bd6832b 0xe0c211834311b1 0xaaa195c0c9087e) (w 0xd0c0b684230abe 0xdbe27088dd0976 0x18ec10e83870a81 0x2574346868f0b96))) (q (q (w 0x6840ad851d09de 0x1c64194803f002a 0x16c43078b1d038e 0x23c434e86c10cf6) (w 0x87622a8bed06a6 0x1b621c3c02307cd 0x58c29843e78aaa 0x13be2ae874e82c7)) (q (w 0x112a28ec175052d 0x1a241108217043e 0x16c4360851d0c1e 0x10e41f98184842f) (w 0x28d43a7421f887a 0x14c403c88428897 0xdfc127828902d6 0x19bc49f82fd0046)))) (q (q (q (w 0x1576168887d054a 0x38403088330229 0x1b84337893f0aba 0x12ba08ac9750046) (w 0x454301855d842a 0x4564ba802300c2 0x57c15287870255 0x4540e94045808a)) (q (w 0xb44337887d008a 0x72c2ae82a6808b 0xc0c18d411580c2 0x24499802b0a0a) (w 0xb44152809b0f36 0x197458083ca8397 0x1d1c38b89190c3a 0xac18580230dc2))) (q (q (w 0x72c30182150f8a 0x159c3f3802301a2 0x4ac0b4815f1562 0x7340c482d114e2) (w 0x2d24095815f022a 0x2144538850f05a2 0x74208ac0230a2a 0x221a0b4cbbf0826)) (q (w 0x24ca0e5c4130a8e 0x10ec02d431b8ff2 0x152c07b831b0b3e 0x20fc3ab81190396) (w 0x5fc45882a702d2 0x8c2d98851022a 0x16e1688b4905fa 0x16c33787e70089))))) (q (q (q (q (w 0xb2c2b78ab2808b 0x7fc0fb81f10256 0x2ad2022c2d1008a 0x16e0fb812b03fe) (w 0x286427840f0141 0x47c1df80f31549 0x57c29881d300f2 0x2e94050812b02d6)) (q (w 0x1f9c0c583d30a1e 0x16c17e81510e0a 0x16e02282d10046 0x11402d817f00f5) (w 0x42c46640458046 0x24cc23d84291606 0x4a40d48a730502 0x16e01182d100f6))) (q (q (w 0x8c3e88567107d 0xbf419688aa80f3 0x28609482d10046 0x154c1c286bb0e45) (w 0x10a415385a9042a 0x59414081af01c2 0x1d1c17e822d0fca 0x8c02d812905a2)) (q (w 0x1ec43858110822b 0x162435681518d76 0xe120b2c5c107ca 0x5a60d489330852) (w 0x1d1c0b28215054e 0x45408e804505a2 0x5a44bf41658046 0x5963a3816501c2)))) (q (q (q (w 0x38406f81510ce1 0x10a441982151162 0x221c4eb837f0fa2 0xb443a381650aa6) (w 0x474022802300b6 0x1dd20a8c281022a 0x5b45248673124a 0x176c3f682a716ea)) (q (w 0x234c2f985f5042a 0x1b6c05e80670226 0x1d1c14081510e46 0x8c387801b05a2) (w 0x45608a811d008a 0xcc0158061095d 0x2024004847708f2 0x287c07b840f0b6a))) (q (q (w 0x117407f811f01a2 0x72c0e885670c2e 0x4940948289177e 0xa9c10a80a11162) (w 0xb4402d811500f2 0xce49f802b8046 0x17cc0b685db1819 0x16e09b81130f76)) (q (w 0x221c55884c515e5 0x93c5ee8a87109e 0xb4401188ab05da 0x1e6019802b008a) (w 0x1132050c0230dc1 0x187407187dd085a 0x1bf424782590456 0x16c08d80b300d6)))))))) (q (q (q (q (q (q (q (w 0x1b4441087490ea2 0x1e438782d116e2 0x8c3a380331602 0x16a059c0a1008a) (w 0x3c3ff40d180ce 0x3ec068876700ce 0xb440598077023e 0xcc58080790e1e)) (q (w 0x1b9c05080450e8e 0x1c5a007c0230e2e 0x170422840678046 0x197424283ca80ef) (w 0x1ebc10a82570c3a 0x120a03cc50d175a 0x8542a28257093e 0x2863d78ab107a6))) (q (q (w 0x1324240830b0d85 0x1444117870505a6 0x5ac03c88330142 0x8c168820902be) (w 0x4ac4db884e80f3 0x2c0437080791066 0x114019800f00ce 0xbb401580230e8e)) (q (w 0x2c0437080790256 0xcc01580450e8e 0x1efc033800f0046 0x23f2007c033008a) (w 0x38403387471182 0x93c4438429109e 0x22ac17688331602 0xb4400780330046)))) (q (q (q (w 0x3e01587e7008a 0x1d3a015c2810de9 0xb443d740338aa2 0x1e64ba800e808b) (w 0xe0c22985390065 0xd2c0f283ac8143 0x42a059c1c70386 0x86c14c40398072)) (q (w 0x2a5c09540d18572 0x284c289815d01ff 0x3643a7410b8316 0x1cf41f3873e81b3) (w 0x16cc3f441158e8a 0x576596876a82a3 0x5964b2857111a1 0x1d3a0b4c3950e9d))) (q (q (w 0x15343a7416b8ade 0x7962a7874e8397 0x15ea0f8c45b0e9d 0x1f143a741f78a6a) (w 0x8be29a8460845b 0x1d3a127c5450e9d 0x150c3a742898a92 0xae601c82f68533)) (q (w 0x114211cc5350471 0xe422642d38072 0xbde2b3874e85db 0x162218dc56d0e9d) (w 0xe42c2432d8072 0xdfe01c85868697 0x1d3a1c2c3910e9d 0xe6c3a743918726))))) (q (q (q (q (w 0xe5601c85228727 0x16721cdc0390b2d 0xe429243e78072 0x113601c8598885b) (w 0x1d3a227c039089d 0x15a43a742318462 0x8ce119874e88a3 0x1d3a22dc0391061)) (q (w 0x14d422f44619116 0x11de29a889a88bf 0x18d223cc0391199 0xe447144818072) (w 0x127e01c86bc890b 0x178a257c9670e9d 0xe43cf44c58072 0xef61de874e8993))) (q (q (w 0x1afa291c0390b61 0xe447845258072 0x150e01c87b88a73 0x1d3a2a2c0390d81) (w 0x24743a745479176 0x152e01c893a8a93 0x26522a6c0390d41 0x273c3a7454f8a6a)) (q (w 0x157629a89888aa3 0x1d3a2afc9d90e9d 0x28dc3a745679476 0x5360a6874e8ad3) (w 0x1d3a2b6c0390f45 0x14d44af456b8ad6 0x15c601c87a68adf 0x1d3a2bdc0391361)))) (q (q (q (w 0x2a643a745859036 0xede1db874e8b0f 0x177a2c4c78d0e9d 0x14d42c745978072) (w 0x1666556874e8b1f 0x254a2cec53514e5 0x14d45af45a98a6a 0x1706518874e8b63)) (q (w 0x1d3a2e3cb690e9d 0xcdc3a745c9921a 0x177e578874e866f 0xcfa19ac3350e9d) (w 0xe435c433f8072 0x179e482874e8bc7 0xa5a208c4110e9d 0xe438c42978072))) (q (q (w 0x72601c81c88bd3 0x1eaa14dc0390535 0x14d44d745f38072 0x17e65e7874e8beb) (w 0x23da2fdc8b50e9d 0x1743a745ff8072 0x1806468874e80bb 0x29a23dc53508f5)) (q (w 0x27143a740a78072 0x14e01c80528c17 0x12c2306c5350ee5 0x14d406a44b18072) (w 0x25e29a809681ab 0x19204dc09b0e9d 0x7043a740658072 0x6160c2874e8383)))))) (q (q (q (q (q (w 0x1e2a239c53508e5 0x14d437f46178072 0x18d629a87048c4b 0x1d3a0e8c1d10e9d) (w 0x14d4513463d903a 0xebe29a83ae8c7f 0x3214ec0390539 0xe43f8400d8072)) (q (w 0x196601c8bec8c9f 0x37a126c24d0e9d 0xe440240df8072 0x199601c86c28cbf) (w 0x1d3a00ec01d0e9d 0x14d4014466b8e22 0xcce01c83328053 0x2612090c1210e9d))) (q (q (w 0xdd43a7466f8a6a 0x158e01c856286eb 0x1d3a03dc53500f5 0x14d4253467393de) (w 0x101e203874e894f 0x1d3a290c0390a41 0x136c3a745278a4e 0x11f623e874e89b7)) (q (w 0x25ca202c4050e9d 0xe432846758072 0x13ee27d874e8ca3 0x127211ac2350e9d) (w 0x166c3a7449d8072 0xb2e165874e8b37 0x1d3a346c0391689 0x11643a745a58b4a)))) (q (q (q (w 0x836106874e88b3 0x30a2dbc5350b6d 0x9043a740c38a6a 0x1a3e45c874e8483) (w 0x2720dbc039036d 0x2eac3a7409d8a6a 0x9e013874e8d27 0x16fa2dcc0390b71)) (q (w 0x16343a745bf8072 0x90e01c82428b1b 0xe920f3c03903cd 0xa2c3a743a58072) (w 0x87601c821c8517 0x85a28ec0390a39 0x87c3a740398072 0x87e29a83d2842f))) (q (q (w 0x1cba0b2c1650e9d 0x5a454f43018602 0x14d62aa837e87a7 0x121e2a28455090d) (w 0x2c72350c2b70899 0x305438946a58916 0x2ec2354c72d0e56 0x88401446ad86e2)) (q (w 0x305438a46b18e2a 0x194235cc73b0e7a 0x10a423c46bb8442 0x1afe18188008d7b) (w 0x702360c4c50ccd 0x81414346c3868e 0x4a41298aab12c6 0x81640484ff024a))))) (q (q (q (q (w 0x11e2143c67b0a89 0x10a43a3875107ca 0x1b2643982b88d8b 0x14cc10a81d70e6e) (w 0xcdc22580ab05d2 0x111c0b48893066a 0x13fc40482050d8a 0x2b8439b42058876)) (q (w 0xb8419ac2af05d3 0x13fc10285ad05c3 0x12941b18532840b 0x166421d81ab12a2) (w 0x13fc102840705ee 0x6b41ef82ec840b 0xcde26286670852 0x1c9a1b1c379138d))) (q (q (w 0x384607437995c2 0x8842ff853f0b33 0x154c313835b06f2 0x254423d85250d3e) (w 0x13fc2d682af094a 0xcdc4e482051356 0x3841c18a2286b7 0x1aa411085ff0a7e)) (q (w 0xd6c2d9850f0e1e 0x154c1298489094a 0x186c292869f0cf2 0x27245ff81a508be) (w 0x26ac27f85ad055e 0x4c21adc205066e 0x88435882f5067e 0x7842f1413184a6)))) (q (q (q (w 0x1c3c09887270d9a 0x14cc29683770a1e 0x186c291863306b6 0x6942a9857308be) (w 0x27241578bff0356 0x13fc19b85ad1356 0x163a098c20508f6 0x6ae1028131176a)) (q (w 0x6ac37d80e70bfd 0x163c17382af08f6 0x11ec1bc82050262 0x4c42c782d9055e) (w 0x12941b14131840a 0x6ac4ac8b3a8357 0x7745f841ab89fe 0x143c0bf802083c3))) (q (q (w 0x1e4456c4021824a 0x8163a8873706fe 0x80a173c4a10c79 0x2542ef433787ca) (w 0x159c04dc44b0136 0xbdc4c387da86b7 0x8e21b1c4f10b92 0xaa408282490122)) (q (w 0xc740c1822e8493 0x4ac2d981d3039e 0xc4c184431d828a 0x20dc310837d0802) (w 0x45608a87428627 0xde6163888f0e89 0xdf656c87df01bd 0xd32200c4e1090d))))))) (q (q (q (q (q (q (w 0x32c2db44a587ca 0x143e35685968197 0x1df225fc4bf0a85 0xb1c393453f8ebe) (w 0x20341e442c786f2 0x15fc3e781e486f3 0x41c08183b9014a 0x40e1578bd4814b)) (q (w 0x20656e82790101 0x2b640eb82af07e1 0x10dc4a743b98572 0xad615a8bbc886f) (w 0x1ec415c839d0225 0x111444b41138c66 0xb1e16382e8873b 0x3b41a286470bd9))) (q (q (w 0x121c32c83530086 0x159e1bb852e81db 0xed61da84410b5d 0x1106087878315b1) (w 0xf622b9c1f3158d 0x11ac2a0830b0706 0xe3c027842087b3 0xe3e09283b0809f)) (q (w 0x128a1d8c5b31031 0x19a41cd44a383e2 0xc242d28a548737 0x5a41ee458f888e) (w 0xf5a2d7c4470632 0x111c2d2858f070a 0x177c04c844a870b 0x16bc1c288750b8e)))) (q (q (q (w 0x1d3204cc1f10a22 0x6fc504438597d6 0x2f422d85230702 0x2e409d825887af) (w 0x11ac193834a8b1f 0xb64155448f891e 0x5940b5860085b3 0x17f43b6852e82cb)) (q (w 0xe3a2d2c5b303ea 0xe0439b45098a12 0x16de2d9838f03ae 0x38454b86e30e51) (w 0x1d4c4f388fd00c2 0x18cc2d987370e2e 0x1d1c00d85230f62 0x102c0e845c9888e))) (q (q (w 0x16dc22e85c90482 0x102e5c083df0036 0x24426b81b5058d 0x8b400481830c6e) (w 0xc2401980ad1682 0x103420b841b08a2 0x136c0a6818d068e 0x2462d9841103e2)) (q (w 0x1da056c7b10a45 0xe943a8414d87ca 0x160c03180de836b 0x145c02985f70fba) (w 0x2dc38b80230e6e 0x111c3a380bd0176 0xdcc2a586fd0e52 0x18e3a886d114ca))))) (q (q (q (q (w 0x8c39b851700a5 0x12143ee80bd0e2e 0x1d441f2806305a6 0x111c3a3872914ca) (w 0x23f413a871680a7 0x1d1c53285230f62 0x1d1a029c053088e 0x2b4029844705f2)) (q (w 0xfec223881680c7 0x2d1c55b40ad8182 0xc6427740b78256 0x362012c5af004a) (w 0x111c1e940938126 0xbe6342849685a7 0x1daa1b9c2af15b1 0x27fc29143d388aa))) (q (q (w 0xeb638f870f075a 0x36a208c4470d1d 0x144c08040db8046 0x1146223886e8203) (w 0x171226dc0231155 0x144c1c744ef8a1a 0x59e28a8166871f 0x13a198c50d0661)) (q (w 0xa4c0e1404f888e 0x18cc307811105ea 0x70e40885230bee 0x1c4c39285dd0d95) (w 0xa4e38f871d0e2a 0xd6a289c1690841 0xa1c58e4235846a 0xc941aa8618850f)))) (q (q (q (w 0x14de29b832c8a2b 0x160e39485830df9 0x290a2d7c0ab1131 0x194419f80850562) (w 0x87424345af8b5e 0x89411e8ad8843b 0xe0446a825a8b6f 0x1716291861f0442)) (q (w 0x48a2e4c13704b1 0x173c32145ed9796 0x1c2422487028b9f 0x17f605582588893) (w 0xfe2300c9970d85 0x111c2088169139a 0x111c45f83088c4f 0x7360e6870e8c87))) (q (q (w 0x94206cc0c101b1 0x15c2128c5ef0cce 0x2112009c013002a 0x16cc1f387531512) (w 0x12dc21284270852 0xabc26286b30686 0x116a1f3c16d0556 0x181c320838b0176)) (q (w 0x674261817b0026 0x38439483e70972 0xe8c1c186870e1e 0x1a7429e8541011a) (w 0xf2a0bdc4550a72 0x18ec05d830f07c6 0x109c32484cb0ba2 0x19641a98343068a)))))) (q (q (q (q (q (w 0x1974070817b090e 0x14f41d183830a86 0x1a7422a8541011a 0x10c32c40bb8a72) (w 0x24ac3a3417b8082 0x2c00983b308a2 0xd14324864d0ba2 0x196407683530686)) (q (w 0x22c156816d090e 0x17dc0bd80bb042a 0x1c3c07084550a86 0x15dc23b400b8e52) (w 0x111c58140138b22 0x3b621485968177 0x213a0cec17f0e1d 0x20221d9caef081e))) (q (q (w 0xf9e120863d0942 0x282207c0e1109d 0x14dc1e440a1842a 0x11de3c785db0cb6) (w 0x5423c85150ad9 0xf242a5845b0076 0x5633285430cba 0x2ee05d84cb0162)) (q (w 0x19ca1e4c52b0611 0x16cc25144b78722 0x17dc314800c8947 0xf24048400d8bd6) (w 0xd1c20b86730066 0x16cc25181f1099e 0xdac0eb86208067 0x7961c881e48123)))) (q (q (q (w 0x44a05dc0bb0dcd 0x132a089c1450b66 0x2eec18e43918b2a 0x44c05582710b86) (w 0x2ec00d844705e6 0x37400a41138a46 0x132c1c88113063b 0x1c5c3ce87288723)) (q (w 0x3fa1e4c5230c3e 0x1841e480ff909e 0x16cc2a5845b01c2 0x1d1c06e80bb0506) (w 0xe44089801b088e 0x16cc07f41138176 0xe4613a80ba81ff 0xde6242859906f1))) (q (q (w 0xc8431683b90ea5 0x28ac05d432188ee 0x19ba1e4c0bb04ce 0x1fd420d810b077e) (w 0xf2422f87290316 0x99c13886ec8217 0x2ec06180730176 0xf9400a40c3831a)) (q (w 0x2fd4086875108ef 0x12162a185f70a42 0x132c085828d0186 0x6c089845f09ea) (w 0x6d43a340c38176 0x111c061810b9106 0x29b453f8a068187 0x8042d9818b0762))))) (q (q (q (q (w 0xec605e87388317 0x1c5c1f280bd0641 0x1ca426587370ea2 0x30c27a818b0792) (w 0x30e05d801b0226 0x1cdc3a884a50e99 0x30e22380c30e8e 0x279a0c5cb810175)) (q (w 0x1cec38d84d50b8a 0xc862a185f70b66 0x6c0618acf0315 0x62e089845f0176) (w 0x128e05d8b810185 0x128c0c18a950a11 0x6c06185b30722 0x44c0c5845f0176))) (q (q (w 0x62e13880ba8187 0x1ca439b84730d41 0x2a4c514875309be 0xf2408984c50d66) (w 0x2ec13a80bb0036 0x142613a87508947 0x14040d982751451 0x2ec00d83c90176)) (q (w 0x1caa0d9c1130946 0xc8622387470642 0x2ec1f28b810ea1 0x58a1e4c4470e8e) (w 0x1d1a0b1c5b303f6 0x4ac13d81fb890a 0xf242b6836b02c6 0x111c0d980bb0036)))) (q (q (q (w 0xa1c3a541638186 0x18406e845a8793 0xc841e4812d03a6 0x6a429684890e8e) (w 0x58c09281f507d2 0x30c2d980bb0036 0x58e0d984470226 0x23f20e9c5c508b5)) (q (w 0x1d1c38d812b081e 0x18407f43c9888e 0x17dc087845b01c2 0x122400940ff8a86) (w 0xd94095846b0766 0x1d1c07f83c3017a 0xf7c22385250cf2 0xf943a882830792))) (q (q (w 0x17dc3a380bb0036 0x1d1a009c4470a86 0x4c0d98447063a 0x58c0d980c30226) (w 0x4c0fa80208027 0x58c0d980bb0036 0xcdc3a640138226 0x4c26585090e92)) (q (w 0x74a010c0bb0226 0x1cfc397871f017a 0x58e22387470b66 0x235401d826f00a1) (w 0x23f41d8813b0a82 0x1ca422a822113ce 0xf8c0b1874b0e2e 0x13142d98321063a))))))))) (q (q (q (q (q (q (q (q (w 0x14e434e85430bee 0x44c00985230c3e 0x111c01087470186 0xee1b8856c8027) (w 0x23f2028c28301fd 0x1d243a587170016 0x17dc05d801b0372 0x1d1c06181130a86)) (q (w 0x4c14684470042 0x2ec05e80508017 0x1c5c36f87288027 0x2294095825f0892) (w 0x7f413e811d0502 0x8c3a380bb00a6 0x2ea010c4470016 0x5fc31a40519742))) (q (q (w 0x30e0058023059a 0xfa43b682811059 0x6c0ff80230b66 0x9f408e88a50176) (w 0x18c05d801b03fe 0x6c089800b1742 0x2e8401040ff8176 0x3fc05d801b0016)) (q (w 0x1f6413f84848043 0x6c06180230e8e 0x111c00580210176 0x8613380ba8017) (w 0x1862061cb891371 0x96403b83250032 0x18543ee83cb14c6 0x18c42dc842f01d6)))) (q (q (q (w 0x1b8c1be84410c52 0xff41734077856e 0x2ec203843112b2 0x19ac2d540ff8016) (w 0x44e00585fb02d6 0x159a0b1c8830ad9 0x2b020bfc5b30402 0xe4c00481670402)) (q (w 0x2c0f88165031a 0x7920b2c0bb0036 0x20240b58377029e 0x2c2d985070a62) (w 0x44c163414f8252 0x80417d814f08ea 0x6c09485b304c2 0x44e05d805302ca))) (q (q (w 0x44c19a805d058d 0x2ec029800b02ca 0x201a02ec0bb04f6 0x9ac00481950466) (w 0x4ac0f98b0702a2 0x44e00585b3028a 0x13fc0a7c54902fd 0x4ac05d801b0016)) (q (w 0x17dc25280d682a3 0x1cdc17485430602 0x54406bc4470e8e 0x17405d8053058e) (w 0x101c21d83fc82a3 0xb1c00580bb07ce 0x17602e812b02a2 0x7e420e828b05f5))))) (q (q (q (q (w 0x111c2d981250282 0x17405d801b0016 0x11f202ec0bb00a6 0x111c0fd4125887e) (w 0x2ec13d80210283 0x10341dd857e82a3 0x18dc54a84d70836 0x133c0c1807f0bf2)) (q (w 0x2c22385b303e2 0x59609580bb0036 0x3841d285f10e65 0x29e410a8289084a) (w 0xdac516875300e6 0x21fc3558b07087a 0x2c0fa88630a5e 0x111c03f82f30e8e))) (q (q (w 0x60403085b31712 0x1fe05d801b028a 0x2ec00d843f0185 0x1dbc2ee86da8187) (w 0x1d4c1d287330eea 0x44c03f88830186 0x1d1c05d801b05e6 0x5440b2812b088e)) (q (w 0xdac493407f80ba 0x30e2148997089e 0x30a03fc07f0281 0x13421284290736) (w 0x51c2a9829900e6 0x137c56889090092 0x14b418984ef077e 0xcc424d81f50732)))) (q (q (q (w 0x2ec00d84470b66 0x12607f800b0ea6 0x220c14984f70e6d 0xcc22387470092) (w 0xe4407f80bb0036 0x544095805d0016 0x2e64389403380fe 0xdc5fb40498e2a)) (q (w 0x45c2148997089e 0x18434c8106806f 0x16cc47e89e701c2 0x17dc3ee8049006e) (w 0x45c02c81f30a86 0x6c22387470066 0xe4407f87530176 0x1fc0a8812b00ba))) (q (q (w 0xde21f85a68067 0xcc223818b03f5 0xce05d80330506 0x6dc31485ef0b05) (w 0x18420685ad0362 0x60c27c810109b2 0x14c39b80210256 0x12605d801b0b66)) (q (w 0x10fc23e89bb0255 0xde2024c00b0092 0x13639b88830b2a 0xb1c05d82710091) (w 0x13d444181b48093 0x2ec00d80210256 0x16601984470e8e 0x8cc05f80ef013d)))))) (q (q (q (q (q (w 0x106401780090726 0x45c010812b03e6 0x2ec00d804900b2 0x8605d82710016) (w 0x4ac05d8ad50035 0x18c21f847d1376 0x5343a8402f8016 0x1cda024c6310fba)) (q (w 0x424157804915b2 0x106c5c983610146 0x1d1c05d80dd009a 0x220c0318021088e) (w 0x1841b387368093 0x16b40ea81cf055e 0x105c2e084c709a6 0x1240268005027e))) (q (q (w 0x2ec00d85b301ba 0x4ac01084470e8e 0x18c21f847d1376 0x53a017c02f0016) (w 0x2ec00d800b09e2 0x6c345838e8093 0x12406b404d8176 0x4ac0928059805e)) (q (w 0xcc010804d0016 0x17606f8750809b 0x1d243a8848b0409 0x168426385f880c7) (w 0x18c3a640738016 0x154c15780490066 0xe4c2128073006e 0x3bc0518117020a)))) (q (q (q (w 0x2c0fc806f0012 0x2ec00d802f083a 0x840268127087e 0xf9403b402f80b2) (w 0x111c3a387290ea2 0x37438b87370ea6 0xbc01084470e8e 0x52017c3910043)) (q (w 0xcc01080bb0816 0x111c3a3802f01ba 0x79c4c540218016 0x1b440958a930ea6) (w 0x220c39b87290ea2 0x1d1c05d801b036a 0x9c41338033088e 0x2b142d2402f8176))) (q (q (w 0xdc1a6874c806f 0x1d440da83e506d6 0x111c3a3812b0e6e 0x9c4017845d0c16) (w 0xcc01082670036 0x860a0800b0176 0x127c38b402f8722 0x102c26e8015078a)) (q (w 0x19743a3800b0176 0xcc223802f0a86 0x3d409040218042 0x124c53c8009017e) (w 0x2ec00d800b0462 0xbe01081410017 0x1d1c05d80130035 0xbc0058717088e))))) (q (q (q (q (w 0x19544f3400b8042 0x73c033812d0027 0x4ac1d581a500c2 0x9f408e82fd114a) (w 0x6c2d9805303fa 0x2c22387470176 0x3c36085f28043 0x2ec00d80510042)) (q (w 0xa0400584470e8e 0x2c24005c00b0176 0x2f404c87468037 0x2c48940218156) (w 0xce0f787c2805f 0x1c3a01bc00b1749 0x2c2da40498036 0x1e22028c511009b))) (q (q (w 0xe143874053898a 0xd0c41d865080b3 0x5d4511886d01c2 0x2492031c00b0706) (w 0x384289406f8016 0x2c23c854b0852 0x1de063800880e7 0x2c3a03fc68d0e1d)) (q (w 0x1bc02c80998016 0x27e04c870e80b3 0x1d1a051cabd15c1 0x114c0e540bb8bbe) (w 0x16602c8736817f 0x1a32061c2bd141d 0x2c2430640d78a2e 0x376005805908be)))) (q (q (q (w 0x35e3a58a6501ad 0x2c06e872910ee 0x1154433848681df 0x1a7c3a5874902ea) (w 0x2c44b83830a4a 0x3bc21f80370e1e 0x16404b80dd0e52 0x3765d3870e812f)) (q (w 0x3be00580cb0069 0xfbc28786ad09d9 0x2b641a682b107d6 0x164c3a6874917c6) (w 0x18a404b87510966 0x16439484c50d2a 0x3ec2ab866081ff 0xd541b887490f2e))) (q (q (w 0x1741d283e501f2 0x1c3c07787470c4a 0x143a8874d17d6 0x199c2c980a70006) (w 0x16407f84c50d4e 0xf6202ec00b012e 0x2ac1ef874b08aa 0x129412b834d0e8e)) (q (w 0x1d2424587170442 0x17439487510e9a 0x149434f86790bb6 0x14c02c809701fe) (w 0x12ec5f3865880a7 0x1a443518565051e 0x1a7c15882b30bb2 0x554143405d8a4a))))))) (q (q (q (q (q (q (w 0x2b841c0805d02b6 0x138c1ca405d88aa 0x14c39b409785d6 0x39c19586fa80a7) (w 0x149434f872701c2 0x3be00586b70d0e 0x10a414885bb0841 0x3842aa8083089a)) (q (w 0xdc38740f98016 0xd427d844281f7 0x117207fc00b006b 0x110a080c35b0772) (w 0x3fc080874707ca 0x14c02c84c50c52 0x1bf207fc7510ea6 0x41600581690192))) (q (q (w 0xc9433083a90991 0xd542108383078e 0xf941d280df0852 0x199c07381050e8e) (w 0x1d442a1865d098a 0x2c02980e10e52 0x116402380a481bf 0x3040538009022e)) (q (w 0x5a428985df08c2 0x14fc10984fb0dba 0x1ddc3b482030066 0x3fc06f87090016) (w 0x1ca40738751098a 0xce070805300b2 0x11e05580bd0175 0x1d42052c3df0405)))) (q (q (q (w 0x1da01ac00b006a 0xd43a940778016 0x1cba01ac05300b2 0x1d1c0808411014a) (w 0x1ccc3958713017a 0x296055805300b2 0x704321834708b9 0x10fc1de816906b6)) (q (w 0x2bc38387470de6 0x2ac391848d017a 0x23f440584428177 0x150c2fb81010e8e) (w 0x131431480a50176 0x14c01a80330a96 0xed432140c180b2 0xabc0ac8347098e))) (q (q (w 0x2b6422e880910da 0x177c20888bf0126 0x24e005816906b6 0x23f426a83370e3d) (w 0x2ec06080930e8e 0x13143148053014a 0x152c2a185f70156 0x24e0198059006a)) (q (w 0x22fc22e860107f1 0x1bd40b4835b0822 0x2f405787090e8e 0x24c39a8725091a) (w 0x16401a854b0156 0xce005803300a6 0xfd45e58a110701 0x1ca201ac4c50c52))))) (q (q (q (q (w 0xce39b80331732 0x14e27183550729 0x172049c1ed0571 0x1d243a586b70d0e) (w 0x290a02ec0330b02 0x269a052c0eb01d2 0x4aa05dc00b07ee 0x3063bd85ad0a06)) (q (w 0x1d34404894f0206 0x128405d40df84e6 0x8bc587870f01be 0x156c35640df8016) (w 0x1134038849d0856 0x203c41c84890672 0x1c3c315862f079e 0xadc5e284e10692))) (q (q (w 0x8bc3a580df0ea6 0x278a038c74d00a2 0x15d406a854f1376 0x10fc06785ab0b5a) (w 0xabc15b85170ea6 0x1c426286290692 0x1ca4019806f0e9a 0x15441f340718016)) (q (w 0xc141fb818481ab 0x145c3f540df8606 0x4aa07fc429087e 0x3fc203810184d2) (w 0x2641ef870f03c6 0x1d3405183e704e6 0xcc394807100de 0xfcc11f830880e3)))) (q (q (q (w 0x13e22f84f3009e 0x186c0c881a307e1 0x16bc42c40999006 0x183c39480990e96) (w 0x29207fc70f0a46 0x1d2c19f88590436 0x3fc3a9804f056e 0x4440ec80e101d6)) (q (w 0x1ca422f845b0386 0x148c30785430bee 0xcc3a480370e1e 0x11540318946809f) (w 0xfcc3a588091336 0x1ca40d6809907ee 0x86c06140638e1e 0x262c0de84030536))) (q (q (w 0x18c052c753056e 0xdc387804f00d6 0x1a7c394874908be 0xcc35b86870a4a) (w 0x116c0588206809f 0x172061c0330163 0x1ca422f85930132 0x30c03580a50a32)) (q (w 0x13c3a380370e1e 0x15c054404f8e52 0x145c06787e1087e 0x4ac13a8ae1055e) (w 0xcc139872904d2 0x28c12e80cb0012 0x2fac38740578e52 0x13c3a6805700bb)))))) (q (q (q (q (q (w 0x10fc060854e80af 0x2b841578517019e 0x15c13987290036 0x2c0198071009e) (w 0x1d3402e87290146 0x1012027c071009e 0x15443aa405784e6 0x266005816905ee)) (q (w 0x35c2f381ab13c5 0x1c3c394836308ba 0x1d4a051c033006e 0x1b3c36880a307aa) (w 0x148c39480370e1e 0x15a038c071009e 0x85415a86fd087e 0x9a417b85b50b0e))) (q (q (w 0x1ca4019805d0016 0x178403887790e9a 0x1ca426285230c52 0x2fac1c4404f809e) (w 0xdc031874880af 0xde22f85250d3e 0x1d1c0d683df0639 0x1bc35b8687006e)) (q (w 0xde5a88033009e 0x2c01b80570e99 0x2f40f5872880af 0x251a02ec7470e2e) (w 0x2c47c84ad0706 0x2b842df86e680c7 0x26ec577812b0506 0x1c624686fd087e)))) (q (q (q (w 0xe0c49489cd0b4d 0x115429e85410aa6 0x1bf421f80710e96 0x1ca424682210e92) (w 0x149434f80370e2e 0x2c0198057009e 0x19d458b403796a2 0xdc06a8b5080af)) (q (w 0x176027805d0066 0x19da038c00b121d 0xa5c29e845702e6 0x8843a984730a3a) (w 0x233a051c5250d3e 0x44435d816f1796 0x1a7c2a185f7053a 0x88429285db1792))) (q (q (w 0x16ac17281f6814b 0x5241718119087e 0x28c05280e114ca 0x1d1c373853b0e1e) (w 0x2f405a80b9015e 0x1204394875108c6 0x1fa051c7290442 0x302c2d68b0f055e)) (q (w 0x1f8423c86270852 0xc64394874b0dce 0x10441ee80e107be 0x2bc3a381690bbe) (w 0x28c0558021017a 0x10e40c240218016 0x1cc28988c507be 0x299423b874702d2))))) (q (q (q (q (w 0x1d44005854b01c2 0x1b9a010c0a30042 0x1ca43ce80af0502 0x1ce01085250bb6) (w 0x1d1c37383fb0821 0x1fe05580bd015e 0x5d408783db072d 0x27343a580e10102)) (q (w 0x83422981f1118a 0x5a41ad80d501be 0x1ca4587870f0046 0xa0458140818016) (w 0x1fc0408747002a 0x8c38b802100e6 0x1ce21f89a48043 0x88435d8b711799))) (q (q (w 0x14942ed817500ce 0x843a585230c1e 0xe4c11b407f8046 0x1da2040c1d10b0a) (w 0x229c12d40398072 0x13f409b81df03b6 0x8c1d680eb0072 0x183c29285db0e96)) (q (w 0x1ac47e80bd0a46 0x1c3c2a185f713ce 0x1cc37484228073 0x229a051c00b087e) (w 0x299c052c1df03b6 0x1c0427e813704b6 0x3ac03580390146 0x23f44f388e501c2)))) (q (q (q (w 0x1d2c0ba8067017a 0x1c3c03f835b0e8e 0x14942ed85430bee 0x14e434385230c1e) (w 0xe6010802308ba 0x3e403fc2810ecd 0x843b486eb09c2 0x149434f84c50d66)) (q (w 0x14f41d1838a8153 0x2a422a80c18a82 0x2e40578a0d0cae 0x3a4292869f017a) (w 0x14942ed879d0442 0x194c2c780008153 0x14f448c83a30716 0x2a43b184550a82))) (q (q (w 0x149434f85db0442 0x2a607480eb0042 0x10a42cb836d0a99 0x1acc25e83430846) (w 0x138429c8687098a 0xa5448c40c38016 0x11dc29285db0186 0x38405e865f07c6)) (q (w 0x1d343a587530016 0x8c054835b0e8e 0x84033874b08ba 0x155424a837e8153) (w 0x1bac15d85d300fe 0x30422a87630ed2 0x5e42e580010ca6 0x17fc110829d0336)))))))) (q (q (q (q (q (q (q (w 0x1314353802306b6 0x30e3a385250d3e 0x17945c8826d00d9 0x30a036c5d10bae) (w 0x152c05a80b9015e 0x1d2c22e80a911fa 0x8403385430bee 0x161416f883e8153)) (q (w 0x154c11d85050ac6 0xe0c21185ab06be 0xb8c21f8073052a 0x20bc039c0a30192) (w 0x14e4343845d0046 0x30e00580e10042 0xd5c28d89190059 0xd0c21484b90b2e))) (q (q (w 0x288c21384210646 0x150429e83830746 0x19e42ed822108aa 0x14e434385250d3e) (w 0x1194029402d8016 0x9b41c6843506a2 0x283458b86570cc6 0x197426286950cce)) (q (w 0x39c29c86870a86 0x12fa029c0e901d6 0xc3c12d84710142 0x149433c85db0276) (w 0x2841f080528143 0x1d1c05e89e70cbe 0x17dc011802d06b6 0x2c07085930a86)))) (q (q (q (w 0xb40398a66805b 0x6e422e80230186 0x38401085390d0e 0x554216402d8016) (w 0x3442e984951496 0x1bac03f8ba10e02 0x30422a84b50ec6 0x5e42e580010ca6)) (q (w 0x17fc110829d0336 0x131434a802306b6 0x1784292869f0bb6 0x302029c7470a46) (w 0x11540bc80010ca6 0x149434f8221053a 0x2d42a185f711fa 0x14a039c54b0172))) (q (q (w 0x152c05a80b9015e 0x17dc054802d11fa 0x8422e80670a86 0x6c016c0390e96) (w 0xe65b8825a8037 0x1c3c0118b711495 0x8400d85250bb6 0xa5405287b480a7)) (q (w 0x1ac01c87490e9a 0x384075804708b6 0x148c30785250bb6 0x1c41fc86e68073) (w 0x5a41ef84790852 0x2ac05787470822 0x17dc01c854b11fa 0xb401180530a86))))) (q (q (q (q (w 0x6e010801b0e1e 0x19a016c3ef0075 0x384023401b8036 0x2c5d2801a8073) (w 0x147405187688077 0x3845e68137105e 0x176c0ba86bb0442 0x1a1c291860f0a4a)) (q (w 0x962029c0210a72 0x176c011807f96e2 0x8402980390a4a 0x23f41ad87468073) (w 0x150c2fb80530072 0x1c3c010845d0046 0x244c3a5803b00ce 0x6e394800b0036))) (q (q (w 0x2e405a85cf0621 0x86442a4021817a 0x116c12d806b0446 0x162a01cc5250bb6) (w 0x72402081990baa 0x2d405c810d00ca 0x14e30f85c88077 0x1d243a8888514bd)) (q (w 0xe0c5b0865880cf 0x2c292869f0a82 0x28e00584228143 0x2312052c00b1121) (w 0x2c48b40a98016 0x30e005886c8183 0x2afa065c00b1445 0x2c18f40cf8016)))) (q (q (q (w 0x35e0058af681a3 0x2d3a06fc00b153d 0x2c05340e78016 0x3a600584b0814f) (w 0x31a064c00b0191 0x2c00f40c78016 0x3ae005820e803f 0x9da07cc00b0c49)) (q (w 0x2c1e640ff8016 0x41600587b28207 0x129a00ec00b0039 0x2c2ae41078016) (w 0x9e00580268213 0xe72086c00b06dd 0x2c07241138016 0x45e00588be81cb))) (q (q (w 0x144a090c00b1125 0x6e40c9400b8016 0x49e0c4870e824b 0x52a09dc56f0e1d) (w 0x14a4387413f8372 0x516564870e8283 0x1c3a0a3ca790e1d 0x6e443241499542)) (q (w 0x5360dc81e88297 0x1c3a081c1b90205 0x6e40d3414f8926 0x1160dc804482a3) (w 0x2ea0aac5730e1d 0x6c01940bb8372 0x56600d87368067 0x1c9a0b2c049070a)))))) (q (q (q (q (q (w 0x5620b3c01b006e 0x5920b5c01b006e 0x1743934165805e 0xc1421b416f8036) (w 0x2274077807282e7 0x59400d873b0e7a 0xde0b3801b006e 0x1dea039c3d30ec5)) (q (w 0x94c2c28081048e 0x1172040c16b02ca 0x594019808102de 0x11e41d3856081df) (w 0xcbc3d641678416 0x59c34b83710ada 0x2b8416182c50d46 0x6c39380330b02))) (q (q (w 0x5ac26286290126 0x3bc39a801b0e4e 0x3be0b2872d0e5e 0x20422e801b00b9) (w 0x1d4c0ac803302ca 0x18a40ac80ef0dc6 0x85405f405d898a 0xabc26f833f15f6)) (q (w 0xb22040c5ab0b4e 0x3ec02e40bf8432 0x67c0ee80be81df 0x187c570838104aa) (w 0x7643da40bf8a46 0xb040f0416782e2 0xd3c5708381017e 0x16042c9805d0a32)))) (q (q (q (w 0x59c2928679026e 0x1cac01985230c1e 0x594396801b0e4e 0x59e17b8692817f) (w 0x594129845d017e 0x57c0a540bf8066 0x52e24d850d08fe 0x2462b680910701)) (q (w 0x52c117863d07be 0x1c9c07780bf0936 0x1740b282530036 0xdc0b340bf8066) (w 0xcc0b2825308ba 0x1cf435e8080806f 0xf7c04885390d0e 0x52c11782f70c7a))) (q (q (w 0x2fc07780370936 0x1740b282530036 0x1b1c01440338066 0xcc3a940378e86) (w 0x1ca426286290dc6 0xb1417c403382b2 0x206183817280bb 0x562019c0330e2d)) (q (w 0x6e00d8033009e 0x1d4a019c4a10175 0x6a027c6fd0682 0x1e400d4091851a) (w 0xb440ce821e80f3 0x18fc55840bb8036 0x2ec03d8b73143e 0xaa205dc01b05a2))))) (q (q (q (q (w 0x11540508215176a 0x87a050c7490036 0x6c0b680a10546 0x2782050c74b0e6e) (w 0x65c21f80c9044e 0x6c07982db01ca 0x12405d80a0817f 0x17d2050c01b033a)) (q (w 0x6c26f877f176a 0x15e40f682428193 0x122c04b80c9072a 0x151434484c50d2a) (w 0x1d343a8874908aa 0x2ec050874b0e6e 0x10043be40978092 0x57429a40a18ece))) (q (q (w 0x1314353876f0ee2 0x1a2422a83968177 0x1d2c064c7490a8a 0x5b406480ba81cb) (w 0x3be50a801a8177 0x116c042817b0985 0x6640e680610222 0x1274096801903ae)) (q (w 0x115424586a51202 0x148c3d884c50d2a 0x1d2404885450cf6 0x1d2c3a8874d0192) (w 0x6602480970176 0x25e3a984010e91 0x6c00c819d127d 0x6c03d893e8177)))) (q (q (q (w 0x4ec04e80de80f7 0x32600d8a13055a 0xae39280af0055 0x4438b80b500d9) (w 0xdc43de870080db 0xf4270806d01a6 0x131434a8667012e 0x2bc14086ee80db)) (q (w 0x152c015806d0e3e 0x1ec06480e10222 0x1ec43a580bb01de 0xae00c80490a46) (w 0x6a036c2290035 0x61c00d407b85aa 0x34e0c7801a8177 0x6a09dc22d0035))) (q (q (w 0x3d400d40f781ee 0x3ce079801a81eb 0x6a0acc2a50035 0xb3c00d415d8542) (w 0x596153801a82bf 0x6a0b3c2ab0035 0xab400d416b8552 0x5ce048817c82df)) (q (w 0x6a0bac0910449 0x49c00d4179833a 0x5f6168801a824f 0x6a0bfc2cd0035) (w 0xb5c00d4181853e 0x616151801a8307 0x6a0c3c98d0035 0x15ac00d40c18182))))))) (q (q (q (q (w 0x62e4bf801a8313 0x6a0c6c0910985 0x2b9400d418f9162 0x35e06b801a8323) (w 0x6a0c9cadb0035 0x2d1c00d4195909e 0x39e073801a832f 0x6a0cec6830035)) (q (w 0x1d400d419f96e6 0x68e1c3801a80eb 0x6a0d2c5f50035 0x84400d40ff81fe) (w 0x6ae48f801a834f 0x6a081c1030035 0x7400d41ad849a 0x53e0a7801a803b))) (q (q (w 0x6a0d8c66f0035 0x166c00d41b38b7a 0x6de165801a836b 0x1b5a0dcc6030035) (w 0x20d400d41c18122 0x72e4d5801a8387 0x6a007c00f0035 0x11400d410d821a)) (q (w 0x16e02d801a808b 0x6a0e7c2490035 0x23bc00d41d393d6 0x76e228801a83ab) (w 0x6a0efc2d90035 0x2442db401b816e 0xee048803a816f 0x12a2048c0490e95)))) (q (q (q (w 0x10ec40485a307e6 0x4820f0c0a302d6 0x16b4055843b0826 0x78407081850a96) (w 0x4860c881db0472 0x165c39b851f0701 0x4ac09081090852 0x196426f83430322)) (q (w 0x1d240b68455090e 0x20404881790056 0x2063a680190092 0x24404080970e99) (w 0x15c39b408182da 0xfc0c881a5055e 0x1154243865909be 0x148c3d881110022))) (w 0x324070854b016a 0x1fc7170e92 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(5,120960708722802),(6,129672494667138218672177162),(7,16980295873),(9,47832447107086),(10,5906292758),(12,9150666050926558470190),(13,1139511322582794408),(14,1499250),(15,118761685377159),(16,324298209524637706),(17,1581239),(18,1058472920454586482),(19,76171477238713925323776114),(20,70730646814484620961644594),(21,8855473089409966825518),(22,8121098313),(23,1974507),(25,9187519004480523280431),(26,4612230989719581900815),(27,623996741834759925529190072370),(28,284758549830665695489943715862),(29,3911173644627768205335),(31,2821383227736161388455494532022336489336979498),(34,9335106449724656681007),(35,84670046199831),(36,1925166),(37,1135012669683376192),(38,238),(39,16912711768),(40,1925351),(41,1950115267191627798),(42,1139531665762771132),(44,1892544),(45,6936439672716134629390),(46,309518863618569940569451634728),(49,7505108120034717828284770050531426),(50,463901001343385614),(51,111834936590385507417808946),(54,12282405043),(55,1974503),(56,129207381934285),(57,8855491124144945102947),(58,106114483224721),(59,1053963273177809030),(60,16980492481),(61,16980091061),(63,11438017253673466716182),(64,8855473083361914675246),(65,563016481593196636),(73,175929444278313),(75,9298194904293412003882),(76,1139547610359193714),(77,124259243548786),(78,950359589014364275),(79,1892398),(80,623996741686690534649171370026),(81,14765605018),(82,118211594215559),(83,1117024664419754118),(84,14094540954),(86,136903627317395),(88,136901479292942),(89,747788327763868571996120236046),(91,11807294344397840605202),(93,15772000427),(95,139104865312925),(96,14094516363),(97,139102315430088),(99,128657626120331),(100,8633895975097075654702),(101,139102315413658),(103,7969961829223346929810),(104,1035946125889290374),(105,15771984011),(106,1139547610426302578),(107,14765670557),(108,1035946122064060530),(109,1139547611097399479),(110,792727002435403815),(111,128656954572938),(113,224852074258438),(114,9298240005718479364138),(115,15772303499),(116,909811793030471702),(117,118210990121095),(118,1810512),(119,12953403549),(120,1396179110094872614),(121,1286299),(122,1269907),(123,1269899),(124,8634040081488521805939),(125,1974318),(127,15704711315),(128,136901479989416),(129,15704678447),(130,1135019269840666778),(131,963881381267652723),(133,136355549724816),(134,114861308999722206988427362),(137,9298212972024745787548),(138,623996742056138868812214173756),(139,118211594494102),(145,222104838832168),(146,1053936882281431087),(147,11476754478),(152,139104395567159),(153,13208413748962376736809),(157,98415552807026),(158,14020088508102268690461),(159,71939609680754869359657007),(160,106114953125934),(161,100616522227758),(162,765704855117422638),(163,824256598612434990),(164,968374537145081902),(165,9187564043226314096687),(166,623997044324487282064853745711),(167,11946516526),(168,579418808837617502599097942063),(170,6383339152709354840110),(171,891425031574052344718489616454),(172,12013887643),(174,12685041819),(175,12953559197),(176,9150553451042148909206),(177,16107307096),(178,12617924778),(179,12617859226),(180,14430134386),(181,12617924762),(183,11946770586),(185,1342130966025822218),(186,1378131176279400466),(188,11611234350),(189,58830448975883),(190,16980123837),(191,12953559213),(192,12685041835),(193,12684992669),(194,12684976283),(195,129205569691802),(196,136904365744242),(197,139101174317210),(198,1697298636805591089158),(199,106114483306650),(201,16979935389),(202,1482906),(203,100617327837352),(206,139104597409985),(207,139101174382762),(209,76473708774696121416556696),(211,100616723824797),(213,106114818744474),(214,132507191648370),(216,819748601005752435),(217,132504104444049),(218,106115020046450),(219,106115020177522),(220,139101174382746),(224,1992482575180009390086),(225,12953469085),(228,463901001410535438),(229,139104395952301),(230,792727004046802990),(231,66497856874319423049252979),(232,1139547610090717298),(233,1139516819335487633),(234,100617327558790),(237,14430060691),(239,139099832139930),(248,129208120270962),(253,16644751542),(267,9187519001731743850610),(270,307043890308155370335036063782),(271,76473708756678421285011571),(277,30239120113686),(279,15705333875),(282,1017931725500735602),(284,819754100241612915),(288,1139547609688113266),(295,134705409581170),(296,157788307914781),(306,1441214007528095791),(322,1139543212648112304),(323,517972787999858726),(348,21475369008),(351,114852565094406983399596061),(361,1053960520640577650),(366,37783101309053562094321711),(368,16980091053),(374,23623073880),(376,4169256924873861939225),(377,1499200),(378,175926223011888),(379,139104933027954),(395,138548934615101),(397,139104664330354),(406,206716307144792),(409,1135024764311765072),(410,1573053),(414,134704738697353),(416,8389328925),(421,1693419988130267224),(434,8634112154473641828406),(436,8154384215269987958920),(441,21476384833),(442,1121514514984001650),(443,132505379938449),(445,138554573144173),(447,206716307144808),(448,532528),(450,16106659887),(463,1468222412562161670),(471,1135041810433212531),(475,118761685311602),(491,47833118335023),(499,1139547610426310770),(502,1837530776347484185),(504,1139543212648005808),(505,136903762043084),(506,1441220608355999797),(508,119311441690777),(510,136903761952921),(514,9335174018562608398450),(520,118761685434482),(522,1139540461721452699),(527,19194306586),(545,139096341807169),(548,9298276037809067155484),(549,124259243802738),(550,1711436585663037500),(551,23623073872),(557,180238),(559,15436898419),(560,118211057238130),(567,108208048433055081739894822),(569,138555109056627),(571,8120885270),(572,753752),(573,1139543209829310579),(579,517973337956999210),(583,113652235457531251960594505),(588,15053083657681976754216),(597,2957639),(599,1139534964968824946),(603,136904366006386),(607,47834259308566),(610,413),(621,9150454358654194024600),(622,1540331134025130066),(627,16175161559),(628,1585335796432035869),(629,33853944816841031007174696),(633,132506923581645),(657,432),(658,420),(659,9335174016363585175666),(671,1135043459901522009),(673,428),(674,424),(675,124259646742642),(677,213014),(687,9335174030109561127026),(689,63779392602162),(692,124259243827314),(696,517972787932479526),(701,63779392733266),(702,118761685926038),(706,1139547610090455154),(708,134155586953330),(710,118207097659506),(715,753744),(718,9335169523759611019379),(724,626472622134709627167352127603),(728,626472622134709627167352168563),(739,118208976740466),(742,13651153631026661179442),(746,222652312666118),(747,224851335921670),(749,3449143),(751,118207835979890),(753,4362567728),(756,26391433527334),(758,1918673077040220094479),(759,3383583),(761,1585405623943790679),(763,3514655),(766,170434436194342),(770,3186987),(775,3547439),(776,3186995),(778,3383607),(779,29058670640),(780,28110587807869520008265734),(781,1139543212648317098),(783,3547447),(785,13208332681418425950255),(793,3547457),(796,3219787),(801,968390482211733654),(805,3318099),(807,4464634540572782411798),(812,58830449360938),(814,3514711),(822,8389361752),(828,3449191),(829,3481959),(836,3481963),(845,11142698173774585741350),(847,3449203),(855,869298094189404320),(858,563016481593065532),(860,7261682063566002567025611843829807),(863,136354006147224),(868,292764215704682518),(880,117659959230487),(882,307042983687456023622700843014),(940,157233317101585),(957,9335174029561348718773),(969,1117012018828288152),(971,13872496542763753201752),(980,544999334170386520),(984,3547423),(986,11142297321521979711530),(990,8389263389),(1003,9335137999664885547210),(1006,3514721),(1008,10537361542),(1011,12953419929),(1014,3481903),(1021,1080995317913796655),(1028,16980353224),(1029,1117010367546597430),(1041,9298239982621621100591),(1044,13208413754460270542886),(1065,1918659564040838266886),(1066,32340684347767820887670790),(1082,1071985919098724522),(1084,139104932995265),(1089,16107307089),(1102,8634112159971199967296),(1129,30239925387278),(1141,30239925420054),(1150,157236001693722),(1182,136902151143596),(1189,1666430276203339874),(1192,1139547610761756872),(1208,16175128791),(1231,132503232192657),(1249,9335151511563211907253),(1253,157233853972505),(1261,819738705199775883),(1265,136901480054956),(1267,157236001693710),(1284,238050106335270),(1287,1747432393037717551),(1288,1819489987075645487),(1308,6125438744705404038538038238920710),(1313,31131758528153741401669642),(1316,9150620988537844391975),(1318,132504104632497),(1326,213858702778378),(1328,9664061455),(1338,29058351118),(1368,9335151511563211866284),(1388,21475369020),(1392,532540),(1399,139104932823221),(1408,136353804386393),(1409,14362542169),(1413,118761685827734),(1422,13208386729564038815782),(1434,819740354534367366),(1451,118211594469526),(1457,16711606444),(1464,126456051392551),(1471,136901278662809),(1477,222659493994568),(1480,224308761436232),(1505,1693419988130340967),(1507,891425031574052344718489354278),(1509,222654258888719),(1513,1121513967912927255),(1521,8120705072),(1525,7583834159),(1527,1010267275345448851108805279782),(1536,8389140509),(1537,819740902477537334),(1541,16912711773),(1546,108203104088588605979025455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6640cd85e30e6d 0x2241b2854080af 0x632048c0b5010e 0xfc01ec03d00ae) (w 0x1ec408880110e96 0x3842a580910a46 0xfe292869f0192 0x1bbc1fd80eb00c5)) (q (w 0x2447e80af0e8e 0x152c01f871f00e6 0x149434f85230f62 0x32407a80f701c2) (w 0x1d2c01e8096807f 0x1ec40888011007e 0x3842a580910a46 0xf6292869f0192))) (q (q (w 0x1cfc3bb8c010e05 0xfc06480f3007a 0x12400c802b0102 0x112c0ac82d28033) (w 0x6409381fb0057 0x2ac201ec04908ba 0xfe17b85850302 0x1d2c08684690e91)) (q (w 0x12fc3a687531412 0x23f407080df0706 0x1ec426286b3017a 0x1c5c2a286890a46) (w 0xfc093802b0e8e 0x12401e845d02f2 0x9c004402b8032 0x1d42013c169046a)))) (q (q (q (w 0x131435387491786 0x1d342c480990aa6 0x104c0ef403d88ba 0x13741ef82410a4e) (w 0x6240e8865d0706 0xf43a381fb0a86 0xac00c804908ba 0x202402a80c2807b)) (q (w 0x37201fc1170c86 0x151c063405580c2 0x16240b480270afe 0x60c5bf40578ad2) (w 0x2a400180cd0226 0x5a40b382d30bbe 0xedc1ef804e80c3 0x18407980f70276))) (q (q (w 0x112c2b48057096e 0x64024845d046a 0x96a031c03d0056 0x1ec405e89e700aa) (w 0x50438b80558c3e 0xbd439b4073842a 0x1c52040c2af03ae 0x1cc040805515c2)) (q (w 0x59c0b782af042a 0x1ec45e9810e80ab 0x300c38a40738a46 0x3cc03988fd0e4a) (w 0x18a43a3805501c2 0x62429187b1098a 0xac01e806303f6 0x6600c804908ba))))) (q (q (q (q (w 0x8542a084550e91 0x3e406f81490706 0x1a7c0538005024e 0x61410f402b8a4a) (w 0xf60bc874b0056 0x282015c02b0e95 0x13c3a5853f057e 0x56407981490892)) (q (w 0x1314359803d0056 0x74053816d0e9a 0x58a015c0190092 0x52413881451602) (w 0xb8400d403d814e 0x1d2c09e853e8037 0x6c08a8449009e 0x52415780f3007a))) (q (q (w 0x1d34011816502de 0xf605384c50d66 0xe0c2a08ae11139 0x8c0b380df055e) (w 0x73202ac5250d3e 0x1ec420f40638b62 0xae401b40738a46 0x1cc0e6806303ae)) (q (w 0x3840ae84c50c52 0xf410a806d00aa 0x8c05380030286 0x12400c802b003a) (w 0x9cc0bc81008007 0xcca015c0190006 0x51c00d81551106 0x245b181430292)))) (q (q (q (w 0x5bc0a780f504e6 0xac13981a702ca 0x59a00dc0190006 0x12a01bc023066a) (w 0x75c0d782b90b5a 0x1cc2cb81cd0852 0x7540a181551106 0xdc07080f702ba)) (q (w 0x69c01184c50c52 0x9cc00d81970056 0xe07d80190006 0x2974010867f02ad) (w 0x6e12282388033 0x17dc08880110a95 0x27c00140118a86 0x1fb453080b28007))) (q (q (w 0x14068402b8a8a 0x3c11c809d012a 0x7c1b440378372 0x41c08280a30d7e) (w 0x8e400481ab0062 0x9f410484d101a6 0xc0b680370056 0x7e02680bb0256)) (q (w 0x1d1c58086e101d1 0x4ac13e801f03b6 0x1fec02680bb09a2 0x5200fc003009a) (w 0x2ec49e402b9606 0x5b401b80e5003e 0x1b845808014803f 0x254068874704fa)))))) (q (q (q (q (q (w 0x2740d8800502de 0x7c0c3816f0256 0x1408181b0800b 0x24f2002c01f0006) (w 0x1600f8005031e 0x5600183850e6d 0x7e2ce81a90b51 0x442002c0050029)) (q (w 0x1c52018c45b0076 0x1c092403797d6 0x11ec526823907e2 0x1e0c581b902fa) (w 0xa201dc02f0009 0x2e442a82190ab2 0x15c410e80390122 0x1cf435c81370922))) (q (q (w 0x19ec39d87430e2a 0xa6292869f0a8a 0x19fc2ac849706fd 0x110c52e885307de) (w 0x137c04884bd0086 0x6ec2ce845b0222 0x1d8415781d9037e 0x4d40978ad917c6)) (q (w 0x150c2fb8a49026e 0x1a2426286a70c52 0xc292869f0a8a 0x9541118bca807b) (w 0x8742b840439422 0x19402187b48093 0x176c07885450fda 0x77442a40438a4a)))) (q (q (q (w 0x72401880910172 0x1a7c2a185f708b6 0x12e29285db01e2 0x12e02581bd0701) (w 0x2f2c0e340438086 0x88c50880b910aa 0x9545f1815304b2 0x10c3b387610256)) (q (w 0x1464098803d01e2 0x14942ed85450fda 0xdcc2ce403d8006 0x1314314848709be) (w 0x1560dd86168087 0x156430980b70a79 0x24400b88550002 0x131431481bd08b6))) (q (q (w 0x1c740bb85250d3e 0x154236849108e2 0x151433d83650a46 0x1c7402183810e36) (w 0xc01e871b0e46 0x1c2c9803b0052 0xa12000c003000a 0x254439b838103ae)) (q (w 0x19fa014c4f309e2 0xe40bb8bc714ba 0x188c095821d02a6 0x1cf444e81370262) (w 0x164c28c873b0e2a 0x1d2a01cc5450cf6 0x4dc02581370092 0x1b9201ec5930e92))))) (q (q (q (q (w 0x121c32c813906a6 0x10e2a287ed038e 0xa401c803d0e2d 0xc00380010b02) (w 0xc2000c00508be 0x962003c5430bee 0x3c45f18a0f14ba 0x1a429285db0e6e)) (q (w 0xcb4197805c8053 0x18a43538ad906fe 0x175409981228063 0x2e40bb817108aa) (w 0x116c03280070122 0x3c434f85450cf6 0xe629285db026e 0x121c2f481a10bd9))) (q (q (w 0x1154111813310aa 0xe4035874b00ce 0x176c2a2867b01e2 0xc09b85250d3e) (w 0x5dc2eb8bee8073 0x19404880b902b6 0x149434f845b0392 0x151433d813708da)) (q (w 0x1d2401c8750807b 0x11341ac86188073 0x23c0e0823d0d6a 0x4e400b85708097) (w 0x116c088817b0096 0x14f435985430bee 0x19ec24785250d3e 0x12e26286a70a8a)))) (q (q (q (w 0x401d80390e2d 0xebc185846e8073 0x1d1c1f9857d1616 0xc09b80ab017a) (w 0x176c2a2867b04b2 0x1d2400181370a4a 0x1401c84f30002 0x115401e400188be)) (q (w 0x6412c4007800e 0x115460a85710652 0x4dc00380690e96 0x151433d85810a32) (w 0x1d2400185250bb6 0x600280390002 0x1262002c17f02d5 0x5c194815b0bae))) (q (q (w 0x1e2b88287038a 0x60ca80010e2d 0x4a4022824b1385 0xe619480208033) (w 0x1ea441483270041 0x9e43a684730ea2 0x151433d8749026e 0x17dc08880690a96)) (q (w 0x4070802f0a86 0x4aa010c7170006 0x20a201dc27f00ea 0x11cc3a88797073e) (w 0x4742eb86450076 0x4dc3a686d10dce 0x23f405780b50e92 0x131435380110042))))))) (q (q (q (q (q (q (w 0x1d642a585450cf6 0x150c2fb811100d2 0xc00080e1005e 0x155401840218e2e) (w 0x1cec5f587628063 0x78c0498a38807b 0x1cdc3a680f104ca 0x4405a803d026e)) (q (w 0x8400080e10a96 0x15143f684c50c52 0xc01785250bb6 0x4401b871e8023) (w 0x460108003005e 0x13c43eb81850829 0x8622f850b0c36 0x5ca01bc11d03a5))) (q (q (w 0x1cdc34d82650336 0x1b9c5e58609006e 0x1a45b8874d0da2 0x2bc05a87590222) (w 0x152c2fb86290fda 0x842a184c50a8a 0x12cc00080e10006 0x15c2008c7170022)) (q (w 0x4dc3a58c150072 0x152c2a2867b0e92 0x150c2fb811100d2 0xc00080e10022) (w 0x6fc5f140018e2e 0x4639b87510052 0x400180150296 0x3840dc4021845e)))) (q (q (q (w 0x2bc12b810f042a 0x1ec430f80370dce 0xc010852314c2 0x27401980ca8043) (w 0x640c581b9003e 0x1d1c070801502fa 0x116c3d880bd0222 0x1bc11780030a46)) (q (w 0x14438b80010042 0x144000401f8002 0x77401887748043 0x13141c0882303c6) (w 0x13a43a3402985de 0x6c002812a8063 0x1cdc13f810304f2 0x444070874d17d6))) (q (q (w 0x8400185430bee 0x6e13c803a800b 0x272c07183ed0f79 0x46c37386fd009e) (w 0x2fac39b801b023a 0x2984035874d0ea6 0x150c2fb801f000a 0x4640e740058006)) (q (w 0x10a407e82af0dfa 0x1cdc3738083089a 0x1d4c1bd84730ea2 0x116c08880af01c2) (w 0x131435985430bee 0x6e00184630052 0x3f437e811b039d 0x10a40018a6101c2))))) (q (q (q (q (w 0xb45c84029855e 0xa42a580b50bae 0x443a6806b00d2 0x13143598473089a) (w 0x1d4c3a8837b0106 0x7c00080050036 0x1d1a002c0030042 0x150c2fb89e712e2)) (q (w 0x1bf44b880308037 0x440d987530ea2 0x140a6801b14c2 0x1f74117801f0002) (w 0x1c5c01080030a86 0x1605f81928003 0xc0118beb0e6d 0x15ea008c74d0002))) (q (q (w 0x1ec3bd401b8096 0x863fd804c803f 0x278a014c06f0021 0x11e421481cb15de) (w 0x4400080db07be 0xca42558310805b 0x6fc2b88b1d178e 0x252a018c45500d6)) (q (w 0x4b452182630ab6 0x2ac042817b000e 0x774018845b0222 0x150c2fb845503b2) (w 0x1a7c33c85230c1e 0x18e434040078a4a 0x19645e384e5068a 0x1a40de81bf090e)))) (q (q (q (w 0xe040ee80070162 0x1d4c29284550cf2 0x146417987490e96 0xa4016802f0b02) (w 0x1e00880010006 0x1732016c173038d 0x116c01a808d0116 0xc6292869f0a96)) (q (w 0xce04380890ac5 0x4201bc2f30001 0x156442a4039805e 0x15c410a80170a7a) (w 0x10c0b681bb02de 0x2140bd81d903ba 0x116c088861701c2 0x1a7c2a185f70a46))) (q (q (w 0x12200bc4550a4a 0x5c1c081bd037e 0xe43a487510e96 0xa400180110a32) (w 0x20a00bc037000e 0xe2c17f83a109d6 0x192c30881750b9a 0x7640ee8a11141e)) (q (w 0xe631983f50c2e 0x283c52186050059 0xb6307861703b2 0x14f41e084670695) (w 0xe40e381750b9a 0xb450780410c22 0x150c2fb81110c2e 0x1a7c26286a70c1e)))))) (q (q (q (q (q (w 0x148c31983f50a4a 0x6a016c0310066 0x6e2aa802d08aa 0x6c01880330069) (w 0x164c3a4875108e6 0x1c0148037002e 0x146400082530006 0x57c35740018022)) (q (w 0x4fa003c1c301de 0xc28881f1062a 0x2dc417840118002 0x6e000801c802f) (w 0x1cdc37380170e2d 0xbc3a6800300a2 0x406a40178036 0xb4c07f89da8053))) (q (q (w 0x8ac070802d8bbe 0x1b9c38b8b71015e 0x16400180170002 0x1854034800c802f) (w 0x2c0c03f80130c3a 0x1b84373871716e2 0xc02c80170e8e 0x1622006c01b0e6e)) (q (w 0x3c03c819d0982 0x4dc2fe81608027 0x1c5c00987490636 0x148c30f800302d2) (w 0x8c288800f0132 0x4e006800100f2 0x544241824f033d 0xcec066858d014a)))) (q (q (q (w 0x10243c983d1067a 0x33c08f81610d7e 0x40c002816901ee 0x6426d8023005a) (w 0xa40d1831b0006 0x1e4286800f02fa 0x5e0098001001a 0xcf402f858d00f9)) (q (w 0x267c09d83770d7e 0x3dc08f80cf0262 0x5a438b85890896 0x26c011802d000a) (w 0x21e426d800f095e 0x3403c81ad02fa 0x5c3fd845d0002 0x4c00680790006))) (q (q (w 0x1184266809a800b 0x10441db80cf166a 0x40b4800d0046 0x14c33882ec8027) (w 0x10a43738003015e 0x4c1ef83f300e2 0x13402881690e92 0x14c3a440138002)) (q (w 0x1c5a00bc0030a46 0x4e00680230026 0x19f4236848b0ea1 0xc09b80af00a6) (w 0x1d2401384530dce 0x14011816901ce 0x34017874d00a2 0x8c38b80130002))))) (q (q (q (q (w 0x5c38b4013801a 0x3401180130dc2 0xf7c128401380a2 0x3cc067810f0dfa) (w 0xb4081816901c2 0x3401180010006 0x1600287530026 0x2bc002802b0e8d)) (q (w 0x3401187170dce 0x360db812a800b 0x5a407383b70011 0x2f400b40138002) (w 0x5427380178e8e 0x400e871700a2 0xfe421d8070802b 0x40b480d90026))) (q (q (w 0x34c43a4019800a 0x12bc00880090612 0x40f880250136 0x10ec20240118a22) (w 0x7c1f383fd0506 0x2a00ec0050002 0x7e0798001042e 0x74429383ff0abd)) (q (w 0x40c480050262 0x302c16e8752804b 0xc3a6874b062e 0xa00ec06f003a) (w 0x7400f874707ae 0x7e0108002803b 0x1dc060835d0889 0x7e00e801e8043)))) (q (q (q (w 0x2b422580210275 0x12dc002837502d2 0x171c03040218002 0x112c01087e10276) (w 0x6240028375015a 0x5c000845d096e 0x7422e801f004a 0x7638b80150e6e)) (q (w 0xfa00fc4770e85 0x86055804702ba 0xddc005859f0a65 0x298407081d70912) (w 0x234c47586c90c9e 0x12bc0018b710ea2 0x112c10a85890aa6 0x8400a845d0002))) (q (q (w 0x422584af02d2 0x1cdc1c2801508ba 0x5c02c8003003a 0x7a005c71700b2) (w 0x5e00180bd07ae 0x28441e3830d1715 0xfd406b86170706 0x197431484290dee)) (q (w 0x1314291866d0682 0x1c9438d880b0a86 0x1d1c00b87150e46 0x1174000800b00ae) (w 0x7402c80150006 0x171c0c5400b8036 0x2c007800101ee 0x31418c8b56802b)))))))) (q (q (q (q (w 0x5a400a8009002f 0x4400280030206 0x2c00780230002 0x2c00c800e8023) (w 0x31409d40198022 0x5a400a844b007e 0x4257817d000a 0x6422e800b001e)) (q (w 0xa04002400f8022 0x6d409540118016 0x56005800101ee 0x1d400a81250019) (w 0x474000800304fa 0x3602880050016 0x5c00480ed018d 0x144081800502d2))) (q (q (w 0x1bc00688830006 0x34008810b0002 0x1f9c005400d80de 0x47403a4015800a) (w 0x5600a800b000a 0x199c37e8433089d 0x5e53089e70bde 0xc2c53a867d0c45)) (q (w 0x3140548b5701c2 0x9c00483f908a6 0x36407387490026 0x14000871702d2) (w 0xc00a8a61001e 0x2c011800d0022 0x57c02d87488013 0x220c5308017017a)))) (q (q (w 0x340058003002a 0x1d1c00787530e2e 0x2600580230012 0x4e33887b113cd) (w 0x2c0028119000d 0x3c00985f2800b 0x1d1c001801514c2 0x24002801109ce)) (q (w 0xe00580230e2e 0x131433380050be5 0x117400880570e8e 0x3c0018001001a) (w 0xb0046 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h79 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1218,(R Z2270 u112 112),Z3495⟩,⟨Z405,(R u92 Z1439 92),Z2643,Z3794⟩,⟨Z713,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2795,Z3955⟩,⟨Z1052,(R (R Z2062 u103 103) u112 112),Z3071,Z1052⟩⟩,⟨⟨(R u65 Z126 65),Z1248,(R (R u109 Z2325 109) u125 125),Z3591⟩,⟨(R Z484 u2 2),Z1479,Z2681,Z3848⟩,⟨(R (R Z827 u79 79) u112 112),(R (R Z1798 u97 97) u103 103),Z2878,Z4047⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3221,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1305 18),Z2374,Z3642⟩,⟨Z542,Z1512,Z2727,Z3884⟩,⟨Z950,Z1850,(R (R Z2938 u59 59) u61 61),Z4076⟩,⟨(R (R Z1151 u31 31) u55 55),Z2174,(R u63 (R u48 Z3270 48) 63),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,(R u92 Z1375 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3745⟩,⟨Z618,Z1541,Z2755,Z3923⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),(R Z2989 u50 50),Z4153⟩,⟨Z1190,(R u48 Z2224 48),Z3339,Z1190⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1225,(R Z2275 u112 112),Z3524⟩,⟨(R u1 Z421 1),(R u92 Z1444 92),Z2647,Z3806⟩,⟨Z722,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2805 u114 114),Z3960⟩,⟨Z1063,Z2080,(R (R Z3094 u28 28) u59 59),Z1063⟩⟩,⟨⟨(R u65 Z130 65),Z1262,Z2329,Z3614⟩,⟨(R Z509 u66 66),(R (R Z1496 u95 95) u125 125),Z2693,Z3860⟩,⟨(R u82 Z910 82),(R u34 Z1802 34),(R Z2884 u55 55),(R (R Z4053 u39 39) u103 103)⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),(R (R Z3225 u125 125) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1322 82),(R u48 Z2446 48),Z3665⟩,⟨Z554,Z1525,Z2733,Z3900⟩,⟨Z963,(R u109 Z1887 109),Z2958,(R (R Z4108 u39 39) u103 103)⟩,⟨Z1156,(R (R Z2193 u47 47) u59 59),(R u63 (R u48 Z3274 48) 63),Z1156⟩⟩,⟨⟨(R u15 Z314 15),(R u92 Z1424 92),Z2610,Z3759⟩,⟨(R u15 Z630 15),Z1547,Z2768,Z3929⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z1949 98),Z2994,Z4157⟩,⟨Z1197,Z2233,Z3434,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1229,(R u109 Z2307 109),Z3553⟩,⟨(R u65 Z440 65),Z1453,Z2656,Z3817⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R Z1768 u33 33) u39 39),(R u127 Z2843 127),Z4030⟩,⟨(R Z1070 u81 81),Z2093,(R (R Z3118 u123 123) u128 128),(R Z1070 u81 81)⟩⟩,⟨⟨Z173,Z1274,(R u48 Z2344 48),Z3618⟩,⟨(R u15 Z519 15),Z1501,(R Z2699 u114 114),Z3868⟩,⟨Z924,(R u98 Z1826 98),(R Z2910 u128 128),Z4062⟩,⟨(R u82 Z1119 82),(R u98 Z2152 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3701⟩,⟨(R Z561 u79 79),Z1530,Z2742,(R (R Z3906 u39 39) u103 103)⟩,⟨(R Z967 u81 81),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),(R (R Z4112 u39 39) u103 103)⟩,⟨(R Z1179 u95 95),Z2205,Z3321,(R Z1179 u95 95)⟩⟩,⟨⟨Z332,(R u92 Z1428 92),(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨(R u109 Z653 109),(R (R Z1628 u28 28) u31 31),Z2781,Z3937⟩,⟨Z1027,(R u48 Z2028 48),Z3001,Z4161⟩,⟨Z1210,(R u48 Z2242 48),Z3462,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1239,(R u109 Z2315 109),Z3575⟩,⟨(R u65 Z449 65),(R (R Z1470 u31 31) u61 61),(R Z2673 u50 50),Z3830⟩,⟨Z815,Z1792,Z2859,Z4039⟩,⟨(R u18 Z1077 18),Z2106,(R Z3199 u61 61),(R u18 Z1077 18)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1285 u81 81),(R u109 Z2362 109),Z3633⟩,⟨(R u15 Z529 15),Z1506,(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨Z936,(R u98 Z1837 98),Z2932,Z4068⟩,⟨Z1129,(R u98 Z2161 98),(R u63 Z3266 63),Z1129⟩⟩,⟨⟨Z287,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3716⟩,⟨(R (R Z590 u16 16) u28 28),Z1535,(R Z2750 u125 125),Z3915⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),Z2969,Z4120⟩,⟨Z1184,(R Z2220 u123 123),Z3328,Z1184⟩⟩,⟨⟨Z388,(R u92 Z1433 92),Z2633,Z3787⟩,⟨(R Z665 u79 79),(R u92 Z1643 92),Z2788,Z3945⟩,⟨Z1043,Z2056,(R Z3013 u114 114),Z4165⟩,⟨Z1214,Z2258,Z3467,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,(R Z2271 u112 112),Z3496⟩,⟨(R u1 Z411 1),(R u92 Z1440 92),(R Z2644 u123 123),Z3799⟩,⟨Z718,(R u98 Z1735 98),Z2799,Z3957⟩,⟨Z1053,Z2064,Z3085,Z1053⟩⟩,⟨⟨(R u65 Z127 65),Z1251,(R (R u109 Z2326 109) u125 125),Z3596⟩,⟨Z486,Z1481,Z2682,Z3849⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R Z2880 u55 55),Z4048⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3222,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2375,Z3644⟩,⟨Z546,Z1513,Z2729,Z3885⟩,⟨Z960,Z1852,Z2946,Z4077⟩,⟨(R (R Z1153 u31 31) u55 55),Z2179,(R u63 Z3271 63),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1393 u95 95) u123 123),Z2594,Z3749⟩,⟨(R u15 Z619 15),Z1542,Z2756,Z3924⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R Z2990 u50 50),Z4154⟩,⟨Z1191,(R u48 Z2228 48),Z3341,Z1191⟩⟩⟩,⟨⟨⟨Z88,Z1226,(R u109 Z2303 109),Z3536⟩,⟨(R u1 Z423 1),(R u92 Z1446 92),Z2652,Z3809⟩,⟨Z723,Z1746,(R u127 Z2834 127),Z4017⟩,⟨Z1064,(R (R Z2086 u33 33) u45 45),(R (R Z3096 u28 28) u59 59),Z1064⟩⟩,⟨⟨Z139,Z1265,(R u48 Z2341 48),Z3615⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R Z2695 u114 114),Z3861⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1810 34),(R Z2906 u128 128),Z4059⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),(R (R Z3226 u125 125) u128 128),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),(R u48 (R Z2456 u47 47) 48),Z3666⟩,⟨Z558,Z1527,Z2736,Z3901⟩,⟨(R Z964 u81 81),(R u109 Z1898 109),(R (R Z2959 u123 123) u125 125),(R (R Z4109 u39 39) u103 103)⟩,⟨Z1171,(R (R Z2195 u47 47) u59 59),Z3317,Z1171⟩⟩,⟨⟨(R u15 Z317 15),(R u92 Z1425 92),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R u15 Z632 15),Z1551,(R Z2776 u50 50),Z3934⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2011,Z2995,Z4158⟩,⟨Z1199,(R u48 Z2235 48),Z3437,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1231,(R u109 Z2309 109),Z3559⟩,⟨(R u65 Z443 65),Z1455,Z2664,Z3823⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R Z1769 u33 33) u39 39),(R u127 Z2847 127),Z4034⟩,⟨(R Z1072 u81 81),(R u109 Z2096 109),Z3177,(R Z1072 u81 81)⟩⟩,⟨⟨Z174,Z1277,(R u48 Z2345 48),Z3619⟩,⟨Z522,Z1502,Z2700,Z3873⟩,⟨Z926,(R u98 Z1827 98),(R Z2911 u128 128),Z4063⟩,⟨(R u82 Z1120 82),(R u98 Z2154 98),(R u127 Z3260 127),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1341,Z2488,Z3703⟩,⟨(R Z563 u79 79),Z1532,Z2745,Z3912⟩,⟨Z970,(R u34 Z1911 34),Z2965,(R (R Z4113 u39 39) u103 103)⟩,⟨(R Z1180 u95 95),Z2211,Z3323,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u92 Z1429 92),Z2623,Z3765⟩,⟨(R u109 Z654 109),(R (R (R Z1629 u16 16) u28 28) u31 31),Z2782,Z3938⟩,⟨Z1037,(R u48 Z2029 48),Z3003,Z4162⟩,⟨Z1211,Z2252,Z3463,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1242,(R u109 Z2317 109),Z3577⟩,⟨(R u65 Z450 65),(R (R Z1471 u31 31) u61 61),Z2678,Z3832⟩,⟨Z817,(R (R Z1793 u97 97) u103 103),Z2871,Z4044⟩,⟨(R u18 Z1081 18),(R u109 Z2109 109),(R Z3200 u61 61),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1286 u81 81),(R u109 Z2363 109),Z3635⟩,⟨(R u15 Z530 15),Z1507,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z937,(R u98 Z1839 98),(R (R Z2933 u59 59) u61 61),Z4073⟩,⟨Z1130,(R u98 Z2163 98),(R u63 (R u48 Z3267 48) 63),Z1130⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1367 u31 31) u59 59),Z2525,Z3719⟩,⟨(R u92 Z597 92),Z1536,(R Z2751 u125 125),Z3916⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z2972,Z4121⟩,⟨Z1186,(R Z2221 u123 123),Z3333,Z1186⟩⟩,⟨⟨Z400,(R u92 Z1436 92),Z2639,Z3789⟩,⟨Z671,(R u92 Z1649 92),Z2789,Z3946⟩,⟨(R Z1044 u17 17),(R (R Z2058 u103 103) u112 112),(R Z3015 u114 114),Z4166⟩,⟨Z1215,Z2259,Z3488,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,(R Z2272 u112 112),Z3517⟩,⟨(R u1 Z417 1),(R u92 Z1441 92),(R Z2645 u123 123),Z3800⟩,⟨Z720,(R u98 Z1736 98),(R Z2802 u114 114),Z3958⟩,⟨Z1057,Z2067,(R Z3092 u59 59),Z1057⟩⟩,⟨⟨(R u65 Z128 65),(R Z1256 u17 17),(R (R u109 Z2327 109) u125 125),Z3602⟩,⟨Z497,Z1490,Z2690,Z3854⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R Z2881 u55 55),Z4049⟩,⟨(R u82 Z1107 82),(R u34 Z2126 34),Z3223,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 (R u82 Z1316 82) 92),(R Z2381 u112 112),Z3651⟩,⟨Z547,Z1515,Z2730,Z3886⟩,⟨Z961,(R (R (R Z1874 u33 33) u39 39) u45 45),Z2947,Z4078⟩,⟨(R (R Z1154 u31 31) u55 55),Z2185,(R u63 (R u48 Z3272 48) 63),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z305 15),(R u92 Z1421 92),Z2597,Z3756⟩,⟨(R u15 Z620 15),Z1545,Z2761,Z3925⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1943 98),(R Z2991 u50 50),Z4155⟩,⟨Z1192,(R u48 Z2229 48),Z3385,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1227,(R u109 Z2304 109),Z3540⟩,⟨(R u1 Z424 1),Z1447,Z2653,Z3810⟩,⟨(R u15 Z735 15),Z1754,(R u127 Z2837 127),Z4019⟩,⟨Z1065,(R (R Z2089 u33 33) u45 45),(R u92 Z3112 92),Z1065⟩⟩,⟨⟨Z159,Z1268,(R u48 Z2342 48),Z3616⟩,⟨(R u15 Z513 15),(R (R Z1499 u95 95) u125 125),(R Z2696 u114 114),Z3864⟩,⟨Z917,(R u34 Z1811 34),(R Z2907 u128 128),Z4060⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),(R (R Z3227 u125 125) u128 128),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1325 82) 92),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3670⟩,⟨(R Z559 u79 79),Z1528,Z2738,Z3902⟩,⟨(R Z965 u81 81),(R (R Z1901 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),(R (R Z4110 u39 39) u103 103)⟩,⟨(R Z1176 u95 95),(R (R Z2196 u47 47) u59 59),Z3318,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z323 u39 39),(R u92 Z1426 92),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨(R Z643 u45 45),Z1552,(R Z2778 u50 50),Z3935⟩,⟨Z1023,(R u48 Z2025 48),Z2997,Z4159⟩,⟨Z1200,(R u48 Z2236 48),Z3446,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,(R u109 Z2311 109),Z3572⟩,⟨(R u65 Z446 65),Z1464,Z2665,Z3826⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1780,(R u127 Z2850 127),Z4035⟩,⟨(R Z1074 u81 81),(R u109 Z2102 109),Z3196,(R Z1074 u81 81)⟩⟩,⟨⟨Z184,Z1280,(R Z2354 u45 45),Z3620⟩,⟨(R u15 Z524 15),Z1503,Z2707,Z3874⟩,⟨Z934,(R u98 Z1828 98),Z2912,Z4064⟩,⟨(R u82 Z1121 82),(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1121 82)⟩⟩,⟨⟨Z276,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2499,Z3704⟩,⟨Z565,Z1533,(R Z2747 u125 125),Z3913⟩,⟨(R u18 Z971 18),(R u34 Z1916 34),Z2966,Z4118⟩,⟨(R Z1181 u95 95),(R Z2217 u123 123),Z3325,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u92 Z1430 92),Z2624,Z3773⟩,⟨(R u109 Z663 109),(R (R Z1630 u16 16) u31 31),Z2783,Z3939⟩,⟨Z1038,(R u48 Z2031 48),Z3004,Z4163⟩,⟨Z1212,Z2253,Z3464,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1245,(R u109 Z2320 109),Z3578⟩,⟨(R u65 Z452 65),(R (R Z1473 u31 31) u61 61),Z2679,Z3835⟩,⟨Z820,(R (R Z1794 u97 97) u103 103),Z2872,Z4045⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),(R Z3201 u61 61),(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),(R u109 Z2364 109),Z3639⟩,⟨(R u15 Z531 15),Z1509,(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨Z948,(R u98 Z1840 98),(R (R Z2934 u59 59) u61 61),Z4074⟩,⟨Z1132,Z2166,(R u63 Z3268 63),Z1132⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1369 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨(R u92 Z603 92),Z1539,(R Z2752 u125 125),Z3917⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2977,Z4122⟩,⟨Z1187,(R Z2222 u123 123),Z3335,Z1187⟩⟩,⟨⟨Z402,(R u92 Z1437 92),(R Z2641 u123 123),Z3792⟩,⟨Z681,(R (R Z1656 u95 95) u128 128),Z2793,(R (R Z3949 u39 39) u103 103)⟩,⟨(R Z1048 u17 17),(R (R Z2059 u103 103) u112 112),(R Z3016 u114 114),Z4167⟩,⟨Z1216,Z2265,Z3491,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1224,(R Z2274 u112 112),Z3521⟩,⟨(R u1 Z420 1),(R u92 Z1442 92),(R Z2646 u123 123),Z3803⟩,⟨Z721,(R u98 Z1739 98),(R Z2804 u114 114),Z3959⟩,⟨Z1058,Z2074,(R (R Z3093 u28 28) u59 59),Z1058⟩⟩,⟨⟨(R u65 Z129 65),(R Z1260 u17 17),(R (R u109 Z2328 109) u125 125),Z3613⟩,⟨Z498,(R (R Z1495 u95 95) u125 125),Z2691,Z3858⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R Z2883 u55 55),Z4050⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),(R (R Z3224 u125 125) u128 128),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),(R u127 (R u109 Z2420 109) 127),Z3663⟩,⟨Z548,Z1516,Z2732,Z3895⟩,⟨Z962,(R u109 Z1886 109),Z2948,(R (R Z4103 u39 39) u103 103)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2191 u47 47) u59 59),(R u63 Z3273 63),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),(R u92 Z1423 92),Z2598,Z3758⟩,⟨(R u15 Z621 15),Z1546,Z2767,(R (R Z3928 u39 39) u103 103)⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),Z2992,Z4156⟩,⟨Z1196,(R u48 Z2230 48),Z3412,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1228,(R u109 Z2306 109),Z3543⟩,⟨(R u1 Z426 1),Z1452,Z2655,Z3813⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1766,(R u127 Z2841 127),(R (R Z4022 u39 39) u103 103)⟩,⟨Z1069,(R u109 Z2091 109),(R u92 Z3117 92),Z1069⟩⟩,⟨⟨Z172,Z1273,(R u48 Z2343 48),Z3617⟩,⟨(R u15 Z518 15),Z1500,(R Z2697 u114 114),Z3866⟩,⟨Z922,(R u34 Z1813 34),(R Z2909 u128 128),Z4061⟩,⟨(R u82 Z1115 82),(R u98 Z2151 98),(R Z3228 u125 125),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1329 82) 92),(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3697⟩,⟨(R Z560 u79 79),Z1529,Z2739,Z3903⟩,⟨(R Z966 u81 81),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),(R (R Z4111 u39 39) u103 103)⟩,⟨(R Z1177 u95 95),Z2200,Z3319,(R Z1177 u95 95)⟩⟩,⟨⟨Z329,(R u92 Z1427 92),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨(R u109 Z651 109),Z1606,(R Z2779 u50 50),Z3936⟩,⟨Z1025,(R u48 Z2026 48),Z2998,Z4160⟩,⟨Z1202,(R u48 Z2240 48),Z3460,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,(R u109 Z2313 109),Z3574⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),(R Z2670 u50 50),Z3829⟩,⟨Z814,Z1781,(R Z2855 u103 103),(R (R Z4038 u39 39) u103 103)⟩,⟨Z1076,(R u109 Z2103 109),(R Z3198 u61 61),Z1076⟩⟩,⟨⟨Z185,(R Z1282 u81 81),(R u109 Z2361 109),Z3632⟩,⟨(R u15 Z525 15),Z1504,Z2710,Z3875⟩,⟨Z935,(R u98 Z1836 98),Z2922,(R (R Z4067 u39 39) u103 103)⟩,⟨Z1126,(R u98 Z2160 98),(R u63 Z3265 63),Z1126⟩⟩,⟨⟨Z281,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩,⟨(R (R Z588 u16 16) u28 28),Z1534,(R Z2748 u125 125),Z3914⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z2968,Z4119⟩,⟨Z1182,(R Z2219 u123 123),Z3327,Z1182⟩⟩,⟨⟨Z353,(R u92 Z1432 92),Z2632,Z3774⟩,⟨(R u109 Z664 109),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2787,Z3944⟩,⟨Z1039,Z2053,Z3007,Z4164⟩,⟨Z1213,Z2257,Z3465,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1247,(R (R u109 Z2323 109) u125 125),Z3579⟩,⟨Z455,Z1478,Z2680,Z3837⟩,⟨(R (R Z825 u79 79) u112 112),(R (R Z1795 u97 97) u103 103),Z2875,Z4046⟩,⟨(R u18 Z1087 18),(R u34 Z2119 34),Z3220,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1296 18),(R u109 Z2365 109),Z3641⟩,⟨Z541,Z1510,(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨Z949,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),Z4075⟩,⟨Z1135,Z2170,(R u63 Z3269 63),Z1135⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1370 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨(R u92 Z610 92),Z1540,Z2753,Z3918⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1937 98),Z2978,Z4123⟩,⟨Z1189,Z2223,Z3337,Z1189⟩⟩,⟨⟨Z403,(R u92 Z1438 92),(R Z2642 u123 123),Z3793⟩,⟨Z701,(R u34 Z1723 34),Z2794,Z3950⟩,⟨Z1051,(R (R Z2061 u103 103) u112 112),(R Z3017 u114 114),Z1051⟩,⟨Z1217,Z2269,Z3493,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
