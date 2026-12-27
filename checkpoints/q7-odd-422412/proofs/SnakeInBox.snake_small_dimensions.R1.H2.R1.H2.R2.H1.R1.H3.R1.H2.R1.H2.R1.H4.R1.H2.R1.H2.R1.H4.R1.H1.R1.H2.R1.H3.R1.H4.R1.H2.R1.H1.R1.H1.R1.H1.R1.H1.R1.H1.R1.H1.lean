import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2576589 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094074931) (lf 1585337444088905808) (lf 3408183)) (node (lf 5838659591) (lf 68723839311901) (lf 68727060930667) (lf 3506535)) (node (lf 123708011454617) (lf 1712209) (lf 13724936101522781667380) (lf 138548129792016)) (node (lf 166029477404710) (lf 66526963769417) (lf 8658034785) (lf 136352327729216))) (node (node (lf 5033385995) (lf 1396146674501730326) (lf 1013430876934635680) (lf 3440961)) (node (lf 972861642219094152) (lf 139101174472861) (lf 138554371817644) (lf 3441009)) (node (lf 56628003266567) (lf 101553901350691461164236816) (lf 13872528070709319761976) (lf 102265050841116)) (node (lf 35737416605713) (lf 1558296054712647754) (lf 3482023) (lf 133055269191766))) (node (node (lf 1225023082331250700) (lf 66524816023605) (lf 130857454854310) (lf 3457359)) (node (lf 12483526811) (lf 178126521466952) (lf 13577380161132188794928) (lf 3449251)) (node (lf 7046897705) (lf 6241820755) (lf 9298289549712696230074) (lf 136351119769646)) (node (lf 132503030849681) (lf 68725718605909) (lf 3424537) (lf 128658296356966))) (node (node (lf 82814444134824463330082835) (lf 137451571470514) (lf 131957033582760) (lf 3473755)) (node (lf 121508719730837) (lf 7181393995) (lf 1666395641519816754) (lf 3244417)) (node (lf 4094009387) (lf 14899937495) (lf 139104127525053) (lf 117660227125306)) (node (lf 63225610002451) (lf 123709890977949) (lf 3326245) (lf 63225610002451)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 123710025212065) (lf 3178809)) (node (lf 14362542231) (lf 106115557187757) (lf 68727060930637) (lf 3359083)) (node (lf 1008911880453030032) (lf 6510223433) (lf 139104664576181) (lf 105563317338136)) (node (lf 130853696299174) (lf 103972048106303450790821912) (lf 8657838145) (lf 1835104))) (node (node (lf 42333143965709) (lf 12282380454) (lf 194621209395299) (lf 3547567)) (node (lf 1946378259) (lf 9298023808193998979228) (lf 16175194287) (lf 3539313)) (node (lf 127005875314855) (lf 50033618231379) (lf 16712007896) (lf 119857237147676)) (node (lf 62126769446953) (lf 122610379350171) (lf 3424519) (lf 126458467762266))) (node (node (lf 114909770817677) (lf 66524279021593) (lf 1908841) (lf 3162451)) (node (lf 51131384569883) (lf 6912925767) (lf 132507057856721) (lf 3375485)) (node (lf 11879653513) (lf 7852466261) (lf 68727329235005) (lf 1490998)) (node (lf 106114751733905) (lf 68725718605853) (lf 3522845) (lf 138553901154406))) (node (node (lf 99516339658901) (lf 1548349) (lf 59930564976683) (lf 3318163)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 16779215091) (lf 100065222246416)) (node (lf 4094009357) (lf 122060287959190) (lf 1139548160517701820) (lf 128655343566906)) (node (lf 11289920815357093109778) (lf 123160135155868) (lf 3408175) (lf 11289920815357093109778)))) (node (node (node (lf 22541666230281) (lf 12685058197) (lf 123709890961617) (lf 3391803)) (node (lf 10330573011789929414664) (lf 139100906021045) (lf 13429788193594314162220) (lf 3506539)) (node (lf 1482925) (lf 6510223377) (lf 138555110105268) (lf 123155503644696)) (node (lf 1450033) (lf 136904298930329) (lf 3195139) (lf 1982578))) (node (node (lf 11543904397) (lf 31339772813337) (lf 56631493189671) (lf 3260741)) (node (lf 50031738724379) (lf 1441222253865304112) (lf 1080995317913796782) (lf 3539315)) (node (lf 126456052383911) (lf 63228026216531) (lf 16980599003) (lf 131951865233436)) (node (lf 91882494649641645356941328) (lf 1126021967399051418) (lf 3457291) (lf 136354072559706))) (node (node (lf 3422724115) (lf 33539064422427) (lf 66528037642313) (lf 3424599)) (node (lf 10478164998020038606860) (lf 5973286983) (lf 1085498367919587536) (lf 3539325)) (node (lf 32438747504683) (lf 48934106587159) (lf 14020102025498287898684) (lf 126456051843126)) (node (lf 8855234388183685070992) (lf 53332555702301) (lf 3473695) (lf 138554169589866))) (node (node (lf 1677910035) (lf 68723839311931) (lf 1630362445917274154) (lf 3514795)) (node (lf 2342934) (lf 7315628109) (lf 16779206834) (lf 117657408552976)) (node (lf 11879686285) (lf 66526426882133) (lf 2056415) (lf 138550948364346)) (node (lf 133603213631667) (lf 15101321431) (lf 3522863) (lf 133603213631667)))) (node (node (node (lf 11275468937) (lf 31339772796951) (lf 1013431976714764496) (lf 3522875)) (node (lf 88520954929289) (lf 106115557138589) (lf 139104396091565) (lf 3309933)) (node (lf 56628003282983) (lf 62127843418129) (lf 70926621024313) (lf 133051108442136)) (node (lf 26941189333009) (lf 136354476007576) (lf 3326211) (lf 123159664394326))) (node (node (lf 1425551) (lf 66524816023607) (lf 1612345298024710182) (lf 3211591)) (node (lf 6107127819) (lf 12953551024) (lf 70926084153393) (lf 3252619)) (node (lf 2751782921) (lf 12470404365078758055954) (lf 16846315707) (lf 105564793733166)) (node (lf 106114751783081) (lf 53332555817045) (lf 3490065) (lf 131956428636256))) (node (node (lf 5570224147) (lf 1414162721943142426) (lf 136905372803303) (lf 3277145)) (node (lf 121508719730843) (lf 7047094345) (lf 1085497268139327664) (lf 3441023)) (node (lf 58827026554891) (lf 1540279456911474710) (lf 139105067049149) (lf 136351656640566)) (node (lf 32439284441139) (lf 105181121531399715726983244) (lf 3195173) (lf 136355683172466))) (node (node (lf 47832447000599) (lf 35738221977629) (lf 137454927315179) (lf 3309923)) (node (lf 123705863938201) (lf 183623811153990) (lf 66528306159669) (lf 128652524994576)) (node (lf 1062952877965025420) (lf 66526426882073) (lf 8658067569) (lf 123158187999296)) (node (lf 133053390684339) (lf 53332555800657) (lf 3277107) (lf 133053390684339))))) (node (node (node (node (lf 141838208024582) (lf 7852171315) (lf 1585337444088873040) (lf 3424567)) (node (lf 5838921751) (lf 68723570810909) (lf 62129722712109) (lf 3539303)) (node (lf 123708011454609) (lf 6510223437) (lf 13724936103172250435636) (lf 85772107743256)) (node (lf 166029410254886) (lf 53332287234073) (lf 8658034753) (lf 138551351017536))) (node (node (lf 9814001136677395988491) (lf 1396146124410372118) (lf 63229100089443) (lf 3473729)) (node (lf 972865490711134344) (lf 139100905971869) (lf 138554573168812) (lf 3457393)) (node (lf 10847144912192706764806) (lf 132506252353681) (lf 136905641238745) (lf 105563585773596)) (node (lf 62126769446957) (lf 1558296054712647706) (lf 3514795) (lf 136353804124246))) (node (node (lf 1225023082331250696) (lf 66524279119897) (lf 15571148966) (lf 3490127)) (node (lf 14631010459) (lf 5839069255) (lf 13577380161131920359472) (lf 3506553)) (node (lf 11879653543) (lf 7852433491) (lf 2072701) (lf 138550143057966)) (node (lf 106114751766673) (lf 51133398294557) (lf 3244315) (lf 131956831289446))) (node (node (lf 1220629) (lf 1126003273486450842) (lf 136355080093864) (lf 3490139)) (node (lf 8117414157133615939732) (lf 6107521035) (lf 1666395641519685682) (lf 83572547584016)) (node (lf 7315234859) (lf 122060287959190) (lf 1139548161054703836) (lf 119859250413626)) (node (lf 63225878437907) (lf 139103053766813) (lf 3211559) (lf 63225878437907)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 123710025179345) (lf 3211577)) (node (lf 1253401) (lf 106115557187741) (lf 68727060930605) (lf 3391851)) (node (lf 160532187676712) (lf 7583965257) (lf 139104933028021) (lf 1245208)) (node (lf 130853696299150) (lf 136904298930391) (lf 116061638501487749844697152) (lf 1884262))) (node (node (lf 9887797121270329483274) (lf 12282380438) (lf 1892455) (lf 3178821)) (node (lf 1946378251) (lf 1581121) (lf 16040943847) (lf 3359091)) (node (lf 127005875364007) (lf 63227757764691) (lf 136905574121688) (lf 123155772080156)) (node (lf 62125695639569) (lf 137453853442267) (lf 3227913) (lf 128657491050586))) (node (node (lf 114909770817673) (lf 94298575369917379513745432) (lf 66528037642343) (lf 3277139)) (node (lf 10478020865789331144716) (lf 5839052807) (lf 132507057856689) (lf 3391869)) (node (lf 15637815465) (lf 7852499029) (lf 14020102025498824900700) (lf 117659958689846)) (node (lf 132504104607913) (lf 68725987057749) (lf 3359007) (lf 131957099724906))) (node (node (lf 12080840853) (lf 35738222026805) (lf 58830516477995) (lf 3375457)) (node (lf 19193348118) (lf 5167996941) (lf 137455330025650) (lf 102264245534736)) (node (lf 7315365933) (lf 14899929238) (lf 1139544861982818492) (lf 131953878499386)) (node (lf 102816619602099) (lf 138553297944732) (lf 3440943) (lf 102816619602099)))) (node (node (node (lf 40133852274697) (lf 16443220149) (lf 123709890961569) (lf 3440955)) (node (lf 10330573028832560988180) (lf 103916399599773) (lf 139104396091627) (lf 3539307)) (node (lf 12081004712) (lf 7583965201) (lf 2039929) (lf 126454038577176)) (node (lf 35737416622125) (lf 123159866687640) (lf 3227907) (lf 2031736))) (node (node (lf 11544002701) (lf 66524279136309) (lf 1612345848116297798) (lf 3293509)) (node (lf 3959644179) (lf 1441222253865271344) (lf 1974385) (lf 3228021)) (node (lf 1384489) (lf 50033618214931) (lf 16980598971) (lf 133051376877596)) (node (lf 106114751783085) (lf 137453719216282) (lf 3244301) (lf 138553095848026))) (node (node (lf 5570207763) (lf 1414163272303001642) (lf 66528037642281) (lf 3490135)) (node (lf 88521223397525) (lf 7047028807) (lf 1085498367919587504) (lf 3359103)) (node (lf 58827026571307) (lf 48934106488855) (lf 139105067245789) (lf 128655075131446)) (node (lf 8855301943827497320592) (lf 68725987057693) (lf 3490079) (lf 133057014022256))) (node (node (lf 1677910023) (lf 33539064504349) (lf 1630361895557480490) (lf 3539297)) (node (lf 19193348118) (lf 6241755149) (lf 2007157) (lf 119856431841296)) (node (lf 15906250925) (lf 53332287348809) (lf 1958111) (lf 1572928)) (node (lf 102266796671155) (lf 14967070935) (lf 3211569) (lf 102266796671155)))) (node (node (node (lf 2885787659) (lf 31339772698647) (lf 1013431976714764448) (lf 3277117)) (node (lf 119307817394327) (lf 139101174472885) (lf 138554573168874) (lf 3285391)) (node (lf 56628540153895) (lf 62128917192777) (lf 13872528070710125199448) (lf 136349643374616)) (node (lf 35737416622097) (lf 1794139) (lf 3350935) (lf 126458199326806))) (node (node (lf 1187857) (lf 31339772715033) (lf 131407277777063) (lf 3342663)) (node (lf 6107389979) (lf 12953551008) (lf 62129454063665) (lf 3375481)) (node (lf 7046766631) (lf 12470512451469814947858) (lf 16846250203) (lf 1425454)) (node (lf 132503030849705) (lf 53332555817037) (lf 3522833) (lf 133055940280416))) (node (node (lf 3422773267) (lf 103916399648923) (lf 132506789404841) (lf 3359067)) (node (lf 103914654638229) (lf 5973286921) (lf 1990771) (lf 3473791)) (node (lf 58827831861259) (lf 1540279456911376406) (lf 139104664527069) (lf 138550679928886)) (node (lf 63225610018867) (lf 105181121517887267174711324) (lf 3227941) (lf 138554706460786))) (node (node (lf 3691175955) (lf 68723839311925) (lf 16779149547) (lf 3408231)) (node (lf 106113677893777) (lf 22415016010) (lf 68727597867093) (lf 131951059927056)) (node (lf 1433647) (lf 66526963769429) (lf 8658067553) (lf 128655746220096)) (node (lf 133053390700723) (lf 12987084341976316444752) (lf 3309875) (lf 133053390700723))))) (node (node (node (node (lf 2617319431) (lf 4094107701) (lf 123710025212121) (lf 3506487)) (node (lf 118209782161559) (lf 95509714816837451367415836) (lf 68726792478797) (lf 3211625)) (node (lf 1008894837687255184) (lf 7583965261) (lf 139104933028083) (lf 100065759117336)) (node (lf 131403519221927) (lf 66526963769369) (lf 8657969249) (lf 1753174))) (node (node (lf 15944059559947) (lf 100617327796375) (lf 194620672491619) (lf 3506497)) (node (lf 972865490711117960) (lf 139100905906333) (lf 16175194347) (lf 3482023)) (node (lf 100617059377319) (lf 15034097808) (lf 16712106216) (lf 1277980)) (node (lf 62125695672337) (lf 1558296054712582170) (lf 3547567) (lf 138552827412566))) (node (node (lf 114908697059465) (lf 66524816023593) (lf 130857454854310) (lf 3539279)) (node (lf 14631256219) (lf 6912811079) (lf 132507192107185) (lf 3187075)) (node (lf 11342766217) (lf 5704933397) (lf 70926889558125) (lf 102266795671606)) (node (lf 132504104607917) (lf 68725718605901) (lf 3375389) (lf 133056342933606))) (node (node (lf 15944596496403) (lf 137451571470490) (lf 136355549880488) (lf 3539291)) (node (lf 8117414157133615939724) (lf 7181262859) (lf 1666395090623021106) (lf 85771570872336)) (node (lf 4094042157) (lf 122060287959190) (lf 1139548161054703804) (lf 123157785346106)) (node (lf 11289668611578937106450) (lf 139103322218653) (lf 3326247) (lf 11289668611578937106450)))) (node (node (node (lf 9666409167489918369799) (lf 12148170901) (lf 123710025179297) (lf 3326265)) (node (lf 31337759301641) (lf 139101174472891) (lf 13429734148749316948012) (lf 3441003)) (node (lf 1417385) (lf 5436416017) (lf 136355885498548) (lf 117657945423896)) (node (lf 1071953480082833550) (lf 123709622509721) (lf 3162371) (lf 1917034))) (node (node (lf 9887797121271134789642) (lf 12282282134) (lf 57731273482311) (lf 3195205)) (node (lf 3959660571) (lf 35738222010417) (lf 16040943791) (lf 3391859)) (node (lf 100067236446375) (lf 47834460741651) (lf 16980599027) (lf 126454307012636)) (node (lf 62126769446929) (lf 122060556427418) (lf 3260681) (lf 131956025983066))) (node (node (lf 114910844690577) (lf 94300641405253634983526424) (lf 62129454243913) (lf 3342675)) (node (lf 10478164980977407000588) (lf 6912794631) (lf 132507057660081) (lf 3416479)) (node (lf 15637749897) (lf 7852433429) (lf 14020102025498824900668) (lf 119858981978166)) (node (lf 132503030800529) (lf 53332555767837) (lf 3408159) (lf 133056611369066))) (node (node (lf 12080873621) (lf 35738222026797) (lf 1630362445917470794) (lf 3408225)) (node (lf 19193348118) (lf 6241787981) (lf 137455330025650) (lf 105562780467216)) (node (lf 7315234829) (lf 1777753) (lf 3129472) (lf 133053390143546)) (node (lf 133602945179827) (lf 138553499295900) (lf 3457327) (lf 133602945179827)))) (node (node (node (lf 9740205152083657170950) (lf 1098981675319574676) (lf 123709890896033) (lf 3473723)) (node (lf 10330573028832560988168) (lf 139100906021037) (lf 132507057873069) (lf 3178861)) (node (lf 1368103) (lf 62128917192781) (lf 66528306077753) (lf 128653061865496)) (node (lf 26941189365777) (lf 1117015867454570648) (lf 3285391) (lf 2064508))) (node (node (lf 11678122127) (lf 35737953558569) (lf 1612345848116297766) (lf 3342661)) (node (lf 6107127827) (lf 106115557105825) (lf 70926084186161) (lf 3309941)) (node (lf 3288670247) (lf 63227757748243) (lf 16846315755) (lf 136349911810076)) (node (lf 97318524526737) (lf 137453853434010) (lf 3375377) (lf 126458870415456))) (node (node (lf 1812127763) (lf 1414163272303001626) (lf 13282160193960348811304) (lf 3539287)) (node (lf 103914654638235) (lf 4899528713) (lf 1085498367919390896) (lf 3383707)) (node (lf 32438747488267) (lf 47834326425623) (lf 139105067245757) (lf 131953610063926)) (node (lf 8855301943827497287824) (lf 68725718556701) (lf 3522847) (lf 136355548954736))) (node (node (lf 3691192343) (lf 33539064438813) (lf 137454927315179) (lf 3162467)) (node (lf 88521223381137) (lf 7315496973) (lf 68727597867123) (lf 123154966773776)) (node (lf 15906349229) (lf 66526963769431) (lf 16779165918) (lf 117660629778496)) (node (lf 1089973376620331187) (lf 123160269373654) (lf 3244337) (lf 1089973376620331187)))) (node (node (node (lf 5033271307) (lf 1396146674501828646) (lf 1013431976714698912) (lf 3350935)) (node (lf 119307817394325) (lf 106115557073053) (lf 1135039063399415980) (lf 3375473)) (node (lf 30239724199943) (lf 62127843385361) (lf 13872528070710125199416) (lf 138548666662936)) (node (lf 62126769446959) (lf 51133398212635) (lf 3416479) (lf 128657222615126))) (node (node (lf 44531361882121) (lf 66524279136297) (lf 15973810407) (lf 3359055)) (node (lf 85232590957988797898440714) (lf 106115489988768) (lf 13577380161132188991568) (lf 3408249)) (node (lf 3825606697) (lf 12470512453668838203410) (lf 16846250171) (lf 123156980039726)) (node (lf 106114751783057) (lf 68725987057755) (lf 3391763) (lf 136354475212896))) (node (node (lf 5570256915) (lf 138001394393267) (lf 136904835915945) (lf 3391835)) (node (lf 121506840682637) (lf 6107537483) (lf 64329148424243) (lf 3506559)) (node (lf 1417261) (lf 1540278906820018198) (lf 139104664527037) (lf 105565599039546)) (node (lf 32439284424723) (lf 105181121531399715324264476) (lf 3260709) (lf 138555109113976))) (node (node (lf 5838659603) (lf 35738221912093) (lf 16779165931) (lf 3424615)) (node (lf 123708011454621) (lf 22415016006) (lf 68727597867061) (lf 133050571571216)) (node (lf 1360113478899417126) (lf 53332287332377) (lf 8658067521) (lf 131954281152576)) (node (lf 1482805) (lf 1585320401323098192) (lf 3326259) (lf 1482805))))) (node (node (node (node (lf 4764803079) (lf 7852204085) (lf 123710025212113) (lf 3522871)) (node (lf 12215058583) (lf 106115557187765) (lf 68726792478765) (lf 3342697)) (node (lf 1008911880453062800) (lf 5436448785) (lf 136905641320629) (lf 102264782405656)) (node (lf 96768768655502) (lf 66526426767385) (lf 8657969217) (lf 1785946))) (node (node (lf 24740957921293) (lf 100617260679318) (lf 194621209362531) (lf 3522881)) (node (lf 1269787) (lf 9298010295745849426076) (lf 16175194343) (lf 3506545)) (node (lf 127005338443943) (lf 16107839632) (lf 16712106200) (lf 117658213859356)) (node (lf 35737416572945) (lf 1558295504352788506) (lf 3383707) (lf 123159932829786))) (node (node (lf 114909770817679) (lf 66524816023577) (lf 15973802150) (lf 3244369)) (node (lf 1286173) (lf 4899528711) (lf 132507192074417) (lf 3219847)) (node (lf 15637749927) (lf 6241853525) (lf 70926889492541) (lf 105565330604086)) (node (lf 132503030833297) (lf 51133398229021) (lf 3391773) (lf 136354877866086))) (node (node (lf 46731190542357) (lf 137451504287898) (lf 1925227) (lf 3244381)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 138005152948403) (lf 95667175669776)) (node (lf 7315267629) (lf 14497276054) (lf 1139548161054572732) (lf 126456320278586)) (node (lf 11289920813158069854226) (lf 138553499295962) (lf 3359023) (lf 11289920813158069854226)))) (node (node (node (lf 13745036271623) (lf 16443154611) (lf 123710025113761) (lf 3359035)) (node (lf 48929945346057) (lf 103916399665309) (lf 13429788191944845393964) (lf 3457387)) (node (lf 1482921) (lf 7584096337) (lf 138554908754100) (lf 119856968712216)) (node (lf 130853629116558) (lf 136903762043033) (lf 3187075) (lf 1966192))) (node (node (lf 10470162573) (lf 35737953558581) (lf 57731273252903) (lf 3227973)) (node (lf 6107144219) (lf 1441222253865304120) (lf 16040911023) (lf 3424627)) (node (lf 126455515512999) (lf 63228026200147) (lf 16980599019) (lf 128653330300956)) (node (lf 91882494582086001678942224) (lf 1126021967399051418) (lf 3391755) (lf 133055537627226))) (node (node (lf 6493974569610265067656) (lf 1531963) (lf 66527500754985) (lf 3359063)) (node (lf 10478164998020038606868) (lf 12027736550504451858438) (lf 132506789224625) (lf 3441021)) (node (lf 1044931881915957384) (lf 1761367) (lf 14020102025498824769596) (lf 123157516910646)) (node (lf 132504104607889) (lf 68725987057741) (lf 3440927) (lf 136355146301546))) (node (node (lf 1237015) (lf 35738222026781) (lf 1630362445917470762) (lf 3490145)) (node (lf 2342938) (lf 7315529805) (lf 16376553650) (lf 1179664)) (node (lf 12685025453) (lf 53332287348821) (lf 2056431) (lf 136351925076026)) (node (lf 133603213615283) (lf 15101321435) (lf 3506479) (lf 133603213615283)))) (node (node (node (lf 92919001391241) (lf 1499191) (lf 123709622460577) (lf 3506491)) (node (lf 88520954929301) (lf 139100906021021) (lf 139104127639725) (lf 3244397)) (node (lf 30239724216359) (lf 53331750395921) (lf 66528305946681) (lf 131951596797976)) (node (lf 35737416622121) (lf 136354006220952) (lf 3293443) (lf 119861129461846))) (node (node (lf 1179791) (lf 35737953558553) (lf 1612345848116068390) (lf 3162439)) (node (lf 3959644171) (lf 106115489988768) (lf 70926084153425) (lf 3342709)) (node (lf 3825541159) (lf 63228026183699) (lf 16846315739) (lf 138548935098396)) (node (lf 132503030849709) (lf 1810525) (lf 3457297) (lf 128657893703776))) (node (node (lf 3422740499) (lf 1414163272302936090) (lf 13282196226605859799080) (lf 3211609)) (node (lf 121506840682651) (lf 5973352521) (lf 1085498367650955440) (lf 3408255)) (node (lf 58827831894059) (lf 1540279456911474758) (lf 139105067180221) (lf 133053121708086)) (node (lf 1466419) (lf 68725718491165) (lf 3178789) (lf 138554572243056))) (node (node (lf 5838675991) (lf 68723570860061) (lf 137454927315179) (lf 3228003)) (node (lf 106113677893785) (lf 5436432455) (lf 66528306159701) (lf 126453501706256)) (node (lf 15906218125) (lf 53332287348761) (lf 8658067577) (lf 119859653066816)) (node (lf 133053122248883) (lf 1843297) (lf 3162419) (lf 133053122248883)))) (node (node (node (lf 2885902347) (lf 1396146674501828630) (lf 1013431976446263456) (lf 3375425)) (node (lf 720660063086346376) (lf 139101174472877) (lf 131957302050988) (lf 3408241)) (node (lf 56628540203047) (lf 62128917192721) (lf 13872528070710125068344) (lf 100066027552796)) (node (lf 62125695688721) (lf 50033349713947) (lf 3449251) (lf 131955757547606))) (node (node (lf 1225005488064790536) (lf 66524279136281) (lf 130857454854310) (lf 3440975)) (node (lf 120409073885339) (lf 12953452704) (lf 13577380161132188991536) (lf 3424633)) (node (lf 3825541129) (lf 5973385299) (lf 16846119099) (lf 131953073193006)) (node (lf 132504104607919) (lf 53332555816989) (lf 3375385) (lf 138553498501216))) (node (node (lf 5570453523) (lf 103366643826842) (lf 136905372803241) (lf 3440987)) (node (lf 121508719763613) (lf 7181279307) (lf 1666395641519816786) (lf 3539327)) (node (lf 3288703019) (lf 122610110881943) (lf 139104664395965) (lf 1523770)) (node (lf 63225878470707) (lf 139103322218715) (lf 3309861) (lf 63225878470707))) (node (node (lf 3691175943) (lf 68723839311917) (lf 1941613) (lf 3457383)) (node (lf 106113677861009) (lf 22414966854) (lf 13724918087124272185396) (lf 136349106503696)) (node (lf 166029477404714) (lf 66526426865689) (lf 8658034801) (lf 133053792796736)) (node (lf 3825639475) (lf 1585337444088905816) (lf 3359031) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cf637a819f0e79 0x6b60cf81ad0e71 0x6b4373819d0dd9 0x1b9e36a85ca835b) (w 0x1f7e07687398c3e 0x19f43f0c6c10bd5 0x1ed422587bc8fc7 0x1f9e36a861e8fcb)) (q (w 0x1f543dc83850e2d 0x189e2d286268fd3 0x1fae33e86c10b9d 0x174c15985a30c49) (w 0x1fbe36086be8fdb 0x1b0435046218c42 0x1b542f346a18d7e 0x1fc6225851a8d7f))) (q (q (w 0x3c43f9c6e70cd5 0x169c369856c8feb 0x1fe636a866a8fef 0x19ac3fdc6d50da5) (w 0x100c3ffc56d0ffb 0x183e36a860e9003 0xc7c37b48038cd6 0x168433f48058f86)) (q (w 0x1aea403c4390cff 0x20262b687fb8ff6 0x11922f3c7e70bcd 0x1b5434e480b828e) (w 0x1752407c6d3101b 0x1ae434b48118b4a 0x123e160848f0c5e 0x5f22dcc6710b71)))) (q (q (q (w 0x29c1324697823e 0x172c40ac0ef1027 0x1afc34e45a78b4e 0x205e0f882608b97) (w 0x1cc240cc19d0565 0x15b240dc7ad077e 0x174c2d1881d8dba 0x17b435285d0903f)) (q (w 0x208e037822a9043 0x1d52412c0bb01dd 0x5fa413c7c30252 0x1b142fb482982ae) (w 0x17de08581e70bae 0x3ba415c2390439 0x1d4078482d9042 0x3dc07c8778905f))) (q (q (w 0x20ce1c785289063 0x11d241ac50509d9 0x1ce407848378926 0xa2c3b848398562) (w 0xa5c3ae483b8f06 0x19b241dc83b0542 0x19ba41ec6cb0d9a 0x2106312883f8ce2)) (q (w 0x1b6c320c6a50c81 0x21162b682fd1087 0x190a423c1cb057d 0x21262f786438ce2) (w 0x1002425c59f0c05 0x213e075884d8fe6 0x19ac32dc6d50cb5 0x214e05f878690a3))))) (q (q (q (q (w 0x184242ac5a30c2d 0x21662e688578d9a 0x1d9242ac8550cc5 0x1efa42dc75d0b12) (w 0x214c3af485d8afa 0x217e32d86c890a7 0xaec15f816f054d 0xb042cd863490c3)) (q (w 0x1b642b648638bc2 0x15a40b982bc8db3 0x4ac0c44865853e 0x21a62d085ec90cf) (w 0x147a2ffc6d50bfd 0x75c12a46218c42 0x21b62d1860490d7 0x1942437c5d30442))) (q (q (w 0x21c62e786518d82 0x1b54327487386b6 0x21d642585ce8c9f 0x21de26185a50d51) (w 0x77c2e9886d0445 0x17b435286da90f3 0x17c22f6c1810ada 0x19540c0887b8b4a)) (q (w 0x21fe328863e90fb 0xa7c440c1b30579 0x1d2c11c87a29107 0xdd43ac48858eea) (w 0x19aa443c74f0e96 0x1b3436548898c9e 0x22362d185d29117 0x1ef2447c1470225)))) (q (q (q (w 0x22463a787790472 0x42c30586c70bb1 0x22560dc81129127 0x1d0c44bc1b30225) (w 0x226e43980ea9133 0x174c0c085a30bdd 0x7a42ca85f88b47 0x6e43a141e98bba)) (q (w 0x18ac16045959132 0x1d0e14f82bc8bf3 0x166e085859b0bc1 0x225a2f0c5050a4d) (w 0xa2413048978372 0x14a4283888e9133 0x1afc335489d8a4e 0xac2450c181113f))) (q (q (w 0x14f423c48419082 0x22960df82b89147 0x88c12a88570c01 0x22a62988574914f) (w 0x19ac455c6d50c79 0x1972457c2fd115b 0x11643eb48b18d9a 0x19f421b48b38f92)) (q (w 0x22de32085d0916b 0x167c45a48b985fa 0x1e7c22c879a8b3f 0x15ec2bb87bc916b) (w 0x15fc2c287bc9177 0x1de42c08780917b 0x16242c187bc917f 0x116c22248bf917e)))))) (q (q (q (q (q (w 0x1d3c2c087589183 0x44c44b87429187 0x180e3f086028e87 0x52c08947e18302) (w 0x149c2948213118b 0x71415e48c782de 0x231a465c29f1193 0x40415d82bf0722)) (q (w 0x844070806c918f 0x2336105822881c3 0x225a467c87301e1 0x1ea2468c12b119a) (w 0x1cda469c7c50662 0x1b4a46ac27104de 0x1f9e2b682b10fce 0x235e3bb83310efd))) (q (q (w 0x9323f6c7ed01e1 0x108c3db424d9126 0x2366106806c9127 0x236e39580af0f4d) (w 0x23763da85810f8d 0x237e0c0882101e1 0x134a470c14709ad 0x6e40c648e388c6)) (q (w 0x2b4396418d824a 0x19c436e48e58ece 0x3c22e9c5d30dbb 0x16043ea48e7903e) (w 0x98245ec8bd0f72 0x1a8a474c28703d6 0xf243d345a18b42 0x11e2351c72b0f7e)))) (q (q (q (w 0x1b5434448eb82ea 0x9dc0ab82568d13 0x23be0cd82b291db 0x1aba478c0bf04c9) (w 0x184e30988f38d82 0x1aaa47ac4a109a5 0x11fc26946ab8daa 0x1d3408f87a88dab)) (q (w 0x23e635d852091ef 0xaba47dc88b0d79 0x180c0c148fd8c3e 0x2406362858c91ff) (w 0x240e08580030bae 0x1ab2482c15302b2 0x55c0c149078d9a 0x5fc2f382b09213))) (q (q (w 0x163c2c680028bcf 0x163e42b867a8b1b 0x17a234fc88b0d3d 0x2436308890b8d9a) (w 0x243e11b82390e35 0x72c488c2a70571 0x1d02489c10d021e 0x9923a0c76f02ae)) (q (w 0x169430c491584d2 0x186608f84388b4b 0x152a307c60f0d91 0x99c3b2491787a6) (w 0x11da48cc1d703be 0xc9426a491b88fe 0x247e11c82b2923b 0x159a31ec80d0c79))))) (q (q (q (q (w 0x130a406c4f304d2 0x248e2258921863e 0x24963b982390f25 0x159a356c90b0d59) (w 0x1a3a493c3b709e6 0x24a630a868f8d4a 0x24ae2b482130ac5 0x1432496c16f0315)) (q (w 0x24be2b485630426 0x11c2498c1df04a9 0x24a412b493382ae 0x1b34345492988e2) (w 0x127a49bc601126b 0x184412b44cd899a 0x15a22cec59d04d2 0x1b04346461188fe))) (q (q (w 0x137c236868d8d5e 0x24e62d282528d5f 0x1a2a2e5c5cb02fd 0x1b14324468b9216) (w 0xa342b346498c56 0x1cfc0cd86fa9217 0x12042a841ad835a 0x24ee0eb822a8e7f)) (q (w 0x130249ec23f0f01 0x1b0433e493f8902 0x250648682588cfb 0x134426a814b08c5) (w 0x75408681d29287 0x7560eb826683a7 0x14a24a2c4490a51 0x1a3c23849478296)))) (q (q (q (w 0x1854434817e88e3 0x17c643b85f09293 0x18aa43bc191057d 0x18ae16080031202) (w 0x19c0328013001e 0xaea009c093012a 0x240a480c1f30416 0x14420ecc1d903ba)) (q (w 0xfaa0eec55f0426 0xda24a5c28d0516 0xe2c1b0494d8716 0x25462248524929f) (w 0x8a24a9c1f104cd 0xa241324955825e 0x42a4acc56f12af 0x5bc15d486390c6))) (q (q (w 0xf7c1d5495b857e 0x257e0a581d092bb 0x25863cb80b10e4d 0x258e2bd85890f05) (w 0x100a420c84107fd 0x19c43534965863e 0x259e1ef85668d4f 0x11da0f4c1e90215)) (q (w 0x5b443149698956 0x904122834d05ea 0x33c068854f0aa2 0x187c2e286c9055e) (w 0x17163f983fe869b 0x1dc076496b81da 0x14e40f884f092db 0x25c636685cc92df))))))) (q (q (q (q (q (q (w 0x111a4b9c85901dd 0x1fec28f49758256 0x25de27a87fb8ada 0x1b5a4bcc7ff07fd) (w 0x15b41d0897b9162 0x25fe2bd83bd12fb 0x25600882490129 0x260616e82e30c55)) (q (w 0x160c14080af0699 0x260e42c8256869b 0x158a4c2c0ad12da 0x21d4078498782ea) (w 0xa041574989843e 0x1884157498b8afa 0x72c26946218b06 0x263e240846c931b))) (q (q (w 0x100a4c8c45909ad 0x3b2444c35b1112 0x3dc15d49938176 0x19764b8865c932b) (w 0x25c605d83a51326 0x265e19983290c55 0x266617080af0749 0x135c26881730941)) (q (w 0x83c10982609337 0x267e3f98402933b 0x268e18889a181de 0x21ca4d2c0ad01d9) (w 0x21ce4b6807706ee 0x158a4d3c5390ae9 0x21441ff49a98a5a 0x15b42e980ee90a3)))) (q (q (q (w 0x19be353866e8ba7 0x194a353c1d709d9 0x21d410f486d90da 0xd6443880f090eb) (w 0x26b64cf80ec9357 0x226a4d7c30f0979 0x4a446049b18106 0x26ce18484029183)) (q (w 0x4ba4dac1c9057d 0x10a421949b78286 0x1b7432944298cf2 0x26e61ad86dd8ada) (w 0x25e24ddc6d70ad9 0xef44bc49bd87a6 0x27061458994937f 0x15b436586cd0dad))) (q (q (w 0xb0236bc54b0d97 0xa844ca46358c6a 0x2716364854c9387 0xfee36987f907f5) (w 0x26e2329c6710ca5 0x169436f46d38106 0x271e2b682590ff3 0x272633986271315)) (q (w 0x1b7c303c6290c0d 0x8fc4e5c56d043e 0x9dc12a49cd80f2 0x274608082ba939f) (w 0xd824e9c6070445 0x1fcc07749d586da 0x275e18784c08fe7 0x4ba4ecc36d07fd))))) (q (q (q (q (w 0x3b24edc229021e 0x203c2b649dd8106 0x277e2258432901f 0x13aa4f0c45d0a51) (w 0xb024f1c50703da 0x1a7c2a5462f8c5e 0x202c223469f897a 0x112425e480b887a)) (q (w 0x26a628289a893cb 0x11824f3c0bb04b1 0x13cc2a749e9828e 0x27b605d83a493d7) (w 0xd841b580850731 0x18ce31982c093df 0x13a4278820f0a21 0x123e0b3848e93e3))) (q (q (w 0x3c21fdc3fb0ad9 0x1756314806f0baa 0x27ce17d88ad0801 0xb024fac40d0575) (w 0x19c433146498c92 0x19c63fc856c8cc7 0x9523fcc9c907fd 0x1ff420049c98ce2)) (q (w 0x27de1de87fd8ada 0xe8a4fcc2690571 0xbe24bdc56d12f6 0x112428d49fb8592) (w 0x27fe22c84d093fb 0x99a421c8430ad9 0x22e40774a01814e 0x6b615581ac9407)))) (q (q (q (w 0x1fc24b4c53512d1 0x162420147f18afe 0x259e2988966940b 0x21024b2c58512c9) (w 0x165c00148418b12 0x16662cc80028b2f 0xa2c8c5910005 0x16a400640038b26)) (q (w 0x164e2d88022801b 0x182011c5af0045 0x175c08540618b7a 0x16be2ec810a8b53) (w 0x42a2d8c5db0215 0x177c08545bd8bba 0x175e31682c08217 0x15b2160c6310581))) (q (q (w 0x1b6c2b645d98dbe 0x162e370858a8adb 0x8a2e3c6cd0b8d 0x1b3403040238d9a) (w 0x170636085c080c3 0x16da006c6c10019 0x1a942c945b78d4a 0x16ee31485ba8b27)) (q (w 0x19d22e4c6290b91 0x1b1431b45db8d8a 0x164636385908bbb 0x175a2d7c6c70b5d) (w 0x1ae433b45d78d8e 0x16ae35c85aa8bbf 0xa314c6b90d65 0x1ae42d840038d72)))))) (q (q (q (q (q (w 0x18b635c862e8b63 0x16f22d6c69b0b59 0x1a6c16045bd8d36 0x165e33485968583) (w 0x1792317c6690c65 0x18742fe45e58c3a 0x183630e860c8bfb 0x26fa2ccc61d0b31)) (q (w 0x15ec4fb461d8af6 0x15b432082fe8c63 0x18de17089fa8c67 0x218a334c0b1139d) (w 0x30c131467585ae 0x1a6e3fb861e8cef 0xbfa352c65d01dd 0x22dc07746b390fe))) (q (q (w 0x15d2360c2ff0d73 0x1a3c2b646c5894e 0x159c0ba849e8d8f 0x20403e85988d9b) (w 0x9fc2cd46db81e2 0xb2c161862a8dbf 0x26fe45889ba8dc3 0x13024e7c3c91331)) (q (w 0x144427649f78b42 0x281e34d82b293f7 0xbea504c1150889 0x282e18986b98d72) (w 0x266a506c0af12d9 0xa342b44a0f88b2 0x284e04283649423 0x3b250ac0a7075d)))) (q (q (q (w 0x153a50bc81d111a 0x23cc31f4a199116 0xb3417e4a1b89be 0xcde19b8980943b) (w 0x173250fc6c90a9d 0x198c3404a199432 0xb8416484330742 0x288e34d82ae9443)) (q (w 0x28962a8847f09a9 0x153c33484dd0745 0x289e03b8a1689bb 0x208a514c87101d5) (w 0x1dc4d54a2b83ae 0x16643434a2d86f2 0x123431786988d0f 0xb2444d416b82d6))) (q (q (w 0x122c2448862945f 0xaec0b781d08913 0x9a415d448b857e 0x71414482bc9463) (w 0x28d626782be9467 0x12f2422c2c91089 0x120425e4a37901e 0x1b3636685629473)) (q (w 0x137251dc0a713b9 0xe8a26ec3c90162 0x98a51ec0af0792 0x197a51fc0a703ae) (w 0x18e4167465f91e6 0x2906324833a8c73 0xfea4bec2e112f9 0x12042a543fb861e))))) (q (q (q (q (w 0x291610782629487 0x1402523c2cb05fd 0x140628d8521040e 0x13aa4f2c69d13c9) (w 0x4a41164a498a12 0xbb417482f89497 0x293e122810a949b 0xd5c1ad80590679)) (q (w 0x199c1ed433d8c92 0xbc424743db8c5a 0xbc622584bd0986 0x123e2a7883d07fd) (w 0x282324c4f51485 0x12ac23e4a4391b2 0x294e27984ea94a3 0x13aa52ac28d04c9))) (q (q (w 0x9c43f34a5783de 0x294629a8a5094b3 0x153a52dc2c906ad 0x1dc47345178a2e) (w 0xd361e4834c94bb 0x29252fc2c906b5 0x8a2070c2bb01c2 0x1b40524a6183e2)) (q (w 0x298e45b82fa80db 0x1b52532c3d30801 0x73c15f46d58322 0x29a641e855094cf) (w 0x29ae1e982770802 0xeba536c1cf09a9 0x129c50743af8a62 0x29be1b68526941f)))) (q (q (q (w 0x12ac2ba4a7192f2 0xcd403e835c94e7 0x29de252857494eb 0x23e021808f01e1) (w 0xbf253cc2710561 0x142c2924a7b86a6 0x125c14a856894fb 0x142c148856694ff)) (q (w 0x2a0e0fb82609503 0x143a542c2c905f9 0xa942b44a878426 0x2a2e22f85289513) (w 0x2a36230810f0a1d 0x15d219bc32f066d 0xc0426b4a8f8a7a 0x2a4e1988a5a9523))) (q (q (w 0xc0426a46dd8dba 0x2a5e2838526952b 0x159254cc1750acd 0x1d40764a9b88fe) (w 0x2a7e0f88262953b 0x295a51cc30f1471 0x12642b24a578a0e 0x2a8e14482b89543)) (q (w 0x1372552c1f112a9 0x52c23044dd84ee 0x2aa654382ba954f 0x6be0d785af0be5) (w 0x17ce22f8459025d 0x1b6a555c4970ac9 0x98a556c0ef0156 0x1302557c20f0426)))))))) (q (q (q (q (q (q (q (w 0x13d42a74ab18cde 0x68c0d4859a9567 0x2ade05380ee956b 0xaea55cc08301e1) (w 0x82c0f94abb81f6 0x2afe22d898c957b 0x1ad2560c4590879 0xdd420146b58c5e)) (q (w 0x2b1633784c29587 0xd5a563c33106b1 0x13d43104ac98662 0x2b2e19889aa8c43) (w 0x215412b4acd80ee 0x2b3e0eb822890ab 0x2622568c50b0a4d 0x1a944e74ad380ea))) (q (q (w 0x2b562d282568d4b 0xae2554caa90a4d 0x29a41ff4ad78322 0x2b66287852494d3) (w 0x2ac618f8ab112c9 0x123a56dc1f90451 0xd7c044448f87a6 0x82c10984ea95bb)) (q (w 0x13b610584ec95bf 0x982570c53514e5 0x2c41d14ae38a72 0x2b9e187840095cb) (w 0x21023fcc3d30ff1 0x1d62420c28107a6 0x19cc2004ae9848e 0x1144229848895d7)))) (q (q (q (w 0x2bb61bd886288a7 0x2bbe05980b70b31 0x2bc6120827b055d 0x2bce0c981970b51) (w 0x2bd605a80b90b2d 0x124257bc5390d89 0x65c085449185de 0x82c1334af98326)) (q (w 0xc443744afb84ca 0x2bfe122859a95fb 0x159a580c1bf0311 0x1dc4674b038416) (w 0xb243598a92960b 0x2a4e0f782608d67 0x1402456c8ad05f5 0xa6415d45018d6a))) (q (q (w 0x2c1e2c4881c8d6b 0xe92584c1470261 0x2bc0774b0b85c2 0x16e02d8904961b) (w 0x9dc476860f0e7d 0x2c3e08a84468c1f 0x149a588c1150301 0x2c42546c529151a)) (q (w 0x11fc2604b1390f6 0x4340db88e2962b 0x2c6643d817e962f 0x172a2f8c5f10301) (w 0x135a2e5c93f02ae 0x82c1544325864a 0x14ec2ba4b1b82de 0x13a410781f2963b))))) (q (q (q (q (w 0x83c2784b1f89e2 0x2c8e0b089029643 0x8b2592c1f309e1 0x51c0964b278256) (w 0x1eda594c43d088e 0x9bc1584b2b82ae 0x2cae5958764965b 0x1492597c90d04a5)) (q (w 0x7e41154b3188c2 0x2cce116812f021e 0x15d259ac52d0ae9 0x4644814b378a5e) (w 0xfa42b341198242 0x2cee1e9860e9673 0x138a59ec19f0dd5 0x7541114b3f83be))) (q (q (w 0x2d0648384e283ab 0x8725a1c87b02f9 0x83c2b24b4583be 0x2d260e28aa2968f) (w 0xae00185b30055 0x2a1a5a5c4a508f9 0x5d42514b4d8abe 0x2cbe5978182969f)) (q (w 0x127a53cc19b14f1 0x2b3a5a8c56502e6 0x5f41298acf822a 0x15325a9c87b0b4a) (w 0x47c3da48fb91f6 0x2d5e23c87aa96ab 0x240a5acc4810a99 0x13825adc025004e)))) (q (q (q (w 0x14cc1304b5d8846 0x2d8628284e896bf 0x130a5b1c3131405 0x2d543a74b658626) (w 0xc3c456840296ab 0x2b43984b678b0a 0xf4c1ff4b698ed6 0x2db618782fa96d7)) (q (w 0x9924d7c585135d 0x18fa5a7c477169e 0x24e42ec459f8b3e 0x28462998a108c7f) (w 0x11f25b7c53f04cd 0x14e40fb4b718a7a 0x62212fc26504be 0xa545414b738952))) (q (q (w 0x12642548b1696eb 0x2dde24b8476962f 0x2de61de83bf0e6d 0x238a5b8c4ad16e1) (w 0xc3c2014b7b892a 0x1cd41c2870296fb 0x1ec41c2870e96ff 0x1d941df87209703)) (q (w 0x2e1624984d29707 0xbea17cc2e105f1 0xa240894b8785c2 0x2e2e25584449713) (w 0x2de439483d30f65 0x2e3e18886fe971b 0x1bf25c8c4f50f99 0x15925c9c70109ea)))))) (q (q (q (q (q (w 0xcc0274b958a0a 0x13e14382ba8067 0x2e5e17182dd132d 0x1e325ccc2870225) (w 0x15c41324b9b88fa 0x15cc2b88b9a973b 0x1a8e5c686a29737 0x106a5cfc49f0ac9)) (q (w 0x2ac25d0c3b706da 0x21c1b24ba3870a 0x2e964f4852486cb 0xbb433a4ba78a1e) (w 0x12f40b2813d040a 0x15e425f854d0a96 0x12261c38488897b 0x1616d80050029))) (q (q (w 0x23c233ac44b097d 0xa3415c48f1852e 0xb6c00380149753 0xc44021840305fa) (w 0x116425384d2802b 0x207432182fa9757 0x13642538462975b 0xa442b24baf89aa)) (q (w 0x28da5d8c5330a16 0x11ba51bc5790902 0x21240c04bb382ae 0x2ed61db85689093) (w 0x22ec3df85810fb9 0x258c42e87789177 0x258e296883490bb 0x201e21188070ad9)))) (q (q (q (w 0x2ede3b783790e0d 0x2ee63ac83790e09 0x238a572c33115c9 0x5bc0894bbb82ea) (w 0xdd41bc8710977b 0x1c6c1bb87bc977f 0xe143864bc1977e 0x6e415f4bc38f32)) (q (w 0x2f045e187a2978b 0x2f2617087d0978f 0x1e125e5c20f0451 0xb2421b4bcd86d6) (w 0x2f461db83ac979f 0xae25e9c0890459 0x44a5eac1b3053e 0x2cda5ebc4d502ea))) (q (q (w 0x640524bd9895a 0xc601880e897b7 0x97656d825d0451 0x2e525eec45f11e9) (w 0x14a45e34b958a5a 0x7ac0894bdf86da 0x2f8e257857497c3 0x1302404c8090fe1)) (q (w 0x1a741db8be58c22 0x2f9e18787f707f6 0x18c0eb84f30429 0x222c06782550a9e) (w 0x18e13b85c710ae 0x13325f4c30f1341 0xfcc1b044cd82e6 0x2a062998a8097d7))))) (q (q (q (q (w 0x1ad24ffc4a713fd 0x3fc4da4bed81ee 0x2efe5df8bc297df 0x2afa002c1390009) (w 0x14cc2ba4139894e 0x29fe2978a7e957f 0x2cda49fc579127d 0x14e452b4b37894a)) (q (w 0x2d862968b6094af 0x1cfa559c5771565 0x12945c2473f8af2 0x23c629988f0970b) (w 0x2b9a578c57715e1 0x16241574ae78b0a 0x28e62c28a389787 0x183a5f8c4a71581))) (q (q (w 0x161459d460f8af2 0x2dee0868b7a9677 0x20225eec10d17b9 0x15dc4bb48098afe) (w 0x1a7e2bc869e92ef 0x2ac21fdc58507f5 0x15ec2474ab18b0a 0x2e8e2c08ba2891f)) (q (w 0x192252ac53314a9 0x15f453c46498afe 0x2dee2528b7a94f3 0x2962535c57b14d5) (w 0x15e42e54a598afa 0xbc62bf82f08b97 0xbf25f3c58517cd 0x14425f9c2c90622)))) (q (q (q (w 0x2aca5fac28d050e 0x124c3aa4bf78792 0x2fee109811297f3 0x6225fec4230869) (w 0xa6c15c4bff824a 0x300e18887009803 0x44a602c3110dc9 0x30260c48c07824a)) (q (w 0x7e2359c2e10d65 0xb243e44c0b8416 0x303e105822a981b 0x12a4095812511c5) (w 0x13ba608c4a90312 0x222c39f4c138416 0x4ac5d24c158cda 0x306614f8112982f))) (q (q (w 0x8b260dc22509e1 0x119421f4c1d982e 0x307e257844688cb 0x30863e4844b0fb9) (w 0xa64611c29d0225 0xc9c1cb841e984b 0x30a618986f4984f 0x15d2247c4f5091d)) (q (w 0x50c12e4c2b8a6e 0x30be0a18ada985b 0x1bba618c1ed09dd 0x83c1154c338626) (w 0x12bc4ba4c358a4a 0x30e613b8ab2986f 0x14a261dc1ed0451 0x128c23b4c3d88c2))))))) (q (q (q (q (q (q (w 0x1f1422587d8987f 0x310e17083a69883 0x1e92622c64f14bd 0x1e52623c7a109ea) (w 0x11ca624c79109ea 0x14b45244c4b85c2 0x313e20b8360989b 0x298a628c4a111c5)) (q (w 0xec2075c0eb05c2 0xdc0c543b187de 0x314e1448b9894c7 0x284262ac35f0725) (w 0x72c15c4c5787be 0x316e042822a98b3 0x136262ec4a508e9 0x12642b44c5f882e))) (q (q (w 0x318e1f783aa98c3 0x27ea550c50d1541 0x298456c4c6591d2 0x319e08781430296) (w 0x2982634c1030575 0x1e4a635caa50286 0x4ac2324c499892 0x31be0d98aa298db)) (q (w 0x1f4a638c3130df9 0x1ec2639c7d709ea 0x314a63ac7350792 0x31e60c48c77824a) (w 0xeaa2dec5bd0c35 0x6e415c461b8a7e 0x31f6256847c98f7 0x166263fc0c304c9)))) (q (q (q (w 0xdaa640c0ab0152 0x1cc2cc4c8380de 0x321e1348260990b 0x99c132829317c1) (w 0x70c0e48be09913 0x2b8e0f88ae29917 0x1592337c66f127d 0x323e2868c8d8a66)) (q (w 0x2b1a1cac4130729 0x6d401b4c9186f2 0x127c6474c93831e 0x325e24f8c8c992b) (w 0x11f424f4c9998fa 0x32761c880889937 0x7ac2874c9f8716 0x5cc6474ca183e2))) (q (q (w 0x5cc23b4ca3992a 0x28861988a20994b 0x8ac116812917c1 0x32a634e893e994f) (w 0x2b72655c129088d 0x50c294822d0136 0xae415d8be10296 0x1b2c5594cad84c6)) (q (w 0x294c2a74caf8aee 0x32c618082fc94a7 0x20f61ff883d1565 0x15d2659c45f15b1) (w 0x13f40854cb587e6 0x287e3fb8a1e89fb 0x2b624ecc9d90a51 0x5240704cb788ba))))) (q (q (q (q (w 0x38608082bf0836 0x2b0265cc101057d 0x77c10f4cbb8ade 0x32fe29a8574997b) (w 0x261c660c5310acd 0xdbc43149878a62 0xbcc0b4813f05b6 0xac41598a050802)) (q (w 0x187c33580410086 0x16242e886e70b6e 0x5a6092822c827f 0x44a16dc81f1049) (w 0x1240174cc38932 0x13542b4817901ba 0xbe28581130932 0xff2024c4cb0a49))) (q (q (w 0xc4406ec2e1115a 0x1e1c1b684130f12 0x14c41db85270f1a 0x1242b2856b0a5e) (w 0x2b439440498dde 0x22b6077882502f3 0xaea510c4231441 0x12615c81cf0092)) (q (w 0x108c5d9868d09c1 0x331629788368d1b 0x1ab627086ad02f9 0x3164024850b0225) (w 0x20a2024c2b9038a 0xa6c60c4cc790f6 0x1cba665c0491993 0x94c12a8157015a)))) (q (q (q (w 0x333645685cd10ae 0x1d82667c5050a49 0x1db43b387630d66 0x55c4944cd18ed2) (w 0x1d8c1df80dc9253 0x3763b487210eca 0x2c43d784230f51 0x1694344825708e6)) (q (w 0xff2344c6730cd6 0x1e321fec689077e 0x332c0e5845f170a 0x2e1605d81788d13) (w 0x332c669c45f0a49 0xdb40ab83fc99ab 0x1e24294873b05c2 0xeac3c3875f0e4a))) (q (q (w 0x13642b984a90602 0x15742aa898d0272 0x9a43448cd50abe 0x72c02482a1051a) (w 0x4e6665845f199e 0x1494294855d18bd 0x72c22f82bf0272 0x872024c0491996)) (q (w 0x4e608f8bb3126e 0x4e21fec2e112e1 0x10f209cc1df0846 0xa345af4689894e) (w 0x25c62528cc4926f 0x62262fc28d1919 0x1d43864cc5822a 0x16043fe4ccb8106)))))) (q (q (q (q (q (w 0x2ecc46186c699ab 0x1e1a09cc4230272 0x1b1e3928789077e 0x1ed2461c5811001) (w 0x1d943db87bb0272 0x335e05787208273 0x336638380770ec1 0x332c38280770e95)) (q (w 0x336e5c387529997 0x1ec266ec55709a5 0x209266fc7a719aa 0x338e0bf8ce19042) (w 0x2d1244fc89f02fd 0x180c5a24ce5823e 0x1ed40ab811f02fa 0x1eec3a787650f6e))) (q (q (w 0xae209cc1390daa 0x10d2301c56f19ba 0x21a433e856d0a32 0x47c09c817d0bd6) (w 0x1eec3a787b50846 0x1d943db81570f7a 0x10d209cc73b087a 0x19f42708b450a2a)) (q (w 0x17a42f589071096 0x77c211811f02fa 0x1d343d887a902ae 0x14663d587af0ec6) (w 0x1d7a66ec29b0575 0x47c46f4ce782ae 0x1c1c3b3807519d3 0x33b60ab8ce299d7)))) (q (q (q (w 0x95a677c10119d6 0x1d7c0ab80bb1292 0x1cec67782bb04d2 0x14cc3018191037e) (w 0x1cec28c87490f1a 0x15bc02486890272 0x14b429785310a66 0x4e630181bf0322)) (q (w 0x96430a88691051 0x14bc3c681570176 0x180c0df873b0322 0x6fc4aa81d70ebe) (w 0x10f429986030396 0xde456645198ade 0x33be60589549293 0x5e412b4cf18576))) (q (q (w 0x22b20bcc2690542 0x22340bc82bb01fa 0x20a42f485ef10ae 0x14643d5876302ae) (w 0x14bc29885330e76 0x1e2430181bf0322 0x10f44aa41398272 0x14665a185d882f3)) (q (w 0x2d0e3ac811f0f8d 0x1bac1fb831101b9 0x160466385d881bb 0x331e3d587630f62) (w 0xb6a679c88d1049 0x33b43e74cf58b02 0x331c3af819119ea 0x6440df81390e76))))) (q (q (q (q (w 0x14bc29985310c06 0x1fd457341398092 0x331e2bc856c8c07 0x88267ac2c905fd) (w 0x2b454e4cf78106 0x1a9e27986a699f3 0xaba67dc1ef1899 0x2b043da4cfd846e)) (q (w 0x66c3f64cff823e 0xfcc04187988fdb 0x2cfe1988b3e9a03 0x79c27f85fd0d6d) (w 0x13cc53741e78406 0x62101c54f07fe 0xb843e04045808a 0x17f617e82fb0592))) (q (q (w 0x20a43a9811f0f81 0x12045d94a6f8302 0x341611c8a069a07 0xe92683c1c30579) (w 0x1b9c2df485590aa 0x276e4ed89fa8b7f 0x2f0a684c3cb0c5d 0x9ec36f4bc3848e)) (q (w 0x2ad655a86b68dbf 0x342e1e783cb0c69 0x13fe1038ab509fd 0x34224d9c3811365) (w 0x136c56d4ab5879e 0x2ad433c84269a13 0x32ae65581129a1b 0x3b2687c37b0c5d)))) (q (q (q (w 0x2f841144d1180de 0x3456347846e9a27 0x1c9a31dc63b059d 0x145c4bc4d1787a6) (w 0x342c28bc7f70d92 0x2bc415789b30b36 0x23f268cc7f70cd6 0x346228bc7f70a2e)) (q (w 0x163247ec7f70c3e 0x11642924d19816e 0x34761c885269a37 0x1c9a68fc06f11cd) (w 0x34546634d21815a 0x2b542ec4d158902 0x272410c8a1695ab 0xf4c18887fc8433))) (q (q (w 0x222c5294d238e4e 0x248e49186f094a7 0x3496373866b15cd 0x3ca693c213054d) (w 0xf4c3fe4d2990b2 0x34ae2bc8799063e 0x1632696caef0c69 0x25cc12a4d2f80fe)) (q (w 0x2292698c277015a 0xa940894d338416 0x100423f8bb49a6b 0x18942d0883f0982) (w 0xdec31a4bb58c46 0x84400c809e9a6f 0x34e632e8998813f 0x159a1a1c3430a05))))))))) (q (q (q (q (q (q (q (q (w 0x1332281c52d0a0a 0x10742b3856b0a5e 0x34f625781889a77 0x100269fc81101dd) (w 0x1fc0784d418fe6 0x223405980b70b1a 0x1f9c583821915e6 0x8bc51140b79446)) (q (w 0xb4c22b40b7816e 0x3c210cc4350872 0x2cc68c44398436 0x12fe24084be9a33) (w 0x34ba251c4a308f5 0x45c0ec4d2f80f6 0x7660a88155023a 0x18fa6a1c3bd0a9d))) (q (q (w 0xd0c272463f82ae 0x1adc1a1c42509c2 0x10962d4859b0bb6 0x13522d4c1910301) (w 0x351624986b7894a 0x5fa6a3c5310755 0xef45294d499042 0x29640c988fc94a7)) (q (w 0x294a6a5c2710b12 0xe22435c0bb10d6 0x3ba2ebc5d70cae 0x2c4411646579306) (w 0x187c03786bf14a7 0x94a6a6c2b11072 0x7b44aa4d4f82ae 0x27ae4f58a709aa3)))) (q (q (q (w 0x83c5d34d538b12 0x293c1594d55974a 0x355e21184e4949f 0x333a6acca2b142d) (w 0xedc3fe4aa7954e 0x29f62308a7c9ab7 0x31326aec36d1289 0x1bc0504c4d83da)) (q (w 0x358608a84369abf 0xdb44a2c9450985 0xc3c3fb8be70d3a 0x32bc5d088089ac7) (w 0x24ce17089329743 0x2b6a6b2c12515b5 0x8b26b3c181022a 0x3c408a8d6980de))) (q (q (w 0x95a6b6c1831ad7 0x24360ab8829121a 0x209204fc10f013d 0x17162bd83bd0b8a) (w 0xaa6b7c0030b65 0x1cc17a801b02da 0x34412b855100e2 0x17242d2888b134a)) (q (w 0x9dc339866d1022 0x6fc4aa401b815a 0x13d439b402b88b2 0x20ac3ab416d8e66) (w 0x8e415742f58efe 0xfd22e4c7830eb6 0x684085477f869e 0xabc158822f046a))))) (q (q (q (q (w 0x166c0d3813e8343 0x2ad40d0827f04f6 0x19ac30f84011a16 0x247a09fcab90dce) (w 0x1fd420141a18336 0x3bc1348812834f 0x189c40882b1046b 0xc4440048138ae2)) (q (w 0x2ad60cd8812923f 0x1e4248fc85d123d 0x15c46444d7183e2 0x35ce18888c29913) (w 0x247c6bac3750f25 0xabc2a483fe923f 0x187c335851f8a3e 0x15262e786e70fde))) (q (q (w 0x20fc30f86bb0a3d 0x1bba28fc6050bfe 0xc44200491f923e 0xffc06482ae9aef) (w 0x223441f861f13ba 0x87a2ffc6050bfe 0x152428f89dd147e 0xaa43a480830472)) (q (w 0x1d22154c3750ae2 0x27c417a46058472 0x99c13481d70c42 0x147c55b857104ca) (w 0x62408a86050a92 0x99a17ac85d036a 0x18160f7851f8ae2 0x222c5598757156e)))) (q (q (q (w 0xffc339866d1022 0x8e438f83d30502 0x18843ab4a3f86ea 0x181638f82810c0a) (w 0x18126bcc2690fcd 0x28ec1ba85491572 0x28fc2a487f90e3e 0xdd442e82f50552)) (q (w 0x64426b87d68553 0x148415984490976 0x1b9c18087ef0c3e 0xbd607689ad0b9e) (w 0x172430f86e71571 0xbd4053826304d2 0x20c2ff821f03ae 0xaa43ad87370472))) (q (q (w 0x1e4c42e857106ea 0x26f2131c91f01ea 0x1e0c3c0872306ea 0x1f405585968553) (w 0x204407880ef0102 0x904339810b0977 0x1fe41ff81970326 0x1c7c1e988410c0b)) (q (w 0x170c05e49ad86ea 0x152407840038006 0xdd44d682390106 0x29c0eb851e817b) (w 0x20c2ff82f5043e 0x2f43ad87370472 0x204455c40bd86ea 0xbd61e983ff0ce6)))))) (q (q (q (q (q (w 0x2be431782ef0aa1 0xac4200898b045e 0x1b9c445861f0cd6 0xdcc1b78ab90b9a) (w 0x1d641e9828105ea 0x1cec05e87dd0e6a 0x3d442e82a904c6 0x35c428f40bd923e)) (q (w 0x20444458ab3156e 0xa041ff86730cda 0x1e5442e872507a6 0x60a131c79306ea) (w 0x23f2154c0f11042 0x2be217ac621048a 0x15c44f845498b2e 0x17fe0ba82648b87))) (q (q (w 0xb0c4d98309115d 0x98e07a82628c43 0x208616488070f9d 0x247c05e82630ee5) (w 0x98e39c80ee817b 0x262a05ec0bd0f11 0x1a6e3bc88910d36 0x80a39ccab915f9)) (q (w 0x1b9c33585cd1116 0x224636589ea8407 0x2c1a457cab90e91 0x22be45788fd911a) (w 0x99248fc45f09ad 0xa3c13249ad8526 0x28ee58c85d893d7 0x98251fc57109e1)))) (q (q (q (w 0x29c50b4b198ae2 0x20c43a89dc9ae3 0xa162de828490eb 0xe8c1ff8351142d) (w 0x173437388b10cd6 0x2adc0538787077a 0x1bc50b45bd90ba 0x16f605f85bc9af7)) (q (w 0x26c11681471911 0x99c65085270a4a 0x22bc05e85710b7a 0xa0410145bd8f2a) (w 0x186616486189afb 0x24526bfc1d709e1 0x15c41d949158ae2 0x5d40b78baa9b03))) (q (q (w 0x360e35187fc9757 0xb0c1b983091111 0xa041e988909113 0x147a6c2c85d0e4a) (w 0x32842934d8783e2 0x16f46c287949b13 0x15c423e40bd817a 0x2f605e87728b7b)) (q (w 0x1e226c2c19b1071 0x2bf453240bd817a 0x239c33580830e3e 0x20c4734a658fee) (w 0x29946c6c75b1b17 0x363e07f80f714cb 0x45460688b3087d 0x190411182fd150a))))) (q (q (q (q (w 0x2ae42e785d11096 0x16143ad80831806 0x75c07f8d8f0af6 0x3646452873a9b1f) (w 0x1d6c57e83d319a9 0x364e6c5871f0eb2 0x35dc1ff83750dfd 0x1cd46028ac29aef)) (q (w 0x1f746018ac29b2b 0x2b0e6bb8d9507a6 0x22ec07f80f71b25 0x321c1014d779b1e) (w 0x28044ee4c878ae2 0x300c2004d8f8ae2 0x321e3738c870cd6 0x3fc6438d8f0e91))) (q (q (w 0x364e6c5871e990f 0x321c6c983d31b19 0x10f2643cd7701ee 0x19045f987c91166) (w 0x22ce3808ab90ba2 0x1d6a6c6c47d17b9 0x321c2bd85851166 0x28044d148b381fe)) (q (w 0x20446c788870dd2 0x15c41a78ac30ce6 0x3dc6bb88b31176 0xc3c37d48b381fe) (w 0xc4437b4c878622 0xdb42948c8708b2 0x44a6bbc40107fe 0x117c0894d8f88ba)))) (q (q (q (w 0x2d2422f8be09b27 0x321c1b685291b2b 0x255a6cbc40107fe 0x51c1164d998ae2) (w 0x149c292809b1b37 0x32b4134854f09e6 0x2adc2b88d9917c2 0x19cc33688111116)) (q (w 0x32b62bd80ff1b2e 0x239c6cbc64314f5 0x20042bd881d1b3b 0x15ec65683d3180a) (w 0x2002656c0ff01ee 0x2b626cec81d1b3a 0x36742c287d71b2a 0x7c40f58cad1806))) (q (q (w 0x23a40894cad81fe 0x26c29481471b3f 0x32b411582291132 0x22ce05e88b30ae2) (w 0x2b0a656c3311479 0x25aa6d0c8bb0ffe 0x22cc6d0496b815e 0x2f605e80ff01ee)) (q (w 0x622459c31f0ff9 0x1f526d1c1250372 0x10041ff831f06ea 0x2f605e87889b4b) (w 0x2c341988b410b99 0xc5e18b862a9b4f 0x149a6d4c5790f71 0xef450f4dab8726))))))) (q (q (q (q (q (q (w 0x36b60968446943f 0x2ba64878ae90e09 0x1c26487893d0e11 0x5fc0c181970245) (w 0x1794010801f19ea 0xc2407786350006 0x190c43d83cb079e 0x17644bc8801111a)) (q (w 0x239c040807d103a 0x243e03b80f08bcb 0x7da49ec19d0fcd 0xa5c06b8a810a06) (w 0x2b442f081f69b5f 0x36ce1a083da9b63 0x18d26dac3e90a05 0xd441d14db79902))) (q (q (w 0x47c2f64db98cc6 0x36f64088b0c9b77 0x124c3e74dbf8bb2 0x124c37c4dc18faa) (w 0x36fc3974dc38df6 0x15c414a82609b8b 0x20746dc8a169b8f 0xefc4b54db992f2)) (q (w 0x372655a85d892d7 0x372e39d80f50dea 0x2e41bd8381062d 0x20fc07783ff0802) (w 0x189403f807b0dce 0x6860d087ed0c3e 0x261c18bc3a904c9 0x201a3f6c571052a)))) (q (q (q (w 0x373e08f8dcd8592 0x134a41ac5711069 0x37462b9845f039a 0x11da6e9cd8b0e91) (w 0x1dca6eac5730ae2 0x37663c48dd78b12 0xa546304ddb9ba6 0x24541584c618ae2)) (q (w 0x377e55c87589bbb 0x6741878bb51031 0x249c4bc4bb58ae2 0x2a42493c5710ff6) (w 0x2ab431a4de18892 0x25e44088303079a 0x13a26f1c5d91002 0xc5c2b44de58ae2))) (q (q (w 0x6744eb43178ae2 0x17442d0878f13af 0x15c413280a701de 0x4546e64de788fe) (w 0x1e340a7878b0f22 0x5c22f81cd1182 0x2c640f881eb0226 0x15cc6f384930932)) (q (w 0x223c1164dcd8e76 0x157429385250136 0x223e6e682950522 0x20fc2618d5d0805) (w 0xac431186250b42 0x44a6aec19d061e 0xa546ae878f1ba2 0x223c5d8831704d2))))) (q (q (q (q (w 0x41c3c487730e76 0xd3c1fa8ddb11e2 0xc5e6ec8573017a 0x7c4447c1eb0a19) (w 0xea42b38d7b0456 0x15c41328571014e 0x96c68f822a8753 0x37366f187309af7)) (q (w 0x1f1a6e8c5611b01 0x100a410c7d91042 0x67418788130ce6 0x20841ba86211b9a) (w 0x11f42b98dd109a6 0x44c0a18129028e 0x15cc2b8822d022a 0x373668f8291052a))) (q (q (w 0x361c6bd8573017a 0x23c439d83a91af6 0x22fc3b98573017a 0x1e246ed877f062e) (w 0xea61ba8926862f 0xc923bfc2950225 0x640504d7b8ae6 0x37461fa838f021a)) (q (w 0x1bbc1de8311109d 0x1bc3ca88530f12 0x41c05f80d31ba2 0x34e053885d049e) (w 0x2b9a429c0f50185 0x16f2562c30f158a 0x214c06945bd8ae6 0xf4c10180ee90a7)))) (q (q (q (w 0x1dd43d287270502 0x3d442983f30f32 0x217418b80a701a6 0x1c041de86f281a7) (w 0x26b62b889ac90a7 0x2b126e8c10701a6 0x35f43eb4ac5833a 0x2b143d68731161a)) (q (w 0x17562ea86729bb7 0xc0402584010142 0x17fe2b885fe8097 0x1c8c3be8d251619) (w 0x1352692cddb0eee 0x15cc69281c70096 0x236441984490e76 0x2c32025c0f5071e))) (q (q (w 0x1e9c39582811432 0x13cc02587bf0ef2 0xfd4351838f0a4e 0x1e12025c0f510ba) (w 0x17fc0258a1987e6 0xc5c0698dd10a3e 0x1cc414087d68097 0x34c0c88a9481a7)) (q (w 0xabc40c82b30802 0x34e2b9861f0cd6 0x206639880af0f59 0x321c3eb86310f59) (w 0x135423f854a952b 0x19ac36484010602 0xa3c5224dd18ae6 0x364c54a428f8ae2)))))) (q (q (q (q (q (w 0xa3c39d8449158a 0xa3e47e80ef014e 0x4cc00a85ad0cb1 0x16dc320866b0712) (w 0x1b9c1a382d10226 0x3bc4d18a030ba2 0x361200ac311014e 0x9a406d814d1abe)) (q (w 0x267400a82650226 0x214c0cd808b0ae2 0xe3c2938513051e 0xfd43b9873b1066) (w 0x56025885d062e 0x204447784390301 0x36e0cd862710f6 0xf2c147c2d10bad))) (q (q (w 0xbf4200840305d2 0x36c322867305f6 0x1d2c3d286f10622 0x22c00a83f30eea) (w 0x1cec289885d062e 0x44a00ac1070f12 0x349422f80c3155e 0x15c441985270892)) (q (w 0x21741fa86a3071e 0x5407a87891432 0x5639d83170096 0x2ada025c2390341) (w 0x19cc0d0c2651022 0xe262b88c870802 0x9ec21cc62f15f1 0x18745118d0506f6)))) (q (q (q (w 0xc0c37f86f30472 0x1bca2d6c3110612 0x100433980db0c62 0xc4431845ad8b5a) (w 0x16b4374874d0cb3 0x1d6c02587008b5b 0x12e2d687dd0f66 0x1e0c3bb86590dd9)) (q (w 0x1ec4682874c8b5b 0x1d6a32cc19b077a 0x66c32c87dd1a0a 0x12e2d6804b10a6) (w 0x1bd42d6c0db0bb1 0x217402587790e9e 0x1d2c2d686f08097 0x217402583f30eea))) (q (q (w 0x1fc181862a8097 0x3c420080a90156 0xe04373883f01de 0x2a630f862506f6) (w 0x1c9c4c583d30ff2 0x1d2c3d287a3110a 0x2a44c546598eea 0x1ec439482390ff2)) (q (w 0x1fe66df87348153 0xdec1c083030871 0x145c30e863104f6 0x2a605487f91a0a) (w 0x1d6421cc2810a2d 0x2bb2054c0a90e3e 0x64c0cb82790606 0x17244d9840107fe))))) (q (q (q (q (w 0x1b9c30f866b0566 0x1d6c39b8239161a 0x2a605487dd0f66 0x17263bb8dbf0e45) (w 0x19641f986a30152 0x1a6c39540a990ba 0x12c07a80a90f7e 0x1cec18b885d002a)) (q (w 0xc4406d8aea802b 0x2c1c44688148097 0x4dc14240a98ae2 0x5fc0c0820502c2) (w 0x189c43d88ef0562 0xc440cd84010ce6 0x58414246598dd2 0xba41a3828e8d37))) (q (q (w 0x19cc17d82fd0806 0xa3e18880db0c8a 0x98240ac2971739 0x41c14b88151b5e) (w 0x1bda40ac0150ae2 0x20ac08a811f088e 0x64c0cb82850402 0x189c30382b3055e)) (q (w 0x12c37f82390bb2 0x150c12785730cb2 0xc4466a4285818e 0x1cec14287810dda) (w 0xb846828dc0850b 0xba41a382d107b6 0xbec17e840313ae 0x36c32286730d52)))) (q (q (q (w 0x11fc2a183110336 0x190c1fc82fa8cb3 0x370c170881d124e 0x1bfc3798239176a) (w 0x15c41db85690cb2 0x336c4eb8bf88cb3 0x20ae23f86450d52 0x5fc12282410d35)) (q (w 0x189c43d88ef0562 0xc440cd882b0d37 0x1964374874d0eb2 0x15c41db85690a86) (w 0x3bc1ce8bac8cb3 0x1bb418885d91022 0x23c414286590eee 0x93c08380c7052e))) (q (q (w 0x375c00a88150e76 0x169c30f42858f12 0x3bc1df8d388b4f 0x1cc440c87ad0f96) (w 0x20561f48c608cb3 0xefc442cd391619 0x15c4061826691df 0x1e141f9838f1b62)) (q (w 0x169c159426781ea 0xc0c69b45a78ae2 0x10041ff8c811317 0x1b9c41f80ef1366) (w 0x18d2522c61f0c4a 0xffa54ac3d1079a 0xd9a4c5c4011316 0x2b160378aaf86da)))))))) (q (q (q (q (q (q (q (w 0x2bb61f9857118fd 0xe7423f846916ad 0x3bc5b689d715ce 0x1b9c45585a1107e) (w 0x179c30f86230c4a 0x15cc2b8819d0562 0x188e1bd85f88bcf 0x1d244ebc2391445)) (q (w 0x2bb413487730f26 0x99c3c28aed917e 0xc5c00a828501ea 0x99e1db8400802b) (w 0xe3c142c08506cd 0x2eb618b878496af 0x8b25dac01516ae 0x26cc4c54b139626))) (q (q (w 0x914409859b0ce6 0x9a413c827d0b4e 0x1afc00481808b4f 0xac441c861f148a) (w 0x19ac4d945a78b4e 0x2be4077862f0dce 0xf341e882790192 0x2ad41de8aea879b)) (q (w 0x1f7437f87b10622 0x204e40985d887a3 0x2b8c5c987f71ba1 0x66c380851704d2) (w 0x1cec4098191035a 0x20e46e488529073 0xfcc1e8873b07e6 0x175a1e8c7890e76)))) (q (q (q (w 0x100c16882e90772 0x19cc17e82fb0802 0x1ec41888ab50c8a 0x1472168c7bd0dfe) (w 0x166c224824109f2 0xc04181863509ae 0x335435d837b0702 0x65c37e87f712f2)) (q (w 0x204c0c881930336 0x1cec57185730712 0x159c4478c5a8713 0x15c45718389076e) (w 0x66c34d4389852e 0xb441c48dca8d37 0x22fc00a808b07a2 0x2eb408383f3176a))) (q (q (w 0x100a168c3170e76 0x1bb418887ff155e 0x2ed445f82d10ef2 0xb4600a8bad010a) (w 0x316a18bc7f90f61 0x10e43d9438983e2 0x91436f43d18e52 0xc0c23f863501a6)) (q (w 0x1fdc36b837b0702 0xa040b6861d0c62 0x36fc39b40d38a2e 0x32ba069c3d101a6) (w 0x1eec3df872b0502 0x22fc18b838901a6 0x2a42069c3f30d46 0x2f841168cdf028e))))) (q (q (q (q (w 0x1eb42b988150456 0x1ca42d38191033a 0x15c40d085d8862f 0x135c1808cd48343) (w 0x50c6df85730e62 0x8ac5f0822d028e 0x68413482950bce 0xfcc04286c7062e)) (q (w 0x1cac6df87a68343 0x1cec1f987930342 0x734470822c862f 0x2f8411543898ae6) (w 0x1cec18b80d287a3 0x545d68bb5117e 0x8aa00ac2d101ea 0x542e440d383e2))) (q (q (w 0x2eb41f982d101ea 0x36e200acbb5117e 0x2ec50b42d18176 0xc44444813e862f) (w 0x2bf46ce413f8106 0x362c3a744399b16 0x33fc46f44398872 0x1bd468087b90336)) (q (w 0x10e42c485870e9e 0x1cec3c2857307ea 0x47c4248a848b4f 0x179e2c487888b93) (w 0x1d9c54a845913b1 0x237c08b811f0b36 0x1b7e47e80ee8d8f 0x9543dd81d71069)))) (q (q (q (w 0x26942e688571262 0x1cac680826f015a 0x217442d85890e9e 0x169c07a83f51ba6) (w 0x10e22d3c0150f0a 0x10e62d38785117e 0x2a523fcc8bf1b15 0x91412081930b36)) (q (w 0x19ac15782b107fe 0x188407786e70c3e 0x221c38f826f015a 0x1fe43a787450eb2) (w 0x10e407a88bf0f0a 0x1dcc00a873b0b4e 0x17640378b128873 0x543af45a791ce))) (q (q (w 0x378c1b786348ff3 0xc24181888d0db6 0x174c6ce881d0156 0xffc1848a948db7) (w 0x223441f8aad140a 0x9f409b824c9027 0xac4159818104f2 0x2f3a126c5ef0c4a)) (q (w 0x34d40174815822a 0x14a42938ad108be 0x2692017c5730ae2 0x20d610181d71046) (w 0x367241cc1d71391 0x21266a682711806 0x2041848d2d01dd 0x367444683cb079e)))))) (q (q (q (q (q (w 0x9c440e889111ce 0x21240cd870110b7 0x2b442d87369093 0x217640e888d01de) (w 0x2172444cd510225 0x212639d884901ea 0x33044c382a30225 0xbc192845f0a46)) (q (w 0xf8c2d38191035a 0x1cec1fa8573020e 0x1e1421c87f91092 0x6b65b486de805f) (w 0x2b408a89090e5d 0xc04077822d1a8a 0x3674446887b00de 0x6b440e85d911ce))) (q (q (w 0x169c0c8819d0e76 0x212401780f5035b 0x10e400a87850e76 0x2b6a017c7890ff2) (w 0x35ac0c043258252 0x19cc3fcc87b1022 0x1bac1888a051093 0x2106420872101ea)) (q (w 0x3d439083d30c09 0xdd4420819b0dd6 0x281434d86728c0b 0x1bac0838311018e) (w 0x1bc3fa83fe8d37 0x4542cd822d152a 0x60413c827d048a 0x32c2122c2b10566)))) (q (q (q (w 0x19ac26b82c91156 0xffc342844908aa 0xab41e685af0a42 0x1b0c310857304f2) (w 0x6740c883751026 0x19ca13cc1970326 0x166c54a83ff0976 0x9e4157824115f2)) (q (w 0x6740c981970ed6 0x204c31285ef048a 0x181434d80f50e42 0x1e143b783750c42) (w 0x9a41568926848b 0x3bc68c8af284f3 0x204408824104fb 0x90647385d91446))) (q (q (w 0xdd46a5870104f2 0x169c0cd81970dfe 0x10e401782450f0a 0x28ea0cbc0150e76) (w 0x9e647e80ef04a2 0xea439a43cd8fce 0x9a446a826f055a 0xea412087928753)) (q (w 0x9140cb80f5079a 0x10e400a87850e76 0x14a2017c789005e 0x8ac114809b0be6) (w 0x1dcc2f3802e832f 0x15cc2b88836805f 0xa3e147804a848b 0xea628985890116))))) (q (q (q (q (w 0xe3c1d482850e89 0x16242d643a9869e 0x18c4557869a8873 0x1dbc21c8745010a) (w 0x1d8c37583110752 0x1eca1d4c58907e6 0x209221cc19b14b2 0x12ee21c845591fa)) (q (w 0xa3e2898589051d 0x20443a9882b08f1 0xa3c3a6882519da 0x15c40cd83110976) (w 0xa3e2c4808b0ae6 0xa3c22ac4550de5 0xe3c14283f3069e 0xdec1ed428f8e76))) (q (q (w 0x26cc50282e908f3 0x36c322867305f6 0x16243d8874d0096 0x16ac2d9404b8622) (w 0x1004179802d000a 0x19ac02180410302 0x5540a885b710d2 0x338c4d185d10dce)) (q (w 0x150c02580bb104a 0x16240cd83110976 0x8b2002c3f308aa 0x21a4529404b822a) (w 0xbcc23c40db8ba2 0x1044d98401140a 0x1b9c2db866b05e7 0x11e618885890ba2)))) (q (q (q (w 0x16242dc883f05e5 0x9440bf42f38622 0xbcc31285ef0562 0x10e42a1847901de) (w 0x9460cd85890f62 0x66c12880db1049 0xa3c002808508aa 0x1cec1f9808b0752)) (q (w 0xbc08380c7002a 0x9ac21287ba800b 0x45c0ec825516c2 0x1efc0a8874f023e) (w 0x21411641078a26 0x294a083c115020e 0x1ef4682874f010a 0x60453c8107117e))) (q (q (w 0x215c48388690c3e 0x17443738ced19c6 0x2ec412819b0b9a 0x143b287a70dea) (w 0xbc1f980150e76 0x81410d86c6800b 0x60415982b102c2 0x354a083c58902fe)) (q (w 0x6446a287710502 0x21a42e6888b020e 0x1004180861f0ba2 0x162458686e70cd6) (w 0x35f46a28770820f 0x144c083824d0322 0x1004180888d0116 0x162458686e70cd6))))))) (q (q (q (q (q (q (w 0x5841028afe820f 0x6440bf82b30562 0xd3431a87711a8a 0x1dac083876f06f6) (w 0x1da418083030612 0x266420083ff15ce 0x22c4434861f0cd6 0x2c342e685d10dce)) (q (w 0x16243b187211706 0x58647e88ac820f 0x27b41ff82dd1a1d 0xee431741d99366) (w 0x7664d981d90776 0x94612a81d718b5 0x5439d8161020d 0x1407a802f07e6))) (q (q (w 0x1d32002c7730f12 0x353200ac7970106 0x41e0cd802f8b12 0x5aa0b0c0b50c55) (w 0x5ae2a5854f05de 0xa061b683f91289 0x3ba0f7c1ef1631 0x2f844aa428f95ea)) (q (w 0xbce57c8a4e85bb 0xd363cb8dbf0e4d 0x1d243c2813f0f29 0xfd447885890dde) (w 0x2fc4d68112827f 0xfe62b889ea8753 0x53c22e845f0f85 0x6740ea8115023e)))) (q (q (q (w 0x212c30f8ddd0322 0x20c55c85cf0dce 0xa0eac5890ae2 0x7543a44003803e) (w 0x2fc1fc83a9002e 0x362a0eac73b0f0a 0x221c2f243a98b12 0x93c2c483a90eb6)) (q (w 0x23c4063839b0e76 0x4fc3c283f503aa 0x9a408386ee827f 0x15c46c6878e820f) (w 0x357401781910ae6 0x994478858904d2 0x2fc39d85711912 0xea6149811283ab))) (q (q (w 0xdd42c482f50f21 0xbc3ca81930f26 0x147c0f88b9d04d2 0x1e1447880bf0e76) (w 0x2fe1fa813f03aa 0x1d2209fc0a70dbd 0x7dc58c41938106 0xbd6249847a83ab)) (q (w 0x1e121fcc2910efd 0x66c1264439915e 0x3bc44687250dde 0x2e72126c589014e) (w 0x1cec045824d020e 0x2fc21c8513042e 0x9361f683b2820f 0xfb61fa813f0ae2))))) (q (q (q (q (w 0x5c0c880390065 0x9a414a83f9005e 0x41c09f83ed173a 0x10e405f873b000a) (w 0x2fc09f824c805f 0x2e72019c57107ea 0x147c0f885891b9a 0xbc09f80330e76)) (q (w 0x1e1421c80bf07ea 0x15cc560878a805f 0x17840a38ada8067 0xa8c07140398a52) (w 0x216c3ca406980d2 0xeca05fc5890ebe 0xfd405f83e3027e 0x41e01787850ae2))) (q (q (w 0x1d7a09fc0ad0ba5 0x41c21c80bf035a 0xbc3c285890e76 0x41e2c488e6817f) (w 0x9e20d6c7410f9d 0xf3439d42798b12 0xd2c1ed43cd8b12 0x36744bc87fb0606)) (q (w 0x9c4156862106ea 0xab61cd858904de 0xf3415685890481 0x2fc1fa875f0f26) (w 0xbe39d802f0f0a 0x189c07780a71bb9 0x162458385d9111a 0x90622f8832817f)))) (q (q (q (w 0x60a156c0a71229 0x224410d83d30006 0x1fc07782ad1446 0x239c446887b00f6) (w 0x93c2c48b070bb2 0x1ee0538b9c8007 0x3bc03d824107f1 0x2c1c001888d0f66)) (q (w 0xbc1f9874d0f5a 0x223411a40038e76 0x16242b88b071122 0xe7417d421b877a) (w 0x1cda120c7fd046b 0x84c0a683f90752 0x1ec41985270146 0x223403780ef161a))) (q (q (w 0xe3c2c48b0711ce 0x2fc0ce80030436 0xe39d8005005e 0xbc002c3f30f0d) (w 0x2fe249878c80f7 0xbc1c782850005 0x1fc446828e8007 0x1e4a083c107160e)) (q (w 0x9a405440038006 0x9046f0851c8437 0x207c32186bb01de 0x16242b98b070fee) (w 0x16244eb42098412 0x16241de8516851f 0x2bb414b80a8855b 0xa3c28982ad0eb6)))))) (q (q (q (q (q (w 0xbc001807b0436 0x1e5414b81a0851f 0x2a415685890a26 0xc39d828f0436) (w 0x9f2001c07b005e 0x239c13c888d00fe 0x1ee1358589160e 0x2dc1f987630e76)) (q (w 0xfcc3b185890e76 0xe3c14283f30e9a 0x152a054c3f30f62 0x1dc205bc27f091a) (w 0x25f43b480b7048a 0xee44bc8349067e 0x34bc3b585f90d2a 0x2e418783030612))) (q (q (w 0x209407782410e8a 0x239c44686430d92 0x2a42c48b070fee 0x2bca05bc02f0006) (w 0x1d1405c822f1a5e 0x288c446882501de 0x162458388e70fce 0xc05480b70343)) (q (w 0x1e4a054c73b005e 0x2a601780a916ae 0x1d3411c807b1445 0x1ee1f985890ec6) (w 0x67457c82090ed5 0x8e468281070322 0xbca05bc5890e8a 0x22c430f866b03b2)))) (q (q (q (w 0x9b413585cd0dce 0x1ec2c480b7104a 0x1ee39d807b0342 0x22c42c481d915f1) (w 0x2094373866b0b9a 0x1d7c135882501b6 0x2a403d8005010a 0x2de39d802f0006)) (q (w 0x20942e6885704a1 0x1405b875f0176 0xbc00180a900f6 0xbe47f82228007) (w 0x60203dc5871279 0x191c19040a9959e 0x2b3c0c140b78c5a 0x21ec0ab863f01b7))) (q (q (w 0x36c12941078bb2 0xe001878881b7 0xe8a0d0c573088d 0x2f3a0ecc3a5066e) (w 0xb243964209823e 0x8be0ab8c4a8437 0x9061b983091001 0x9163e883bd0f55)) (q (w 0x1c8a128c5731651 0x75c111426b9076 0x9e6283852484db 0x1dca136c26d04c1) (w 0x1a1c22b40038006 0xb9418481210276 0x2a1453a88070866 0x190421182c919ea))))) (q (q (q (q (w 0x1b64328856d0cfe 0x9f6195862a8277 0xb9416f83090242 0x2a1453a880706ae) (w 0x1904164837519ea 0x9fe36c86510ada 0x2662147c15713cd 0x5d426942ad877e)) (q (w 0x2e417383a685e7 0xc8642f854a85cf 0xa3a195cb431041 0x1d243c6834983be) (w 0x47c484439d8ebe 0x1db43ab87c50f9a 0x1da415687208753 0xf3615f80f7104a))) (q (q (w 0x26ec42b839d0751 0x29521cec5d910f6 0x20441ce83ed956e 0xe7639d80030bb2) (w 0xafc0c88a6f0ebd 0x3fc6438d9c8873 0x1243c2843908ab 0x1cec2ec887b0006)) (q (w 0xedc54081d488af 0xaec07f8c870ffa 0x2ff223cc049051a 0x1ea4224848d823e) (w 0xfcc41987ab0e9a 0x21ec23c84570752 0xc36c85d90cfa 0x10e222bc39d0e76)))) (q (q (q (w 0x200221cc5d910f6 0x204419583750e72 0x22b43b1432b8bb2 0x12ee3c283f308f3) (w 0x10e407b80ff0656 0x20441f685d91022 0x72c089432b8bb2 0xc22b832a87db)) (q (w 0x1e62195c39d0e76 0x1ed43d38dcf07e6 0xcac3db874f0f76 0xa3a195c73b073a) (w 0xb8423986930b4a 0xe760ef81570846 0xba21cc5850eaa 0x115e1f987850106))) (q (q (w 0x55c0ef84390f5a 0x16143aa811f0ed6 0x17241f9879e8873 0x64407f8c870cb2) (w 0xa345d489c10576 0x1f4c3e187cb0872 0x1e4c2c280490eaa 0xcac39d80030b02)) (q (w 0x1e9c680802e8657 0xcae19587888873 0x1da43a98ce50f81 0xb8448284728a2f) (w 0x76c3b7800b089e 0x2d14110843503c2 0x212c08f8807043a 0x26ec49a86d90cfa)))))))))) (q (q (q (q (q (w 0x8bc3a2400b8846 0x26ec49a84230016 0x1d9c1a487508017 0x212c1d485170016) (w 0x21ec4dd88570db2 0x20c50c400b8bb2 0x2d141108763045f 0x9fc3c24349823e)) (q (w 0xd243a6875907e6 0xd26041878484ff 0x1d443d4822f1979 0xea428b827f0ece) (w 0x1764425887b0016 0x212c672400b8db2 0x1d3c3dd87b50eca 0x2a82005c00b0db2))) (q (q (w 0x6446dd422f853e 0x20444dd88b1079a 0xd24111427f8bb2 0x1da43d581df07e6) (w 0x20cc30c87848693 0xd2421184350892 0x19f4425811f04fe 0x4ec3c2427f8db2)) (q (w 0x11cc170874d07e6 0x1d6c0ab84231a06 0x24d413f87450ea6 0x21ec1d485131376) (w 0x2654396413b8bb2 0x77c31f826904ee 0x1d443e087c50f92 0x9a44ca427f8ece)))) (q (q (q (w 0x1b2426e8a1f0e5e 0x26ec45888570fee 0x1f3c3e884f50692 0xd2636c884b0ed2) (w 0x271c239839f09c9 0x1b64479815703be 0x13821e6c9bb126a 0xef40ec847300b6)) (q (w 0xb3417082330a2a 0x23cc1e6876f0ee2 0xb4c4dd89351162 0x108c21a8141100e) (w 0x16e08f86d90cfa 0x8ce2ec887b1211 0x8cc3b18dcf1431 0x16e08f834900b6))) (q (q (w 0x7fc0f181190305 0x11cc270848705ca 0x55c21184f508de 0x1d143a987590eb6) (w 0x24d436c88f300b6 0xea42ec887b1376 0x21ec13f813b0016 0x362c3ce400b8bb2)) (q (w 0x16e6e287ab07e6 0x143c543820f1631 0x2ff402d41198a4a 0x4ee36c867d023e) (w 0x1d2c1f989cf0e99 0x1c7c21184330592 0x19f409d87530eb6 0x4ee4dd88b10db2))))) (q (q (q (w 0x1ea41f98d8b0f35 0x1f043e4872d139e 0x26ec458813b0ea2 0xfcc4e787ae8277) (w 0x19f445882090f42 0x1f6c39986d91376 0x4ec3ab87c50f9a 0x1cec4e081190892)) (q (w 0x16e02d87528467 0x18d424282ad0e6d 0x17419781590b32 0x25f41d2847308da) (w 0x24d445882cd05c2 0x27045bc84231376 0x36ea13fc11f100e 0x112c48b879f0daa))) (q (q (w 0x1e8c3938c470f4a 0x24121a4c4490ae6 0x1384141818303c2 0x2e3422784f50a9e) (w 0xfcc3d887b30e52 0x1b246e782cd0692 0x21ec36c88f30fee 0x47c40384230bb2)) (q (w 0x47c40382d304fe 0x9a458c427f9382 0xf4c270854f03ae 0x1d643ad871f09ea) (w 0x4ec119842304fe 0x1b6447987f70d92 0xcac00589c100b6 0x9dc73b0006))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008928924963815577),(2,14967038042),(5,23021349496673258453797310883286324527761608941615),(6,15532473782929555783687),(9,5679292589441038684265956960772106),(10,981902378725490711),(13,874024357973806524243017670672),(17,15384917846937680576523),(21,616566985941803192001534238888),(23,2029367053930761338902),(24,66497856829283426775498896),(25,136905372721254),(28,76473745542053789032677545),(34,114910240563337),(36,139104932995265),(37,12282150951),(39,106115422920864),(45,8634080629279001935978),(48,126033542186047456325828627),(49,8458230324886134136814740573495322),(52,76472675473257231524511897),(54,7969804175746853445768),(61,62126769537071),(71,86448231532086434510086161),(74,84629271881429188815798289),(79,6973684499365963677840),(84,1360187696202776623),(91,33853465102418673146593296),(94,623993719151244479538979348567),(95,139104396091498),(105,133603213631638),(109,94911819497360631901052970),(110,579421831705618402075982102586),(112,8302034751046783672473),(117,481935193276629014),(131,6752084850557898416175),(133,222104838832168),(140,9298280542513307312315),(156,1139548710609158337),(157,2698708711537492089271443016010552047450251361),(159,8590417949),(176,27506161791550352840015878),(180,100617059377302),(181,63140926257732844179407098236942032968),(182,9298248970029465772060),(188,8781695114816557269160),(198,8781519474430888452238),(201,12214525975),(203,75264524425910794151272601),(208,15503974566),(211,576514084523606038),(214,9150639005139001606187),(215,33851841631294956146851856),(233,1080969475564880016),(234,8929228537758970462388),(236,104576326562183575138156550),(238,136355885326525),(243,36272091640008663909163026),(244,34456525915544702910005266),(247,1094497317615526069),(257,86749614612427828932345916),(260,13208337187767973240879),(268,891425031574052344718489354278),(269,1035913682041233436),(279,626473226892803397596241887405),(281,2810232856466205296403892476685990500702036096),(282,1504253408939999259),(288,70375254450249),(290,9298212975316300472413),(294,9298285036216457068698),(296,127008559775918),(302,9261355500028149792934),(303,846779546498138266),(305,2629658),(307,1585388573460013136),(309,7084400972808057208860),(310,93700975238950153789685782),(316,136905507012789),(318,284752506234715910802440798214),(320,911199129269186335951974768688),(322,118761685704857),(327,11585037213481465954351),(340,25841342136342),(342,1558304301452582941),(352,220457719136328),(360,4722803382617142648891),(365,8590680123),(366,8486344547653704319144),(371,1558304301049856011),(376,61147003124512628533347499552801423432),(377,8892402627795351896237),(378,139105000104171),(380,1504261105521393734),(395,70374851567638),(400,12802616916633994494044),(402,8929264565456209346729),(405,5132048863433533699970343158268057),(411,4243161010154053894150),(414,6936866361981906311838118422577222),(417,61816607172050968150277726847409487922),(422,981902376980971606),(434,999917878961946776),(452,72846008816487621385699473),(458,9150580475388960710808),(462,34760565381073155974946863),(471,1139532766281162906),(472,1126023616666493082),(486,316947410622415905532013895727),(488,842273747176325270),(493,37480131907821365445066780),(502,1085473625149415596),(508,139100906021032),(509,62128917282904),(510,481935743770910742),(530,61479310120983581885907971940762877992),(532,122114716163302961300955206),(540,4543811901493035786976627660242982),(553,37783396483989687744757812),(554,72542670345253863606198359),(555,67405694365145331724009510),(562,9150666055327893749926),(568,1914089222441615402),(572,1288149352678916186),(580,2535600816102142060207824680845337),(581,8855306445777454497936),(582,108203104088588605979025455),(583,37783396492990288788684829),(584,13429788193594314203180),(593,1135044561158889644),(605,10552542015143818248278),(606,63145794036037720617211347521329856569),(607,111225898334040836727963696),(614,130307833077937),(622,7708172398800220013494626989596701),(630,1126034063570215093),(638,14905532228039044595752),(639,297140974715081595626671513649),(640,62476312257366017395436919340032163912),(641,1139547611231649980),(652,576487143736950822),(655,122608097312922),(676,19646963250823611354791942),(694,3473536),(709,119688415960331637368815680),(710,213856219643910),(711,2941243),(712,216055242899462),(713,15680065752117033402379),(714,9298028306845622304814),(715,222652312666118),(716,224851335921670),(717,224853617901608),(718,1878104952422088730),(719,1508763056686546982),(720,3481969),(721,157783140196390),(722,3547451),(723,100613904269359),(724,166038134448166),(727,216057524879400),(728,218256548134952),(731,3481873),(732,3514641),(733,3547409),(734,1925343),(735,2351385),(736,3449113),(737,138555110088927),(738,563003285842886715),(739,3416349),(741,37783101309046964621803567),(745,1048602),(746,2891927),(747,36271058496239748084465688),(748,3539072),(749,3187043),(750,3187015),(751,3252579),(752,139104933011672),(758,70371965788198),(760,38689795660247136882516006),(761,1121528814004191399),(763,34456378341592113233592338),(764,213310893555784),(766,12323479010000729989200),(767,1067475719784079514),(769,62128917282838),(771,3547447),(774,3350841),(775,309519165923766777377276010522),(776,1139548159443697773),(777,3039547),(780,13208332681419566800943),(781,122060556427451),(782,68725987041368),(785,14315218390085811142728),(787,3547457),(788,3252597),(790,218258695880776),(791,222656742391880),(792,68725987041360),(793,8590540870),(794,224306009833544),(795,12322906983029065572432),(796,14462706768234112671750),(797,15053002578592818323462),(798,3023183),(799,4722848401019082522671),(800,3481935),(801,3514703),(804,114852565094406983399596124),(807,3383639),(808,3449175),(809,3514711),(811,32989308600346),(812,8855491117550626799713),(813,3383643),(814,2842911),(815,3039579),(817,3514715),(820,11585118278274758623261),(823,13023964328121953026096),(824,2580608),(826,111225898316026438285582384),(827,9224353924940186402972),(830,3449191),(836,16175136999),(837,2973999),(838,287236849716500806075570077743),(839,3481963),(843,11142297321521979711530),(847,37783212016548400826384464),(848,3088753),(849,1135030266030686301),(850,563008783400542234),(851,137455261884467),(853,3383667),(854,287236849347309189185243791398),(855,35063092006408789468790858),(857,4243233078744281972823),(858,106115020095645),(859,1085497268340654256),(860,5369315354),(863,3383599),(864,4966629402),(866,137455128600798),(869,3121280),(870,9335178535360402374876),(873,576509136654090295),(875,576529479565672540),(876,3440768),(877,70375254450205),(878,4722884453457749278807),(880,3210111812980367835146),(883,3383583),(900,1116998270905163831),(924,10552357344465392427089),(926,8264925050529462878257),(927,14020088508102268911676),(929,9334921794992907550880),(1007,21542158358),(1008,170977279729702),(1009,2941231),(1010,9150621011627119288416),(1011,70373106745392),(1012,9150666047626010296409),(1013,2941215),(1014,9335151502216356389037),(1015,3449209),(1016,13872496542763753201752),(1017,2891802),(1019,3383424),(1020,238056548728879),(1021,576527280542253112),(1022,70375254491216),(1023,2891904),(1024,70375254458448),(1025,2892091),(1026,8855473062466563088465),(1027,4722884455657577693222),(1028,544999334170386520),(1029,136355549921511),(1030,1139548159443116093),(1031,3022976),(1032,3547423),(1034,1612380482799722583),(1035,1126033510123397303),(1036,1080983767806246939),(1037,8855419025868775497821),(1038,3506304),(1039,2351232),(1041,12282380311),(1042,19193880635),(1043,8855198355534348337206),(1044,1360145915297792047),(1046,2482202),(1047,19193585689),(1048,725165861937872960),(1049,136904768675993),(1050,41375933366713407367821599088776208413),(1052,806214706070511642),(1054,316950433453550340663233151036),(1055,3514721),(1057,2744448),(1058,70375657103440),(1059,132504104542368),(1060,194076083617839),(1061,3449143),(1062,1292603468309823568),(1063,4722803382616403951638),(1064,1562819445952053336),(1065,9298140877039728304144),(1066,27808651491857247890653210),(1067,3416379),(1068,2580767),(1072,9298028310144358809756),(1073,3099395317540793450536),(1074,9335178522163108225184),(1075,1071983717189550255),(1076,3481903),(1077,69292378575947753108785274781430153275),(1078,2810167),(1079,1292563883072208918),(1080,2810143),(1081,436896997308579865),(1082,391843957598208026),(1083,12953321521),(1084,10588949044705714552854),(1085,3547439),(1086,188569465774118),(1087,2810191),(1088,869298093920985248),(1089,1139516820342284448),(1090,58830046847005),(1091,9150593984536427307062),(1092,8966153548354129592488),(1093,3416445),(1094,3514655),(1097,8634085096041432768608),(1098,869293696008708268),(1099,106114953126063),(1100,1126006022265520301),(1101,396364600662245398),(1102,1121529912374952103),(1103,194067023913002),(1104,194067023912998),(1105,130857723322555),(1106,132504104698031),(1107,18136064257745605194104854),(1108,139104194642139),(1110,157244793782331),(1112,3416411),(1113,576522881220706321),(1114,9187528005075795230806),(1115,2744607),(1116,19260899398),(1117,138555109933185),(1118,136355549806721),(1119,136354475802753),(1120,1085498367583641769),(1121,66526963761232),(1122,128105185681580),(1123,136904298733721),(1124,1085473625686253728),(1125,1139543209829310624),(1126,103916131229862),(1127,48384350666774),(1128,8523265060698026549423),(1129,8929260079443331440723),(1130,1134992872366907451),(1131,8929206021953145167936),(1132,12013764757),(1133,1008926173768187931),(1134,1117019166458519654),(1135,26391433494550),(1136,8892402614600339890343),(1137,74962293218737005958398120),(1138,1035930179346415643),(1139,1048598),(1140,1126006022265561269),(1141,1126030764498460845),(1142,94905289007684416478355482),(1143,58830382391325),(1144,139102919286941),(1145,3449203),(1146,76171219038350535755694252),(1147,8486484158686758821927),(1148,15200693644016407478328),(1149,13909421561056567590972),(1152,869296994879168672),(1153,1918659564040838266886),(1154,32340684347767820887670790),(1155,3416435),(1157,9335178535359059861691),(1158,3947873480190300905498),(1159,19193847833),(1160,76169447916702588443394204),(1161,9298244486775166017692),(1164,75566128560876916274815027),(1165,137454927306861),(1166,8892402629996723962000),(1167,9187564047073396785321),(1168,111225898279992692725645329),(1169,61148828598326733016084066016172884016),(1170,136352327213111),(1172,32644945066126123295170586),(1173,1139548160517701813),(1174,1071960626908471438),(1175,9335178537559559864540),(1176,11585073225236054728730),(1177,13355929156955450859567),(1178,3416427),(1179,139101174456498),(1180,1950091627960090666),(1181,12282150963),(1183,13577366650333239574576),(1184,1364623126042066970),(1185,9150670558927857172688),(1187,136903694622889),(1188,544998782938046489),(1189,995415377369866427),(1190,1121520017173307542),(1191,136904298971351),(1192,16712106089),(1193,1126033510056255642),(1194,1035928531555958952),(1195,1126006022265479322),(1196,1076466426364403866),(1197,12953428128),(1198,1139548159779520731),(1199,8855486591412219510928),(1200,8043744272225300602907),(1201,139104933011634),(1202,1585329197751664657),(1203,1139544861244612796),(1204,133606502392039),(1205,4722803382067185033238),(1206,157236001456153),(1207,16308986039),(1208,16980517099),(1209,2580506),(1210,130857387352239),(1211,563016481593032760),(1212,70375254491224),(1213,576511335945879578),(1214,576519582350270546),(1215,563003285842837578),(1216,3357685765020355543046),(1217,1292566082363932698),(1218,3210003717241516040217),(1220,30790016974870),(1222,8892402629997260972201),(1223,13356005721448725102666),(1224,9187564047074940551344),(1225,157236270161942),(1226,106115489833113),(1227,27506272503542194532073478),(1228,1558304301117038621),(1229,9298244511517399384272),(1230,137455396675765),(1231,1292603468309790800),(1232,576514084523606042),(1233,576514084523163665),(1234,157234122432534),(1235,133606636503227),(1236,1139547611231781084),(1237,48384350765078),(1238,1004405532851937434),(1239,1657386792527921249),(1240,396364600662482970),(1241,1585337445699559497),(1242,106114214789265),(1243,126455716888743),(1244,576509136654090262),(1245,3408000),(1246,576529478290440221),(1247,2842752),(1248,106115422724249),(1249,139101174210713),(1250,15200693646216236204092),(1252,576493741612089370),(1253,576491542320398358),(1254,4722911466257004249113),(1255,1558314197728321565),(1256,123708011675801),(1257,1950088878576943126),(1258,14899929177),(1261,623997346814237134598085951662),(1262,157236001693722),(1263,13208413754460270772294),(1264,136904701575337),(1265,1126036812349235381),(1266,15201166525826176221264),(1268,131957033582759),(1270,1558296054712582203),(1271,1117015867790123191),(1272,138555244347635),(1273,576514084792041546),(1274,1013432526269063356),(1275,15680308985535077679152),(1276,12953452605),(1277,9298285049412207411378),(1278,13873000952519625441368),(1279,1121528814205984976),(1280,137451504287771),(1281,5369282586),(1282,1585320401054597185),(1283,70373106712624),(1284,130857454854183),(1285,62127373238289),(1286,1288079527045734425),(1287,9298280541963685781712),(1288,1139540462862344379),(1289,999917878961954969),(1290,1126021967399051291),(1291,8590147606),(1293,1508769654561849426),(1294,183625354706951),(1296,34760565385583354886971479),(1297,70373106745400),(1298,7707912408425331219701467485798460),(1299,70374582861849),(1300,23018553366),(1301,12281339927),(1302,66526292623385),(1303,463919145969467414),(1304,12953321533),(1305,1085473625619144864),(1306,1085495617328259232),(1307,563012083009781840),(1308,13577366650333239771233),(1310,1558314196654506013),(1311,16309280946),(1312,34457559077345613054541842),(1313,7969799669948001468552),(1315,183624280915975),(1316,1139548160987144370),(1317,127005875314838),(1318,183624683593798),(1320,16309379303),(1322,139101174456474),(1323,136905506644149),(1325,1540287703315832914),(1326,8590647321),(1327,1540287703315832854),(1328,133603213631654),(1329,130853696299152),(1330,76169041953205183581003863),(1331,132504104468625),(1332,38690238400128653223198780),(1333,4612172460518827057181),(1334,8892402629995650359441),(1335,91282533493058972573630511),(1336,1121530456224571484),(1337,137454725947614),(1339,137455128633566),(1341,1504251209648308247),(1342,9335174029561080225960),(1343,1139539913106481325),(1344,1139547609687875765),(1345,9224462011331243327668),(1346,183625354764368),(1347,138554908754109),(1348,9335178530961013186717),(1349,136905372663977),(1350,9298280542513844240600),(1351,130857656107195),(1353,1126033510123397301),(1354,1837521980522823709),(1355,136905506881717),(1356,9335178535360200933549),(1357,1139548161054310509),(1358,157233853972505),(1359,9224466514930870706330),(1361,106115422879917),(1362,8966153550553756844200),(1363,9335174031211019157681),(1364,9298280542512233324704),(1365,9335178535360066453677),(1368,4169450602750334599185),(1369,14020088512500852293692),(1371,2343067),(1372,19193847863),(1373,106115489833105),(1374,103916332564659),(1375,139104194642107),(1376,136905372844263),(1377,871585959133831136442225270871),(1378,14429134871),(1379,12618090910408166268950),(1380,12618090910408166268998),(1381,517963990832963606),(1382,517963990832963609),(1384,139104932790453),(1385,30790016974873),(1386,576493741612023834),(1387,12953550897),(1388,1135044011537268916),(1389,1089973376687440038),(1390,122610110365847),(1391,137455262474421),(1392,133606435250398),(1393,133603280773303),(1394,104576326562183576145059869),(1395,193521630584924),(1396,1116992773347090489),(1399,224854087524358),(1400,1441220608355999797),(1402,222657211752454),(1403,1094507216106143931),(1405,137451504312474),(1408,1085498365033439398),(1409,9335178535359059763379),(1410,48384350666777),(1412,128108541165735),(1413,1558304301117038618),(1414,19193880605),(1415,15973802023),(1416,166037463367727),(1417,1950159254032089135),(1418,13577871061738244931632),(1419,9335169526511208620205),(1420,122608164495538),(1421,9298023808193931911324),(1422,130857656107227),(1423,137455262449846),(1424,137455397134517),(1425,18438037404183536125165574),(1426,1126033509989138612),(1427,127005875363990),(1428,130857387344046),(1429,8634085135073625366571),(1430,11806492703664504176669),(1431,2213875028714106208294),(1432,1121530463741853864),(1433,8929260061856581927062),(1434,139104530317534),(1435,139104396075230),(1436,76473782561663619087958172),(1437,309519165923789295375412863002),(1438,6862837375892594237487),(1439,111829918476942290041921591),(1440,1878064824006098994),(1441,9150620988537844391975),(1442,11437499272096421175334),(1443,9335178530958865768627),(1444,132504104689837),(1445,16779190507),(1446,134706416558269),(1447,76171551088753261007036570),(1448,76473782561672416254722225),(1449,130872971751863002314694698),(1450,8486511180284925698087),(1451,136903627563161),(1452,114852675792886373922201660),(1453,15717511525130361974661126),(1454,13651113095330943262770),(1455,139100838912178),(1456,16980582643),(1457,62127104802833),(1458,13577380161131920097297),(1459,62128917250122),(1460,1080966175620202523),(1461,12987084357369814777885),(1462,183626025934922),(1463,120409074057370),(1464,15772115119),(1465,132502963740838),(1466,76473782552636076452118701),(1467,1139548160652042413),(1468,1134992874514653275),(1469,9150670557278186635437),(1470,1585337445162688600),(1471,9150287705671201398812),(1472,9150566928848098377817),(1473,8264979100320718872634),(1474,119857236893723),(1475,183625623232592),(1476,869298644482162856),(1477,129208187412646),(1479,1116971880478941265),(1480,8929278042715825545322),(1481,9298248963432396005392),(1482,1139547611231781052),(1483,3357699280217485934598),(1484,869298644482097320),(1485,1826922),(1487,76473782561672416254722220),(1488,37389040472561365564072881613588717628),(1489,36574175493945280184918033),(1490,1121530463741853863),(1491,76171514204273412018700455),(1492,139101174456496),(1493,1121528813870096557),(1495,9150670557826466054312),(1496,1139547610761617589),(1497,13355929156955920621615),(1499,9150422813659485626426),(1500,9150404799260976144438),(1501,614091106047866508673444847784),(1502,103915929870504),(1503,1008923974476701785),(1504,1117015863091470423),(1505,11806461196059701379097),(1506,106114617516192),(1507,1117015867252736089),(1508,1135035757280059467),(1509,134702456807590),(1510,14899396694),(1512,122060488786013),(1513,117660026454168),(1514,139101174358189),(1515,72846562218813131945541800),(1516,139103993315503),(1517,7969750132551123632272),(1518,76171514199768713148104873),(1519,1044958273214808153),(1520,842273747646120104),(1521,137454457438383),(1522,7464553207369674258485549325746224),(1523,76473782309401008938876976),(1524,576522881220673562),(1525,14698610903),(1526,106115020071065),(1527,106114214731921),(1528,16712081639),(1529,1504258906900848657),(1530,1117027410715844795),(1531,114852565094406981922816029),(1533,134702859387048),(1534,13208386729564038815782),(1535,1071957328440713385),(1536,139101174407344),(1537,1134986279256858705),(1538,702640713217220636),(1539,824257699600760999),(1540,8781474436785414463660),(1541,133053592060083),(1542,1135033558256771143),(1543,103916131229846),(1544,9150670557824788332719),(1545,134156727591093),(1546,13023964328121953124412),(1547,9187577558970112794791),(1548,1139516821281865896),(1549,1126033509787689111),(1550,9187577558970112794774),(1551,15503581350),(1552,9298276032309361516649),(1553,869298644012302493),(1554,106115557032093),(1555,614090803336760244045505298576),(1556,1008885488952279121),(1557,133606636503259),(1558,75869024256230603103805609),(1559,8929061901823508881577),(1560,134156727541941),(1561,9664602193),(1562,1121523862846480534),(1563,15503646895),(1564,114852565094406981989916701),(1565,133602945179814),(1566,1121528264047394984),(1567,9298285045013825806508),(1568,9150675058121249792105),(1569,1558304301049856026),(1570,1860043276859138070),(1571,9298249001915302977622),(1572,138555110080629),(1573,1630361895557619754),(1574,139104529866933),(1575,1013431976379162785),(1576,5111781311226268831380319266767016),(1577,106115557187752),(1578,1008928926641356951),(1579,9335115474518849102011),(1580,132504104698025),(1581,118209782366361),(1582,137455128641771),(1583,1139544861982597307),(1584,9335137991417541386413),(1585,137454054768859),(1586,623997346814237114257389314226),(1587,9298280512273448837289),(1588,123708011675793),(1589,8966153550553756868782),(1590,74962256325246106606100648),(1591,106115422871725),(1592,1089950282312196177),(1593,9298249016208954138736),(1594,9150566931049000927325),(1595,7121294495598079500455),(1596,71938207561566033974526127),(1597,106115489980585),(1598,16779141295),(1599,1126019766228050076),(1600,224852074258438),(1601,14899929111),(1602,1841985993033531402),(1603,131951059804241),(1605,7121285486199533084817),(1606,1139544861982556347),(1607,76473708765686720051503284),(1608,103367622207080622914215958),(1609,1071954029838704806),(1610,5132063721132225743661129644015788),(1611,76473561182725831608721580),(1612,626473226745220408669849903276),(1613,1126031864211808428),(1614,1121520016837755031),(1615,136904298930327),(1616,1135041808822624435),(1617,5132063721132225743661129644015793),(1618,1126030764498362541),(1619,1040434330542112918),(1620,15200680128819680116784),(1621,1071983717189583020),(1622,12765709912188457246749),(1623,563016481593065532),(1625,9298280542513910939817),(1626,137454927175895),(1627,9298280542513239851177),(1628,123708011577497),(1629,138005421367527),(1631,133606636609758),(1633,1139543212782157992),(1634,130853696299047),(1635,28455182449),(1636,139101174472872),(1637,117659959230487),(1638,70730203930466475263279151),(1639,139104933011688),(1640,599233709661055685143284088890),(1641,136905574195369),(1642,66526963794000),(1643,837755298705260571),(1644,963872585039691799),(1646,139101174407328),(1648,20334731323),(1649,409860004905345066),(1651,102261762416683),(1652,463901001410535446),(1653,69520097501215630387707951),(1654,481935191867523119),(1655,73148498440241567900221608),(1656,599232499370032876828291825824),(1657,28790448187),(1658,183625354764362),(1659,1396163716999208998),(1660,1288061932712206361),(1661,139104529899701),(1662,11806492703664571342873),(1666,576527277119430704),(1667,869298093786661009),(1668,837770148085809267),(1669,1837537373954220104),(1670,37783138180027561815023688),(1672,19194372122),(1673,842273747176325286),(1674,563012083009732650),(1675,7895909093815544946774),(1676,213858971246598),(1677,136905574195431),(1678,136905574064281),(1679,1237120),(1680,963856087936098331),(1681,64683287310063136517308433),(1683,9298262498974652268700),(1684,21139505174),(1685,67707741667894863071518737),(1687,213858702778378),(1688,68723436568605),(1689,1085473625216540847),(1692,1292591923102179357),(1693,626471412655433664724085383328),(1694,127005405601958),(1695,3547162),(1696,576514084792041498),(1697,114852675792886372848328764),(1698,1139543212648169648),(1699,139103120883931),(1700,157783140196394),(1703,11585037196439035723823),(1706,76171514204273412018692263),(1707,13651108587333000773682),(1708,100613904293914),(1709,121504625598544),(1712,1612380482799722566),(1713,626473226929453629236006625328),(1714,8929061901823508865193),(1715,91282828442806326198140975),(1716,12282282007),(1718,1360244329909968938),(1719,147885521977350),(1720,10402922518),(1721,66526963761169),(1722,136345952133207),(1723,106394659253224796662276188),(1724,103912439291952),(1725,8892375601801822863504),(1727,16779206707),(1728,122610312241306),(1729,76170591758937149150077008),(1731,1094497317548384410),(1732,9298280528216635924659),(1734,76171551129287307122049193),(1735,1121524415823511724),(1736,132504104697902),(1738,75264524651099022729601203),(1739,1932093174248505367),(1740,1004408832326475930),(1741,128105386942614),(1743,9224241334399477842088),(1744,76171477229674286046519383),(1745,1071962826468614313),(1746,871584749912737490003192111121),(1747,4280162589091381526557),(1748,1080987064529297504),(1749,1121530462667980952),(1750,1071983717122425000),(1753,37480131907820815689252892),(1754,76473745663671872041484444),(1755,3099395317539249807366),(1756,4722803382617142648858),(1757,576517380843634735),(1758,29058883613),(1759,8590680093),(1760,9335169524304802873450),(1763,1139533313822048429),(1767,38689869460746877603864623),(1770,15839617247),(1772,15033958529),(1775,1288165845084602455),(1776,1085498363892015185),(1778,16376553695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576589,get4 s2576589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc15d80bd0f35 0x273c2a787a904d2 0x1f2439684f507a6 0x22c402d813b0f8e) (w 0x15cc3fb89bb0d92 0xcac00589c10466 0x1cca02dc0030e76 0x26ec45889c1139e)) (q (w 0xdd416486d28277 0x4ec3d783f30f42 0x1f643e287cd0fb6 0x2c119805b0eae) (w 0x2e195873b0006 0x1cac1458bed03a9 0x1e9c1e689cf0eca 0x1e644dd83f31162))) (q (q (w 0x1ed43df8dcf0846 0x2c3db874f0f76 0x2e195873b0006 0x16e3ad839d0ee1) (w 0x77c02d84570f65 0x1d6c08f877102ae 0xfcc55c87a480b7 0x204433182ad0f66)) (q (w 0x112421a86830d02 0x16c4e081190e6e 0x1f6c3e8811f0846 0x22ec2bd875b0f92) (w 0x77c1ce843880b7 0x138209dc11f02ae 0x2c2c2a280a71232 0x15c417083c908da)))) (q (q (q (w 0x2f42d482be83ab 0x7543d383f30f32 0x21ec3318935120e 0x10d434186810cf6) (w 0x270408c872b0892 0x47c211813b0eca 0x1d3c3dd87b50f7e 0x2c45d805b0f6e)) (q (w 0x1cec00185730656 0x1b6c3c2400b84a2 0x4ee056872480b7 0x1e920eac0ad01dd) (w 0x1f3a119c6f11a46 0x9463e887cb0092 0x282a13fc57b0f29 0x44a166c2e1015e))) (q (q (w 0x15c458f42d3838a 0x1da21a4c00b0657 0x23bc602439d904a 0xe761ce82e105f6) (w 0xea63b481d50e5d 0x377c1ba87391185 0x204423c83f30f0a 0x2db439843cd8bb2)) (q (w 0x26ec45882e1055a 0x1e4a21cc56d0c82 0x19041ce444f8b02 0x17642b683cd1022) (w 0xefc4268b0c873b 0xf3614682ba877f 0x7bc169c1cb05a5 0x115e1468ba903df))))) (q (q (q (q (w 0x20041b68d1f0141 0x2c640e888d90292 0x2ea464380f7051a 0xd241e680ff08ae) (w 0x2842050c0030016 0x2840b981499ab6 0xf3407f8457190e 0xd240018ba90016)) (q (w 0x36d43f68c968143 0x115c45e89c10a0a 0xc1a4828d0142 0x141c27640a18016) (w 0x7140e581130ae2 0x2b7a1a4c2bf0576 0x72c08984578ae2 0x2c15d82bf02de))) (q (q (w 0x2b447644858006 0x121e3b787dd0e6a 0xca272c457054d 0x64439d87491b76) (w 0xce07b84e50572 0x360a276ca650f09 0xc04276851587e6 0x71415c817509aa)) (q (w 0x28400585730066 0xc24280ff01ee 0x13b658684788067 0x3dc07f80330739) (w 0x2822019c003090a 0x21a4606818308b2 0x3bc1f985d10f0a 0x23bc0568a030f66)))) (q (q (q (w 0x3dc07f87371806 0x1dc43e881570692 0x15cc019857b1176 0x284005873b0006) (w 0x2fb42b88b248067 0x2c27280030016 0xc15d82bf02de 0x15ec3eb43498142)) (q (w 0x55c3e5439d8b0a 0x11143e044858ed6 0x130c2348449085e 0xbec17e84850982) (w 0x19040c0817f022a 0x17642b6869d10f6 0x11e2217c5730fee 0x176440883a90872))) (q (q (w 0x1e141ce8a648873 0x1396412877088d3 0xe7423483f30871 0xcc1a480f701fe) (w 0x7ba019c0a10006 0x7be14382b9050e 0x15cc5ee8aa30225 0xb4c2b889f10693)) (q (w 0x284005800303de 0xdb440041ef8066 0x7240a58c870a52 0xafc027839d0226) (w 0xc2e182bb0512 0x2840f780330016 0x10e628a82328017 0x3dc07f80bd190e)))))) (q (q (q (q (q (w 0xcc0f7839d0016 0x1e2400185730142 0xaec0e58cc88017 0x33740894033857e) (w 0x7be15d829f0143 0x1cbc1ba80ad1345 0x1da43e786f90f3a 0x333c45e842e88d3)) (q (w 0x52c0a18c8715b6 0x64401981ef136a 0x1eaa019c2bf19ba 0xc441df846907e6) (w 0x1f3c37c872f0b02 0x41c02d872083df 0x290c62d405b8e76 0x2640a74469810a))) (q (q (w 0x2660948a4b08b6 0x21411681471af5 0x2b41888a02829f 0x1cd437f87a30592) (w 0x16c2c088dd0ede 0x3fc02481ef029e 0x44c04c82691386 0xcc15c829f0536)) (q (w 0x26600580030e76 0x20b20a7c5a70e75 0x1dbc39a8829015a 0x2640c8814f0b02) (w 0x3fc4e1804903de 0xc39d800b0066 0x19ac1408ae68133 0x174437389a30b42)))) (q (q (q (w 0x7bc2c2819f015a 0x1f2c37c872f0752 0x216412942818ed2 0x16c140451581e2) (w 0xcc07f809904d2 0x2c00189c30e76 0x19cc0ab89388a2f 0x11a206ec40301ba)) (q (w 0x44c0a280dd06da 0x21462d822d03ae 0xa04643851707e6 0x270c01980ff0132) (w 0xa7c134873b0016 0x195a06ec0030536 0x16143b5848516d2 0x270c04c826901ba))) (q (q (w 0x74206ec73b0006 0x53a0a2c10f0222 0x37428bc2b90322 0x15a2290c00b0006) (w 0x20b4414426784ce 0x14842c2876b16d2 0xa0406e82b90322 0x270c01980ff0132)) (q (w 0xce001800b0e76 0x80a04cc0ff14cd 0x1cbc1d481ef07a6 0x5d448e40dd8fa2) (w 0x16e134805a83df 0x316c10581ef054d 0x15cc01980dd00b6 0xafc15c826901ee))))) (q (q (q (q (w 0x16e001800b0132 0x2b40eb897304a5 0x1dc439b819702ae 0x16042bd88bb04a2) (w 0xae407b826900b6 0x12cc019873b057e 0x237a02dc0030016 0xa0608a81ef80de)) (q (w 0x1cec15a88cd013e 0x71404c81130322 0xc005805b0396 0x1cbc13b80dc8a43) (w 0x250206ec7690fa2 0x55c41480ad03ae 0x9443b88737032e 0x53c2c0857b1176))) (q (q (w 0x44c5f685210576 0x16c0c881c50396 0xc005873b0966 0x2fb4089405b8066) (w 0xaec0b789b5029f 0x303a0cbc0ff057e 0x7be466811503de 0x6440cb8521854e)) (q (w 0x3fc15d82bf02de 0xcc001800b0e76 0xafc0c8842e8a8b 0x321c1ce873b01ee) (w 0x215c0ab80da885f 0x36e2e888690b9a 0x1daa2a5c157165d 0x4542a58589967a)))) (q (q (q (w 0x347c115822d03ae 0x1dc4654876a8b57 0x4540c0854b0d7e 0x347c115822d03ae) (w 0x16ae643839d0b56 0x3742d582690a2d 0xc005842f073a 0x1cec019805b0a8a)) (q (w 0xb4c0f58b188067 0x8ca02dc28d1752 0x22ec0a3822d010a 0x23d414383490226) (w 0xafc55182b9017a 0x37604c89c10ae6 0x3740e281cb1b3d 0xc005857100b6))) (q (q (w 0x15c46b1405b8066 0x25bc3c78ca30b0a 0x5141468ba90322 0xa345d482bb01fe) (w 0x16c01980030016 0x13c5c482ba81bb 0xd2607f89b505a7 0x1e9439383d30c05)) (q (w 0x10be03780850f3e 0x15cc15f80bd0871 0x27041a48c87073a 0x4646d0842e8873) (w 0x52c0a18a61045a 0x27041a4828903a2 0xcc02d80dd0872 0x2ada08cc0030016))))))) (q (q (q (q (q (q (w 0x7442f78d99111a 0x8b408a81430302 0x46415d80bd085e 0x3741a484390322) (w 0x15cc01989c100b6 0xe001800b0e76 0x21a41348ad71051 0x1e22005c5d101b6)) (q (w 0x2d2a001c5bd0006 0x37943c840338ae2 0x2f60cf8b6480b7 0x22b406dc4ed0e41) (w 0xedc5f2881a81bb 0x1b9c2d0866b0802 0x2b9a08cc5710ba2 0x1f945b2434987a6))) (q (q (w 0x1bac05686e48873 0x1d82276cb69033e 0x237c39d45179a42 0x8ac114806f022a) (w 0x30a42bc88448a8b 0x1ee43cc87bf0f6a 0x16b60568ad48b57 0x36e22d9c1cb1751)) (q (w 0x2e0a2e4c2d119ae 0x20742e4888d104a 0x34c413b88348bcb 0x1f5c398876b0bcf) (w 0x1ca42f387b28c0b 0x71415c45e78ec6 0x1441a281e68c43 0x19a451e84dd0a9e)))) (q (q (q (w 0x215c458888b019e 0x9dc58685cd0b8e 0x33e2858daa80a3 0x79e38788250e0d) (w 0x20021a2c5730879 0x333c56d44dd863e 0xe2312c12908ba 0x3324146829b0726)) (q (w 0x33c089462b87ee 0xaec08281c90386 0x33e1fb862b0572 0x18ae3d8896b0e69) (w 0xaec0828c8b0ced 0x412323c5710572 0x195e15d82b9039e 0x243c33dc30f133d))) (q (q (w 0x41e08387068cff 0xb2441384470f85 0x15cc33f8b6910e6 0xc3c05689a08cff) (w 0x1a1e38187170e0e 0x2f1c34382170cfd 0x19fe1fb817b0006 0x19fc3cf851717d1)) (q (w 0xfdc0bd8003178e 0x1d9c22d84d68cff 0xd6c20182c90602 0x1b9c00586510cd6) (w 0x41c03b890f0b9e 0x5ec0018bc70ae6 0x2b6a083c1cb07ee 0x135c2ae81471bca))))) (q (q (q (q (w 0xa6c146857309aa 0x145c07746938396 0xcc1d481070d2b 0xc0420186731022) (w 0xc5e3867f0d26 0xa3413483f702f6 0x297434341079992 0x64464585448cff)) (q (w 0x2f9c3cf46878572 0x4140c886870cfe 0x41c32b82bb0572 0x5ec0018571178e) (w 0x5ec00180cf07ee 0x13cc27440cf87ee 0xc3c1df8b80820f 0xea233fcb7f0fd2))) (q (q (w 0x19cc408847905c2 0x19641878b670806 0xc3c40d83fe88f3 0x37437381190cd6) (w 0x191c0c8867f07e6 0x5ec00186570572 0x4661fb80cf07e6 0x15740a384e915b5)) (q (w 0x206c0e584d509ae 0xffc2018301061e 0x15c406e86e70cd6 0x332414d828d0ae6) (w 0x191e06783f30232 0x35146e083850e29 0xc3c3f481cb09aa 0x2e0447783bf0602)))) (q (q (q (w 0x464664864716fe 0xfcc0bd80030ae6 0x2ce208cc3f7019e 0x70c0e481130a16) (w 0x15c415d82b9020a 0x375423c43bf87e6 0xd7c1168ba50aba 0x332401c862506da)) (q (w 0x1241df828d0536 0xc06783f30232 0x341a067c3f702f6 0x71448e411981f6) (w 0xa842b981190932 0x11e61c2876e877f 0x191e5c081e7104a 0xefc0b98c8704cd))) (q (q (w 0x99e150857107ee 0x159c265820f02f1 0x5e62b985710ad2 0xc4437f83850dc5) (w 0x5e21dfc3ff0802 0x12408983bf076e 0xfdc0bd800303a2 0xaec07d867304ce)) (q (w 0x1fa20bcc2a10572 0xedc2948569162a 0x321c201840106da 0x1aa40bc81cb0296) (w 0x3ec0c887f90ce6 0xc2b882bb0572 0x33c15083f702f6 0x20442dd808e819f)))))) (q (q (q (q (q (w 0x33e0678772811f 0x24da0bccc870805 0x321c400426797c2 0x1c741c287dc8b77) (w 0x19cc40888248caf 0x19cc408839b01b6 0xfdc35183ff0cb3 0x2044323467f8736)) (q (w 0xe6c13b85510da2 0x11e4383464796fe 0xc0453687e888f3 0xefc2008ae708fe) (w 0x11e42b986590c8e 0x195c1fb817b0006 0xfdc351817b0006 0x191e33f84798736))) (q (q (w 0x2e0232cc90f0e39 0x19fe1fb8bc707e6 0x1a8c1f98d170f49 0x204425d468787ee) (w 0x12ee34383ff0ce6 0xf4c349c90f0e05 0xfdc0bd80030cb2 0x1b0e1e987348d37)) (q (w 0xffc363c81f0d35 0xffc1de8c028da3 0x1b5642486d38806 0x195c42483bd077d) (w 0xfdc0bd80030daa 0x1b6e08a8c3a8dab 0xae42d3c1910b4d 0x1f5c1e987308dbf)))) (q (q (q (w 0x179e35185e68e47 0xefe1df83bd0cad 0x1ce638e83770f49 0x1f723a0c1cf0f1d) (w 0x1b1c34346c38d86 0xefe1df86d28d8f 0x84c1158c550a4d 0xd2438b477f8416)) (q (w 0x1a1c57343498e06 0x1ce41a483770f3e 0x15c4060824c8693 0xfdc2f347ed87ee) (w 0x179e36f829d0fda 0xc0426a8ae70c09 0x18165bc85730802 0x95c0ab88eb0751))) (q (q (w 0x20442d280db0176 0x179c1cd86050ce6 0x44c14e816f02ea 0xc2b985710efe) (w 0x1b7c13483f702f6 0x12ec1a7808881b7 0xfdc0bd80030cfe 0x2de423c83fe8753)) (q (w 0x82c11587ff0752 0x12ea1d4c6df0532 0xc3ff867f0da2 0xa7432383f702f6) (w 0x1b7c06d83a90226 0x247a06dc6df18a6 0x11e62b983a98396 0x12ee0e480fb057d))))) (q (q (q (q (w 0x100c0bc83010751 0x36043c343a98ae6 0x8b40a182bf01be 0x3bc07880a700de) (w 0x1b7c1d486731022 0x1eb21d4c0db0976 0x16846c086f3017a 0x2f42e880f0817b)) (q (w 0x8b406f80d500de 0x52c0a3845f057e 0xea41b685290892 0x2f606d84bb0dbe) (w 0x149c292835f1b35 0x222c6a184e481bf 0xea6339866d1022 0x10041de82db0ee1))) (q (q (w 0xdb4294845f190e 0x37c27983a90da6 0x12ec05e839b07ea 0xa2c06d826907ee) (w 0x3541d940bd8dbe 0x36c2b881cb057e 0x19fc1ff83b70dbe 0xfdc0bd8003017a)) (q (w 0x19fc06d84bb02f2 0xfdc0bd8003017a 0x35cc37940d58ffe 0xc33f80d50f62) (w 0x12ec05e83f702f6 0x2bd427e40d581b6 0x3bc41280730ede 0xef42a8816701e2)))) (q (q (q (w 0x204444584e503ce 0xefc339866d0752 0x2f406a839b0daa 0x9a41fb817b0006) (w 0x12ec36f828b0266 0x11e439140bd81b6 0xffc201830f0602 0x59e34d868681ab)) (q (w 0x8b20bcc6590f49 0x29c12641e79aaa 0x354339881101de 0xfdc2b880db017a) (w 0xd242ea822c81ab 0x3545ef814708be 0x2f40bd800307e6 0x3563c383f701b6))) (q (q (w 0x22c439b82ad0fa1 0x3c45bc85cd0406 0x8a4037825b169e 0x14a423c8147045a) (w 0xffc200836d0602 0x43c15382690ae6 0x2de436f8571021a 0x93606d80d5017a)) (q (w 0x153c12dcb0d0e6d 0x19cc33688111116 0xfd406f84f3049a 0x9a406a839b16f2) (w 0x1b7c1fb80db017a 0x2f436383fe81ab 0xc06a839b0cfe 0x25e206fc3f702f6)))))))) (q (q (q (q (q (q (q (w 0x20440b380d50cfe 0xe6c05e80df0ce6 0x37e1fb817b0006 0x100432b83011449) (w 0x1b9c445866b07fe 0x1eba0b3c5730b9a 0x3bc55980a71b0e 0x5b2126c7b10f66)) (q (w 0x2984037862b12d6 0x11fc4c68147045a 0x19b4445854f0aa2 0x96c1fb86a307fe) (w 0xffc336888b049a 0x43408782a70ae6 0x1a8c06d81cb02ce 0x9a406a80bd01be))) (q (q (w 0xfdc0bd80030dbe 0x19fc5868b7e855b 0xc0e58167055a 0x1b7c06d826902f6) (w 0xfdc06f86a301aa 0xc3c3f44167817a 0xab61fb83ff0802 0x1cd411581f102d9)) (q (w 0x153c0788b0d00de 0x2044445824d04b6 0x59c15686730cda 0x5ec00180df0d46) (w 0x43c05e82a704d2 0x1b7c1fb80db021a 0x1a8c4bc40bd81aa 0x36e0f6811281ab)))) (q (q (q (w 0x153a06fc8cd15b5 0x59e3d287a3188e 0x18c11585cd1a21 0x2f43b94063815a) (w 0x22411540bd819e 0x1dc50a8a16819f 0xd2607d8a66849b 0xb463d682d10ed5)) (q (w 0x2aea0d3cc87034d 0x7c406743a98542 0x25e41db824c8767 0xb24582424d86ee) (w 0xefe1a5850086ef 0x2b8a117c111045d 0x2f845af4479851a 0x14cc02484bb845e))) (q (q (w 0x12ac54744fd851a 0x154664589548a03 0x17560e481cb034d 0x34c415c829d0e4d) (w 0x44c3d28761038a 0x181618788008bcf 0xeac05383b71a81 0x67c2e5462b876a)) (q (w 0x14d453b4647863e 0x139627287b28caf 0x46232cc2990225 0xbcc15c4119853a) (w 0x1eca179c56f038a 0xaea336c7710176 0x1a6e08c80fb0cb2 0x1b1e37980bb0dd5))))) (q (q (q (q (w 0x13c2368c10f13f5 0x2b430746d38a72 0x464089460f87a6 0x121e24387ce8dab) (w 0x17ca36fcc3515b1 0x2f45e6477f82f6 0x1fb668f8a5d0556 0x1dbc3ee8d310e69)) (q (w 0x1e6c62388088feb 0x1fe63d18bc70f3e 0x1bfc3e786470fa9 0x1cb23ffc76f0fba) (w 0x1f42409c16d0fe2 0xc92410c77102ae 0x2d2416e4325821e 0x23a421d8ad885bb))) (q (q (w 0x322c55148278aea 0x16a415c482b97c2 0x414339828b10f6 0x5ec643848b0806) (w 0x79c4aa45a987ee 0x20d62308ad883cf 0x1fc241bc95503d6 0x1bfc40286fb1726)) (q (w 0x21060878cb29077 0x25e41db861b0d45 0xa2c15580bd07ee 0x97230dc1cb0572) (w 0x30541ff4845828e 0x1f6c3e6873307a6 0x188614f86209093 0x13f2426c7f711f1)))) (q (q (q (w 0xa7c55544fd8b66 0x216e2828ba48b67 0xae242ec44b1099 0x217e11489550286) (w 0x1e7a447c52f14e5 0x14342d948918c0a 0x18143c745b38a5e 0x22be5c187629157)) (q (w 0x322c08a81430b51 0x15422d4c22b045a 0x1bc0d385518392 0x16a60bd8ba90b52) (w 0x8ac116814317c1 0x114468648ef9752 0xc3c51b83fb1a2a 0x72c22d88f487f7))) (q (q (w 0xc6c1df4451821a 0x25e440486bb062a 0xc5622587f71186 0x44a1dfc84105b9) (w 0x114417988c38a0e 0x1b1425384591a36 0x1fb438548f995c2 0x1cc413b890c91fb)) (q (w 0x1f5c3b587cb16d2 0x2b43f9896491ff 0x1fce3b4872f0df2 0x2ac4375860f0dc9) (w 0x227c4b249098902 0x24243b8870102ae 0x64407f88ff0fe6 0x227e4ca82b90576)))))) (q (q (q (q (q (w 0x13ba48acbed1845 0x1b9248bc1ed0a0e 0x67c27686eb1676 0x67c48649099212) (w 0x1dc439b8701015a 0xafc07f89199212 0x245448b82a702de 0x227c134878f0f1a)) (q (w 0x2f447c8ae111fa 0x1174221489f8556 0x227e44f88f98252 0x1b1429b85c50e1d) (w 0x1b8c07d87028b8b 0x171438b86470c1e 0x171657087150576 0x2ec1ff880304ad))) (q (q (w 0xfec38b4803877a 0x200c38785370d8a 0x1c6c0ab85c504d2 0x1fb4383871d0e2a) (w 0x2b8444f84db0856 0x3521fdc2ab017a 0x200e4ca83f70a6e 0x242443d88290ee1)) (q (w 0x23fc5be87f30ce6 0x3fc0c888030d8a 0x2b844ca82bb0572 0x3523f9c2ab017a) (w 0xfec3f983f7122a 0x14dc36288aa81ab 0x35615580bd01aa 0x55c2e282690a29)))) (q (q (q (w 0x2b84383871d0e2a 0x8a40eb822d00de 0x175415f43fb8252 0xfec3f982a701ee) (w 0x434094822d00de 0x2f43f680d5021e 0x45428c40d58556 0x228228ac15707f7)) (q (w 0x74228cc965033e 0x183c39a45c582e6 0xada2eac7d50f9e 0x1bc07842b7854e) (w 0x200e61189948fe7 0x2bc3b1489f97da 0x372455c7211143 0xffc33989099022))) (q (q (w 0xc941fb889f0d46 0x12ac2ba853b0e16 0x1fb406a82ab017a 0x84c04d82ba922f) (w 0x346c2948ad90dbe 0x64428a491d88b2 0xafc56d875f0f1a 0x1c8228ac0f717da)) (q (w 0x21ec1e9872f1052 0x1cda48fc5d912f2 0x64448f8771027e 0x24e63618978924f) (w 0xc040b689fd09ad 0x25e440086bb07a6 0x55c2d6493d8fee 0x24e449e87710e6e))))) (q (q (q (q (w 0x249c15c82690f1a 0x129c385891d0a2a 0x16b648b80d50fda 0xafc0c881c30a41) (w 0x1c0408a85188a43 0x51447f891f15b6 0x1e3a28cc17b0322 0xae4134878d1232)) (q (w 0x1fb438585150a32 0x3fc29082ba8a33 0x16b438585150a32 0x35606a89170fda) (w 0x1e3228cc08506d5 0x1164294452199ce 0x17342ce82b88b5b 0x55c67688250322))) (q (q (w 0x17943d8459d8176 0x1d822f2c3f706ea 0x17943ce87970b3a 0x1144385889f1426) (w 0x129c3f686570a6e 0x16b415580bd0d8a 0x10022cec0d506da 0x1b9c445866b02d6)) (q (w 0x5ae1de88250b9a 0x20742f2c88d01b9 0x245e192889f11ff 0x1cd43d880ad00a1) (w 0x5aa028c7dd0ede 0x1e943cb8761188e 0x14ec48b870a82d7 0xaac05e86c50fda)))) (q (q (q (w 0x21ec6b649178b3a 0x55c40e85d9111a 0x245c3f687070e2a 0x121e33884869233) (w 0x1d842e6885711d9 0x1e7439387a50a2e 0x284c24383750d2a 0x167448b89190a2a)) (q (w 0xdb415580bd0b5a 0xc9444f448781aa 0xc9615580bd15c2 0x167615580bd15c1) (w 0x19c60a282130571 0x167448bc17b0a1e 0x354243836d0a4e 0xaec0b78d268b3b))) (q (q (w 0x167448cc0ff057e 0x23f4192836d0a4e 0x22cc37f459d81aa 0x3562459c7d50d86) (w 0x1dbc39a87f5015a 0x1674509878506ea 0xaac05e88fd064a 0x1d8a192c0d506da)) (q (w 0x1ecc3d586f30c8e 0xfdc35185c905a2 0x239c21d8d6885a3 0x227c29482d11856) (w 0x3541b689e10e16 0x2f43f68325090e 0x191c3b042d18556 0x1e74378859d8f4a))))))) (q (q (q (q (q (q (w 0x14a421582d1116a 0x1fb4192870b1426 0xaac05e80d506da 0xaec0e182a685a3) (w 0x2a5c16880ff057e 0xdb44f0870b113e 0x149a168c7ed01aa 0x121c06a836d122e)) (q (w 0x1c2c44f891905a2 0xdb43f689e10a4e 0x191c37142d181aa 0x1c1c38e87170e2a) (w 0x1bc42ce879e8b93 0x1724509859d8f3a 0x17261b687ff06ea 0x17563ee85d50edd))) (q (q (w 0x1c9c3d2860f0ec1 0x17541ba879d0f3e 0x172447e81971426 0xdb43f682ab017a) (w 0xb44192848701aa 0x14ec16d870e81ab 0x203c5b2419794ee 0xdb42948449033e)) (q (w 0x1b8c0cb871709ba 0x1fb415580bd0e0e 0x44c1078a70832f 0x1a8c60582b9038a) (w 0x14ec420889f12aa 0xb461fb8a770cae 0x50c116806f034d 0xc9607b889f057e)))) (q (q (q (w 0x3bc08a84ed0301 0x1bc43d8811045a 0x69e20181a70ce6 0xafa192cc87064a) (w 0x121e07b889f0296 0xb44192836d1879 0x65c0bd82ab017a 0x52c48845c981aa)) (q (w 0x121c2e485d5821a 0xc941b68529152e 0x2f406a819705a2 0x2b6a192c17b0556) (w 0x26c2934487974e 0x43c33881e70916 0x65c1688325090e 0x35415580bd02f6))) (q (q (w 0xa9c1058954832f 0xaec0e481c3122a 0x65c38580ff057e 0x65e06a87ed02f6) (w 0x112c18f819f0985 0x79c53b871683cf 0x2234412870f0a76 0x1c4c3fb881d0d3a)) (q (w 0x2f4383871b0dc6 0x227a168c7ed0556 0xc9607b82bf0396 0xe041ba8a1302d5) (w 0x1444bc836d06f6 0x195c29d83250d46 0xfdc10b84b314ee 0xb4423382ab017a))))) (q (q (q (q (w 0x27c2028c0d5032e 0xc960cb816b8a6a 0xafa0d3cc87034d 0x183e24585c9985e) (w 0x69c323c0f717da 0x354028819705a2 0x22ca0d3c32502f6 0x284c323869506ea)) (q (w 0x207444681a706da 0x2f40bd8051064a 0x3540cb82d10556 0x1dbc0ea873480a3) (w 0x69e34a8375032f 0x43c08681c9056d 0xb460fc8954856f 0x191e07f8bed136a))) (q (q (w 0x191c339c2b719e1 0x5ec47e80ff064a 0x19d2028c05101aa 0x1c0437c86fb0902) (w 0x25540f68802864b 0x18fc37c464782f6 0x347c11647f58dd6 0xafc401c1430fff)) (q (w 0x2222323c64701ee 0x354323488982f6 0x34c4396464791fa 0x167244fc7670f92) (w 0x2fcc3fa459d8bce 0x190c0e282b904d2 0x115424545e7903a 0x44c28c859d0bce)))) (q (q (q (w 0x23f402882ab017a 0x25540eb889f03da 0x115606a864702f6 0x43415388030571) (w 0x284c0d34519821e 0x146422a41a786da 0x5bc44444558c8e 0xadc07f82bb057e)) (q (w 0x191c47e845501fe 0x31cc5ae42b781aa 0x2e4222ac7d30f96 0x13d45ac459d8902) (w 0x1f0c3e487c50f82 0x23f402885148bcf 0x1dfc1164515856e 0xae415d809b03a2))) (q (q (w 0x44410585270a4a 0x14644aa82d1041e 0xadc47e80d502f6 0x69c49346478a2a) (w 0x2554168820b0572 0x191c40e888d0a32 0x14415580bd02f6 0x145415b88fd01aa)) (q (w 0x14407f867280a3 0x5ec47e82b70a2a 0xe3c509405181aa 0xa844ca870a81ab) (w 0x174a028c7ed00a2 0x1443af813b8276 0x26944c9872880a3 0x2d2468f8ca6834f)))))) (q (q (q (q (q (w 0x14563918978856f 0x14663fb866b16fa 0xafc03786030e81 0x35dc41580ff0456) (w 0x1ffc413853f0d46 0x19ac4e0842b07ee 0xaac05e80510fee 0x270428c836d13c2)) (q (w 0x120436b460380a2 0x1cfc07f8a308c8f 0x1b244e086c31166 0x1f743ea87cf0fee) (w 0x25bc28082b70c06 0xaac05e805111fa 0x26c29486d0856f 0x31ac1158147057e))) (q (q (w 0x14e40f88a61154a 0x14447e82b702f6 0x8b404d8d888c07 0x319c5d382bf0452) (w 0x5ec1df8837021e 0x2645c7467380a2 0x1b4418787d48da3 0x180c33986c30ffa)) (q (w 0xadc47e80511382 0x14e40f88c64856f 0x8cc07f895a8c07 0x8b409483690226) (w 0x14641b68375085e 0x23f44e086c511d2 0xaac05e8051056e 0xdd4509834c885f)))) (q (q (q (w 0xadc1a6c97906da 0x14fc35182ab017a 0x14447e89c107ee 0x2adc4ac442f885e) (w 0x7ac40e888d0226 0x10bc028817b12aa 0x19ce15580bd0aea 0xdd403783690465)) (q (w 0x26430d88e706da 0x2f415b80511382 0x186e47e86730556 0x186c339810d0945) (w 0x15d4217817b0962 0x10be30d82ab017a 0x10bc29f86a30699 0x270415580bd07ee))) (q (q (w 0xade15b805111fa 0x1fdc3358ac30465 0xd36416817e8467 0x200441d831f0e45) (w 0x10be3fb86bb12f2 0x1e7c3938d2b0f49 0xfdc21783750de2 0x201449f442f8a26)) (q (w 0x186e1448c3e8947 0x2844339c0d714a9 0x2ea423c84fd0b8a 0x13f614682bb020a) (w 0x2f44478d631929 0x2ea40c885330556 0x1c5c02882b7051a 0xdb42d446d18fda))))) (q (q (q (q (w 0x16a602882b70a52 0x16a438d880f03cd 0x298438b86d10e26 0x4340a1814b0396) (w 0x5ec37184fd021e 0xadc5d487ed07ee 0x321c0a441e780a2 0x2f40bd86c50b8a)) (q (w 0xadc5d485330556 0x2d24133414980a2 0x2afc23d84b089fb 0x5ec0a484fd0b8a) (w 0x2ea429982ab017a 0x206a0a4c051056e 0x3bc31585d113ee 0x295464380a7109e))) (q (q (w 0x26c2948c8f08fe 0x64429988ef00de 0x43c4e0828d0576 0x50c530814b021a) (w 0x72c15580bd03ce 0xadc0288ba90292 0x52407f870a8293 0x14414687ed0576)) (q (w 0xc7c3984051856e 0x52640089bd0dca 0x52438084dd0fad 0x2b6433885248293) (w 0xade1098c3083cf 0x137639489330e5d 0x232227ec4950225 0xe143fd45a9853a)))) (q (q (q (w 0x1b4665d86c4870b 0x13a2391c4a5151d 0x129c46047418a6e 0x1fb614b875e8eff) (w 0x8ba3fac5371969 0x4442d9422f8092 0x200e0878cb68b67 0x19d2015c45f0055)) (q (w 0x12442046758afe 0x80e2bd82029037 0xe2415c5811365 0x43c3124039821e) (w 0x20ee2c18d048c4b 0xaea420c57b10d5 0x123c3ca486b9732 0x123e3c887250f26))) (q (q (w 0x344a444c31105f5 0x1f0a401c803104e 0x30b222ac7d508aa 0xaec15f848b050e) (w 0xa1c6338112913f 0x22d61ba81489167 0x1bbc3c98ba30f1d 0x14345a848c18e16)) (q (w 0x23f6211878a9193 0xa6c488c1450571 0x245e0bd84b0922b 0x1bdc12082c90679) (w 0x25e440082ed0de2 0x1bba176c81d0ca6 0x211c08949198622 0x26d4089491d9196))))))))) (q (q (q (q (q (q (q (q (w 0x249e2628b46923f 0xf5428d84530a99 0x32bc12187ef1116 0x9dc4bb86d91376) (w 0x1443c4445389ea 0x146c21684de9273 0x193c35587ef1592 0x10b619886c90d9e)) (q (w 0x8aa26fc63d1509 0x204427081d70fe6 0x18f636c88f30bb2 0x2b438888310e55) (w 0xa0c0f2464f80ee 0x13d452e871c83cb 0x1aae48787168507 0x1532367ca5d0e05))) (q (q (w 0x32624086490192 0x5e2324ca5d0e29 0x3bc36786490192 0x1b2440882830d56) (w 0x1c4a064c7f70bb2 0x2c743b1493d94ba 0x2b449e85010956 0x202407786cf015e)) (q (w 0x176414188110d56 0x297438c40c98192 0xfa064c0c9127f 0x1c4121824916b6) (w 0x25dc2da808d00e6 0x1e7c0cf87f711ce 0x1e9439387a10de2 0x1e8a064c0c90e1a)))) (q (q (q (w 0x3242dac71b14ba 0x75c5b78bb68193 0x138c05380ad0e1e 0x23cc1a880ef161a) (w 0x176436c88e71022 0x1c0c38c871d09ea 0x36dc077435186f2 0x23c40880730632)) (q (w 0xe1c0cf85d911ce 0x1c9c378879f06fe 0x16d406483510e1a 0x108c344893c811f) (w 0x14ec3b140c98c92 0x18f4064872314ee 0x1b3c07780af015a 0x1aec408851b0892))) (q (q (w 0x23c3fb85d90506 0xa0e16487c48193 0x3261a880c9127d 0x3bc0ca80ab1205) (w 0x16e44468b5b007e 0x9240398071011a 0x25dc473881d0486 0x7940b3403f8de2)) (q (w 0x17ec19c83d709c6 0x32042cb864d0c6a 0x3bc58680ab015a 0x1b24479837f070e) (w 0xfc0398071111a 0x239c40e87f70db2 0x1e9462387270f42 0xfe10b80c90e1a))))) (q (q (q (q (w 0x3f408181010b6a 0x2974388408d9272 0x1d92055c0510f32 0x8ac07781f1015a) (w 0x239c40e806f111a 0x2ac41880c98e56 0x2ae04680510556 0x239c03780d319b1)) (q (w 0x1b3c44680ef015a 0x2ac07e8101103a 0xde438e4195811a 0x1bc069869483cb) (w 0x65440e88e7111a 0x23605580fd011a 0x2d92055c53112b9 0x29c2e940d389be))) (q (q (w 0x2360468a55032b 0xce60568cd911cd 0x223434a80ef0d9e 0x4040468351903a) (w 0x3ba046c93901fa 0x207444688e70c9e 0xf5e2868966870f 0x1b3c446833901dd)) (q (w 0x223c3da4339903a 0x1dc4d244df8f6e 0x20dc0a38bd28bf7 0x40c0bd83bf03ce) (w 0xce449c808d118e 0x24e404688c701fa 0x1bcc29f8802877f 0x12fc0c8819f1546)))) (q (q (q (w 0x5ec0f386ab0892 0x3bc05781790da2 0x168444686cf0c92 0x3f4280856d103a) (w 0x24e404688c70206 0x231c07e8339077e 0x209a0bcc939011a 0x1e5c6ca8d550a7e)) (q (w 0x2c34116822b0dbe 0x239c446806f0d2a 0x2340bc8727103a 0x2ea20bcc93901fa) (w 0x3f41a881790b4e 0x5e649c808d118e 0xecc0f3c0fd06a1 0x23449c88c702f2))) (q (q (w 0x12044078674811b 0x1cbc5fb87aa82f3 0x1fc435e81791116 0x10b4559417989ea) (w 0x5e439887ad0792 0xe5c20d417989ea 0xece5db87608673 0x309439383c9195d)) (q (w 0x9a43d287a30f2e 0x10b60588736877f 0xce225fc3c90e49 0x25dc6104339876e) (w 0x1dc64845a7909a 0x192604682ba8c7b 0xa2c143891f011d 0x193604686490512)))))) (q (q (q (q (q (w 0x1eec3df86a3195d 0x110c2f3464f8f7a 0x1b241b6847b02f2 0x96c3d941798fee) (w 0x1e5c1e487268d2b 0x13d42a6847f02f2 0x1a543fb86c9195e 0x1cca0bcc81d111a)) (q (w 0x1ec21e4c7af161a 0x5e43d18735195a 0x52c0a186950792 0x64444f848b01c2) (w 0x22344dd88b1057e 0xa2c0bd864f103a 0x23432682bb04d2 0xa1c144891f00a2))) (q (q (w 0x183a0bcc08d0576 0x5e4047829902f6 0x1c2a047c649011a 0x1b6432887870c7a) (w 0x26d43c883bf0f26 0x23e0468649011e 0x5ec2458145185d 0x5e60bc808d057e)) (q (w 0x1e1c3ca84bf195d 0x26d43c9814f04d2 0xaec15f816f02f2 0x23e3c8808f011a) (w 0xedc3ca8caf0f25 0x9a429f814f8756 0x23c04687910576 0x50c12e814e82f3)))) (q (q (q (w 0x5bc13481d1028a 0xeb20a7c2bb057e 0xedc5de82990182 0x1e5413486c91566) (w 0x23c0bd814f136a 0xafc15d81790fee 0x23e3c88793011a 0x2344238c25007d)) (q (w 0xaec2da808f039e 0xfe04682bf011a 0x3cc17e82cb1a31 0xc043af87850c12) (w 0xedc0a0841d0496 0x13d465789770a36 0x1db44d28732829f 0x2941b68795029e))) (q (q (w 0x84404f806f0032 0xaac10b82a703fa 0x1fdc35d80990116 0x2074446856d0c82) (w 0x211c15f816f1732 0xaec13480510f12 0x3094046808f007e 0x23404788470576)) (q (w 0x5bc459403f8f26 0x43c0a58ad8811f 0x27e34d82a68133 0x53e08a81910bd9) (w 0x23c245809f119a 0xafc04c82bb02de 0x27e01f817b011a 0x82c109802b0a49))))) (q (q (q (q (w 0x2b6422c82d08057 0x23c04c809f0056 0x5ec01f82bb057e 0xa343af403f811a) (w 0xb243d4409f8576 0xbf61ad8ac702f3 0xefe40e888d1159 0x337415d828d0b91)) (q (w 0xaec664808d007e 0x1c9201fc08d007e 0x143469d43c987ca 0x146e2408674897f) (w 0x172a2dac3131509 0x18fc3c645c98626 0xfc301875e8b97 0x2d4c0ab878c8c13))) (q (q (w 0x64413486090bb2 0xc4c06946098c92 0x1dac37587670896 0x1822307c7610ede) (w 0x23415f803f02d6 0x2efc3f2884c82d7 0x1e741bc87148c13 0x5ac046809e8c7b)) (q (w 0x50c11481d70b96 0x23415d8269057e 0x172e60c8648813f 0x5ac0468cdd013e) (w 0x30a406986f4813f 0x1e643dc84df0fca 0x1cb405887a881a7 0x2724328896114be)))) (q (q (q (w 0x3841b6895d0db2 0x75c03780d3184e 0x50c3078229045a 0xafc13482a10322) (w 0x23402889b50576 0x2b8423c84670a5a 0x172c0b5803f013e 0x2474046816b19ba)) (q (w 0xfe046816b19ba 0xda046c1b90e75 0x61c044809f81fe 0x23439d8125045a) (w 0x12bc39d408d807e 0x19d435087f081a7 0x137e47d87f082d7 0x6222e5c0af1451))) (q (q (w 0x19ba307c125095a 0x1f3c37f8da5063e 0x1ef43d187dd0faa 0x19365f080ce8c93) (w 0x5ae24084f502d5 0x1eec3dc87b70f6a 0x6445e385bb0f7e 0x1a7428d466f837a)) (q (w 0x1efc3dc87b70f6a 0x19bc4ca842f0fee 0x1cec15c81bd0322 0x3dc5e0466f807e) (w 0x192424086c31562 0x1f743ea87cf0dfe 0x6f433787bd0f46 0xfc39d82b90322))))))) (q (q (q (q (q (q (w 0x4ac25784648c93 0x1cec046864908cb 0x14f46cf4649807e 0x1d841ba87648cdf) (w 0x200407b8bbe8d2b 0x1bd2119cc870466 0x1a7411987b90872 0x10e615c81910fee)) (q (w 0x1ff45e089950d85 0x1f5437f831f1002 0x6f421c87bd0f46 0x31b401f873b0572) (w 0xfc39d8649095a 0xde438b4439811a 0x146c3c546498f3e 0x1a6e0d9864c8a37))) (q (q (w 0x169e42685a71881 0x1a863cd83790e25 0x1cec046869b0571 0x1a6e01f84390202) (w 0x1dac3b3837902d5 0x1c1c3b087710eda 0x17ec38e416b8ed2 0x20242408c470d57)) (q (w 0x9dc2f346bd8cea 0x16743e846cf8f92 0x1b3c33a88090d7a 0x7943d2459d9026) (w 0x18f435086750902 0x2da44b641e58b3a 0x7942cec79f0e2e 0x1a7435d86c9111a)))) (q (q (q (w 0x5ae0b587f7103a 0x2b450b41e595ae 0x1dbc35ec73500ee 0x794367c7a30e36) (w 0x10e408080fd0d36 0x1a6e5b8873a83cb 0x13d43f88c450d75 0x1dac3b38cd906f2)) (q (w 0x1c1c3b087710eda 0x1a745b246d18ede 0x112c40487f71726 0x203e47285d29007) (w 0x1dc51748279006 0x1f0c3cf871716d2 0x30e438e4827904e 0x59a418c7030e32))) (q (q (w 0xde43d2872704ee 0xc0420c83b71062 0x1fdc34e86c90986 0x1924418c36d0896) (w 0x192636888270d42 0x1af438d482795ae 0x1b4441386bd8f46 0x3f401f81e50d36)) (q (w 0x79621c81030202 0xfc0f284650e75 0x114c3b241e5811a 0x1eec3dc87110e56) (w 0x21243dd44398f7e 0x1c742fd8770904f 0x204c404882709ea 0x209c28a87b8904f))))) (q (q (q (q (w 0x223435d8bc70ff2 0x1fdc36485e7103a 0x202425e851c8a2b 0x32bc27a848107aa) (w 0x1ee439587b70fca 0x3fc21787bf0f76 0x1aec36485e70a2a 0x314c61287f70d3a)) (q (w 0x186a1eac79304d2 0x10e2217c4ad0a7a 0x1c4221ccbc70466 0x1aac4de87bb08a6) (w 0x207435d888d1026 0x6c1ff44bd8fee 0x1f5c38b873107a6 0xec36884bd0f72))) (q (q (w 0x6e5e387f90872 0x6c07f82330b55 0x3ec11987888037 0xf5421787930036) (w 0x8ce466825c8037 0x6c09584af0aea 0x794046803f0e76 0x2edc27a84de8037)) (q (w 0x1db43b587670902 0x9763b487610ee2 0x16bc30585fb0495 0x311c5c98207034a) (w 0x169c4048813027a 0x207444687f70d76 0x108c1a989de834b 0xde43818719134a)))) (q (q (q (w 0x311c5ac87a487ab 0x1b240d2863d07aa 0x223436c867d0fee 0x17ec3984439903a) (w 0x179c21c879f0e2e 0x1fdc40e86c9111a 0xaac629816b04ba 0x1cea0b5c79304d2)) (q (w 0x114c389425d885e 0x204c0d287c90f8a 0x1c0a0d2c7f70d76 0x1222217c379027e) (w 0x14740d5824306fe 0x1e94378870d0a9a 0x1a84225842f188e 0x1fdc35d86c9034a))) (q (q (w 0x2da451341a58da2 0x6940d5c79f0e2e 0x97436886bd0c92 0x5ae13482ab02d6) (w 0x5ac0d2cc370e75 0x6c07e81010206 0xfc10b808d03ca 0x23601f8d910037)) (q (w 0x5ae39d812b1601 0x12a463c41e5894e 0xad400d803f0e76 0x1b0c534425d811a) (w 0x15321bfc7bd0fba 0x1fdc4de86c902da 0x1e641c3876482db 0x5b623f816d0873)))))) (q (q (q (q (q (w 0x1dc40568c0d10e5 0x1efc3d287370e3a 0x238c23f837f02da 0x12a415a82690556) (w 0x244c5e3803f0e76 0x5b600d808d04ba 0x8ce362812b0465 0x5b414c829d1811)) (q (w 0x1cec11982b50952 0x5b600d808d007e 0x8ce134848f0f11 0x8cc3c28d750f11) (w 0x236046816d01ee 0x6fc254810314c5 0x6c046803f0e76 0x1c746068b048037))) (q (q (w 0x5b61bc808d8f4a 0x1cec15f81b905a5 0x1192119c03f0036 0x4ac69e425d8372) (w 0x1e2c1ba880885a7 0x1e3c3c487931892 0x1cec15f825d0f0a 0x1cea1bfc01b007e)) (q (w 0xedc5594489807e 0x20c420d87d30fae 0xce4559448f86da 0x1b2440187d30fae) (w 0x64413481bd0fee 0xfc39d801b0576 0x114c3b3433986fe 0x1f143e187130e5a)))) (q (q (q (w 0x1cec12e83390f92 0x59a19cc233007e 0x106c1db848f176e 0xce435086cb06da) (w 0xaec134819106fe 0xfc119873b04ba 0xaec61287930036 0x6c01f873b0372)) (q (w 0x1e2c401878e82cf 0xa9c1088bdb06da 0x6cc0de81b90322 0x2e843c843398576) (w 0x1e3c2ca878b1892 0x9741bf83390532 0x9a401f82330e76 0x1e4c00d81670576))) (q (q (w 0xafa0b3c01b057e 0x59c119c73b037e 0x33a00dc03f0036 0x6c39d889703da) (w 0x225c39d40cf807e 0x130c18f8c2882cf 0x18c39843398896 0xc92031c7d70ed6)) (q (w 0x191c3e043398672 0x1a7403183390f92 0x85435184f30fee 0x61404b8c2b197e) (w 0x59c0f682290456 0x180c39d81bd0322 0x40407b803f0036 0x6e42328793019e))))) (q (q (q (q (w 0x18e15a803f0e76 0x26f440280fb0e59 0x3ec37f40979002 0x33e4bc89650d86) (w 0x1cb210ac4ad197d 0x1e6c3b387130bf6 0x1dbc2fd87348673 0xae21bfc7a30e36)) (q (w 0x26f4390406380c6 0x1c42229c7710eca 0x207444689bd0bf6 0x123c28c872a891f) (w 0x1e644de8726891f 0xc543df448f891e 0x12f618e862e862b 0x1baa229c48f08a5))) (q (q (w 0xbb2247c76512ca 0x1fdc335861d12ca 0x137e1c3879885db 0x114c07d848f05da) (w 0xaac404831509f6 0xbb65e387f70cd6 0x18743d685370499 0x1f5c3cf87170f72)) (q (w 0x1f2404b87b4849b 0xbb406787bc812f 0x136c5e3824d012e 0x180c0f387f70cd6) (w 0x52406440978036 0x1c9c69586f08193 0x33c1ba8386819f 0x40407b80ff0556)))) (q (q (q (w 0x1efc1ba87a4819f 0x3fc0648695019e 0x1ee2064c10101ee 0x3fc064879f116a) (w 0x1cfa064c10101ee 0x1f743ea87cf0d86 0x1fdc36480c90f7a 0x9a404b80f70202)) (q (w 0x180c39d821500c6 0x1cec61b801b007e 0x146c3c64063807e 0x220204bc2bf0322) (w 0x33e08980c9853a 0xaea0a4c25d05a5 0x168404b41e7856e 0x16543c78793198e))) (q (q (w 0x18c0a482bf03ce 0x6c01f873b042a 0x14e425489da80c7 0x314204bc9a703e2) (w 0x6fc45289131776 0x51c5b941e78952 0x93625488f518a2 0x9340f3829d1149)) (q (w 0xfc04b873b037e 0x79400d80630cae 0x239a00dc063007e 0x6e00d80639906) (w 0x98204bc1eb180d 0x2bc07541e797c2 0x25e637809681d7 0x952126c1030e01)))))))) (q (q (q (q (q (q (w 0xc6425e425d9276 0x2dfc39542b78216 0xbb60588b0a85a7 0x139218acb6901dd) (w 0x359218cc5d91022 0x6cc15c4387821e 0x67c2e44453853a 0x9dc0568254897b)) (q (w 0x1dc40ea873689eb 0x14560c88b1089f7 0x17dc2f180010245 0x59410081350b5e) (w 0x20a414782570306 0x215c434812382ae 0x4d605d85cd0ba2 0x23a464a8ca31545))) (q (q (w 0x1e2228cc28d0a66 0x3f4061451b9182 0x11fc28d83d714aa 0x2142a88915191e) (w 0x16cc146819111de 0x2ea400d84890a32 0x6c14682bb0036 0xf5e00d828d15c6)) (q (w 0xa3462c85330975 0x6c14683d715c6 0xa344748ca287af 0x6c5d4801b0a66) (w 0x19bc0dc860e8913 0x6c1eb84890b66 0xa341eb88a515c6 0x18c01f43d78036)))) (q (q (q (w 0x14b44ae403f8e76 0x108c16489de80c7 0xad454d86748913 0x123c3b544bb8322) (w 0x13dc24182b6891f 0x202433a82490986 0x1c4430486f50fca 0x1eec3da87bd0f6e)) (q (w 0x2f1c2b685a10b76 0x146e2dd87b8856f 0xa8415c8191056e 0x2f1c08981fd020a) (w 0xfc00d8bd5070e 0x6f415c42b787ae 0xe1c08982b70536 0xf5c01f801b17aa))) (q (q (w 0xc6c3068a94856f 0x13e421a81370496 0x112c42e880107fe 0x1e2c3c484230fe2) (w 0x1e443c6878f0f26 0x1fbc40e883f0e4a 0x218a125c6d90cfa 0x85c125431b863a)) (q (w 0x248c3cd424b8556 0x65c1ba879f06ea 0x26941a98432863b 0x1edc39587e50846) (w 0x1e643dc87bb0f6a 0xae40c8831d0eca 0x3dc12581130536 0x223415b808b01fe))))) (q (q (q (q (w 0x168436c867d103a 0x6c5ea83870ada 0x69a125c3d7007e 0xade3af8077111a) (w 0x1bc427b84830635 0x92415b87a10f3a 0xbbc103888d0b3a 0x1c64572870e840f)) (q (w 0x81c38687030e0e 0x259c23f856b076e 0x64415a86750986 0xce422581030cc6) (w 0x40444680fd0b3a 0x1fbc3f8885d09e6 0xe1c66482b90db2 0xce42b685a10b3a))) (q (q (w 0x2074446810101fa 0xf545b286f0840f 0x64410383b30c7a 0xce42258cc90572) (w 0x404081859d06fe 0x6c1c3824b01fa 0x19f440e888d007e 0xf5c2b685a10db2)) (q (w 0x9264488798840f 0xddc542830f0e21 0x223432183390492 0x1672124cbc7103a) (w 0xf5c40e8249111a 0x202427984ba8493 0x2f1c2dd87b50f7a 0x2f1c28d856d0b42)))) (q (q (q (w 0x9241d482a10572 0x92600d82070a5e 0x123c15585bb09bd 0x92407f881d107e) (w 0xdc0c6424b87ae 0xc7c1788cd4831b 0xe041ba879b0de2 0x2074446819706f6)) (q (w 0x65e21c856d0b42 0x1f543cf83750f71 0x3dc1258197056f 0x150c155824901fe) (w 0x81c00d846707ae 0x9262e58c90832f 0x12ec15c8bff1991 0xdfc19c87f109e6))) (q (q (w 0x15b444687ef0b42 0x14bc256881d0db2 0x3f40d5810101fa 0x81c01f83d70202) (w 0x174a0d5c1970036 0xecc367842f0a2e 0x65c07e81010356 0x1a543b7419787ae)) (q (w 0x44c09287fe8357 0xfc0cb8c4d17aa 0xe1c08941978036 0x6c44180a0840f) (w 0x65e01f8197178a 0x1e3c125c6050f11 0xdb468f836885df 0xeba177c19705de)))))) (q (q (q (q (w 0x2f5408942f187c6 0x1e4408a8bfc8637 0xd8218ecadb0f1a 0x11fc2b583398826) (w 0xa6c60081910cea 0x19f42d084f3063a 0x112c36c856d1012 0x3f4407801b17b2)) (q (w 0xf5c01f819705de 0xb343b1437b8f26 0xdfe3b487210dd6 0x9a41c0cb851391) (w 0x2f542758b9f03ae 0x14b41bf880909e6 0x1bdc16687a886ff 0x1ec21d7c7c10e5a))) (q (q (w 0x1f3c39a86ff059a 0xdec03183af06fe 0x6c01f8bd907ae 0x2754177810301fa) (w 0x112c18e437b832e 0xe0218ec6d90cfa 0x1d0413482a103ae 0x202427982bb09d6)) (q (w 0xbb4392437f8a5a 0x2fac1db83e50f0e 0xc741bf836d0836 0x1d7c3c9881d0cc6) (w 0xdec66e878b0f1a 0xfc0cb8bd907ae 0xc520cbc2ef0036 0x65c3c742ed81fa)))) (q (w 0xbbe49c873a832f 0x81a18ac9a50e59 0x12a458b8c01166a 0xf5c0cb803f037e) (w 0x11e465141978036 0x81e66e828d057a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123160269013145),(2,14967038042),(5,10589300393649860206639),(6,15532473782929555783687),(9,5679292589441038684265956960772106),(10,981902378725490711),(13,9298276027915946090624),(17,15384917846937680576523),(21,75264524470952838343073969),(23,2029367053930761338902),(24,66497856829283426775498896),(25,16175161567),(28,9335174016363987919017),(31,9150584965792368279680),(34,114910240563337),(36,139104932995265),(37,12282150951),(39,106115422920864),(40,869295341987176495),(45,16376389746),(48,126033542186047456325828627),(49,1139544311488823515),(52,76472675473257231524511897),(54,7969804175746853445768),(61,62126769537071),(70,9298194958721854963800),(71,76171513983568989845381297),(74,84629271881429188815798289),(75,7121285486199533068455),(76,1135044011536818345),(79,106113677861007),(80,1139516820140916896),(84,1360187696202776623),(85,139103322226907),(91,33853465102418673146593296),(94,8228072085981523083311),(95,139104396091498),(100,869290946961080477),(103,7121253956603356643485),(105,16040910894),(106,1121518367435841689),(109,1094475326778867880),(110,157244794028188),(111,1089975026156232870),(112,8302034751046783672473),(117,481935193276653590),(131,16779206773),(133,222104838832168),(140,106114483200145),(145,52178324404540922302229504235372142618),(154,710612040883729943691151196207),(156,1139548710609158337),(157,10470031419),(159,8590417949),(162,1080963428250927248),(164,9150666051477053038767),(167,97317987287087),(176,27506161791550352840015878),(179,106114953125934),(180,100617059377302),(181,8892402627245864575022),(182,623991300930350578595594428441),(188,1035947767103152199),(198,8781519474430888452240),(201,12214525975),(202,1269888),(203,9150621010532977008768),(208,15503974566),(210,15503646766),(211,1288149350664855574),(213,9150593984536695742522),(214,9150639005139001606187),(215,33851841631294956146851856),(233,1080969475564880016),(234,19193618461),(236,104576326562183575138156550),(238,136355885326525),(242,1085494516742807598),(243,9224218816401340989608),(244,34456525915544702910005266),(247,851280947034062895),(257,10589552563342484930620),(259,626472622134709629916601049248),(260,13208337187767973240879),(266,133606435176623),(268,891425031574052344718489354278),(269,1035913682041233436),(279,9335178534260957520045),(281,132504104468526),(282,1504253408939999259),(288,70375254450249),(290,9298212975316300472413),(292,36574249204354882524618774),(293,123153893171288),(294,9298172429179449999376),(296,8633945489401927565418),(301,1288168042363060315),(302,11585379519488806314010),(303,846779546498138266),(305,2629658),(307,9334921798841735151784),(309,7084400972808057208860),(310,93700975238950153789685782),(316,136905507012789),(318,284752506234715910802440798214),(319,16912490593),(320,91819354751023),(321,1089997561311977543),(322,118761685704857),(327,11585037213481465954351),(340,25841342136342),(342,106394622792095409355104348),(347,9150666047630171045977),(352,220457719136328),(358,508965587872096273),(360,73148498426729119549341864),(361,9150593952648576835612),(365,8590680123),(366,72846267003352858871840936),(371,1558304301049856011),(374,86447051553017398090276976),(375,1008912431685419136),(376,1139532766213546138),(377,1130536013191979181),(378,139105000104171),(380,1504261105521393734),(382,103371644061172647422779414),(394,10552573523844911292438),(395,70374851567638),(396,1135026965348089980),(397,1139516820677845160),(400,12802616916633994494044),(402,61149599567608196705190767746540240912),(405,133605629575350),(411,4243161010154053894150),(412,1013431976781865121),(414,6936866361981906311838118422577222),(417,61816607172050968150277726847409487922),(418,15571149023),(420,132504104444049),(422,26391433527322),(424,963872585308897408),(434,999917878961946776),(443,56630755123225),(450,4722911482202741473305),(451,1089973376687399081),(452,72846008816487621385699473),(458,9150580475388960710808),(462,138554572284001),(468,139101174210705),(472,1126023616666493082),(473,9150548933144977547322),(479,119857237459003),(484,139103322218524),(486,139101174456480),(488,842273747176325270),(493,37480131907821365445066780),(502,1085473625149415596),(508,139100906021032),(509,752171509736661034),(510,481935743770910742),(530,61479310120983581885907971940762877992),(532,122114716163302961300955206),(534,9297861642867312123931),(551,16644055137),(552,76171219038350535688724649),(553,106114617548957),(554,7505115550093248009750285254524978),(555,133605629599925),(562,9150666051476381884584),(564,7969961814378195132552),(568,1914089222441615402),(572,1139544309341053111),(578,8855491099955487432747),(579,623997044361407791257596911796),(580,108203325485551235583762519),(581,8855306445777454497936),(582,108203104088588605979025455),(584,13429788193594314203180),(593,61149356153906950567452909233089814576),(606,4612194984013112664081),(607,42041866003510659377670677153174659232),(614,130307833077937),(622,896339318646545811890508259356),(626,1288168046524317820),(630,72542412068313880431288347),(634,1414199006430904349),(637,1288168044376588412),(638,1085497818096238760),(639,297140974715081595626671513649),(640,129208120230075),(641,1139547611231649980),(650,166038135431215),(651,963872585308356635),(652,626472622208523650349594534071),(655,122608097312922),(656,128655343083563),(674,100617260744752),(676,19646963250823611354791942),(677,3947873480190435123238),(694,3473536),(708,8855274904080005603375),(709,119688415960331637368815680),(710,213856219643910),(711,2941243),(712,216055242899462),(713,15680065752117033402379),(715,222652312666118),(716,224851335921670),(717,224853617901608),(719,1508763056686546982),(720,3481969),(721,157783140196390),(722,3547451),(724,1085473624679514269),(726,136905372786904),(727,216057524879400),(728,218256548134952),(730,1504264404861640721),(731,3481873),(732,3514641),(734,1925343),(735,2351385),(736,3449113),(737,138555110088927),(738,8855504605810728960144),(739,3416349),(745,1048602),(746,76170923687756981402411164),(747,36271058496239748084465688),(748,3539072),(749,3187043),(750,3187015),(751,3252579),(752,139104933011672),(754,235859875414172),(758,70371965788198),(760,38689795660247136882516006),(761,1121528814004191399),(764,213310893555784),(765,1288077326143430681),(766,12323479010000729989200),(767,1067475719784079514),(770,70376328274008),(771,3547447),(776,1139548159443697773),(777,3039547),(780,13208332681419566800943),(784,139104395731117),(785,14315218390085811142728),(786,9335174024610325127337),(787,3547457),(788,3252597),(789,9224371956377166028880),(790,218258695880776),(791,222656742391880),(792,68725987041360),(793,8590540870),(794,224306009833544),(795,12322906983029065572432),(796,14462706768234112671750),(797,15053002578592818323462),(798,8634040080387332194393),(799,4722848401019082522671),(800,3481935),(801,3514703),(803,4722929496602325114972),(806,7896048737294864416920),(807,623996742129880823407181561916),(808,3449175),(809,3514711),(811,133606837936350),(812,869298643475431581),(813,3383643),(814,2842911),(815,3039579),(817,3514715),(820,11585118278274758623261),(822,1135026965348057115),(824,9039985566143269421200),(825,9335047902930104754333),(827,9224353924940186402972),(829,1292603469383606360),(830,3449191),(831,9150589446846235230297),(835,9298163401634934923350),(836,16175136999),(837,2973999),(838,287236849716500806075570077743),(839,3481963),(841,1288115265536188444),(843,11142297321521979711530),(845,15772114990),(847,37783212016548400826384464),(849,1135030266030686301),(850,563008783400542234),(851,137455261884467),(854,287236849347309189185243791398),(855,35063092006408789468790858),(857,4243233078744281972823),(858,106115020095645),(859,1085497268340654256),(860,5369315354),(863,3383599),(864,4966629402),(866,137455128600798),(867,981886983012048912),(870,9335178535360402374876),(873,16308986034),(874,869293695404581009),(875,576529479565672540),(876,3440768),(877,133602945179687),(878,4722884453457749278807),(879,9298280542513306984598),(880,3210111812980367835146),(883,3383583),(900,1116998270905163831),(913,132506923548859),(924,9298122867041077305433),(926,8264925050529462878257),(927,14020088508102268911676),(929,9334921794992907550880),(959,132506654793897),(1007,21542158358),(1008,170977279729702),(1009,2941231),(1011,70373106745392),(1012,9150666047626010296409),(1013,2941215),(1014,139100905775162),(1017,2343063),(1018,133606636478679),(1019,3383424),(1021,576527280542253112),(1022,70375254491216),(1023,12282282112),(1024,70375254458448),(1027,4722884455657577693222),(1029,136355549921511),(1030,1139548159443116093),(1032,3547423),(1034,1612380482799722583),(1035,1126033510123397303),(1036,1080983767806246939),(1037,1121529364297031849),(1038,3506304),(1039,2351232),(1040,9298212957725321977899),(1041,12282380311),(1042,19193880635),(1044,1360145915297792047),(1045,193522167455817),(1046,2482202),(1047,19193585689),(1049,136904768675993),(1050,76171514204273412018700456),(1052,806214706070511642),(1053,66524816007216),(1054,316950433453550340663233151036),(1055,3514721),(1056,8458542306634247192136072540160059),(1057,2744448),(1058,75869024454392285444341929),(1059,132504104542368),(1061,3449143),(1063,4722803382616403951638),(1064,1562819445952053336),(1065,9298140877039728304144),(1066,27808651491857247890653210),(1067,3416379),(1068,2580767),(1069,9335174031211019157671),(1071,8486371572000851640494),(1072,9298028310144358809756),(1073,3099395317540793450536),(1074,9335178522163108225184),(1075,1071983717189550255),(1076,3481903),(1077,869297543963803808),(1078,2810167),(1079,1292563883072208918),(1080,2810143),(1082,391843957598208026),(1083,12953321521),(1084,10588949044705714552854),(1085,3547439),(1086,188569465774118),(1087,2810191),(1090,58830046847005),(1091,9150593984536427307062),(1092,183624952004625),(1093,3416445),(1094,3514655),(1095,139103993389278),(1097,8634085096041432768608),(1098,869293696008708268),(1099,106114953126063),(1100,1126006022265520301),(1101,396364600662245398),(1102,1121529912374952103),(1104,981886977240703003),(1105,130857723322555),(1106,132504104698031),(1107,18136064257745605194104854),(1108,139104194642139),(1109,981886983817609243),(1110,157244793782331),(1111,8265123232005697019962),(1112,3416411),(1115,2744607),(1116,19260899398),(1117,138555109933185),(1118,136355549806721),(1119,136354475802753),(1121,1121531013698519208),(1122,128105185681580),(1123,136904298733721),(1124,5132068674705845428627354439549105),(1125,1139543209829310624),(1126,103916131229862),(1127,48384350666774),(1128,8523265060698026549423),(1129,8929260079443331440723),(1130,1134992872366907451),(1131,8929206021953145167936),(1132,12013764757),(1133,1008926173768187931),(1134,1117019166458519654),(1135,26391433494550),(1136,8892402614600339890343),(1137,74962293218737005958398120),(1138,1035930179346415643),(1139,1048598),(1140,1126006022265561269),(1141,1126030764498460845),(1142,94905289007684416478355482),(1143,9334921798841735151766),(1144,139102919286941),(1145,3449203),(1146,76171219038350535755694252),(1147,8486484158686758821927),(1148,136904701305001),(1150,126451555590243),(1151,119859250954368),(1152,869296994879168672),(1154,32340684347767820887670790),(1155,3416435),(1156,238058898669724),(1157,9335178535359059861691),(1158,3947873480190300905498),(1159,19193847833),(1160,8855306453474908422288),(1161,9298244486775166017692),(1162,9335133471322622247056),(1163,1080995317913796655),(1164,9664471121),(1165,137454927306861),(1168,111225898279992692725645329),(1170,136352327213111),(1171,626473226634535440627562602673),(1172,32644945066126123295170586),(1173,1139548160517701813),(1174,1071960626908471438),(1175,9335178537559559864540),(1176,11585073225236054728730),(1177,13355929156955450859567),(1178,3416427),(1179,139101174456498),(1180,1008912431685042223),(1185,9150670558927857172688),(1187,136903694622889),(1188,544998782938046489),(1189,995415377369866427),(1190,1121520017173307542),(1191,136904298971351),(1192,16712106089),(1193,1126033510056255642),(1194,1035928531555958952),(1195,1126006022265479322),(1197,12953428128),(1198,1139548159779520731),(1199,8855486591412219510928),(1201,139104933011634),(1204,133606502392039),(1206,157236001456153),(1207,16308986039),(1208,16980517099),(1210,130857387352239),(1212,70375254491224),(1213,576511335945879578),(1214,576519582350270546),(1215,563003285842837578),(1216,3357685765020355543046),(1217,1292566082363932698),(1218,3210003717241516040217),(1220,30790016974870),(1222,8892402629997260972201),(1223,13356005721448725102666),(1224,9187564047074940551344),(1225,157236270161942),(1226,106115489833113),(1227,27506272503542194532073478),(1228,1558304301117038621),(1229,9298244511517399384272),(1230,137455396675765),(1234,157234122432534),(1235,133606636503227),(1236,1139547611231781084),(1237,48384350765078),(1238,1004405532851937434),(1239,1657386792527921249),(1240,396364600662482970),(1242,106114214789265),(1243,126455716888743),(1244,576509136654090262),(1245,3408000),(1247,2842752),(1248,106115422724249),(1249,139101174210713),(1250,15200693646216236204092),(1252,576493741612089370),(1253,576491542320398358),(1254,4722911466257004249113),(1255,1558314197728321565),(1256,123708011675801),(1257,1950088878576943126),(1262,157236001693722),(1264,136904701575337),(1265,1126036812349235381),(1266,15201166525826176221264),(1268,131957033582759),(1270,1558296054712582203),(1271,1117015867790123191),(1272,138555244347635),(1273,576514084792041546),(1274,1013432526269063356),(1276,12953452605),(1279,1121528814205984976),(1280,137451504287771),(1281,5369282586),(1282,1585320401054597185),(1283,70373106712624),(1286,1288079527045734425),(1287,9298280541963685781712),(1288,1139540462862344379),(1291,8590147606),(1293,1508769654561849426),(1294,183625354706951),(1296,34760565385583354886971479),(1297,70373106745400),(1299,70374582861849),(1301,12281339927),(1302,66526292623385),(1305,1085473625619144864),(1306,1085495617328259232),(1307,563012083009781840),(1308,13577366650333239771233),(1310,1558314196654506013),(1311,16309280946),(1312,34457559077345613054541842),(1315,183624280915975),(1316,1139548160987144370),(1318,183624683593798),(1320,16309379303),(1322,139101174456474),(1323,136905506644149),(1325,1540287703315832914),(1326,8590647321),(1329,130853696299152),(1333,4612172460518827057181),(1335,91282533493058972573630511),(1341,1504251209648308247),(1342,9335174029561080225960),(1343,1139539913106481325),(1344,1139547609687875765),(1345,9224462011331243327668),(1346,183625354764368),(1347,138554908754109),(1348,9335178530961013186717),(1349,136905372663977),(1350,9298280542513844240600),(1353,1126033510123397301),(1355,136905506881717),(1356,9335178535360200933549),(1358,157233853972505),(1359,9224466514930870706330),(1361,106115422879917),(1363,9335174031211019157681),(1364,9298280542512233324704),(1368,4169450602750334599185),(1371,2343067),(1372,19193847863),(1374,103916332564659),(1375,139104194642107),(1376,136905372844263),(1378,14429134871),(1379,12618090910408166268950),(1381,517963990832963606),(1382,517963990832963609),(1384,139104932790453),(1385,30790016974873),(1386,576493741612023834),(1388,1135044011537268916),(1389,1089973376687440038),(1390,122610110365847),(1392,133606435250398),(1393,133603280773303),(1395,193521630584924),(1396,1116992773347090489),(1399,224854087524358),(1400,1441220608355999797),(1403,1094507216106143931),(1405,137451504312474),(1409,9335178535359059763379),(1410,48384350666777),(1412,128108541165735),(1413,1558304301117038618),(1414,19193880605),(1415,15973802023),(1417,1950159254032089135),(1419,9335169526511208620205),(1421,9298023808193931911324),(1423,137455262449846),(1424,137455397134517),(1425,18438037404183536125165574),(1427,127005875363990),(1428,130857387344046),(1429,8634085135073625366571),(1430,11806492703664504176669),(1432,1121530463741853864),(1433,8929260061856581927062),(1434,139104530317534),(1435,139104396075230),(1439,111829918476942290041921591),(1440,1878064824006098994),(1441,9150620988537844391975),(1442,11437499272096421175334),(1444,132504104689837),(1445,16779190507),(1446,134706416558269),(1448,76473782561672416254722225),(1449,130872971751863002314694698),(1450,8486511180284925698087),(1451,136903627563161),(1453,15717511525130361974661126),(1455,139100838912178),(1456,16980582643),(1457,62127104802833),(1458,13577380161131920097297),(1460,1080966175620202523),(1461,12987084357369814777885),(1464,15772115119),(1465,132502963740838),(1466,76473782552636076452118701),(1467,1139548160652042413),(1469,9150670557278186635437),(1470,1585337445162688600),(1474,119857236893723),(1475,183625623232592),(1477,129208187412646),(1482,1139547611231781052),(1483,3357699280217485934598),(1484,869298644482097320),(1485,1826922),(1487,76473782561672416254722220),(1490,1121530463741853863),(1491,76171514204273412018700455),(1492,139101174456496),(1493,1121528813870096557),(1495,9150670557826466054312),(1496,1139547610761617589),(1497,13355929156955920621615),(1499,9150422813659485626426),(1500,9150404799260976144438),(1505,11806461196059701379097),(1506,106114617516192),(1507,1117015867252736089),(1508,1135035757280059467),(1509,134702456807590),(1510,14899396694),(1512,122060488786013),(1513,117660026454168),(1514,139101174358189),(1515,72846562218813131945541800),(1518,76171514199768713148104873),(1521,137454457438383),(1526,106115020071065),(1527,106114214731921),(1528,16712081639),(1529,1504258906900848657),(1530,1117027410715844795),(1533,134702859387048),(1534,13208386729564038815782),(1535,1071957328440713385),(1536,139101174407344),(1538,702640713217220636),(1539,824257699600760999),(1540,8781474436785414463660),(1542,1135033558256771143),(1544,9150670557824788332719),(1545,134156727591093),(1547,9187577558970112794791),(1549,1126033509787689111),(1550,9187577558970112794774),(1551,15503581350),(1556,1008885488952279121),(1561,9664602193),(1562,1121523862846480534),(1563,15503646895),(1567,9298285045013825806508),(1569,1558304301049856026),(1573,1630361895557619754),(1575,1013431976379162785),(1577,106115557187752),(1578,1008928926641356951),(1579,9335115474518849102011),(1580,132504104698025),(1582,137455128641771),(1583,1139544861982597307),(1584,9335137991417541386413),(1585,137454054768859),(1588,123708011675793),(1589,8966153550553756868782),(1591,106115422871725),(1592,1089950282312196177),(1594,9150566931049000927325),(1595,7121294495598079500455),(1597,106115489980585),(1598,16779141295),(1599,1126019766228050076),(1602,1841985993033531402),(1603,131951059804241),(1605,7121285486199533084817),(1606,1139544861982556347),(1607,76473708765686720051503284),(1608,103367622207080622914215958),(1609,1071954029838704806),(1612,626473226745220408669849903276),(1613,1126031864211808428),(1614,1121520016837755031),(1615,136904298930327),(1616,1135041808822624435),(1618,1126030764498362541),(1619,1040434330542112918),(1621,1071983717189583020),(1625,9298280542513910939817),(1628,123708011577497),(1629,138005421367527),(1631,133606636609758),(1633,1139543212782157992),(1634,130853696299047),(1635,28455182449),(1636,139101174472872),(1637,117659959230487),(1638,70730203930466475263279151),(1639,139104933011688),(1640,599233709661055685143284088890),(1641,136905574195369),(1642,66526963794000),(1643,837755298705260571),(1644,963872585039691799),(1646,139101174407328),(1648,20334731323),(1649,409860004905345066),(1652,463901001410535446),(1653,69520097501215630387707951),(1654,481935191867523119),(1655,73148498440241567900221608),(1657,28790448187),(1658,183625354764362),(1659,1396163716999208998),(1660,1288061932712206361),(1661,139104529899701),(1662,11806492703664571342873),(1667,869298093786661009),(1668,837770148085809267),(1669,1837537373954220104),(1677,136905574195431),(1678,136905574064281),(1679,1237120),(1684,21139505174),(1687,213858702778378),(1688,68723436568605),(1689,1085473625216540847),(1692,1292591923102179357),(1695,3547162),(1696,576514084792041498),(1699,139103120883931),(1700,157783140196394),(1703,11585037196439035723823),(1706,76171514204273412018692263),(1707,13651108587333000773682),(1712,1612380482799722566),(1715,91282828442806326198140975),(1719,147885521977350),(1720,10402922518),(1724,103912439291952),(1727,16779206707),(1734,76171551129287307122049193),(1735,1121524415823511724),(1739,1932093174248505367),(1740,1004408832326475930),(1743,9224241334399477842088),(1745,1071962826468614313),(1747,4280162589091381526557),(1748,1080987064529297504),(1749,1121530462667980952),(1750,1071983717122425000),(1753,37480131907820815689252892),(1758,29058883613),(1759,8590680093),(1763,1139533313822048429),(1770,15839617247),(1772,15033958529),(1776,1085498363892015185),(1778,16376553695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c44784790a31 0x13b40bf431d8036 0x1764446887b01de 0xdee39d8157103a) (w 0x1d7c1bd813f0e5d 0x40c07e8197111e 0xc7618e82ef0036 0xf9415084bf0579)) (q (w 0xdfe14f8d0686f7 0xbbc3af837b0275 0x223c18e820719ba 0x15a209dc01b032e) (w 0xa8420e82bd099a 0x4d4456437b87ca 0xdec031878d0f0e 0x4ec26d852d0ebe))) (q (q (w 0xbbc18e82070e76 0x65c447842b042e 0xe1c23240638036 0x18c2578b35157e) (w 0xfa00dc01b032e 0x65c00d84a712ea 0x112c49083248037 0x1f2425187c0807f)) (q (w 0xc3c542403f807e 0x1dcc123870a80c7 0x4ee2978c7c826b 0x65e3bd8c430eed) (w 0x355a103c53912a5 0xa0c1ad431d8662 0x33cc3af4283958e 0x82c2b54325903a)))) (q (q (q (w 0x2ffa0fcc1f9041e 0x2c0a1c0c4a90376 0xcd413e43af841e 0x97630b825c84fb) (w 0x24c219ac0fd06f5 0x1c243a3437b8c26 0x15fc2bb87d687ab 0x1f4458587b287af)) (q (w 0x10b621687b2885f 0x1bc3c683fd0f0d 0x15dc2bc87d487fb 0x197405d83a28873) (w 0xff43af44659326 0x15c429a853906d6 0x12a42ba4479876e 0x33f403a87de8907))) (q (q (w 0x128e32e8b0a891f 0x153a257c3111a81 0x88225dc2550d4e 0x2c2a08dc23d0236) (w 0x210211ec4810642 0xafa190c5cd10ae 0xf5c3ee44bf928e 0x130e170898e87af)) (q (w 0x3b2266c85113d9 0x216412c44df90de 0x1f3c2bf87ca89d7 0x1ec42bf87ac89db) (w 0x113e227878889ef 0x55c0d685810f6d 0x1f0a27cc24f0e76 0x146e3e385198afe))))) (q (q (q (q (w 0x14762bf83130dfd 0x952156c8bd0559 0x9bc12a454d8176 0xaec2e6877310ae) (w 0xdac209806f134a 0x1c942af83f106c2 0x2ec0eb83eb07d2 0xfc44a7454f8f0e)) (q (w 0xf9e4f883e70aa3 0xff41b3836d0999 0x1e341708789117e 0x6fc60843fd8f0e) (w 0x1444ca873b055a 0x196c1fe85810cd6 0x15cc23a878d1616 0xf943c989ef0f12))) (q (q (w 0xf9c2ad855f0a0a 0x13c427480bb0a9e 0xedc1278787163e 0x221439042ad88f2) (w 0x34e412d43fd8ed2 0xf5a12dc7370fa2 0x28f439743d78872 0x1a92266c3a105c2)) (q (w 0x27ca2a7c7cb1032 0x128c07745958622 0x16761f885748947 0xe761ce8da90f7d) (w 0x169e3aa8b630dd1 0x1fea2d5c39906cd 0x160c2d9c9cb158a 0x25bc3a48773124a)))) (q (q (q (w 0x13a427984f103ae 0x104c15d45bb8f26 0xfa44e083988b93 0x1bba2e4c3610b92) (w 0x160417085950752 0x1654451878c8b2b 0x15cc1f8878907d2 0x14143c985bb0b92)) (q (w 0xf9c274855b0abe 0x11e415687870ebe 0x26fc4e742ad876e 0x1dc44d43e78afa) (w 0x4041c88aa888f3 0x16ee5a685248b2b 0xd6a2e4c9d30d05 0x7ca2e5c6810ca6))) (q (q (w 0xae410581130512 0x105c0ba84d483e7 0x15bc0e282bf0572 0x178c06d84ee8bc7) (w 0x10722f3c52508be 0x229220ec571146a 0x15bc0df8d3317ae 0x180e67587448bef)) (q (w 0x69c2e8886914dd 0x1cec0f981910c06 0x105c07e8ccb0bee 0x13bc292845f083a) (w 0x14dc1c8838b0bce 0x346c27485390a6a 0x1e542be877283e7 0xbe08f802e883b)))))) (q (q (q (q (q (w 0x7ce5b081f30839 0x7ce0f985230d11 0x1e408f887d06b5 0x1c2c1bb878a89df) (w 0xe2c0f9836d0f0a 0x141c27e41f38722 0x129429a84e908ea 0x230c27444fd9516)) (q (w 0x13540ba82b88afb 0x103c15f45e7838a 0x44c2f38575038a 0x179e54584e90a0e) (w 0xc0405d82c91405 0x1e1c3af878b0f0a 0x14e465d83610832 0x7cc2f385710a6e))) (q (q (w 0x1c9403b80ea8bcf 0x3f418087850e16 0x1e341b087870202 0x15bc1d5841b0832) (w 0x7cc27e85e70ae6 0x7cc5b0841c83e7 0x21c41ae41f38f22 0x179e164835c89fb)) (q (w 0x17de39682770ecd 0x18265b080fd07d5 0x44c30485a907d5 0x2d8420e8a971516) (w 0x15d2304c79103e6 0x1e44304853707de 0x44c5a480c08a6f 0x2a5c54583e1076a)))) (q (q (q (w 0x182e07e85a88c13 0xfaa306c3fd0ec5 0x15bc304857d0c16 0x107454585370ae6) (w 0xfae3c881f316c2 0x13a4283895b0225 0x1e445b0841d108e 0x141e0f983eb0826)) (q (w 0x196415d8c1310c1 0x148c15f82bb038a 0x14d429c88471336 0x2d8420e85070ade) (w 0xfac20884130f22 0x131c2dd43eb83e6 0x136c20982bf0576 0x1fac487441187d6))) (q (q (w 0x1e2c16484230866 0xd843c2878d0e16 0x129420885290892 0xfbc0248595094e) (w 0x33ba208c3eb09b6 0x104463142dd85ba 0x3c2208c3ef0aea 0xb242774507916e)) (q (w 0x1c2c3c5874909df 0x141c54245378f0a 0x47c2e486188a0f 0x1d2403c842303be) (w 0x1c2c3af878d0f16 0x15f61f783610f0a 0x108c16485cb0c31 0x1e343c5874900f2))))) (q (q (q (q (w 0xb2446745bb8e16 0xe2c2dd87848b93 0x14fc5f8857d06da 0x104429d80490b2a) (w 0x15f639d83eb09b6 0x23943b3890d0f81 0x151c5d945bb8bee 0x17a442b893504a6)) (q (w 0x1c1a2a3c1571052 0x151a2e5c76106ee 0xddc38a45478846 0x16ec2e585470f3a) (w 0xaec0c880fd011a 0x255416e81d70572 0x206c29f836d1976 0x104429d80490b2a))) (q (q (w 0x15f439d83eb09b6 0x255410782d085bb 0xb722a3c5ad0a4e 0x14fc2be85470716) (w 0xfac26d84111036 0xae4543852685bb 0x6fc1f584db0092 0x128426a454785ba)) (q (w 0x15bc2f182bf082e 0x151c0df80490a76 0x4c216ec2dd0822 0x6240248bdd1582) (w 0x151e26484748943 0x2dcc0988b711225 0x2b0402482bf01fa 0x2c245b944a18942)))) (q (q (q (w 0xb842fe879c8afb 0x1e5c104874c8b2b 0x273c3ce42098f52 0x96c26683310e4e) (w 0x13361f8836084b7 0x335a2d6c2dd0f0d 0x1cb22ddc0ed1326 0xcc460682c9147a)) (q (w 0x173c458865106ba 0xcc45f885bb0b9a 0x172e07e83eb0092 0x75c33285a50cd1) (w 0x1c0c38e822b147a 0x1bc6658cd900ee 0xd3c2d683310b96 0x1241f5810101fa))) (q (q (w 0x133626687848b4b 0xe2c3c245ad8b4a 0x19322d2c5a50b5a 0x8222d6cb491036) (w 0x173c458867d04b6 0x14da104c0f10b9a 0xae40c8873b06da 0x16942a885ad17e2)) (q (w 0x96e1f584db0202 0x15d41db853d0411 0x19da104c73b0832 0x133c10485378ae2) (w 0x96c2948449098e 0xb7402480fd17e2 0x154408085ad1996 0x169415c83eb09b6))))))) (q (q (q (q (q (q (w 0x1d2c674879a8413 0x194456388f684b7 0x96c07888df0b9e 0x83c68d852706da) (w 0xae40c882090226 0x4042d68ccb05ba 0x16945a4873b0aa2 0x2e641f584db1036)) (q (w 0x2d241f584db1036 0x12a425042098b4a 0x15442d68209037e 0x4041f584db0b4a) (w 0x1f1463885068413 0x1e5212dc7a10fa6 0x142c54142dd8af2 0x131e2bc878e8943))) (q (q (w 0x18d2283c53316e9 0x149a1bec37d0706 0x1fcc11643839796 0x1aa408a88110b4b) (w 0x2cb22d6cb650be2 0x1002131c0ad04c6 0x16622e5c3030776 0x100417d8d0b0042)) (q (w 0x16666a480f08803 0x2c8a2f1c67b01e1 0x15400f8009026e 0x3c4077818102fe) (w 0x26102881110f6 0x15d2102c4a71321 0x14cc36245f18a7e 0xacc00482b08bef)))) (q (q (q (w 0xe3c1b440098c4e 0x67c0bf42b18006 0x2f605e87788567 0x3ca2fec33112f5) (w 0x2c3c111460989fa 0x1352305c5731096 0x15cc2b884d30a8e 0x77c05688748a8f)) (q (w 0x2ec057826a8c1f 0x184e19883a684d7 0x18663b985870f1d 0xf942b885691986) (w 0x10f447e461b9bb2 0x1e3419882e10d5e 0x117c0f987850f0e 0x1e4c1f783f10ae6))) (q (q (w 0x15a423f85830926 0x1e3c2b8856709e6 0xf943b985870c36 0xdec59f41f39bb2) (w 0x1e4c669811286f7 0x186e3b985830c32 0x14a230ec3ef0f0d 0x15cc22f84d10816)) (q (w 0x157415281130c93 0xa9430c861b0f26 0x37643b9858303e6 0x159c285879283e7) (w 0x15c41f281f30546 0x7ce3b985831bb2 0x95c1d3815b132d 0xb0c1e388571162))))) (q (q (q (q (w 0x1b0425185cd0596 0xa8e17080af01de 0xe9a30dc5830f25 0xcc417080ef0cba) (w 0x1e1430e878d0c9b 0x186c1f583f10926 0x44a32ccdd90ee6 0x44a32dc5711256)) (q (w 0x196c202866995a2 0x1d7c151878c8cb7 0x5bc2a387850f0e 0xfc4324865b052a) (w 0x37643b9861b07de 0x2bc30e42a384d2 0x1c946ec82a30cb2 0x28843c642a383e6))) (q (q (w 0x1e143c38dd50f16 0x101c4ff84d10892 0xfc42b98569076e 0x1932268c57107de) (w 0x124c392878d015e 0x134630d83eb09a2 0x1e1a2a3c3f10f09 0xfbc151854709a2)) (q (w 0x1e3c0f987731bb2 0x7ce20e87730b0e 0x3c2151c1810e75 0x33b43db44d19172) (w 0x1e4c2c187728b0f 0x186e56687108b07 0x192608f81df0d59 0x193626d83eb0b05)))) (q (q (q (w 0x1966376883b0dfd 0x1e2a1eacae907a9 0x1e145f887870d66 0xe2c3c8836d0f1a) (w 0x257432dcdd90b06 0xbd46ec841d03e6 0x14c432d466f883a 0x193420e866f0a5e)) (q (w 0xbea326c6191bb2 0x19443208359172e 0x173c2e882cb0586 0x286a32dc0f109a2) (w 0x19be19886370846 0x1e1233ac07709a1 0xf7c631467786c2 0x106418082fa8cf7))) (q (q (w 0x198c1d083b70d03 0x108c23686910c86 0x14bc62e468985c2 0x197c1d146918f1a) (w 0x9940eb80a709c6 0x2ac6ec469584c2 0x19d616486748157 0x2aa350c4991511)) (q (w 0x2a2a055c41d03e6 0x1a962c186190c9a 0x165617d85950f0d 0x1a9e1f288850e49) (w 0xa5425180bb07f9 0x376435385690d42 0x119c30c841d0932 0x19dc337878a87fb)))))) (q (q (q (q (q (w 0x158c1808bab09e6 0xff41db84190ad2 0x37641f5864d03e6 0x186420e84990b06) (w 0x2044412875e87fb 0x106418082fb0c8a 0xb846ec864d03e6 0xff620e83fd0a66)) (q (w 0x10741fe83b70d4d 0x107424c86911bb2 0x2fc34843fd8c32 0x1e2c1988688817f) (w 0x2fc23f8bf10cee 0x18642c18dd907d6 0x19be0f9841d0c9a 0x2ec436080bb0ebd))) (q (q (w 0x19dc3c581130592 0x1904340468997e2 0x3bc25185d1076e 0x19bc344468185c2) (w 0x7cc1fe80bf05c2 0x160c352864d083a 0x2ae05587870c32 0x1d8a05fc33106b9)) (q (w 0x123a0d3c1a70b76 0x1de43a7871111b6 0x1dc1ac41f38156 0x27d429443fd86f2) (w 0xf9407e8864883b 0x5cc15c448f8ae2 0x15c415d84090ad2 0x26643924583852a)))) (q (q (q (w 0x2d044dd46198f1a 0x19363c287910662 0x18742b380ab09e6 0xfc42b882950b06) (w 0xe9c17381608b07 0xb0c45883c50782 0x18cc4dd897d0596 0x31ec0f3416185c2)) (q (w 0xa1c0f3cc6f0ae2 0x586198816085cf 0x1a4a1e0c0fd0d69 0x14e454f43c58202) (w 0x11c6238856c8cdf 0x15a21ffc3bd07fd 0x129c26b46898a66 0x22bc306469388b6))) (q (q (w 0x1a9600183928d43 0x12042bc87f71389 0x1aa608080028d4f 0x7a2355c1310311) (w 0x88413d805780ae 0x189c30382af043a 0x281c2ec81a90346 0x884100805683d3)) (q (w 0x189c30382af043a 0x281c2ec81a90346 0x68e2258a3680af 0x6a6088850b173d) (w 0x14cc148899d1919 0x87617084708403 0x310a0cbc8d7032d 0x1d343a9827b8662))))) (q (q (q (q (w 0x124c348444b8eae 0xdbc1b9863488e3 0x3b42df80928d23 0x24e19d805900a6) (w 0x18da19dc3f11669 0xb244dc45bf9086 0x109c0ac8c4a8c6f 0x10a20acc5db0b1a)) (q (w 0xb8c5cb859705b2 0x2aa16cc33305c2 0x48421b42e392b6 0x10a624b847a8243) (w 0x125e03383410199 0x125c19f803d0121 0x2ac4dd406780ce 0x1ab608a85ec8bb7))) (q (q (w 0x1abe3d680bb0ed5 0x1ace371823f0dfd 0x23e15d808f057d 0x1aee27a80ad1a51) (w 0x15dc3e983eb0fb1 0x1d418b46bd8af2 0x20c27e8ab8862f 0xe2c68e808889fb)) (q (w 0xdb42bc824b0d87 0x8b422f878f0a1e 0x2a32125cad9028e 0x206c4f0814b1752) (w 0xd2364c52903e2 0x2a8c63780359916 0x7ac36486cb8226 0x1b2e0f586ca8d93)))) (q (q (q (w 0x239a01ac0351751 0x143c36186cf873a 0x206c03781eb006a 0xd60f886c90d96) (w 0x6e45d4824b0f29 0x7c436486cb006a 0x7c441a403583d6 0x2ac68f424b83d6)) (q (w 0x1b2605588e68d87 0x1a9201ac06f006a 0x176a352c35f193a 0xcc446384e3120e) (w 0xfc43c380890f0a 0x1e3a271c79107de 0x2ac2c286cb8092 0x3284271878911ce))) (q (q (w 0x75c352852709e6 0x15cc0c781f100de 0x2220c7c035044a 0x1e52271c8c7129e) (w 0x1442bd85850d96 0x1cec36184e30f12 0x31bc44a418f831e 0x7ac0c781870d86)) (q (w 0x1c4201ac035044a 0x63e3da879906ee 0x171408280d70d11 0x1246cc8ba90916) (w 0x52c20e44e3852a 0x1eb2344c28d1752 0x1ce4046454f8a9e 0x224c3da408d8f7e)))))))) (q (q (q (q (q (q (q (w 0x2fe16480be8d4b 0x1b0e31b88d306b1 0x1e0a365c58500a1 0x3552368c7d7033a) (w 0xfc405e46ed994e 0x8b2384c0ab0eea 0x7c40898cb30dda 0x323a376c03503d6)) (q (w 0x2a8c0b98c8b09c6 0xa2408681eb03e2 0x652271cc6f0006 0x6565a48d99073a) (w 0x65239cc8bb1271 0x19cc485419589c6 0x322c01a81050a1a 0xc15d82b911de))) (q (q (w 0x15c4146811318f6 0x138e0ca81eb03e2 0x79c39d46738e72 0x368c08941e78ce6) (w 0x1ce60f586738ae6 0xfcc408890f0f31 0x144388864f0bb2 0xa2c39c80030e76)) (q (w 0x6540f881e704d2 0x138c37684e31176 0xb9c6034195832a 0xb9e2b88d9e83cf) (w 0xb9c0a38c550a51 0x22640f380030456 0xb9e0ca82290ae2 0x1e3c3c486cb0e75)))) (q (q (q (w 0x1e4c2c0805089c7 0xb9c327c7890e76 0x8a42b8889903ce 0x321c66a4195832a) (w 0xedc60088a5037a 0xab20f3c5710ad2 0xc6a173c5730fea 0x19ca0f3cc7b03ce)) (q (w 0x79e0f3829f0536 0xa6c08984e9070d 0xc6e2b8829f0aba 0x1ce62b985711935) (w 0x6540f3831b114a 0x8aa0f3c79317aa 0x6543af431b83da 0x79c45d82da8e83))) (q (q (w 0x1d2e4f887908e8f 0x1d0639d87470e81 0x1f423a3c57312e9 0xbec475825708d6) (w 0x112418080ad086a 0x13543b887370f92 0x207c1ce857b09a6 0x5d40c481150256)) (q (w 0xae45ea845304d2 0x174442b867d0c82 0x15cc2b885cd0b9e 0x3362235c1b3032a) (w 0x3c43b183f3013e 0x6cc15f81d5161a 0x301204fc573125a 0x19ac200870301fe))))) (q (q (q (q (w 0x90403b80810c82 0xfcc28b856d0fee 0x3bc07888ad0166 0x6cc15f809f0e42) (w 0x2f5422984fb0af6 0x11ac0d981950572 0xfc22a409f8f12 0x15b436c85a111e6)) (q (w 0x22f40c881bd187e 0x307415c81e70f26 0x34cc107820b03da 0x15c41158b2703ae) (w 0xfe3c4809f0ae6 0x6fc059c8bd11cd 0xd7c04d8daa83cf 0x79c3678ad10a16))) (q (q (w 0x90601f806f037e 0x19ac3c9837516d5 0x15ec1e986e70406 0x1f2439683150f36) (w 0x80e3c481950ece 0x285a18ac3750c6d 0x1e4c45d83150a2e 0xa641018789032a)) (q (w 0x90460082b904d2 0xe4a101c03f00de 0xfc10185270136 0x26e12082b90426) (w 0x1ecc3d7867f1079 0x149c3c987411176 0xd7c042868708ae 0x84c04d834f07e6)))) (q (q (q (w 0x300415c82690532 0xfc3c4817b0482 0x79a04dc57312ea 0x234401f8ba500de) (w 0xafc15d88cd0426 0xfe0bd809b0466 0xfe01f809f0ce5 0x26e01f80030111)) (q (w 0x8b40a383930a51 0x44c01f80030136 0x1edc2a587648137 0x26341ce8dd500a2) (w 0x8b40eb8115028e 0xfc39d85730456 0x347a04fc269032a 0x44c1af8a8b073a))) (q (q (w 0x30fc24e409b8136 0x27c6c685730ae2 0x26c11681430572 0x26e08985730ae2) (w 0x27e0a18aa715b5 0x2b7411641e78c4a 0x44c01c803f0006 0xe2101c09b032a)) (q (w 0xfc00181950726 0x12d45a986b08483 0x1a9427081570c7e 0x1ed43dd87b70d1a) (w 0xfc39d87650f72 0x33343b54315832a 0x100436583148803 0xfcc1af822b03ae)))))) (q (q (q (q (q (w 0x13cc2ae8dd50482 0xa841018ba510b6 0x18940f382b904d2 0x44c04d80490072) (w 0x26e0ca803f0e76 0x261437a81190e55 0x1e9c1f987990566 0x185c434888d104a)) (q (w 0x1c440ab8d4f0c2a 0x329415c41e78006 0x15c42458105053a 0xfc001810d0ae6) (w 0xa7c35d87be8407 0x70c08c82b90e56 0xfcc3cc80770406 0x1d9401f80030e22))) (q (q (w 0x33cc30b4241832a 0x9043d380bb04aa 0x1ee43b281e70f6e 0x79e0ca803f0e76) (w 0x15cc2b88ca50b0d 0xfc39d87650322 0x26c13482b9032a 0x1edc005890e8483)) (q (w 0x1e9c1f982030f32 0x9a415c81c30482 0x6543b2809b0e76 0x80e01f80030e22) (w 0x1eda120c73d11bd 0x173442b88ed1baa 0x5d405689a50f7e 0x46415c872b053e)))) (q (q (q (w 0x1d9439d82410386 0x45401f87b9032a 0x75c115806f0452 0x46604d820303ce) (w 0x1cac4aa81d71a61 0xae43df829d1756 0x1d9408c81c50c42 0x26c086803f032a)) (q (w 0x15ec31087948233 0xfc39d811900a2 0x33843d641e78136 0x2b6c1f181150302) (w 0x70c5ca8569020a 0xa7c15c819102e6 0x15c40f3839d0ed6 0x14417186cb0006))) (q (q (w 0x65401f873b0232 0xfc327409b8136 0x6b4671409b8136 0x1442c0876f0f62) (w 0x161c3d341198e76 0x1240c881190eca 0x139208cc73b1802 0x15ec12887710016)) (q (w 0x65439d80510b02 0x2c41241e7807e 0x79c3b287a70f6e 0x12cc01f81950e76) (w 0x26c01f81950232 0x64446f41198066 0x8ac15c811500de 0x1cec10782130452))))) (q (q (q (q (w 0x7ba0f3c09b007e 0x1cec15f82bb0322 0x1eda0f7c03f0136 0x1e64487800b0066) (w 0x1cec02887650e22 0xc08c83f3032a 0x15ec0c7400b807e 0x346c293808d06da)) (q (w 0x4641f981e71176 0x236005803f0006 0x6b427c85810ec9 0xebc4118598831f) (w 0x73c08283e3031e 0x300402480330322 0x65439d8571011a 0xfc001809b0232))) (q (q (w 0xfa2005c00b03de 0x159c1d48dab07e6 0xe7414d850b122a 0xfc0018571117a) (w 0x1cc2019c00b0136 0x14a2046c7d70a9e 0x6f415f409b8722 0x23a0f3c1030233)) (q (w 0x8aa047c2bb051a 0x1daa04bc22d012e 0x1ee20f7c731134a 0x5bc06d42038482) (w 0x26d415d82bf01be 0x14145a840db8452 0x243c39342418a5a 0xa8415d42b38e06)))) (q (q (q (w 0x2821f1c0fd062b 0xdfe08189b506fe 0xfa615f81430915 0x10063c7857f0f25) (w 0x70e14f81c30571 0x7b413c89e90451 0x9e62bb879283db 0xaca22ac8cd0575)) (q (w 0x17bc446846b83aa 0x1af43ed449d8302 0x3c42358cd8896b 0x134e45d801a88d7) (w 0xd32270c049089d 0x211409c44e5815a 0x1e7227ccc59021e 0x204445644fb99da))) (q (q (w 0x2ec33283a28a9f 0x13ee27d83310a9e 0x1c1c3b083b31599 0x18ba1d9c73b09f6) (w 0x28ac4e440298052 0x3ec48844fb942e 0x92a2a7c2990d6a 0xae442f8c6b0132)) (q (w 0x142c64f8a8c8133 0x305c095811303da 0x25c01a8229024a 0xd4116409798de) (w 0x10ec36f424b8452 0x25243d245879aaa 0x185e3ee871d0f66 0x127c283c1110a0d))))))) (q (q (q (q (q (q (w 0xce01980aa8c7f 0x2daa104c2090155 0x129c228464f8af6 0x104620880aa88a3) (w 0x2f21ffc57b07fd 0x138405540bd8066 0x19fe2c28b7c8ce7 0x11a206dc08f01b5)) (q (w 0x21ac0554469871e 0x126e31f849a8d0f 0x92231fc5790c8d 0x16142f1424980ee) (w 0xb6617b82d88bc7 0x1812323cb990155 0x15e411e46058b0a 0x48e05d8122847b))) (q (q (w 0x179a27ec2c909f9 0x3f420d45e78106 0x134c339801a8d1b 0xfc17744d38016) (w 0x134c45e46738036 0x5b43d244d38ce6 0x1e520b6c5770e3a 0x6c1ef86738aee)) (q (w 0x1ad63c984d307de 0x1e4a0b6c10102d9 0xfbc00d86bd8ce6 0x14743c746cb89a6) (w 0x1bfc2bf86fa8a3b 0x1ad46a386ca8d9f 0x302235ac4d307de 0x6fc2548b171802)))) (q (q (q (w 0x10c62188c4a8d97 0x1c9a36fc0b11251 0xf161f880fd078a 0x1e5c38786750f51) (w 0x1e5c52e870e8e7b 0xf1658683c48e83 0x40435a8741103e 0x134c3a0c01b07e2)) (q (w 0xfc40b687928ea7 0x1de661b875309a6 0x16f430b85770359 0x1bc1548457096a) (w 0x82c466822b022a 0x1a4c08982b90c8e 0xfc41eb81010d6a 0x1de439d84d3081e))) (q (q (w 0x9e43a944578ea6 0x12d436d88de8fb7 0x1c743d2861700ee 0x6440e581130fb6) (w 0x134c1f881010d6a 0x1d4c3bc873b07ae 0xcc409082d88db7 0x173c30486c10cfa)) (q (w 0x243c05786750592 0x1f1c3d187b100ee 0x11240b6871b0e6a 0x1ad436d84d708ae) (w 0x15cc1eb80fd0202 0x1cec269840f07e2 0x1f3a090c7530ef2 0x1f7439a87b1139e))))) (q (q (q (q (w 0x24cc571877085b3 0x1ecc30b87d1096a 0x22c449a82d90aee 0x11ac053895685b3) (w 0x5d416c85cd01de 0x71426a847f092a 0x103c3bc873b0242 0x1ad42b8857307e2)) (q (w 0xf5c26980fd0202 0x22143e741218ea6 0x1f7439a87b118ea 0x1ad422bc67305b3) (w 0x18263a984d301fa 0x1c7439b82490f49 0xcc423246178fba 0x1e8c63a876f00ee))) (q (q (w 0x19ce30b85770e36 0x1b6e3d885770f65 0x140420b83610ce5 0x12545bd84b50d6e) (w 0x71430484a5197e 0xf5c26980fd0202 0x1ad43a986db0242 0xf1c1e1862e892b)) (q (w 0x34419780288a03 0x3416385010746 0x42c0f18597001e 0x1dc40cc81550a9a) (w 0x1c7439b87010cda 0x237c154827902be 0x215c2e385cf0db6 0x3607885cd1162)))) (q (q (q (w 0x1bc0068a630e75 0x82c466822b022a 0x40c08082b904d2 0x244c08981fd0d6a) (w 0x129424a84d301fa 0x13d2006c75307ae 0x174442b88690152 0x1cd43b78b0d0b9a)) (q (w 0x6fc39d87950aee 0xf5c35a86db0322 0x3e3a984d301fa 0x15043628483025d) (w 0x3c15c800d119a 0x3f435a89130226 0x4843a983d709a6 0x115a006c4db092a))) (q (q (w 0x134c07e800d0e46 0x1ad43a9812107ae 0x25bc13a8770801b 0x90c01e810b0196) (w 0x14c04980950122 0x1404520864b00e2 0x170418683a70582 0xf0c1b685c71162)) (q (w 0x17342e786b9078e 0x2c3417084a30d02 0x1cdc38087d1015e 0x195c16c85770e3a) (w 0x3f4080800d096a 0x4841eb84d30206 0xd3c35a87530db6 0x1c042bb86fe801b)))))) (q (q (q (q (q (w 0x940ad8022801f 0x1f443b889970047 0xc1c18682f70596 0x196c5828657134e) (w 0x28b425a84a70b9a 0x2bc586837900ee 0x1cdc3d2861702da 0x343ed87dd0e3a)) (q (w 0xf5c09086db001e 0x3f408086b50ea6 0x1d9a006c4d30206 0x173442b87c10246) (w 0x11e2014c5d110d2 0xb2417087150c7a 0xa3c3ce403d99ea 0x75c014803d0ec2))) (q (q (w 0x129c278896f0e76 0x85c59a852d0952 0x19042e68857015e 0x1db2014cb0d0ba2) (w 0xc342fb89970046 0x1ae452383c70506 0xb84251837900ee 0x1bf43e687a10e32)) (q (w 0x19442e680af0052 0x2c342e886410b9e 0x1e7451687148047 0x22c401183a705c2) (w 0x8e0578b0d0b9a 0x2cd458284a70435 0x1c9c381873306f2 0x2c1425381788053)))) (q (q (q (w 0x1c3c3d78379166a 0x8e01480230f2e 0x11cc23681630921 0x18bc33c8699084e) (w 0xa635c830700ce 0x9c1ec80530199 0x17e443186670b1a 0xcb45ad403d8c5a)) (q (w 0x4c121803d092e 0x15fc01482e505be 0x4e1bc8077012a 0x2e143b1828d0cdd) (w 0x24d42e08013014e 0xb2c2e685cf0b8e 0x2c1407882c30592 0x1ebc1bc8077145a))) (q (q (w 0x1c3c39486f30f56 0x40435a83f70f2e 0x150c269810301fa 0xa405b4013801a) (w 0xb844cc80eb078e 0x173449a88b10b8e 0xa605785cf0b82 0x79201ec28d102d)) (q (w 0x164c01e876902aa 0x196c1838997004a 0x1be43e687c1172e 0xb0c16482cb0052) (w 0x1dc1fe8b050652 0x17442bf854306f2 0x9605785cf0ca2 0x17e4389815902d5))))) (q (q (q (q (w 0xc3416482cb0666 0x1b041d383c70786 0x1b8c17089990d72 0x24d445880250e2a) (w 0x1cea012c0af0b9a 0x25bc3b086cb051e 0x402f82cf0856 0xc342fc8a410bba)) (q (w 0x1b041d383c70786 0x1e7417089990d72 0x2bc01286f10f42 0x215c2b8857307ee) (w 0x4c1e285cd1162 0x3f4081800d0046 0x626986b50202 0x2e433383dd0945))) (q (q (w 0xb0c18389970c5a 0xca4582865b148e 0x28b41bc807705c2 0x1c9c37287030e5e) (w 0xf142e886410002 0x40435a83f70046 0x150c269810301fa 0x15fc3c78013001a)) (q (w 0xde403b865a8003 0x40417a857f0e2e 0x4e006852f09a6 0x134c08182f50a39) (w 0x4c011c00d0a5e 0x964b8879e8027 0x1ebc24989690e79 0x8c01280130f5a)))) (q (q (q (w 0x134c08086b50002 0x1e1a000c57f001a 0x33343af40258d6a 0x13640a3822903ae) (w 0x15a413482b5175e 0x3f435a82ad1422 0x12a439d856f001a 0xa63c884d30002)) (q (w 0x6440df8ced0e75 0x2afc26a87cd0eda 0xfc400680290676 0x96000802509a6) (w 0x3162014c33b0f21 0x1e4427481130aba 0xa42b784c51802 0x134c00680250932))) (q (q (w 0x134c1f88c4f0002 0x962bf878f0002 0xfc40128b370f1d 0x15fc00684d30002) (w 0x78c49b876a8003 0x1c4032806103ae 0xcdc0ec83c31302 0x190428d8a1d058a)) (q (w 0x17441f8888f1162 0x1ae4501879f0b9a 0x1c5c398801301de 0x40435a84f71032) (w 0x15fc00684d301fa 0x14bc17a80230002 0x6442a24013801a 0xa6c60083af114a))))))))) (q (q (q (q (q (q (q (q (w 0xa3447080de8047 0x8c0898c590396 0x15cc204840f045e 0x136c00684d30ae2) (w 0x9243d540238002 0x95c0ab879d0e2a 0x334423f8b8509ba 0x136c20c836d125e)) (q (w 0x13640a380de804b 0x165418080250ac2 0x174442b89350c82 0x40435a846b0b9a) (w 0x8c36284d301fa 0xe1c39d82690396 0x136c0068c59051a 0xaa2012c0130002))) (q (q (w 0x1d7c08a878d02ae 0x941b580df00de 0x316414683870e76 0x426d80130046) (w 0xa341684025801a 0x249c15c40298536 0x134c2ce82d112aa 0x3436284830052)) (q (w 0xa6006822f04ce 0x18341d988290f55 0x1cec23585d110d2 0x1bc17e8784807b) (w 0xebc20c822706da 0x454180803d076e 0x21a432081810b2a 0x11ac2e785d10ca2)))) (q (q (q (w 0x22940c8873b11d2 0xa4089829b1802 0x1ad411786c5004a 0x3426980fd0202) (w 0x8c009800109b6 0xedc1cb8418804b 0xa041144029807a 0xce40fc403d8456)) (q (w 0x40435a8029007a 0x426d84d301fa 0x1cec29980230026 0xae426584cf0322) (w 0x4e00680250272 0x340098c370d95 0xa7c27c81128027 0x3401280130536))) (q (q (w 0x15fc3c7800109b6 0x15cc23b40018f26 0xf1403b870e801b 0x1d02009c10101e2) (w 0x1dc2000c4d30002 0x1cd2011c76f0aee 0x1b6c058842d0aee 0x232c5198860804b)) (q (w 0xa600081110b52 0xa9c15f814f08a9 0xaec00080290466 0x415d403d8002) (w 0x4423803d1732 0x168c079403d8052 0x1154115806f022a 0x8cc00082bf0322))))) (q (q (q (q (w 0x9415d81130416 0x442386870046 0x28435a803d0052 0x8e0008029108e) (w 0x134c01183c10225 0x8e0148001108e 0x9600082890575 0xfa414683d70ffd)) (q (w 0x44c4da8bc50576 0x8c000804f004a 0xaec1f480de804b 0xa601280230002) (w 0xf603b843911cd 0x168438a891b0981 0xc4c0cf8cc7097a 0xf437187170e0e))) (q (q (w 0x16d43d4403d8872 0x190405d86af00a7 0x17e21c856d1392 0x1d9a030c5730889) (w 0x190402f876b0b6a 0x3ca02fc4390ada 0x2074446805f0d8e 0x8b40eb806f00c2)) (q (w 0x122c1f4814b0452 0xf44e88269057e 0x15cc2b880010f0a 0x8c21c84d307e2) (w 0xf60bd86b5004a 0x2f1426983c1019d 0x8c0a4405f8002 0x1bcc02987ac80c3)))) (q (q (q (w 0x223458680538f2e 0x1962b6881d0c82 0x1cc437285b50e59 0x15b403286410e4e) (w 0x8c21c83f100c2 0xf439d805f0d6a 0x79c269403d89a6 0xf0436a405f807a)) (q (w 0x401e89b509a6 0xafc28a8454807b 0x15b443488610002 0x42a180230872) (w 0xf4012805f0e76 0x44da8028807b 0xa7c46482bc8053 0x94000886080bf))) (q (q (w 0x18402f811280c3 0x119c2b880230002 0xf5c41083fa80bf 0xafc66e84550322) (w 0xa45cd846700be 0xf401280230002 0x10c40c1402982f6 0xe9a02fc1570246)) (q (w 0x1c8405780f306aa 0xbfc170805f0ec2 0x9a44e8405f85c2 0x2e140ab870f15aa) (w 0x1e5c3b187290bf6 0x9435a821700be 0x215c01484db07e2 0x21a44dd89351162)))))) (q (q (q (q (q (w 0x2074446856d0c82 0xefc3b4402989a6 0xa635a80250052 0x17e39a857f0e61) (w 0xa601184010051 0xa2030cb851141 0xf5c18c40298b7a 0x435a8cdd00cb)) (q (w 0x19e01e80250046 0x2f14033874300c9 0x435a80290e76 0xa601e80250046) (w 0x435a831500c9 0xa401e80250046 0x4200801a8003 0x15fc3b740018046))) (q (q (w 0x454125401b8ed6 0x2a9c0c082d10047 0x2f5415c873b0322 0x4340888001053e) (w 0x2d8412687be804b 0x10dc08a824b15b6 0x1a0c54285b5096e 0x15e42c28dbd0c8a)) (q (w 0x417181110592 0x1c0418986748053 0x1efc46381030e3a 0xf62bc85850002) (w 0x14c50883df1851 0x2a9c32182d1150a 0x9415c85c50bde 0xf40e1829f17aa)))) (q (q (q (w 0x44408682e30052 0x10ac1a785850002 0xa60818c32804b 0x1c2a029c08911dd) (w 0x27c00040658cea 0xa40324067821e 0x742014c001118e 0x2ea455f8143030a)) (q (w 0x1e22032c0010496 0xa43c440898b0a 0x19c08940298b0a 0xa404782bf19ba) (w 0x1152014c42b0002 0xaec4308213174a 0x94014803d011e 0x9606380010856))) (q (q (w 0x117432d83b10f51 0x333c060836d0826 0x2b6c089852d0bc2 0x49439d403d8002) (w 0x45408981810123 0x3c42e8886917a6 0x18940004093869e 0xf40cf8090812b)) (q (w 0x1c4c18980770126 0x14c08280950dee 0x19404a403d869e 0xf446380330f6a) (w 0xf608985850002 0x7243da8ba90129 0x1614089803d0206 0x40c07f8392807b))))) (q (q (q (q (w 0x245460b8c1e80a7 0x142c5688a7d00a6 0xd3c000803d021e 0x14e04a8066807b) (w 0xafc033ccdd0226 0xb7401e808f0127 0x9601280c70002 0x454053882d0301)) (q (w 0x27e000824b14aa 0x223404488c708d5 0x2b6c08a81810bde 0x17140c88b95013e) (w 0xa7c5ea82b90e76 0x4441a780c70386 0x1e540008025021a 0x15443c240258af2))) (q (q (w 0x27e000803b020a 0x19444c803506d1 0x1c041f8838b0a66 0x1e2400081030f0a) (w 0x1962bc8585013e 0x231c01980d50f31 0x1962c280650002 0x359a04fc5510001)) (q (w 0x2f540b9873b172a 0x2a60c880010222 0x29f42cd842b0c75 0x2a4029811303fa) (w 0x1c16a8011004e 0x16dc43480430082 0x7541898b630ba2 0x1d8438686f10a2e)))) (q (q (q (w 0x1940c882b5013e 0x446380c7004a 0x2b6a003c0890206 0x4600801196c2) (w 0x1d840cf849c804f 0x1cec294838b0de2 0x9c08a8125028e 0xae4600829f0226)) (q (w 0x31c0128065000e 0x2240818001118e 0x149a003c5790f2a 0x1e94430838b0426) (w 0x415d808f0f7e 0x23c15f82e300ce 0x31c0008025000e 0x17c2003c5790b0a))) (q (q (w 0x8ac10383ef0b0e 0x92c03780a71032 0x417680f101de 0x6440d982a2804b) (w 0x1e003878e8087 0x19639b85790e61 0x24c089839d0782 0x23c15f82e30286)) (q (w 0x2452033c0070002 0x2a6000850b182e 0x14a4014838b0e4d 0x44c09481470e5a) (w 0x3f439b80a90002 0x19c0818579000e 0x1dc04f87268053 0xae439d819111be))))))) (q (q (q (q (q (q (w 0x1cdc014829f17aa 0x446380fd0e06 0x15e40338115000e 0x746b7802c8053) (w 0x190c02082fb05d6 0x7603980710b72 0x10c39d82030bde 0x50c089815d08a6)) (q (w 0x30a438882b90322 0x2a407b82a10dea 0xa41ce872b0752 0x19c08a80070b0a) (w 0x17bc00e88de8053 0x57422980430e76 0xae40c881430226 0xe7418880a90542))) (q (q (w 0x3f438b86fb0f72 0xa439880f701f6 0x76003811500ce 0x2b6c15c85c51729) (w 0x43414f8bd50386 0xa6000824b0222 0xb6000824b0021 0xdb439586050e61)) (q (w 0x1c0168ad10a9e 0xb6000801d073a 0x40878c1f14f9 0xe7401680110083) (w 0x46000801d0496 0x134439382c90079 0x1b940498313013e 0xf8c014837f0e62)))) (q (q (q (w 0x8b4037824b000e 0xb60088001003a 0x30342da887f06b5 0x15e438087a50f92) (w 0xdb41c588f90f1e 0x36c116806f097e 0x1c016806501fa 0x76000801d0022)) (q (w 0xf0400e82e30225 0x44016806501fa 0x17b439d4007800e 0x115408a8213182e) (w 0x64415d816f0226 0x460038001057e 0x1e141b686370f15 0x50c116806f11f2))) (q (q (w 0x4425f838b057e 0x1f22008c0070002 0x1e9200ec72d0d76 0x7431b87270d76) (w 0xb664f822a803b 0x3f4003801d03ae 0x44000838b06da 0x139c1d583be803b)) (q (w 0x8ac1168d55174a 0x104c206801d00de 0x4407e8001000e 0x11840f685d4803b) (w 0x740008529151a 0x763af801101fa 0x2da401ec27709f5 0x1c398876b0fae))))) (q (q (q (q (w 0x110a021c01101fa 0x12742248065822a 0x30dc39d819f0b5a 0x44638007013e) (w 0xc4c00e801101fa 0xf200ec75f0086 0x1b943758701015a 0x3f40818007003a)) (q (w 0x40c377401d8022 0x14e444c403d8022 0x19c42878ca10226 0x92c09581290a4a) (w 0x2d9401240438002 0x17bc35f888d0d3a 0x45407e80070302 0x1cec0218449007a))) (q (q (w 0x400e824b0256 0xae2012c0110206 0x9201ecaa31732 0x92c094803d0322) (w 0x262012c001003a 0x9400e8001012e 0x51c0168528804b 0xad4144803d0dda)) (q (w 0x4400e824b004a 0x327c29440118002 0xa7c0898147003b 0x2ea40138c010572) (w 0x49459980010022 0xa7c013811310b6 0x4415c8c011752 0x2f5416840258002)))) (q (q (q (w 0x2a9c0298a7d0226 0x2f544db40278002 0x2e940a1850b0226 0x4401280270496) (w 0x10ec29440258002 0x15a42048413157e 0x50c09581030b8a 0x92c047828d0a66)) (q (w 0xb601280110002 0x1cec0c880070bd9 0xdfc0e8403d822a 0xb4029803d0052) (w 0x10408940298022 0xa401ecbd50256 0x94008802d00a6 0xa7c04a81128053))) (q (q (w 0xa415c8c011752 0x1d92008c011004a 0x1cec028872b027e 0xae400882a1000e) (w 0x2d841c340259752 0x2ea414f8113004a 0x9600082b91802 0x9401380530079)) (q (w 0x9e008800705de 0x6542ba818509c5 0x94000824b0022 0x138a012c0270a66) (w 0x83c59840278022 0x30dc0128487070e 0x41258229004e 0xdc07d87248053)))))) (q (q (q (q (q (w 0x225c15f818714d6 0x1e3c3c6830f0902 0x8543c487950ebe 0x4125802903da) (w 0x4401f8c37004a 0x12045354029804e 0x1e343af8725061e 0x31bc3c487950f1e)) (q (w 0x40f6811308a6 0x30dc0148125004a 0x2a32016c0270022 0x1bbc2408ab106da) (w 0x1e243ca878f0f1a 0x84c15c8191037a 0x2e94012802d174e 0xa40008011186e))) (q (q (w 0x1c473402d804e 0x946aa822b00de 0xa401684ad197e 0x4008803f186e) (w 0x31dc4524007804e 0x46000824b000e 0x1cec3c4827f00a1 0x1c00080490022)) (q (w 0x1c02487948023 0x15ec02840258002 0x12ba012c0250f12 0x15ec056802787a6) (w 0xa63d286f10e4e 0xb6164859f1509 0x1bdc396857b004d 0x1d82013c7c911ca)))) (q (q (q (w 0x11a4013802d0052 0xc040238045020a 0x2dcc26a8449022a 0x114c496817505e6) (w 0x120c2548049021a 0x30dc15f88a50016 0x44012873b037e 0x2e00387890002)) (q (w 0x19ac3ca864f0e49 0x1c02480f10dce 0x4115806f0f12 0x34cc109852706da) (w 0x1cec4528049054e 0x1c0008011004a 0x63408940118016 0x12a400883490532))) (q (q (w 0x1c012873b114a 0x79c01b400b8016 0xac08940118016 0xaec42382bf02de) (w 0x347a012c0070002 0x2c01280010412 0x1ab41164027800e 0x6440df873b004e)) (q (w 0x2c01280010412 0x231c1a84027800e 0x2c01280fd0412 0x1bb2012c001000e) (w 0x400380491692 0xa42a880248053 0x2a012c0010016 0x4012822b003a))))) (q (q (q (q (w 0x12a4008818a8017 0x9c003800b0be6 0x600080250452 0x1652003c5711835) (w 0x302005c81d0c86 0x461d583b501b2 0x55c25d82450f6d 0x215c44582571042)) (q (w 0x23545c280ef0b9a 0xcc2b886a30c1a 0xd3c38483f307e2 0x1c5200ec0010e76) (w 0x55c2f087cf048e 0x97412b82af06be 0xd3c38483f10066 0x11fc26e40258002))) (q (q (w 0x94134826f0ad2 0x223442b89350c3e 0x2e1445685cd0dce 0xb9c1f985710d42) (w 0x41a7870907e2 0x19fa00ec73b003a 0x140c398872b05a6 0x952012c26904de)) (q (w 0xb9c2b880251afe 0x12ec217402587e2 0x1dcc01286a311aa 0x215c458888b0cd6) (w 0x2e1445685cd0dce 0x401985710d42 0x44a012c3f307e2 0xc844124027875e)))) (q (q (q (w 0x8e44e5402984e2 0xb6336842e8057 0x111a01bc0f70191 0xfc42d5403d824e) (w 0xd9a01fc1f1010e 0x10621e84e90a46 0x21c01f85730ae2 0xef434f403f83e2)) (q (w 0x1e543c78481061e 0xd14224878d0f0e 0xfcc2748b6109e6 0xfc0018bf116e2) (w 0x202a021c57107e2 0x15c408989f118c2 0xf402182e70ae6 0xfc42b9803f0006))) (q (q (w 0x15c427883f10f12 0xfe05d8c42807b 0x202a021ca990ac5 0x72022c5730932) (w 0x219c023c3f10006 0x15a4152816f12d2 0x15cc2b88505008a 0x894020404585ce)) (q (w 0x1062b885730342 0x10428880451955 0x13a451f803d0ae6 0x260c45640418ae2) (w 0x10458f4045970a 0xaa201ec571007a 0xa43b9404180ea 0x1d7c3c387890f2a)))))))) (q (q (q (q (q (q (w 0x1460a1822c8053 0x71c08480e90039 0xfc40db817102de 0xc035800105ce) (w 0x1eb2029c3f1036e 0x19e1de87a90346 0xfc41f980010051 0x4c2014c96f0ae2)) (q (w 0x1ce0868029007a 0x1ff2047c0290655 0x232049c1f30156 0x24c18084d5061e) (w 0x97c1348b1b03e6 0x17fc4d686a31b32 0x16f41f885730a3e 0x236047802907e6))) (q (q (w 0xe72049cbc90f65 0x285a04ac0ab1692 0x25e38b875500ea 0x23405380950ba5) (w 0x1aaa046c08f07e2 0x1cc04680031926 0xf41f88573021a 0x231441940738052)) (q (w 0x15cc0c480730b86 0x239a046c3f10006 0x1c2c3a4857b00ea 0x1e24014808d0f2a) (w 0xfc43c4408d87e2 0x2fbc44e87e8811f 0x20fc643836d15ce 0xe7440e87fd12f2)))) (q (q (q (w 0x50c2b9814711ea 0x50c15c828b0d46 0x26611b85d6812b 0x28e422681e900ce) (w 0x1d343bb8605061e 0xef41e583cf0f52 0x262033c7f70d3a 0xee402b82c50472)) (q (w 0x181418785cb05f2 0x1f243d9875b0f06 0x20fc321824500ce 0x207441f8ae7103a) (w 0x17419f8a4080af 0x18c44bf83a505ae 0xb842e583bd07fe 0x15c3e587d70f5a))) (q (q (w 0x26ec40e88b1107e 0x50c47a839d012a 0x93c2b984db028e 0x2340478113022a) (w 0xf41f883f3069e 0x2c7c03980290b7a 0x238a014c5710052 0x43424c80531352)) (q (w 0xa401e82e70ae6 0x409a8792807b 0x1c2c1c2879280a7 0x302400180530f12) (w 0xf41f880330ae6 0x35e401840538656 0x42403580bd003a 0x6ec0e680850e76))))) (q (q (q (q (w 0xcc00082e700a2 0x44c0c8803d07e2 0x2d84195803d00a6 0x762b881070052) (w 0x1ee43ea8bc30e2d 0x2f42ec862700f6 0x1dda018c0010066 0x1f9c446875d1326)) (q (w 0x644028806f103a 0x15cc018873b1812 0xc608680010066 0xfc4001808502d1) (w 0x14600086c8807b 0xc4134849f0ad1 0x741f9802905ce 0x15c401e810d07e2))) (q (q (w 0x972018c02916c2 0x1a8406e8b85111a 0x5bc0238189000e 0xfcc2b98269054a) (w 0x39c012400787e2 0x1c2b4817700d6 0xc41738113003a 0x15c41f980c50052)) (q (w 0x39404e8366803b 0x7447f82e701ce 0x15a40bb8033018a 0xc408980070ae2) (w 0xfcc1f882e70052 0x1c0378050800f 0xa2003c5bd0656 0x2fd415c401d96c2)))) (q (q (q (w 0x16042d98925112e 0xfc43c987890e92 0x75c003896f003a 0x15c427484f309e2) (w 0x21c1f880258006 0x1e1b3800712de 0xfc401283f10731 0x1f52003c007003a)) (q (w 0x2c846f2401d8c0a 0x38a003c0070ae2 0x3420f4025818a 0x88c436835c801b) (w 0xc604187508053 0x3582019c30f0ef9 0xb2401840478892 0x2832028c35906ae))) (q (q (w 0xa6c4e840538cba 0x14a4267832680af 0x106420d804d0a1a 0x15ac2b485710a5a) (w 0x1360b781730222 0xe8434a89090cc9 0xedc279855305c2 0x1e341ef878707ca)) (q (w 0x102433b83310a4e 0x2e543c883df0f0e 0x176026817302de 0x133419882e312f9) (w 0x1e1c3c8878d00ba 0x2e5402683df076e 0x11ea026c16f02e6 0x1360b9804d0a5e)))))) (q (q (w 0x1762b8810110c9 0x19e05288d90a6d 0x74a035c3f904c9 0x1d7c3c68b7112e2) (w 0x2ac3b982630946 0x19a039c0af0322 0x19e052806d0422 0x28c037881f0b75)) (q (w 0x187405584050812 0x10241f7806707ca 0x1c82033c3e5080a 0x1862036c0af0176) (w 0x1cc26b407b88fa 0xf2420383b70ae6 0xe7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,123160269013145),(2,14967038042),(3,16309280983),(4,1950129011758071855),(5,8634112174271495143504),(6,75566571647586736314908832),(7,1135043455203942416),(8,1126021967331696826),(9,86446498141701731914096727),(10,981902378725490711),(13,1117024661466521658),(14,1117024657037074520),(17,136901748514855),(18,66498963705999737239085204),(19,9335178522162168692904),(20,26297162157928486757777430),(21,4722911454162376343574),(22,104581381609640745281486940),(23,3800277004654618165270),(24,1035927976699158551),(25,1080969470195408960),(26,1121499123834839191),(27,869290946961055897),(28,9335174016363987919017),(30,1004420926685913241),(31,1558304301049856059),(32,247723820847513625),(33,1139548161054572717),(34,981870484700749866),(35,1612416770911297606),(36,139104932995265),(37,12282150951),(38,9335174021313803460781),(39,106115422920864),(40,12618608874393092939858),(41,1562799104315334681),(43,1139534413736353945),(45,16376389746),(46,76472860129882140734496921),(47,1117024659453255708),(48,981886983817371675),(49,1504264404861722711),(50,15571148839),(51,76472860129882690423038088),(52,76472675473257231524511897),(53,1139548157228941466),(54,102265051111451),(57,5132046386948807747457043208994907),(61,12766272929766205784155),(68,15033442417),(72,100616656707630),(73,1135035763588563019),(75,8855256894084240769050),(77,136904768757913),(80,1139516820140916896),(85,1572993),(89,136355549806614),(95,12618090917005437362198),(105,16040910894),(110,157244794028188),(112,8302034751046783672473),(140,106114617442449),(141,11437526317883373985814),(156,1139548710609158337),(157,16980467887),(159,8590417949),(162,1080963428250927248),(176,4722929496052166516823),(179,106114953125934),(180,100617059377302),(199,74962034901242087692312619),(201,12214525975),(203,856727655831627952069055873050),(210,15503646766),(211,1288149352678916118),(212,76473782584190414391574709),(213,9150593984536695742522),(214,9150639005139001606187),(215,33851841631294956146851856),(234,19193618461),(238,136355885326525),(247,10552618576337483726870),(256,139104060137653),(258,1121528813870252208),(259,133603213631642),(260,1121528813467213953),(268,891425031574052344718489354278),(270,576520133112717354),(282,1504253408939999259),(286,37783212016547850265255962),(288,76473745663680669208248497),(293,136901748514982),(296,8633945489401927565418),(301,73148867559786017358495766),(303,846779546498138266),(309,7084400972809869197339),(310,93700975238950153789685782),(317,12765664871794137030682),(318,34759827421229969580310534),(319,16912490593),(321,103372086837060417840930838),(322,118761685704857),(327,11585037213481465954351),(340,25841342136342),(342,133605495619799),(344,9187487473233065877654),(345,1288147151642361884),(347,9150666047630171045977),(358,508965587872096273),(365,8590680123),(369,11611144321),(376,1139532766213546138),(395,576510784042360857),(397,133602945179798),(398,111829881547431942942285874),(402,12483297371),(410,76473782516628172838543517),(414,6936866361981906311838118422577222),(417,61816607172050968150277726847409487922),(418,15571149023),(422,26391433527322),(434,999917878961946776),(443,56630755123225),(445,287236849089221411937397956634),(446,1837521980254421017),(448,132503433502889),(449,1121515066753458342),(451,1089973376687399081),(452,72846008816487621385699473),(458,9150580475388960710808),(462,138554573062273),(471,1139548159443640499),(484,139103322218524),(486,139101174456480),(488,842273747176325270),(490,1116998272919207993),(491,138555110064257),(493,37480131907821365445066780),(497,139103321989277),(499,563008783400837149),(501,1121528813466951794),(502,1085473625149415596),(512,16644964481),(520,9224493565668243497089),(526,9187523507530931642556),(530,61479310120983581885907971940762877992),(532,139105000054957),(549,856727655831627946571497652250),(551,16644833409),(552,9298244509318174482601),(562,414381199000559638),(568,139104396075114),(577,137455128527023),(578,8855491099955487432747),(579,623997044361407791257596911796),(580,108203325485551235583762519),(582,108203104088588605979025455),(583,9335065933821691404445),(589,8929305125893824798902),(592,626473226929710397091963429046),(607,1121515067424448672),(609,13356005721448725102683),(611,16107184253),(623,252231818252861462),(624,1139543211909849217),(626,265738769448386589),(629,1292565532004139034),(630,1117024664687747178),(631,31133086873877081502375961),(635,1117024663614005338),(637,824229104579993626),(638,56630687973431),(639,297140974715081595626671513649),(641,1139547611231649980),(643,1139543759182545069),(652,1080990363064148070),(653,1117024664419311718),(654,1117024658647949393),(656,128655343083563),(675,15101321302),(676,19646963250823611354791942),(677,3947873480190435123238),(680,16711950551),(694,3473536),(702,8892380108697233653935),(705,626470808192528361009058258994),(708,8855274904080005603375),(709,119688415960331637368815680),(711,2941243),(712,216055242899462),(716,26391433527318),(718,137454927225047),(722,19194634406),(723,8855256889682301468698),(727,216057524879400),(728,218256548134952),(730,1504264404861640721),(734,1925343),(735,4722848424660730306640),(738,8855504605810728960144),(740,56630755123222),(741,1585337444088897613),(745,1048602),(748,3539072),(749,3408064),(751,3252579),(752,139104933011672),(753,62128917250070),(754,235859875414172),(755,1540287703248683063),(763,1139543212379848891),(764,213310893555784),(765,1288077326143430681),(766,4722884447410435317786),(767,1067475719784079514),(769,69520097636375296456654895),(770,7584096344),(771,3547447),(773,15533198964176602939414),(775,4243142982560129671197),(776,1139548159443697773),(777,12765664862997775466522),(781,67705454226584381300605015),(782,15101321306),(784,139104395731117),(785,14315218390085811142728),(788,3252597),(789,9224371956377166028880),(793,8590540870),(794,224306009833544),(796,14462706768234112671750),(799,563013732679901276),(800,3481935),(801,3514703),(803,851283145454321793),(804,2353044271366085089298874074783786),(806,8929187972372209819698),(808,3449175),(809,3514711),(812,9150449830856921317392),(814,2842911),(815,3039579),(817,3514715),(820,1139547609419317416),(822,1135026965348057115),(827,14899937366),(829,139104999973083),(830,3449191),(832,8302034751041011671066),(836,76473745582606527315271849),(837,2973999),(838,8302034753247350628509),(839,3481963),(840,1837521980254511180),(841,1085494517749383337),(843,11142297321521979711530),(845,15772114990),(849,1135030266030686301),(850,8634112177563386011744),(851,563013732679901244),(852,1004408831453962393),(853,8781686107067412504744),(857,9150269686871960772624),(862,16913465473),(864,4966629402),(865,846824135369770922095881674774),(866,137455128600798),(870,9335178535360402374876),(871,1117024658647949328),(872,9298239982621621100591),(873,16308986034),(875,576529479565672540),(876,3440768),(878,4722884453457749278807),(879,267427390608957551485506674717),(880,3210111812980367835146),(883,3383583),(924,131957301960876),(927,14020088508102268911676),(931,127008559784111),(933,138555244347506),(959,132506654793897),(1008,170977279729702),(1009,2941231),(1011,70373106745392),(1014,139100905775162),(1017,2343063),(1019,3383424),(1022,70375254491216),(1024,70375254458448),(1027,4722884455657577693222),(1029,136355549921511),(1030,1139548159443116093),(1032,3547423),(1034,1612380482799722583),(1038,3506304),(1039,2351232),(1040,9298212957725321977899),(1045,193522167455817),(1047,19193585689),(1049,136904768675993),(1052,806214706070511642),(1053,66524816007216),(1055,3514721),(1059,132504104542368),(1061,3449143),(1063,4722803382616403951638),(1065,9298140877039728304144),(1066,27808651491857247890653210),(1067,3416379),(1069,9335174031211019157671),(1074,9335178522163108225184),(1076,3481903),(1077,869297543963803808),(1083,12953321521),(1084,10588949044705714552854),(1085,3547439),(1091,9150593984536427307062),(1092,183624952004625),(1093,3416445),(1094,3514655),(1095,139103993389278),(1107,18136064257745605194104854),(1108,139104194642139),(1109,981886983817609243),(1112,3416411),(1117,138555109933185),(1118,136355549806721),(1129,8929260079443331440723),(1134,1117019166458519654),(1135,26391433494550),(1139,1048598),(1144,139102919286941),(1147,8486484158686758821927),(1151,119859250954368),(1152,869296994879168672),(1154,32340684347767820887670790),(1155,3416435),(1163,1080995317913796655),(1164,9664471121),(1175,9335178537559559864540),(1176,11585073225236054728730),(1177,13355929156955450859567),(1178,3416427),(1179,139101174456498),(1185,9150670558927857172688),(1189,995415377369866427),(1190,1121520017173307542),(1191,136904298971351),(1192,16712106089),(1195,1126006022265479322),(1198,1139548159779520731),(1199,8855486591412219510928),(1201,139104933011634),(1206,157236001456153),(1207,16308986039),(1208,16980517099),(1212,70375254491224),(1214,576519582350270546),(1216,3357685765020355543046),(1220,30790016974870),(1225,157236270161942),(1227,27506272503542194532073478),(1228,1558304301117038621),(1230,137455396675765),(1234,157234122432534),(1237,48384350765078),(1239,1657386792527921249),(1240,396364600662482970),(1245,3408000),(1247,2842752),(1248,106115422724249),(1249,139101174210713),(1253,576491542320398358),(1254,4722911466257004249113),(1256,123708011675801),(1262,157236001693722),(1264,136904701575337),(1265,1126036812349235381),(1266,15201166525826176221264),(1276,12953452605),(1280,137451504287771),(1282,1585320401054597185),(1286,1288079527045734425),(1287,9298280541963685781712),(1288,1139540462862344379),(1291,8590147606),(1297,70373106745400),(1299,70374582861849),(1302,66526292623385),(1305,1085473625619144864),(1316,1139548160987144370),(1318,183624683593798),(1320,16309379303),(1322,139101174456474),(1323,136905506644149),(1325,1540287703315832914),(1335,91282533493058972573630511),(1341,1504251209648308247),(1343,1139539913106481325),(1344,1139547609687875765),(1345,9224462011331243327668),(1346,183625354764368),(1349,136905372663977),(1353,1126033510123397301),(1355,136905506881717),(1358,157233853972505),(1364,9298280542512233324704),(1371,2343067),(1372,19193847863),(1374,103916332564659),(1375,139104194642107),(1376,136905372844263),(1379,12618090910408166268950),(1381,517963990832963606),(1382,517963990832963609),(1385,30790016974873),(1392,133606435250398),(1393,133603280773303),(1395,193521630584924),(1399,224854087524358),(1400,1441220608355999797),(1403,1094507216106143931),(1405,137451504312474),(1410,48384350666777),(1413,1558304301117038618),(1414,19193880605),(1415,15973802023),(1417,1950159254032089135),(1423,137455262449846),(1427,127005875363990),(1428,130857387344046),(1429,8634085135073625366571),(1434,139104530317534),(1439,111829918476942290041921591),(1441,9150620988537844391975),(1442,11437499272096421175334),(1444,132504104689837),(1445,16779190507),(1450,8486511180284925698087),(1451,136903627563161),(1455,139100838912178),(1456,16980582643),(1464,15772115119),(1465,132502963740838),(1467,1139548160652042413),(1474,119857236893723),(1475,183625623232592),(1477,129208187412646),(1482,1139547611231781052),(1483,3357699280217485934598),(1491,76171514204273412018700455),(1492,139101174456496),(1493,1121528813870096557),(1499,9150422813659485626426),(1500,9150404799260976144438),(1506,106114617516192),(1507,1117015867252736089),(1510,14899396694),(1512,122060488786013),(1521,137454457438383),(1526,106115020071065),(1528,16712081639),(1529,1504258906900848657),(1533,134702859387048),(1534,13208386729564038815782),(1540,8781474436785414463660),(1562,1121523862846480534),(1563,15503646895),(1567,9298285045013825806508),(1573,1630361895557619754),(1577,106115557187752),(1579,9335115474518849102011),(1580,132504104698025),(1583,1139544861982597307),(1584,9335137991417541386413),(1588,123708011675793),(1597,106115489980585),(1599,1126019766228050076),(1602,1841985993033531402),(1608,103367622207080622914215958),(1612,626473226745220408669849903276),(1619,1040434330542112918),(1628,123708011577497),(1634,130853696299047),(1636,139101174472872),(1637,117659959230487),(1646,139101174407328),(1652,463901001410535446),(1659,1396163716999208998),(1660,1288061932712206361),(1661,139104529899701),(1668,837770148085809267),(1677,136905574195431),(1678,136905574064281),(1687,213858702778378),(1695,3547162),(1699,139103120883931),(1720,10402922518),(1727,16779206707),(1735,1121524415823511724),(1739,1932093174248505367),(1747,4280162589091381526557),(1749,1121530462667980952),(1750,1071983717122425000),(1753,37480131907820815689252892),(1759,8590680093),(1763,1139533313822048429),(1776,1085498363892015185),(1778,16376553695)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f43c884fb163d 0xfc43c283b70ae2 0x2ac1e4826f0176 0x2363b9875f0c3a) (w 0x15c400b80c300d5 0x19c04683e507de 0x1e3c32085b4802f 0x10f403985d10f16)) (q (w 0x64377814d01de 0x2bc1f885730f0a 0x19c30e80170792 0x665c288aa802f) (w 0x27742e688b100f5 0x1e1c3928749015e 0xedc1f785730ae2 0x5c000878507ca))) (q (q (w 0xa7c15d401787e2 0x199440880ec80cf 0x332c1db806b8746 0x1ce1f880170002) (w 0xb2c1d282c3172d 0xde42e689b11162 0xcc43ab871913ba 0x43c283b700e6)) (q (w 0x1dba039c3f1002e 0x102466e407b88ca 0xaec2af84e8811b 0x1ea047c5710812) (w 0x1b403987d90662 0xedc25f82bb1296 0x1e1c0008ccb0f0a 0xf942048405002e)))) (q (q (q (w 0x44c04783f107de 0x19e2048067011a 0xcc403580af0e49 0xedc1f887850f22) (w 0x1dc385406b87ca 0x1e1c00b806b0a8e 0x75c4e5406b87de 0x2d843a4807707aa)) (q (w 0x2ac385896f0da6 0x1c0c4cc871480db 0x207403b86630e1e 0x641f88785142e) (w 0x19c05583b707de 0x1aa039c3e5002e 0x1b43c2407b9bca 0x19c00b83f100e6))) (q (q (w 0x156c006401780d6 0x1014204857100f6 0x1e12006c407002e 0x23fa00bc3f1144e) (w 0x65a033c3ef0156 0x2c7a035c0ab137e 0x43408781bb1812 0x1e340ab821c80db)) (q (w 0x1b439d87870ebe 0x2a1428e809680db 0x146c40e40738b6a 0x1bac18b86f280f7) (w 0x1cc2d386cf0dc6 0x2c7a039c07b0592 0x15c4033807b8002 0x23e16485a6811b))))) (q (q (q (q (w 0x24c204ac1cb0d25 0x25e2e6885713f2 0x25c3a68c910eb1 0x2662e786510002) (w 0xa0c67b845b00c9 0x1d5c3ec8379047e 0x212c32880990f5e 0x27600089a50b9e)) (q (w 0x274399809901e5 0x27e04b81a6813b 0x1e1404e87050e32 0x332c1f7808d0032) (w 0x12465c83f10002 0x2edc566409d80ce 0x27438387630eda 0x2341f887850092))) (q (q (w 0x2760338cb907de 0xdb416489e10ecd 0x194400d8ac706ba 0x283419885cf002e) (w 0x1c1c3b1876d0e42 0x1e1404683ef0032 0x32e41f880011996 0x1d4200bc09d00ce)) (q (w 0x69c4f08097011e 0x1e1415f8103081a 0x32e466583ef0032 0x2732047c3f10002) (w 0x17c39a871f03be 0x1e1404780990bf6 0x32e466583ef0032 0x96a047c3f10002)))) (q (q (q (w 0xafc081840d13c2 0x1f4c50b857f0fb2 0xfc40008cb91996 0x23c04f87048133) (w 0x332c04e80170132 0x6403380011972 0x5e1f8808d07de 0x1ce0398b8b09d9)) (q (w 0x23e56389310e99 0x9a4047844304b5 0x1cc294841d06da 0x22343c283ef02ae) (w 0x173c32885cd10ae 0x332c07985d10c82 0x180a039c3f10002 0x239c2cc8073088a))) (q (q (w 0x6400085731996 0x2782039c3f107de 0x13f400d87670722 0x1d141988083142e) (w 0x29ba047c7630eda 0x1744434834508fa 0x23c2b9857101e6 0x6440a1814b00e6)) (q (w 0x7240e581b90e76 0x400c808d002e 0xfbc1f8878500ce 0x41f887850326) (w 0x197c01f401780ce 0x44a039c331063a 0x19c006805700ba 0x1cc3c34057802e)))))) (q (q (q (q (q (w 0x77c1f8878507de 0x2a7432e803e80bb 0xfe38988d30f52 0x1743d782e10d81) (w 0x2341f780190592 0xfa02ec3f10f0a 0x1e142b9805d088e 0x15c1f883ef0032)) (q (w 0xb243e0403f811a 0x173c328860b06ba 0x1eac54e81df0662 0x6401f87150f9a) (w 0x4665878507de 0x23402b83f100ce 0x1c7c029844a807f 0x1e1401f87050e9a))) (q (q (w 0x64033800107e2 0xfe02b808d07de 0x215c498880d167d 0x16f401f4053920e) (w 0x1804111403f8ebe 0x282029c1df00a6 0xb3437e810310ca 0x1f343ec80490fa6)) (q (w 0x1ccc26f85bd047e 0x15c400680530e32 0x1e1404683ef0032 0x19c0008ccb002e) (w 0xfc08a805707e2 0x21e44d240178ebe 0xfbc00b87290f5e 0x402b8ccb011a)))) (q (q (q (w 0xfc08a83f100ce 0x197422540178ebe 0x5c38f85bd134a 0x23402b8ccb0ebe) (w 0xfbc03380010032 0x1e1a00bc3f10f0a 0x1d2201fc3ef0176 0xfc4b640538002)) (q (w 0x223438583f10f0a 0x5c1f180ab103a 0x5c4e1803f8ebe 0x5dc06280e480af) (w 0xfc07c83ef00bb 0x15c40068569002e 0x1ce249873880cf 0x1cc23f806d093d))) (q (q (w 0x159c28680670226 0x341f785730ad2 0x19e02b80ab0ae2 0x1d7c27880bb1071) (w 0x2ac2b883ef0f0e 0x1b6033826900ae 0x1e4405d827b0f19 0x22c43c385bd0fda)) (q (w 0x5c03380570bb6 0xfc43c2806d07de 0x1b624f892e80cf 0x1bc041822b0895) (w 0xfbc062806880e7 0x5c01f80f9001a 0x14a44f2878e80d3 0x2ac0898a8b0fee))))) (q (q (q (q (w 0x15a423f830100ae 0xfc07c83910842 0x19c2b8800d002e 0x15c42b4805d00d2) (w 0xfc07c800d07de 0xdec3a44057802e 0x149c01c80bb09e6 0x178408987910ebe)) (q (w 0x1e1c02b8269054a 0xfc03480670722 0xfbc1f88785002e 0x1d2419885e6802f) (w 0x194c3c287910f16 0x2ac0a3881d0496 0xfc44f086890a52 0x44c1f78787002e))) (q (q (w 0x3400b8a810bc2 0x332c32986c28073 0x51c125881d0f0a 0x1b0c3c2403f88ba) (w 0x1c6436e871280af 0x15c3c280770e1e 0xe445b0881d0ca6 0x5c34480ab06da)) (q (w 0x15cc21e83f107de 0xdb41c88b61007e 0xfbc00b86890156 0x2a04089803907e2) (w 0x285a01cc017001a 0x16f4036403f80e6 0x15e2b8800d0072 0x1762b88261002d)))) (q (q (q (w 0x159c02e83af0a19 0x17601c8571001a 0x1bc0cd83890dc9 0x223407887e7161a) (w 0x1cec0058301103a 0xfbc1f883810efe 0x19e13481f70156 0xfa034c26b00d5)) (q (w 0x15c403480671402 0xfbc2ed88b10156 0x44c3c383f10f0a 0x174148828d052e) (w 0x15c1f780170a86 0xaa01fc05712e2 0x13c43a481d70106 0x1e143b9879312de))) (q (q (w 0x15c41f8802b8156 0x5c146803f0072 0x2c3455c871e80af 0x19e63d811280bb) (w 0x15c402b85670a12 0x2072034c00d007e 0x22345a1811f0a32 0xaec21f801311be)) (q (w 0x6440a581cb0286 0x1e1404183ef0ae6 0x1cec15c83f10002 0x1424089803900d2) (w 0xfc2b880570ace 0xac0008749001a 0x15c41f88039007e 0x7c42c14013802e))))))) (q (q (q (q (q (q (w 0x5c0098dc703ae 0x140c0154039801a 0x31fc24780390936 0x29fc63083ef07e2) (w 0x3400b82950ad2 0x1e1a006c0130ae2 0x405581d70c9a 0xd402184f3129a)) (q (w 0x14cc006829504c2 0x1434299800d0756 0x4e29980430222 0xf9414a853318fd) (w 0x1ea2009c01307be 0x1ec43d587970912 0xa545718012802f 0x1f2c0b0879e8027))) (q (q (w 0x1b440ce87d30f5a 0x743de402b8156 0xd60b483d0803b 0xe60a081370869) (w 0x18fa01fc2871525 0x66c004405789e6 0x1eec30d879880d3 0x2b34389406d8f4e)) (q (w 0x1ce3d4879b0f8a 0x942034c0690bb1 0x23605585810af6 0x382047c19f0b31) (w 0xc2431a40998722 0xdf44bc88010772 0x27640e883f0b96 0x2d450b8059074d)))) (q (q (q (w 0x2a0a02cc81d0cc6 0x51c0c4409f8a7a 0x1f603e80f28143 0x2f12051c3b712f1) (w 0x132c2be40a581ee 0x2de00087728153 0x24ca05ec4230985 0x9a4347856508fe)) (q (w 0xb8458588550cc2 0xeec2fc40c182ae 0x12438b40c58772 0x31e2c085850e36) (w 0x44a064c57b0e3a 0x2ea40dc81b3007e 0x14cc64c40cb8a66 0x44c4ce81bf051a))) (q (q (w 0x25e2066c5330372 0x33e3c987890b02 0x141c14680cd0571 0x1d3a065c0010196) (w 0x1c42066c7550b0a 0x428340d18192 0x3419a80c281ab 0xae206cc53312ae)) (q (w 0x4341468a110b8a 0xf7c21480d881b7 0x14cc1e6810301b6 0x207a06ccb490196) (w 0x2e5405380ef117a 0x2ea4310817312ae 0x36406a828d0a66 0x14cc00084a081ab))))) (q (q (q (q (w 0x2a0a06ccb61051a 0xa3400080df96c2 0x40c6d540e18a66 0x43c5d482bb0b8a) (w 0x36462f80cb01c2 0x1e9a06cc049051a 0x2ea2070c7ad0b0a 0xa34000809f028a)) (q (w 0x1c141bb8750813f 0x406c87851772 0x173c425826c81c7 0x1e2c072c11f01e2) (w 0x1cec146853301c6 0x38e0008ccb0196 0x1d3a073c5810805 0x2e5c3a680e70cf6))) (q (q (w 0x39e16582c305ee 0xc4c00686c50ea9 0x39c44482fb0e9e 0x174437386410cd6) (w 0x332c0788b05145a 0x1e145dc80e30a66 0x438280d90eb2 0xae2073c0010dd2)) (q (w 0x178c3aa80e9839e 0xf34081874f1996 0x43c28bb901ce 0x2952073c0d9051a) (w 0x332c06c88bd1ae2 0xa3407481030002 0x3ae56687b081d3 0x3aa07bcacb0e1d)))) (q (q (q (w 0x1b407b88e70b02 0x3a43c2810511e2 0x33ec3c880d9178e 0x1b462c811280db) (w 0x2002036c0d5051a 0x25606380950602 0x14cc13080a3004d 0x1e438880c7012a)) (q (w 0xa343c28bc700da 0x39c07180d901aa 0x38c00686c480db 0x13b2036c53300da) (w 0x29c2e984f70d02 0x284462b839504ca 0x3541468533093e 0x256006806d01b2))) (q (q (w 0x38c04a8ae1013d 0x32c006806d01d2 0x1b466580b2812b 0xaec04a800101b2) (w 0x1aa455f406d851a 0x1b4065828d0576 0x13141008112812b 0xedc427409f8396)) (q (w 0xeac0418585063e 0x1e3c3c486ef0186 0x29c04a809f0e92 0x44e085330f0a) (w 0x1aa407f81011752 0x32c14680d50576 0x2caa036ca5500da 0x63c02484850b0a)))))) (q (q (q (q (q (w 0x4f40c040958e76 0x173c425811719ee 0x232051c5d110d2 0x15ec410408d8b0a) (w 0x5ec05580950eca 0x148204ac78d02ae 0x1af2059c0ab079a 0x1e52061c0b30716)) (q (w 0x13c05540c7898e 0x2fc4277878a809f 0xe4406387490e16 0x4061878506da) (w 0x2ac15f81910166 0x30c1f683d68187 0x2ac02782bf05c6 0x2aa4055404f8166))) (q (q (w 0x2cc35e83eb09b6 0x15e437d404f809e 0x76c48240c38e02 0x87c08b811d03c2) (w 0x13c06340cb8442 0x1e340ab875f0166 0x28cc423886a809f 0x90454140b38156)) (q (w 0x14cc14681a9057a 0x254059839d117a 0x13e0558001009e 0x14cc14681a901bd) (w 0x2ac000839d117a 0x3561c586768167 0x366006894f00d9 0x14e43c840df8156)))) (q (q (q (w 0x39e03a870a81c7 0x1f5c3e4819f19d1 0x2cc06f80c681d3 0x1d542bf875881bf) (w 0x127a075c0ab0002 0xd942098a1101b6 0x37c1eb800d00da 0x405981010206)) (q (w 0x1d7c027817b0156 0x1f22059c78d02ae 0x191c2288b430aee 0xa2c14481050412) (w 0x1e4449b853904c2 0x88406581d7023e 0x2cc3c6800115a6 0x212c01d80ab0a42))) (q (q (w 0x22c02780f10b9e 0x36c11f879281b7 0x1ed42bd87c881b7 0x3de08f8bf101bf) (w 0xa2c15c819111be 0x36c0248209020a 0x2ac29080b3009e 0x1e4201dc08b0076)) (q (w 0x8840658b5515ee 0x88a06dc0ab0002 0x14e457b8b551afe 0x5ec001884b0002) (w 0x2ac059804f0412 0x1a140ff85ae81f7 0xe410c8223020f 0x2fc43da86a516aa))))) (q (q (q (q (w 0xc06d80fb0f22 0x54c0bd80010e22 0x19f442584b30f1a 0x2cc02782090a26) (w 0x41c10c40398156 0x123421182230282 0x32c5f887c9023e 0x12cc3c681530f22)) (q (w 0x2ac05980490a26 0x2fcc41987848197 0xfc3e4811308be 0x2d24065853915ee) (w 0xe42bd80c90006 0x13c0bd80490412 0x19f442580ab0166 0x1c742bb871a8073))) (q (q (w 0xfe05588bb0202 0x2372064c1010e15 0x80426580c9087a 0x2ea40e5809f0226) (w 0x14cc14680e51692 0x190401d8039007e 0x13c07885cf0ba2 0xe605585210166)) (q (w 0x1bfc08085810de9 0x87c5d481cf0d66 0x29c07685cf1096 0x24dc52a804903ae) (w 0x3dc45d403b8156 0x15ec37a409f8166 0x295c15c80cb039e 0x212c05980ab050e)))) (q (q (q (w 0x6c446f40cb8cfa 0x44c09985b10bea 0x88411181ff0196 0x2ac1558b49013e) (w 0x22ec259878d02a6 0x2cc29080390076 0x3c204fc84b009e 0x3a04fc09f0b9e)) (q (w 0xec04f81030412 0x13c05585210072 0x14c055400f8166 0x22ec158871c8073) (w 0x15ec15887108077 0x33a01dc8bb0076 0x414001836306da 0x73c01383b701ae))) (q (q (w 0x24dc5a48ba90396 0x2ac299804914aa 0x1d403780c90076 0xe400780830f0a) (w 0x2ac0bd804f0166 0x2540808706804f 0x2ac0078075004e 0x1e340ab804f0072)) (q (w 0x9e62980aa801f 0x1eda027c0d10155 0x1f8c246408d811a 0x15ec3ad40958d2e) (w 0x27e05580010e9e 0x27a04ac9510129 0x1c1b540b38106 0x2543c880b30f0a)))))))) (q (q (q (q (q (q (q (w 0x17ac425822300de 0x37c04f8697023e 0x22ec089820f1a36 0x7140e5819103ae) (w 0x3c04684e10156 0x39c3a440b38156 0x4040c880010b32 0x2cc00782bb0156)) (q (w 0x15dc3ac40b38156 0x166403a80c98eb6 0x2ac0008209007e 0x33e05980c68197) (w 0x9040fa8c690289 0x17a068c0ab0002 0x240405580fd09ca 0x2ac00080d10036))) (q (q (w 0x2cc0c8800f02f6 0xaec055401b819e 0x404073859881a3 0x64405580eb01a2) (w 0x35e1c5836481a3 0x6c03680d113a2 0x2cc00780ab0002 0x2a0a00dc0cf001a)) (q (w 0x2ac00085330352 0x22f412081fb0482 0x2cc05580010036 0x13ac06e401b819e) (w 0xae405540b38032 0x2af200dc01b019f 0x2ac00080d1851a 0x406880c681b7)))) (q (q (q (w 0x7da06ec01b0156 0x2ac00083eb09b6 0x1af406e801b0416 0x2ac00080c881bb) (w 0x406880dc8193 0x6a06ec01b0156 0x2eac06f40db81b6 0x93c2a582a7023e)) (q (w 0x39604f88bb04d2 0x3ae3b2857b0ee1 0x20c01dc03b0f09 0x37c017806f00ea) (w 0x5ec055802708a2 0x27c00d81d7001e 0x1144089402781ba 0x39408f829d01be))) (q (q (w 0x27c01380eb0a96 0x9a40eb80ab01b6 0x374046801b0416 0x4068839c804f) (w 0x6c06e80270156 0x21a443b86968037 0x2ac0ef82530c2a 0x37c08f82a8804f)) (q (w 0x1d400788bb17e2 0xea017c09f009e 0x22341548ab900de 0xbc04581830bde) (w 0x27c5f880df023e 0xbe007817b1176 0xfc064811f0081 0xafc055403b8412))))) (q (q (q (q (w 0x3c017803b007f 0x1065f8878a8077 0x1c1a01dc6bd0076 0x47c3a4404f80ea) (w 0x10605580010082 0x1e1a045c53f0821 0x1d7a045c08b1896 0xfac15d8269004e)) (q (w 0xfac211808b0156 0x1e2c0be85e9126a 0x2fc402080390f1a 0xec01781910196) (w 0x13c43c84027801e 0x9e01386bc805f 0x94a01dc09701d9 0x1060ef8bfd0b1e))) (q (q (w 0x108c0c1868b08dd 0x1384013408b823e 0x13943af409f8156 0x1b406781910e4a) (w 0x15a41ef83e5055a 0x44a064c52d0156 0x1264296801b1492 0x9c007809f0192)) (q (w 0x1d7c05880c08193 0x1e343c38725126e 0x2c6013801b0156 0x4b4220808b0f15) (w 0x2ac00087490f1a 0x11fc3c8800f02f6 0x33c26584c50192 0x15a420a82ba8117)))) (q (q (q (w 0x133c15c40c18156 0x9c05580c10272 0x17ba060c09f0116 0x6440bf80c98bca) (w 0x15a419a83df0572 0x2d7c04f800d001e 0x32e055801b004e 0x1240008dad1285)) (q (w 0x2ac0bd80cb0ade 0x332404580270182 0x2c2045c0ab004e 0xedc1ef81dd0ab2) (w 0x9c150809f0092 0xb8436f40b18156 0x1e343c3875f0e4a 0xa34134856308fe))) (q (q (w 0x2c405580270542 0x458f892e8183 0x1da2065c0ab0092 0x23dc00c80450d02) (w 0x32a022c0c90306 0x9c14680c10aba 0x112060c0b10156 0x135422d82bf082e)) (q (w 0x3042b781390aae 0x27c006800f0002 0xa34134808b0396 0x351c05580270542) (w 0x9c04f800d0162 0x2ac62c808a804f 0x77c0594027804e 0x3c00c834d0b12)))))) (q (q (q (q (q (w 0x258c3c84045804e 0x1dac2c287648117 0x1cc42c2872a813f 0xa3c05680e105e2) (w 0x27c0ef8259014e 0x22f406682410f22 0x9c2b98001011a 0x6440bf85e910ae)) (q (w 0x6c0678937001e 0x20bc381408d8156 0x2ac000871f13a2 0x1d144e8804e8163) (w 0x1392027c0ab0002 0x3c4027800f0322 0x5fc2f7888d0162 0x33c49b800f0322))) (q (q (w 0x15bc04683350036 0x9c06385730156 0x23601380c6809f 0x60a044c0890f1d) (w 0x77c01c406580ca 0x215c3af879104a6 0x3c4b180650bd2 0x23414682690036)) (q (w 0x5ec25880ab009e 0x9c48b4065804e 0xa6c14f80651b1e 0x1004055804f011a) (w 0xa6c0d4404f804e 0x1924279809480cb 0x16143e1408d8846 0x409640958f6a)))) (q (q (q (w 0x1174223817b0156 0x23404a804f087a 0x2ac00d8937013e 0x3c0c882410f22) (w 0x104c2b54095804e 0x74402685230576 0x2ac21e845d0b8a 0x180c0ea80b0813f)) (q (w 0x17bc44682bb01fa 0x3c000809f02fe 0x24dc0138191009e 0x2544e8817b0036) (w 0x2ac04a8c690156 0x13c4548044812b 0xaf407e8103001a 0x2cd2022c0ab012a))) (q (q (w 0x1143c84095801a 0x1b2022c04f012a 0x2ac02285330b3a 0x1160138089009e) (w 0x1e3204ac0d50f09 0x2ac0008749008a 0x27e2aa8524808b 0x47c04684b90081)) (q (w 0x1e3c3c6875f0f16 0xa341348027001e 0x2ca401c80ab008a 0x13c0bd80ab0002) (w 0x9c200801b0116 0x882007c027018e 0xa200dc1170476 0x9e03c82c90662))))) (q (q (q (q (w 0x77c08f8787012a 0x31c3c8878b0cf6 0x2d2c27885730956 0x3c3af890108fa) (w 0xa605580010e92 0xa45a580d9018d 0x1e12014c00f0156 0x77c08f8551004e)) (q (w 0x1d7c3c387910f16 0x14f429d85351652 0x1d2438580290ade 0x3c0bd80ab0002) (w 0x109469f86b0804f 0x6a014c00f08ce 0x144c01481170fc2 0x1e440ef85430856))) (q (q (w 0x67c13a827316c2 0x54411884248037 0x23c4c480a3120e 0x3c23382b30b9a) (w 0x2ac0008ccb0f0a 0x2c3c453402983be 0x1e440ef84ab0036 0xa4056800f16c2)) (q (w 0x10ac38580fd0a26 0x332c5b087910a86 0x1d7c0558001004e 0x241c11883428037) (w 0x183c2ef862903be 0x1cc42c5876b0b9a 0xa605582ab03de 0x332c014801b0ddd)))) (q (q (q (w 0x144c1fb84670f0a 0x1c2c10480fd0206 0x2d843c885430856 0x9c0558001001e) (w 0x3c2558abf0aa2 0x6e0138209018e 0x30c03a84c701d1 0x406b806c8053)) (q (w 0x162430140418156 0x2572022c0ab0002 0x369c3c3404f8a5e 0x14bc2b384f30e4a) (w 0x1344af4075801e 0x1d420982b90a52 0x77c2a88785009e 0x3f40bd807b0f22))) (q (q (w 0xa402080450a5e 0x3c104801b0e16 0x10605580270206 0x116209855f0a4d) (w 0xa4297847b001d 0x1724039404d801e 0x2d846a3852706da 0x1e14665804d0aba)) (q (w 0x6c01480450002 0x2ac08182090e16 0x1d240208551004e 0x31a00dc0ab0002) (w 0x9c00d8209001a 0x15fc238878e8037 0x9e23387930d7a 0x3a00dc00f0036))))))) (q (q (q (q (q (q (w 0x12fc5fd400f804e 0xb8c4e883911a3a 0x2ac00d8101001e 0x6e13f8788801f) (w 0x22400780ab0092 0x3e007844f001e 0x1cec06781bf0801 0x1e12013c0ab001e)) (q (w 0xa61b6838b158e 0x3b42e786510cd2 0x1e440d98c7b015e 0x274407380490482) (w 0x2ac007873b004e 0x1c941f2868c8083 0x1d7a026c00d0156 0x1b432a88111326))) (q (q (w 0x104026838b0052 0x124120879101ce 0xe4055802713a2 0x2ac01380490112) (w 0xe602480888053 0xae2020cb61004d 0x33e2014c0ab0052 0x1d8c3878019012e)) (q (w 0x2ac000874d0e52 0x2ea43c8867b009b 0x274401481b30082 0x2ac007873b066a) (w 0x19463d8113001a 0x3c39d80270092 0xa43c340418156 0x12404480410a62)))) (q (q (q (w 0x1cea014c0ab004e 0x106055800f00ce 0x104c44784610a55 0x1cec15d8c7b001a) (w 0x2ac0138049001e 0x224014852f0ace 0x9c02480410a16 0x12b42978b770156)) (q (w 0x9e007873b0052 0xa6007813b0e75 0x9c14d800f02cd 0x332401340418156) (w 0xa4366404f8156 0x2e141bd804c8053 0x9c14682a104d2 0x15d2026c0410156))) (q (q (w 0x3401380a1013e 0x3c39d8041009e 0x15bc146801080cb 0x2ac013800d00ca) (w 0x4402680948023 0x26427985050f22 0x46055804f001a 0x9c02280490051)) (q (w 0xafc03280110ade 0x1ea008c0ab0082 0x14b40558027051a 0x28409c84828053) (w 0x34007873b0952 0x1160558041009e 0x17c07380ad0075 0x32e401382a1008a))))) (q (q (q (q (w 0x1e4402080ab0022 0xe422780118052 0x43a480ab0022 0x9c146875f0156) (w 0x9e35e80118156 0x3c39d81bf018d 0x31a007c0110156 0x3c01f40298022)) (q (w 0x3c104801a801f 0x3e01380110052 0x10841db80571bc9 0x15b43208b870602) (w 0x3c6df4011801e 0x9e00785d28037 0x18447382070029 0x17200ac00f014e))) (q (q (w 0x3c40e888d040e 0x1cbc00d87aa8053 0xe61f387948037 0x1c01c8015004d) (w 0x6200ac00d07de 0x1ca401380a70052 0x1dcc00d80150e4e 0x562de83ef000e)) (q (w 0x11d43c685bf0f15 0x15c422c84c90f0e 0x3c18083ef0ae6 0xfc43c28529064e) (w 0x5843c640198816 0x15c43c3879508fa 0x3c00683ef0ae6 0x6e3c883f10f0a)))) (q (q (q (w 0x1e542de80110f19 0x341f7878f0f0e 0x6c00c8323081e 0xa2400a40198816) (w 0x3c40e401b8526 0x1f5c0b087ac8053 0x1e1a01cc00f0f96 0xee00783ef064a)) (q (w 0x1e4a008c0110f21 0x2d41ac898106e2 0x1b6450b8651073e 0x64c00782cb0586) (w 0x1e1440e864305f6 0xe7c1ae800f0602 0x223432180f305f6 0x64c36c881d0ca2))) (q (q (w 0xc041f887850032 0x29443c8403f801e 0xfe01f861c8083 0x1e345b880690e75) (w 0x1e440b0803b0dde 0x1160068795001e 0xee01f896f0075 0x1e1401d80450c39)) (q (w 0xee01f80b707e2 0x15cc2b8847d0015 0x3c18083f107de 0xc8c00c85731016) (w 0x2d403e400b8076 0xee26d850c8033 0x239a01fc00f055d 0x3c4bc4045801e)))))) (q (q (q (q (q (w 0x1364b787908093 0x18ca027c9e30f21 0x3c3fb4057801e 0x17e00785d880bb) (w 0x26ea030c00f0db1 0x3c2b64065801e 0x1a6007897c80cf 0x1e42036c00f142d)) (q (w 0x3c4004073952e 0x1e6007880680eb 0x1ff203dc4db174d 0x3c36b407d801e) (w 0x22e58f87908113 0x121a046c00f0fcd 0x216c3c8408f89b6 0x25e26d8386812b))) (q (q (w 0x2a0a004c00f0011 0x3c0b0409989b6 0x286007813e813f 0x141a051c00f09f5) (w 0x136c03540ab89b6 0x2be0078a2280d7 0xb6a015c4db0055 0x1c3c840b1801e)) (q (w 0x276007809c800f 0x162059c00f0c55 0xc6c3c8400f801e 0x5600a879080b3) (w 0x2d1200dc01b0f21 0xe4403940b58472 0xde01b811280e7 0x19201fc239007d)))) (q (q (q (w 0x13fa05bc73f1116 0x2dc057808d0696 0x2fb401b408d8d4e 0x2ec11e4037814a) (w 0x1e543c3878d0ebe 0x6c12f40a58f1e 0x8f43ca401b8226 0x29c3c3878d0f1e)) (q (w 0x13cc1db808b0036 0x278402d802f041e 0x2c3a58a0f080a 0x29200dc3ef0082) (w 0x1d2c507801b009a 0x2c02d804109e6 0x3ba00dc3b707de 0x1c4642402f8172))) (q (q (w 0x16e00383f48083 0x1e5461f80110f19 0x32e400a80f90f1e 0xe4454585290296) (w 0x15cc2b8805b001a 0x112008c787021a 0x1e14385807180ee 0x22a003c0070022)) (q (w 0x15f426b40118ae2 0x296041804480ef 0x3fc08c40af8f0a 0x9bc05680a2816f) (w 0xbc69780c48183 0x1d4024888d0612 0x27c3e440c38052 0x1ea43cd83f5001a))))) (q (q (q (q (w 0xc2431c40c58f82 0x1fc17d82ff0b22 0x1fe01480450c86 0x2f8a063c5bd17c5) (w 0xdbc1ed40c981c6 0x1f45028a4d06e6 0x17433580670c82 0x2ce18780b28197)) (q (w 0x112066c2c900ad 0x2234017809d0082 0x1061f987870052 0xc0c17d82e900f9) (w 0x1c2a04ec0290c86 0x1d72067c04116ae 0x1e3a068c7770176 0x10c42981b509ae))) (q (q (w 0xedc00185730ae2 0x9201dc03b0226 0xebc351885301ea 0x8ac0f5820b041a) (w 0xc0418883b70076 0x118c03a86050092 0xf4142836d186e 0x16c2b88003010a)) (q (w 0x1c2c06783f107e6 0x8d400240258082 0x3bc03e80290c86 0x1d22002c029111a) (w 0x2c43af403b804a 0x4440ba8099007b 0x1a4c08940438ae2 0x2160e086ee80fb)))) (q (q (q (w 0xc04001878f00fa 0x15cc0dd807680fb 0x1f43c781130602 0xc3c02183110006) (w 0x43c2b986aa80ef 0x1f61f880030382 0x2d204cc5e50051 0x1dcc3af8793022a)) (q (w 0x181c04c8037088e 0x15cc001807d00be 0x1c2c01d800500ee 0xfcc1f8805b0082) (w 0x3c03f4037804a 0x2234017878d05c2 0x10ac01b8b710052 0xec03b800300fa))) (q (q (w 0xd3c020870b000a 0xfcc1f8805b004a 0x3e00283110dde 0x16c0128043093d) (w 0xde00783f107e6 0x1c2c0018571018d 0xde01b83f10082 0x30a021cb0d0e61)) (q (w 0x46c03ecd2f0c46 0xfc41d8165035e 0x2fb401b877d0f86 0x7f400787d50086) (w 0x1c2c001817b00ee 0xc241878041004a 0x187c00283110606 0xbc02f860700ba))))))))) (q (q (q (q (q (q (q (w 0x16c01d8029111a 0x1f2007c3f107e6 0x114014888d005e 0xc0c184830f0faa) (w 0x7040df8658805f 0x3c01784d50322 0x10438580030ae6 0xec00283110602)) (q (w 0x214001400f87e2 0x10438580050622 0x814054402f87e2 0x15cc01784d509ae) (w 0x3c00283010006 0xfc402080250e16 0x1e1c002830f0f1e 0x161f8878907e6))) (q (q (w 0x141b5400f86c2 0xbe1f083ac804b 0x260ce800900bd 0x92a01bc00507e9) (w 0x143c2403b80f6 0x2ec13880a2807f 0x1c2c038803e8083 0x16e2b8874a8087)) (q (w 0xcf2038c0471869 0x190452683cb0612 0x19c02480750ca2 0x84066407780c2) (w 0xc2452d827d01de 0x20443288641149a 0x19c02480750102 0xb242e4805f00c2)))) (q (q (q (w 0x3c40378b268043 0xa444680430006 0x1ee0c9804480cf 0x2943a7406780ce) (w 0x19e033803e80fb 0x1d4203dc07b0f09 0x2fcc374407f9572 0x2234321807f014a)) (q (w 0x223403f40858052 0xdd4010407f8052 0x1e2c00287850f26 0x11c1c1409980ce) (w 0x1c411640a38a52 0x18433e804500de 0x264089878b0592 0x10c00180970f0a))) (q (q (w 0x1e2a038c067000a 0x378421b409780ce 0x2662b982c9150a 0x45404b80a9836e) (w 0xc03881111a12 0xa432187850086 0x1e2400280610cfa 0x2c60378044812f)) (q (w 0x2d60218003006a 0x2dcc08a80a90f15 0x19f401f80b5036e 0xc01480610c86) (w 0x25e03380970086 0x1fe002807f0f09 0x25c05ac00500f5 0x30e30287c2812f))))) (q (q (q (q (w 0x18444d740218042 0x1cb40478449054a 0x2b9c0508529076e 0x15c43e187670f8e) (w 0x44402e869d0cd6 0x1141878a7a818f 0xa432182b7019f 0x3424224881481ab)) (q (w 0xdd406380d50a52 0x25c030867d06da 0x84088800500ce 0x1c40338097007e) (w 0x190c06780c28043 0xd4c02340718052 0x354022824b0a52 0x18433e800506da))) (q (q (w 0x843c780710c0a 0x860338097007e 0x8a4292820f1a11 0x10cc3de81150892) (w 0x1e64164848900f2 0x11e030867d000a 0x122403c80230f79 0x1ee435280470592)) (q (w 0x843cc87b70f6a 0x19c04b80610cfa 0x1d52010c5bd000a 0x18c0028785014a) (w 0x25c014864300fe 0x14010878500ce 0x11e00280ae8047 0x8601080230e9e)))) (q (q (q (w 0x1522011c5ff194d 0x19b4068808115e2 0x13540118785035a 0x60c0378191003e) (w 0x3c405380550302 0x1cec0028573004e 0xa4446805d0c3e 0x454095805f10f6)) (q (w 0x2c2b984471582 0x16f401083ef001a 0x8e0498056803f 0x10604f80410ed1) (w 0x1043d5804b00f1 0x34403540418592 0x31416480230082 0xfbc00685bd000a))) (q (q (w 0x331405440418042 0x10401a81b700ab 0x15cc01f804500de 0xa432185bd018a) (w 0x1400f80610cfa 0x26202bc02107de 0x2c4c0c8803f0096 0x15c39d80f100de)) (q (w 0x18444686430cfa 0x7c062802900be 0x16f401083ef000a 0x1ddc04f877a803f) (w 0x60401586d10eea 0x4ac39d805f10f6 0x142b98447022a 0x7c2de83ef001a)))))) (q (q (q (q (q (w 0x2f43cf402b8042 0xfe3ce87970f4a 0x5c1b680a3011d 0x10403780bf0b92) (w 0x18433e80290ca6 0x24d401f80390592 0x1401580c500ca 0x16f401083ef001a)) (q (w 0x2fc3c34041803e 0x1e32025c0290ca6 0xec00b4057817a 0xfc01c811100ae) (w 0x5e1f7800d000a 0x5c01a806f0095 0xb2401180610cfa 0x3140328935007e))) (q (q (w 0x16f4002802b003e 0x10401083ef001a 0x1cec0048772802f 0x24d401f8039002e) (w 0x7c01580c500ca 0xfbc00680050b7a 0x5e002807b0042 0x5c00fc0010169)) (q (w 0x860db84d4802f 0x22a011c2710119 0xc00b85710e8e 0x5c026402b8086) (w 0x1146cb8074806b 0x143c289190052 0xee015878a8073 0x15cc0e080551811)))) (q (q (q (w 0x32a01fc0050f0a 0x1f3c18780230182 0x6ac1ba82b70f02 0xfc3c282c90736) (w 0x190c030867d0076 0x5c02c80050052 0xdc01c804500de 0x8e02180030b7a)) (q (w 0xd0403b80c107b5 0x20ac18180330ed6 0x1d4024860514b6 0xb2401f8023003a) (w 0x194c32187850736 0x18433e8029107e 0x16401d8005006e 0xc022806f002e))) (q (q (w 0x763c480390086 0x1dc41583031b65 0x28403a804900a2 0x1d1444387590592) (w 0x194c41f80830062 0xe6c00b8029008a 0xac00280370f0a 0x143c2807d003a)) (q (w 0xdb403b401d803a 0x25422487950a52 0x44c08a80a9086e 0x1140378169045a) (w 0xe6c001803b0592 0x13c02180050f0a 0xa432180170ae2 0xac01b80610cfa))))) (q (q (q (q (w 0x7605a8789003a 0x7402380350e91 0x10c05b8002803b 0x5c02d4003803a) (w 0xc04287888047 0x74000878500ce 0x340114001800a 0x6c21040038002)) (q (w 0x2c2b880030722 0x5c00a80f9001a 0x169200dc0010086 0x5c003801b025e) (w 0x76001800107de 0x22423f802108c1 0x223400e85bd005a 0x15cc2ed80291162))) (q (q (w 0x1cc089800d0036 0x10841db83ef000e 0x5407c800b0722 0x3474279809b002e) (w 0x4400080030086 0x1ea000c01f002e 0x60028001006a 0x1e1a001c0b9132d)) (q (w 0x6ec3494005807a 0x2e0538026800f 0x3603780831799 0x2ca008c06f0049) (w 0x1a4402440158002 0x2040538aef17a2 0x223404e804501de 0x2f3200bc0010052)))) (q (q (q (w 0x43af80170162 0x21a002c789000a 0x41b58361071e 0xe3407380f0802f) (w 0x3e014888d001e 0x14c02280010019 0x1e1c0178724801b 0x405380bb015a)) (q (w 0x7600083b48037 0x32200fc0010bed 0x5ec59440018002 0x6000873a8043) (w 0x1e1a003c0070e75 0x243c74023970e 0x9a004c00d0ee6 0x16002875f0036))) (q (q (w 0x14cc002400d8a7a 0x9e29f80048037 0x12015c04d0009 0x804002401f803e) (w 0x60008004805b 0x12017c24b0009 0x4c00240318156 0xce57d80048027)) (q (w 0xba002c69b0009 0x1fcc012402f8122 0xc40198112804b 0x129c010401b8036) (w 0x9c00a87888043 0x9c005801c802b 0x34c00b880a8017 0xd1c4d54017834a))))))) (q (q (q (q (w 0xb2c370800300d2 0xbfc05c830b060a 0x20c170806d170e 0xa444680190c86) (w 0x1e343a487850007 0x2400281a5002e 0x5e3c7800b0f0e 0x1e2418780150045)) (q (w 0x1e343c780290c86 0x1e1200ac009000a 0x143c68003001e 0x1e12001c00b0f0e) (w 0xbc3c98489004a 0x4c23f802d0226 0x2f4211879508da 0xb8400187490056))) (q (q (w 0x19f449a800b0f0e 0xa40308065111a 0x24002878d002a 0xe00b878b0f1e) (w 0x163c280110089 0x72004c00d1695 0x1e52006c027156e 0x1e34015801f013e)) (q (w 0x1e2c01080030012 0x2c3c382e1019a 0xc004878d000a 0x1e54053801a8017) (w 0x694000809f0c26 0x334180878b000e 0x343c382e1170e 0xa444686430cc6)))) (w 0x243c6800b000a 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h7 h16 h31 h55 h59 h61 h67 h79 h85 h92 h95 h97 h101 h103 h105 h123 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1293 18),(R (R Z2459 u16 16) u47 47),Z3574⟩,⟨(R u15 Z530 15),Z1516,Z2755,Z3791⟩,⟨Z822,Z2011,(R Z2990 u50 50),Z3917⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z2240,(R u63 Z3270 63),Z4077⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),(R Z2487 u128 128),Z3616⟩,⟨(R Z615 u92 92),Z1542,(R (R Z2804 u102 102) u114 114),Z3828⟩,⟨Z936,Z2037,(R Z3096 u59 59),Z3945⟩,⟨Z1196,(R (R Z2297 u47 47) u61 61),Z3335,Z4121⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z1407,(R (R Z2643 u99 99) u113 113),Z3684⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2883 u55 55),Z3861⟩,⟨(R u18 Z985 18),(R u34 Z2122 34),Z3175,Z4032⟩,⟨Z1218,Z2335,Z3434,Z4153⟩⟩,⟨⟨Z429,(R (R Z1495 u85 85) u95 95),(R (R Z2696 u100 100) u114 114),Z3738⟩,⟨Z716,(R u39 Z1866 39),(R (R Z2934 u59 59) u61 61),Z3889⟩,⟨(R u18 Z1081 18),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3223,Z4054⟩,⟨Z1251,Z2359,Z3496,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),Z2465,Z3581⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1528,Z2767,Z3801⟩,⟨(R Z828 u79 79),(R u39 Z2016 39),Z2998,Z3925⟩,⟨(R (R Z1177 u85 85) u95 95),Z2247,(R u63 Z3274 63),(R u97 Z4086 97)⟩⟩,⟨⟨Z262,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3620⟩,⟨(R u15 Z619 15),Z1552,(R u127 Z2841 127),Z3832⟩,⟨Z952,Z2065,(R (R (R Z3122 u92 92) u123 123) u128 128),Z3951⟩,⟨Z1200,Z2306,Z3343,Z4127⟩⟩,⟨⟨Z394,Z1414,Z2647,Z3697⟩,⟨Z681,(R u39 Z1763 39),Z2897,Z3873⟩,⟨(R u82 Z1008 82),(R u34 Z2131 34),Z3196,(R u97 Z4037 97)⟩,⟨Z1225,Z2339,Z3458,Z4157⟩⟩,⟨⟨Z497,Z1500,Z2710,Z3756⟩,⟨Z723,(R u34 Z1910 34),(R (R (R Z2959 u105 105) u113 113) u123 123),Z3901⟩,⟨(R u18 Z1093 18),(R (R Z2221 u99 99) u123 123),(R Z3227 u128 128),Z4060⟩,⟨(R Z1260 u17 17),(R (R Z2377 u102 102) u106 106),Z3538,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨Z158,(R u82 Z1331 82),Z2472,Z3591⟩,⟨(R Z587 u16 16),Z1533,(R Z2779 u50 50),Z3808⟩,⟨(R u82 Z910 82),(R u39 Z2020 39),(R (R Z3017 u106 106) u114 114),Z3931⟩,⟨Z1182,Z2268,Z3319,(R u97 Z4098 97)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1397,Z2610,Z3637⟩,⟨Z628,(R (R Z1630 u16 16) u31 31),(R Z2855 u103 103),Z3841⟩,⟨(R (R Z967 u67 67) u81 81),Z2076,(R u127 Z3153 127),Z3957⟩,⟨Z1208,(R Z2326 u101 101),Z3366,Z4131⟩⟩,⟨⟨(R u1 Z414 1),Z1455,Z2664,Z3719⟩,⟨(R Z695 u16 16),(R u34 Z1801 34),(R Z2906 u128 128),Z3879⟩,⟨Z1025,Z2174,(R Z3201 u61 61),Z4044⟩,⟨Z1231,Z2344,Z3464,Z4161⟩⟩,⟨⟨(R u15 Z513 15),Z1504,(R (R Z2724 u55 55) u61 61),Z3763⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R u34 Z1922 34),(R (R (R Z2964 u105 105) u113 113) u123 123),Z3907⟩,⟨(R u82 Z1114 82),Z2226,(R u127 Z3255 127),Z4064⟩,⟨Z1274,(R u127 Z2414 127),Z3543,Z1274⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1344,(R Z2482 u128 128),Z3596⟩,⟨Z596,Z1538,Z2794,Z3816⟩,⟨Z924,Z2027,Z3089,Z3937⟩,⟨Z1188,(R (R Z2275 u100 100) u106 106),Z3327,Z4115⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),Z1401,(R (R Z2620 u55 55) u59 59),Z3644⟩,⟨(R u15 Z633 15),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2877,Z3854⟩,⟨(R u18 Z973 18),(R Z2086 u33 33),(R u127 Z3163 127),Z4019⟩,⟨Z1213,Z2330,Z3397,Z4137⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),Z2678,Z3729⟩,⟨Z707,(R u34 Z1811 34),(R Z2911 u128 128),Z3883⟩,⟨Z1039,(R (R Z2193 u47 47) u59 59),Z3213,Z4048⟩,⟨Z1236,Z2350,Z3489,Z4165⟩⟩,⟨⟨Z522,Z1512,(R (R Z2750 u85 85) u101 101),Z3773⟩,⟨Z816,(R (R (R u39 Z1979 39) u47 47) u55 55),Z2969,Z3913⟩,⟨(R Z1126 u85 85),Z2233,(R u63 Z3266 63),Z4070⟩,⟨(R (R Z1286 u73 73) u81 81),Z2446,Z3559,(R (R Z1286 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1297 18),(R (R Z2460 u16 16) u47 47),Z3575⟩,⟨(R u15 Z531 15),Z1519,Z2757,Z3792⟩,⟨Z823,(R u39 Z2013 39),(R Z2991 u50 50),Z3918⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2241,(R u63 Z3271 63),Z4078⟩⟩,⟨⟨(R Z218 u7 7),(R (R Z1367 u31 31) u59 59),Z2499,Z3617⟩,⟨(R Z616 u92 92),Z1545,(R (R Z2805 u102 102) u114 114),Z3829⟩,⟨(R Z941 u17 17),Z2057,Z3111,Z3946⟩,⟨Z1197,(R (R Z2299 u47 47) u61 61),Z3337,Z4122⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z1410,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3686⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u39 Z1751 39),(R Z2884 u55 55),Z3863⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3177,Z4033⟩,⟨Z1222,Z2336,Z3445,Z4154⟩⟩,⟨⟨Z459,(R Z1496 u95 95),(R (R Z2697 u100 100) u114 114),Z3739⟩,⟨Z720,(R u39 Z1867 39),(R (R Z2935 u59 59) u61 61),Z3895⟩,⟨(R u18 Z1083 18),(R (R Z2218 u99 99) u105 105),(R Z3224 u128 128),Z4055⟩,⟨Z1254,Z2365,Z3500,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),Z2466,Z3582⟩,⟨Z565,Z1529,Z2768,Z3803⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z2017 39),Z3004,(R u97 Z3927 97)⟩,⟨(R (R Z1179 u85 85) u95 95),Z2255,Z3290,(R u97 Z4092 97)⟩⟩,⟨⟨(R Z270 u2 2),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2594,Z3632⟩,⟨(R u15 Z620 15),Z1606,(R u127 Z2843 127),Z3833⟩,⟨Z961,Z2067,(R (R Z3123 u92 92) u128 128),Z3952⟩,⟨Z1201,(R (R Z2323 u101 101) u105 105),Z3353,Z4128⟩⟩,⟨⟨Z397,Z1415,Z2652,Z3703⟩,⟨(R Z692 u16 16),(R u39 Z1764 39),Z2898,Z3874⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),(R Z3198 u61 61),Z4039⟩,⟨Z1226,Z2341,Z3460,Z4158⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1501,Z2719,Z3758⟩,⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u34 Z1912 34),(R (R Z2960 u113 113) u123 123),Z3902⟩,⟨(R u18 Z1094 18),(R (R (R Z2222 u99 99) u105 105) u123 123),(R Z3229 u128 128),Z4061⟩,⟨Z1262,(R (R Z2380 u102 102) u106 106),Z3539,Z1262⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1332 82),Z2474,Z3593⟩,⟨(R Z588 u16 16),Z1534,Z2781,Z3809⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u39 Z2021 39),Z3071,Z3934⟩,⟨Z1184,(R (R Z2271 u100 100) u106 106),Z3321,(R u97 Z4100 97)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1398,(R (R Z2615 u55 55) u59 59),Z3639⟩,⟨(R u15 Z630 15),(R (R Z1631 u16 16) u31 31),Z2859,Z3845⟩,⟨Z970,Z2077,(R u127 Z3154 127),Z3958⟩,⟨Z1210,(R (R Z2327 u101 101) u105 105),Z3375,Z4132⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1469 u31 31) u61 61),Z2665,Z3722⟩,⟨Z698,(R u34 Z1802 34),(R Z2907 u128 128),Z3880⟩,⟨Z1027,Z2179,Z3209,Z4045⟩,⟨Z1232,Z2345,Z3465,Z4162⟩⟩,⟨⟨(R u15 Z517 15),Z1506,(R (R Z2726 u55 55) u61 61),Z3764⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R u34 Z1923 34),Z2965,Z3908⟩,⟨(R u82 Z1115 82),Z2228,(R u127 Z3260 127),(R u97 Z4066 97)⟩,⟨(R (R Z1282 u73 73) u81 81),(R u127 Z2420 127),Z3546,(R (R Z1282 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1349,(R Z2484 u128 128),Z3602⟩,⟨Z598,Z1539,(R (R Z2800 u102 102) u114 114),Z3823⟩,⟨Z926,Z2028,(R Z3092 u59 59),Z3938⟩,⟨Z1190,Z2276,Z3328,Z4118⟩⟩,⟨⟨Z353,Z1402,Z2627,Z3651⟩,⟨(R u15 Z634 15),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2878,Z3858⟩,⟨(R u18 Z974 18),(R Z2088 u33 33),(R u127 Z3164 127),(R u97 Z4021 97)⟩,⟨Z1215,Z2331,Z3399,Z4138⟩⟩,⟨⟨(R u1 Z423 1),Z1479,Z2680,Z3733⟩,⟨Z709,(R u34 Z1814 34),Z2912,Z3884⟩,⟨Z1043,(R (R Z2195 u47 47) u59 59),Z3220,Z4049⟩,⟨Z1239,Z2354,Z3491,Z4166⟩⟩,⟨⟨(R u15 Z524 15),Z1513,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3786⟩,⟨Z817,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z2977,Z3914⟩,⟨Z1129,Z2235,(R u63 Z3267 63),Z4074⟩,⟨(R (R Z1287 u73 73) u81 81),(R Z2456 u47 47),Z3560,(R (R Z1287 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u18 Z1299 18),Z2462,Z3578⟩,⟨Z548,Z1525,Z2761,Z3794⟩,⟨(R Z825 u79 79),(R u39 Z2014 39),Z2992,Z3923⟩,⟨Z1162,Z2242,(R u63 Z3272 63),(R u97 Z4082 97)⟩⟩,⟨⟨Z249,Z1381,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3618⟩,⟨(R Z617 u92 92),Z1546,(R u127 Z2834 127),Z3830⟩,⟨Z948,(R (R (R Z2059 u100 100) u102 102) u103 103),(R (R (R Z3119 u92 92) u123 123) u128 128),(R u97 Z3948 97)⟩,⟨Z1198,(R (R Z2300 u47 47) u61 61),Z3339,Z4123⟩⟩,⟨⟨Z386,Z1412,(R (R Z2645 u99 99) u123 123),Z3688⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u39 Z1752 39),Z2889,Z3866⟩,⟨(R u82 Z999 82),(R u34 Z2126 34),Z3188,Z4034⟩,⟨Z1223,Z2337,Z3451,Z4155⟩⟩,⟨⟨Z460,(R (R Z1497 u85 85) u95 95),(R (R Z2699 u100 100) u114 114),Z3741⟩,⟨Z721,(R u39 Z1868 39),(R (R Z2938 u59 59) u61 61),Z3896⟩,⟨(R u18 Z1087 18),(R (R Z2219 u105 105) u123 123),(R Z3225 u128 128),Z4056⟩,⟨(R Z1256 u17 17),Z2371,Z3506,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),(R u82 Z1322 82),Z2468,Z3587⟩,⟨Z573,Z1530,(R Z2776 u50 50),Z3805⟩,⟨(R u82 Z906 82),(R u39 Z2018 39),(R (R Z3015 u106 106) u114 114),Z3929⟩,⟨(R Z1180 u95 95),Z2256,Z3317,(R u97 Z4094 97)⟩⟩,⟨⟨(R Z272 u2 2),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2597,Z3633⟩,⟨(R u15 Z621 15),Z1617,(R u127 Z2847 127),Z3835⟩,⟨(R (R Z964 u67 67) u81 81),Z2068,(R u127 Z3151 127),Z3955⟩,⟨Z1202,(R (R Z2324 u101 101) u105 105),Z3355,Z4129⟩⟩,⟨⟨Z399,Z1418,Z2653,Z3706⟩,⟨(R Z693 u16 16),(R u39 Z1765 39),Z2901,Z3875⟩,⟨(R u82 Z1012 82),(R u34 Z2137 34),(R Z3199 u61 61),Z4040⟩,⟨Z1227,Z2342,Z3462,Z4159⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1502,(R (R Z2721 u55 55) u61 61),Z3759⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1916 34),(R (R Z2961 u105 105) u123 123),Z3903⟩,⟨(R u18 Z1095 18),Z2223,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4062⟩,⟨Z1265,(R (R Z2381 u102 102) u106 106),Z3540,Z1265⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z1337 u92 92),Z2476,Z3594⟩,⟨(R Z590 u16 16),Z1535,Z2783,Z3810⟩,⟨Z917,Z2025,Z3086,Z3935⟩,⟨Z1185,(R Z2272 u106 106),Z3324,(R u97 Z4102 97)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),Z1399,(R (R Z2616 u55 55) u59 59),Z3641⟩,⟨(R u15 Z631 15),Z1646,Z2874,Z3848⟩,⟨(R u18 Z971 18),Z2080,(R u127 Z3161 127),Z3959⟩,⟨Z1211,(R (R Z2328 u101 101) u105 105),Z3392,Z4135⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R Z2670 u50 50),Z3724⟩,⟨Z700,(R u34 Z1803 34),(R Z2909 u128 128),Z3881⟩,⟨Z1037,Z2185,Z3210,Z4046⟩,⟨Z1233,Z2348,Z3467,Z4163⟩⟩,⟨⟨(R u15 Z518 15),Z1508,(R (R Z2747 u101 101) u113 113),Z3765⟩,⟨Z814,(R u34 Z1924 34),Z2966,Z3909⟩,⟨(R u82 Z1120 82),Z2229,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4068⟩,⟨(R Z1283 u81 81),(R (R Z2430 u79 79) u103 103),Z3547,(R Z1283 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z1363 u31 31) u59 59),(R Z2485 u128 128),Z3613⟩,⟨Z604,Z1540,(R Z2801 u114 114),Z3826⟩,⟨Z934,Z2030,(R Z3093 u59 59),Z3939⟩,⟨Z1191,Z2285,Z3331,Z4119⟩⟩,⟨⟨Z366,Z1403,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3680⟩,⟨Z643,(R (R Z1656 u95 95) u128 128),(R Z2880 u55 55),Z3859⟩,⟨(R u18 Z981 18),(R Z2089 u33 33),(R u127 Z3165 127),Z4025⟩,⟨Z1216,Z2332,Z3403,Z4139⟩⟩,⟨⟨(R u1 Z424 1),Z1480,Z2682,Z3735⟩,⟨Z712,(R u39 Z1854 39),Z2922,Z3885⟩,⟨Z1076,(R (R Z2196 u47 47) u59 59),Z3221,Z4050⟩,⟨Z1247,Z2355,Z3493,Z4167⟩⟩,⟨⟨(R u15 Z525 15),Z1514,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3787⟩,⟨Z819,(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z2978,Z3915⟩,⟨(R (R Z1151 u31 31) u55 55),Z2236,(R u63 Z3268 63),Z4075⟩,⟨Z1288,(R (R Z2457 u16 16) u47 47),Z3561,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u18 Z1303 18),Z2463,Z3579⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1527,Z2762,Z3800⟩,⟨(R Z827 u79 79),(R u39 Z2015 39),Z2995,Z3924⟩,⟨(R (R Z1176 u85 85) u95 95),Z2243,(R u63 Z3273 63),(R u97 Z4084 97)⟩⟩,⟨⟨Z261,(R (R Z1388 u92 92) u95 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3619⟩,⟨Z618,Z1551,(R u127 Z2837 127),Z3831⟩,⟨Z950,(R (R (R Z2060 u100 100) u102 102) u103 103),(R (R (R Z3120 u92 92) u123 123) u128 128),Z3950⟩,⟨Z1199,(R (R Z2302 u47 47) u61 61),Z3341,Z4124⟩⟩,⟨⟨Z388,Z1413,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3691⟩,⟨Z671,(R u39 Z1753 39),Z2892,Z3868⟩,⟨(R u82 Z1000 82),(R u34 Z2128 34),Z3192,Z4035⟩,⟨Z1224,Z2338,Z3452,Z4156⟩⟩,⟨⟨Z472,(R (R Z1499 u85 85) u95 95),Z2700,Z3745⟩,⟨Z722,Z1872,Z2945,Z3900⟩,⟨(R u18 Z1089 18),(R (R (R Z2220 u99 99) u105 105) u123 123),(R Z3226 u128 128),Z4059⟩,⟨(R Z1259 u17 17),(R (R Z2376 u102 102) u106 106),Z3536,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨Z146,(R u82 Z1323 82),Z2470,Z3589⟩,⟨Z574,Z1532,(R Z2778 u50 50),Z3806⟩,⟨(R u82 Z907 82),(R u39 Z2019 39),(R (R Z3016 u106 106) u114 114),Z3930⟩,⟨(R (R Z1181 u85 85) u95 95),Z2259,Z3318,(R u97 Z4096 97)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1395,Z2604,Z3635⟩,⟨(R u15 Z622 15),(R (R Z1629 u16 16) u31 31),(R u127 Z2850 127),Z3837⟩,⟨(R (R Z966 u67 67) u81 81),Z2070,(R u127 Z3152 127),Z3956⟩,⟨Z1205,(R Z2325 u105 105),Z3363,Z4130⟩⟩,⟨⟨Z400,Z1447,Z2656,Z3716⟩,⟨(R Z694 u16 16),(R Z1770 u33 33),Z2904,Z3876⟩,⟨(R Z1021 u92 92),Z2170,(R Z3200 u61 61),Z4041⟩,⟨Z1228,Z2343,Z3463,Z4160⟩⟩,⟨⟨Z512,Z1503,(R (R Z2722 u55 55) u61 61),Z3762⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u34 Z1917 34),(R (R (R Z2962 u105 105) u113 113) u123 123),(R u97 Z3905 97)⟩,⟨(R u82 Z1113 82),Z2224,(R u127 Z3254 127),Z4063⟩,⟨Z1268,(R u127 Z2411 127),Z3542,Z1268⟩⟩⟩,⟨⟨⟨Z184,Z1341,Z2479,Z3595⟩,⟨Z592,Z1536,Z2788,Z3813⟩,⟨Z922,Z2026,Z3087,Z3936⟩,⟨Z1187,(R (R Z2273 u100 100) u106 106),Z3325,Z4114⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),Z1400,(R (R Z2619 u55 55) u59 59),Z3642⟩,⟨(R u15 Z632 15),(R (R Z1653 u92 92) u95 95),Z2876,Z3849⟩,⟨(R u18 Z972 18),Z2083,(R u127 Z3162 127),Z3960⟩,⟨Z1212,Z2329,Z3395,Z4136⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),(R Z2673 u50 50),Z3726⟩,⟨Z701,(R u34 Z1810 34),(R Z2910 u128 128),Z3882⟩,⟨Z1038,(R (R Z2191 u47 47) u59 59),Z3212,Z4047⟩,⟨Z1235,Z2349,Z3488,Z4164⟩⟩,⟨⟨(R u15 Z519 15),Z1510,(R (R Z2748 u85 85) u113 113),Z3769⟩,⟨Z815,(R u39 Z1959 39),Z2968,Z3912⟩,⟨(R u82 Z1121 82),Z2230,(R u63 Z3265 63),Z4069⟩,⟨(R (R Z1285 u73 73) u81 81),Z2435,Z3553,(R (R Z1285 u73 73) u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),(R Z2486 u128 128),Z3614⟩,⟨(R Z612 u92 92),Z1541,(R (R Z2802 u102 102) u114 114),Z3827⟩,⟨Z935,Z2031,(R Z3094 u59 59),Z3944⟩,⟨Z1192,Z2294,Z3333,Z4120⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),Z1404,(R (R Z2642 u113 113) u123 123),Z3683⟩,⟨Z654,(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2881 u55 55),Z3860⟩,⟨(R u18 Z984 18),(R u34 Z2119 34),(R u127 Z3166 127),Z4030⟩,⟨Z1217,Z2333,Z3432,Z4140⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1494 u85 85) u95 95),Z2691,Z3737⟩,⟨Z713,(R u39 Z1855 39),(R (R Z2933 u59 59) u61 61),Z3886⟩,⟨(R u18 Z1077 18),Z2203,Z3222,(R u97 Z4052 97)⟩,⟨Z1248,Z2358,Z3495,Z1248⟩⟩,⟨⟨(R u15 Z529 15),Z1515,Z2753,Z3789⟩,⟨Z820,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R Z2989 u50 50),Z3916⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2239,(R u63 Z3269 63),Z4076⟩,⟨(R u18 Z1290 18),(R (R Z2458 u16 16) u47 47),Z3572,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
