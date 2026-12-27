import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2569663 : Store4 := (node (node (node (node (node (lf 155655) (lf 66524816023577) (lf 139104933028053) (lf 155655)) (node (lf 12013723795) (lf 126457260597382) (lf 3326245) (lf 12013723795)) (node (lf 8117414157133615939732) (lf 5973401685) (lf 3424633) (lf 8117414157133615939732)) (node (lf 1433647) (lf 132506789404873) (lf 2031736) (lf 1433647))) (node (node (lf 13355901063) (lf 103916399648939) (lf 1024115) (lf 13355901063)) (node (lf 5838921751) (lf 5436448781) (lf 3350935) (lf 5838921751)) (node (lf 532513) (lf 14967087307) (lf 136349106503696) (lf 532513)) (node (lf 62126769446959) (lf 129757540335786) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 9731940491) (lf 139101174472891) (lf 139104060407996) (lf 9731940491)) (node (lf 101715094446217) (lf 132505178579089) (lf 3359063) (lf 101715094446217)) (node (lf 30239724199943) (lf 8389369933) (lf 126454307012636) (lf 30239724199943)) (node (lf 11289920815357093109778) (lf 1974511) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 114908697059465) (lf 869298094524989600) (lf 3457297) (lf 114908697059465)) (node (lf 102814874558611) (lf 14564368595) (lf 3506535) (lf 102814874558611)) (node (lf 12550758539) (lf 16309346531) (lf 105565599039546) (lf 12550758539)) (node (lf 101717107957927) (lf 1990771) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 1204363) (lf 136901614297241) (lf 138555110105300) (lf 1204363)) (node (lf 14161436819) (lf 14027399367) (lf 3440943) (lf 14161436819)) (node (lf 1812127759) (lf 66526426882073) (lf 3219847) (lf 1812127759)) (node (lf 1360113478899417102) (lf 136355080093896) (lf 138552827412566) (lf 1360113478899417102))) (node (node (lf 110511187435657) (lf 103366643826858) (lf 2072701) (lf 110511187435657)) (node (lf 118207768879239) (lf 15906480331) (lf 3473729) (lf 118207768879239)) (node (lf 4362346525) (lf 14832722075) (lf 102264782405656) (lf 4362346525)) (node (lf 12953460911) (lf 200118633341004) (lf 12953460911) (lf 12953460911))) (node (node (lf 3154255887) (lf 12953559197) (lf 3162371) (lf 3154255887)) (node (lf 7969714099905612644488) (lf 1728595) (lf 3318163) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 14832803997) (lf 138548935098396) (lf 127005338427527)) (node (lf 133603213598867) (lf 1958063) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7674638256168252850316) (lf 106115221553312) (lf 3244315) (lf 7674638256168252850316)) (node (lf 12550643867) (lf 14564368533) (lf 3309933) (lf 12550643867)) (node (lf 11745452171) (lf 1612345298024710182) (lf 131953878499386) (lf 11745452171)) (node (lf 828762948696850582) (lf 134706483585203) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 4764803079) (lf 136351858475160) (lf 1693419988130136120) (lf 4764803079)) (node (lf 116558702747794) (lf 15638077641) (lf 3309875) (lf 116558702747794)) (node (lf 157231907782670) (lf 136903762043081) (lf 3383707) (lf 157231907782670)) (node (lf 8781442908838841073806) (lf 16040960171) (lf 136355548954736) (lf 8781442908838841073806))) (node (node (lf 1812062219) (lf 1548349) (lf 8389500989) (lf 1812062219)) (node (lf 819738705199775878) (lf 14027432077) (lf 3178821) (lf 819738705199775878)) (node (lf 88521223381137) (lf 14161633435) (lf 133051108442136) (lf 88521223381137)) (node (lf 132504104607919) (lf 1974509) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 96216999387271) (lf 1581121) (lf 3326211) (lf 96216999387271)) (node (lf 7969822190145161560200) (lf 16309215443) (lf 3514795) (lf 7969822190145161560200)) (node (lf 126456052375686) (lf 1135028616360984732) (lf 131953073193006) (lf 126456052375686)) (node (lf 3825639475) (lf 1657386792527921200) (lf 3825639475) (lf 3825639475))) (node (node (lf 3422724115) (lf 1745101) (lf 3440927) (lf 3422724115)) (node (lf 1286173) (lf 1540279456911474758) (lf 3457393) (lf 1286173)) (node (lf 1400973) (lf 1071984270166999238) (lf 1572928) (lf 1400973)) (node (lf 35737953558581) (lf 133605831098546) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 10134610055) (lf 4094124059) (lf 136905574121688) (lf 10134610055)) (node (lf 5838675991) (lf 15638012041) (lf 3473719) (lf 5838675991)) (node (lf 270365) (lf 136903761928345) (lf 100065222246416) (lf 270365)) (node (lf 1450033) (lf 16040878251) (lf 138555109113976) (lf 1450033))) (node (node (lf 13624270987) (lf 35738221977629) (lf 139104127525053) (lf 13624270987)) (node (lf 84628054252200188107210772) (lf 5436448785) (lf 3342661) (lf 84628054252200188107210772)) (node (lf 88521156264080) (lf 120960373571738) (lf 102265050841116) (lf 88521156264080)) (node (lf 132504104607889) (lf 139104396091597) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 82208726765350394861289480) (lf 1441187618913386528) (lf 3514795) (lf 82208726765350394861289480)) (node (lf 3959660571) (lf 1089988771796639890) (lf 3342691) (lf 3959660571)) (node (lf 163831125205002) (lf 193520221159456) (lf 117659958689846) (lf 163831125205002)) (node (lf 1396146674501828646) (lf 1085498367919587504) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 10134659219) (lf 127008023060679) (lf 3178789) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 999917878962176150) (lf 3309941) (lf 85837127663781805736280076)) (node (lf 1548429) (lf 1908841) (lf 1753174) (lf 1548429)) (node (lf 66524279136281) (lf 13724936101522781667380) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 141838208024582) (lf 94300641405253634983526424) (lf 138555110105330) (lf 141838208024582)) (node (lf 14161207443) (lf 5436416071) (lf 3162411) (lf 14161207443)) (node (lf 8117414157133615939724) (lf 5973401673) (lf 3449251) (lf 8117414157133615939724)) (node (lf 26941189316623) (lf 136904835915977) (lf 2064508) (lf 26941189316623))) (node (node (lf 13356032135) (lf 103916399648923) (lf 1024059) (lf 13356032135)) (node (lf 100615582834835) (lf 6241755149) (lf 3375425) (lf 100615582834835)) (node (lf 2214830105) (lf 14967087259) (lf 138548129792016) (lf 2214830105)) (node (lf 62125695688721) (lf 130857051963562) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 10537246859) (lf 12685107357) (lf 1139544861982818492) (lf 10537246859)) (node (lf 119309428007061) (lf 132505178546321) (lf 3424599) (lf 119309428007061)) (node (lf 56628540203047) (lf 6241755165) (lf 131951865233436) (lf 56628540203047)) (node (lf 102816619585683) (lf 16175194343) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 6493974569610265067656) (lf 106115490054320) (lf 3490065) (lf 6493974569610265067656)) (node (lf 10537361555) (lf 16443416787) (lf 3539303) (lf 10537361555)) (node (lf 1532075) (lf 16242229475) (lf 1523770) (lf 1532075)) (node (lf 101717107957911) (lf 7718199347) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 9799024774) (lf 136902151184537) (lf 2039929) (lf 9799024774)) (node (lf 46731190542357) (lf 14564270279) (lf 3457327) (lf 46731190542357)) (node (lf 157232310468630) (lf 8120901657) (lf 3277179) (lf 157232310468630)) (node (lf 1360113478899384334) (lf 136355549880520) (lf 133056342933606) (lf 1360113478899384334))) (node (node (lf 109960827576454) (lf 103366643826842) (lf 8389566557) (lf 109960827576454)) (node (lf 118209782161559) (lf 13758980237) (lf 3506497) (lf 118209782161559)) (node (lf 2214797329) (lf 14967005387) (lf 105563317338136) (lf 2214797329)) (node (lf 11879702673) (lf 200119438647372) (lf 11879702673) (lf 11879702673))) (node (node (lf 3154239499) (lf 16980123837) (lf 3195139) (lf 3154239499)) (node (lf 7969822190145161576596) (lf 1522279351851835410) (lf 3375457) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 16980353229) (lf 100067235512366) (lf 127005875298439)) (node (lf 102266796662930) (lf 16040911023) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 7674638256168252850312) (lf 178126521466952) (lf 3391773) (lf 7674638256168252850312)) (node (lf 12550627475) (lf 16443482325) (lf 3285391) (lf 12550627475)) (node (lf 12550758539) (lf 128108608643271) (lf 133053390143546) (lf 12550758539)) (node (lf 101167352037526) (lf 134156727894226) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 4765048839) (lf 1531963) (lf 1693419987324829752) (lf 4765048839)) (node (lf 1237015) (lf 14027399305) (lf 3326259) (lf 1237015)) (node (lf 1318945) (lf 119311441666201) (lf 83572547584016) (lf 1318945)) (node (lf 1071953480082866318) (lf 15906660555) (lf 138554572243056) (lf 1071953480082866318))) (node (node (lf 2885804043) (lf 35738222026805) (lf 8389369917) (lf 2885804043)) (node (lf 963853893275631750) (lf 15906611405) (lf 3195205) (lf 963853893275631750)) (node (lf 106113677893785) (lf 122060556353738) (lf 136349643374616) (lf 106113677893785)) (node (lf 12953460881) (lf 16980484301) (lf 12953460881) (lf 12953460881))) (node (node (lf 79174434898054) (lf 35738222010417) (lf 3350935) (lf 79174434898054)) (node (lf 1269787) (lf 14430134419) (lf 3539297) (lf 1269787)) (node (lf 3825541159) (lf 1827031) (lf 102266795671606) (lf 3825541159)) (node (lf 7852171315) (lf 1657386792259289136) (lf 7852171315) (lf 7852171315))) (node (node (lf 5570224147) (lf 14228750536) (lf 3473695) (lf 5570224147)) (node (lf 33537051025421) (lf 1540279456911474710) (lf 3482023) (lf 33537051025421)) (node (lf 1941675) (lf 1071984270166999206) (lf 133053792796736) (lf 1941675)) (node (lf 35737953558569) (lf 2007157) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 11208351879) (lf 3959840811) (lf 136905574121656) (lf 11208351879)) (node (lf 47832447000599) (lf 1679563) (lf 3506487) (lf 47832447000599)) (node (lf 4362346521) (lf 977398781112287384) (lf 105562780467216) (lf 4362346521)) (node (lf 35737416622121) (lf 130857723248842) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 11476885643) (lf 68723839311901) (lf 139104597410012) (lf 11476885643)) (node (lf 84628054252200188107210760) (lf 7583965257) (lf 3211591) (lf 84628054252200188107210760)) (node (lf 105563922071696) (lf 122059885199514) (lf 105563585773596) (lf 105563922071696)) (node (lf 1466419) (lf 16980517101) (lf 1466419) (lf 1466419))) (node (node (lf 82209907429036952849072140) (lf 1441187618644951072) (lf 3547567) (lf 82209907429036952849072140)) (node (lf 3959644179) (lf 6241820755) (lf 3359079) (lf 3959644179)) (node (lf 12550791339) (lf 193519952724000) (lf 133053121708086) (lf 12550791339)) (node (lf 1396146674501828630) (lf 1085498367919390896) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 12013707411) (lf 118210990497927) (lf 3195173) (lf 12013707411)) (node (lf 121506840682651) (lf 999917878962077846) (lf 3342709) (lf 121506840682651)) (node (lf 1941693) (lf 66528037642343) (lf 1884262) (lf 1941693)) (node (lf 35737953542169) (lf 139104933028083) (lf 35737953542169) (lf 35737953542169))))) (node (node (node (node (lf 1138823) (lf 106115288719513) (lf 136355885498580) (lf 1138823)) (node (lf 12013756563) (lf 7047028807) (lf 3244331) (lf 12013756563)) (node (lf 8117414155484147122316) (lf 8120901719) (lf 3539321) (lf 8117414155484147122316)) (node (lf 11142049619144025096206) (lf 136905372803273) (lf 133055269191766) (lf 11142049619144025096206))) (node (node (lf 9740205152083657170950) (lf 103916399583387) (lf 942139) (lf 9740205152083657170950)) (node (lf 118207768879251) (lf 14027432139) (lf 3408193) (lf 118207768879251)) (node (lf 35736342732817) (lf 14832787659) (lf 85772107743256) (lf 35736342732817)) (node (lf 35737416572945) (lf 1941613) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 10537279629) (lf 16980091067) (lf 1958111) (lf 10537279629)) (node (lf 119309428072601) (lf 131955422757064) (lf 3490135) (lf 119309428072601)) (node (lf 100617059360903) (lf 8389369885) (lf 133051376877596) (lf 100617059360903)) (node (lf 133603213631667) (lf 16175194287) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 7674566190327676371080) (lf 106115490054304) (lf 3490073) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 14832836821) (lf 3342697) (lf 102814874558603)) (node (lf 102816082649227) (lf 1892455) (lf 117660227125306) (lf 102816082649227)) (node (lf 101167352135846) (lf 134706483716307) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 1105927) (lf 105565532897432) (lf 1693419988130267224) (lf 1105927)) (node (lf 86321931657363) (lf 15638012103) (lf 3506479) (lf 86321931657363)) (node (lf 157232310468622) (lf 136903762043093) (lf 3391869) (lf 157232310468622)) (node (lf 1360112928808026126) (lf 16040960227) (lf 136354877866086) (lf 1360112928808026126))) (node (node (lf 109961364447366) (lf 103366643761306) (lf 8389566525) (lf 109961364447366)) (node (lf 118209782145171) (lf 14832771277) (lf 3522881) (lf 118209782145171)) (node (lf 4362346521) (lf 14967005339) (lf 1245208) (lf 4362346521)) (node (lf 16174686383) (lf 16980517101) (lf 16174686383) (lf 16174686383))) (node (node (lf 3154239495) (lf 139101174472861) (lf 3227907) (lf 3154239495)) (node (lf 7969822186296669536392) (lf 133605092925651) (lf 3440993) (lf 7969822186296669536392)) (node (lf 100067236438150) (lf 14832738461) (lf 105564793733166) (lf 100067236438150)) (node (lf 133053122240658) (lf 62129722499121) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 7674638256168252833928) (lf 1679561) (lf 3359007) (lf 7674638256168252833928)) (node (lf 12550627467) (lf 16443416725) (lf 3375473) (lf 12550627467)) (node (lf 1450155) (lf 128108608643239) (lf 136351925076026) (lf 1450155)) (node (lf 100617260679318) (lf 134156727894194) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 9597689991) (lf 4094124083) (lf 136905641238745) (lf 9597689991)) (node (lf 1677910035) (lf 15638143177) (lf 3359031) (lf 1677910035)) (node (lf 2214830097) (lf 136903762043033) (lf 85771570872336) (lf 2214830097)) (node (lf 1071953480082833550) (lf 15906463915) (lf 136355683172466) (lf 1071953480082833550))) (node (node (lf 10403045515) (lf 35738222026781) (lf 68727329235005) (lf 10403045515)) (node (lf 963870385950048390) (lf 1712209) (lf 3260741) (lf 963870385950048390)) (node (lf 106113677893777) (lf 122060556353690) (lf 138548666662936) (lf 106113677893777)) (node (lf 16174817457) (lf 2072813) (lf 16174817457) (lf 16174817457))) (node (node (lf 95667109314694) (lf 1441187618913452080) (lf 3449251) (lf 95667109314694)) (node (lf 1946378259) (lf 133605092909203) (lf 3162467) (lf 1946378259)) (node (lf 3825541129) (lf 6241853521) (lf 105565330604086) (lf 3825541129)) (node (lf 7852204085) (lf 132506789224625) (lf 7852204085) (lf 7852204085))) (node (node (lf 3422773267) (lf 1630279) (lf 3490079) (lf 3422773267)) (node (lf 51131384569883) (lf 1540279456911376406) (lf 3506545) (lf 51131384569883)) (node (lf 1548465) (lf 1071984270166769830) (lf 136352327729216) (lf 1548465)) (node (lf 35737953558553) (lf 68727597867123) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13355835527) (lf 3959840795) (lf 136905573990584) (lf 13355835527)) (node (lf 5838659603) (lf 1663115) (lf 3522871) (lf 5838659603)) (node (lf 270361) (lf 1117012018828214424) (lf 1179664) (lf 270361)) (node (lf 62125695688745) (lf 130857723248810) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 13624369291) (lf 12953559227) (lf 139104597409980) (lf 13624369291)) (node (lf 101715094462613) (lf 5436416017) (lf 3277139) (lf 101715094462613)) (node (lf 19596214312) (lf 1810525) (lf 1277980) (lf 19596214312)) (node (lf 32439284441139) (lf 16175177933) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 82209907429036952849072136) (lf 106115557105825) (lf 3383707) (lf 82209907429036952849072136)) (node (lf 3959644171) (lf 7852499029) (lf 3424615) (lf 3959644171)) (node (lf 11745452171) (lf 1859683) (lf 136351656640566) (lf 11745452171)) (node (lf 1396146674501730326) (lf 1085498367650955440) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 14161191059) (lf 127008023044231) (lf 3227941) (lf 14161191059)) (node (lf 121508719763613) (lf 999917328870719638) (lf 3252619) (lf 121508719763613)) (node (lf 1941645) (lf 13282196226605859799080) (lf 1966192) (lf 1941645)) (node (lf 66524816023605) (lf 136905641320661) (lf 66524816023605) (lf 66524816023605))))) (node (node (node (node (lf 1204359) (lf 136902151184567) (lf 138554908754132) (lf 1204359)) (node (lf 14161240211) (lf 5973286921) (lf 3359023) (lf 14161240211)) (node (lf 8117414157133615890572) (lf 5973401625) (lf 3187075) (lf 8117414157133615890572)) (node (lf 1360113478899417126) (lf 131957033582792) (lf 136353804124246) (lf 1360113478899417126))) (node (node (lf 84122371432583) (lf 102816351084699) (lf 207816020082746) (lf 84122371432583)) (node (lf 100615582834823) (lf 14832738507) (lf 3440961) (lf 100615582834823)) (node (lf 2214830097) (lf 14832787611) (lf 100065759117336) (lf 2214830097)) (node (lf 62126769446929) (lf 68727060930637) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 1171471) (lf 139100906021021) (lf 1949918) (lf 1171471)) (node (lf 6789122479188201341064) (lf 114912656949392) (lf 3539287) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 16980353237) (lf 136349911810076) (lf 127005875364007)) (node (lf 133602945163411) (lf 1958119) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 7674638247921714299016) (lf 106115489988768) (lf 3522841) (lf 7674638247921714299016)) (node (lf 10537361547) (lf 16443449557) (lf 3244397) (lf 10537361547)) (node (lf 12550791339) (lf 1612345848116297766) (lf 126456320278586) (lf 12550791339)) (node (lf 101167352135830) (lf 134706483716275) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1006706695) (lf 136352328261814) (lf 1693419988130267192) (lf 1006706695)) (node (lf 117108525703317) (lf 14564335817) (lf 3522863) (lf 117108525703317)) (node (lf 157232310435854) (lf 119311441764505) (lf 3416479) (lf 157232310435854)) (node (lf 1071953480082866342) (lf 16040960203) (lf 138553901154406) (lf 1071953480082866342))) (node (node (lf 1006739467) (lf 102816283967642) (lf 8389501021) (lf 1006739467)) (node (lf 118209782145159) (lf 15906513101) (lf 3547567) (lf 118209782145159)) (node (lf 4362346513) (lf 14966939803) (lf 117657945423896) (lf 4362346513)) (node (lf 106114751783057) (lf 16175177933) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 96216999387275) (lf 16980091037) (lf 3293443) (lf 96216999387275)) (node (lf 7969822190145161576584) (lf 16309199059) (lf 3490145) (lf 7969822190145161576584)) (node (lf 126455515504774) (lf 16980353181) (lf 1425454) (lf 126455515504774)) (node (lf 133053390676114) (lf 62129454063665) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 1812111379) (lf 1745097) (lf 3408159) (lf 1812111379)) (node (lf 837755303000948874) (lf 1761367) (lf 3441009) (lf 837755303000948874)) (node (lf 1548459) (lf 131407143526567) (lf 138550948364346) (lf 1548459)) (node (lf 1515577) (lf 134156727763122) (lf 1515577) (lf 1515577)))) (node (node (node (lf 11208302727) (lf 4094124075) (lf 136905641238713) (lf 11208302727)) (node (lf 3691192343) (lf 14564270217) (lf 3424567) (lf 3691192343)) (node (lf 4362346525) (lf 136903762026649) (lf 95667175669776) (lf 4362346525)) (node (lf 1071952929991475342) (lf 16040878283) (lf 138554706460786) (lf 1071952929991475342))) (node (node (lf 11476787339) (lf 68723839311931) (lf 14020088509751603462204) (lf 11476787339)) (node (lf 1253401) (lf 7583965261) (lf 3293509) (lf 1253401)) (node (lf 106113677861009) (lf 122060556288154) (lf 100066027552796) (lf 106113677861009)) (node (lf 16174686353) (lf 1941709) (lf 16174686353) (lf 16174686353))) (node (node (lf 44533509398541) (lf 1441187618913452064) (lf 3482023) (lf 44533509398541)) (node (lf 1946378251) (lf 16309182611) (lf 3260771) (lf 1946378251)) (node (lf 1400875) (lf 193520221224992) (lf 1490998) (lf 1400875)) (node (lf 1499191) (lf 1085498367919587536) (lf 1499191) (lf 1499191))) (node (node (lf 5570256915) (lf 1468229558448218118) (lf 3522847) (lf 5570256915)) (node (lf 85835946946058649289785356) (lf 999917878962176198) (lf 3539313) (lf 85835946946058649289785356)) (node (lf 1941681) (lf 1071983720075411622) (lf 138551351017536) (lf 1941681)) (node (lf 66524816023607) (lf 13724918087124272185396) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 11208417415) (lf 3959775259) (lf 136904768684216) (lf 11208417415)) (node (lf 5838659591) (lf 7315529805) (lf 3211577) (lf 5838659591)) (node (lf 270353) (lf 14967087315) (lf 131951059927056) (lf 270353)) (node (lf 35737416622097) (lf 130857723052202) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 13624500363) (lf 106115557187741) (lf 139104597278908) (lf 13624500363)) (node (lf 101715631349909) (lf 7583965201) (lf 3342675) (lf 101715631349909)) (node (lf 1368103) (lf 6241820701) (lf 117658213859356) (lf 1368103)) (node (lf 32439284424723) (lf 16980484301) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 88520417992841) (lf 106115288670369) (lf 3211529) (lf 88520417992841)) (node (lf 10404224881745549475850) (lf 7852433429) (lf 3457383) (lf 10404224881745549475850)) (node (lf 1433771) (lf 23757471843) (lf 138550679928886) (lf 1433771)) (node (lf 1396146124410372118) (lf 1085497268139327664) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10403111059) (lf 117661167575174) (lf 3309861) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 1777753) (lf 3375481) (lf 6936696433977169445004)) (node (lf 1062952877965000844) (lf 136905372803303) (lf 1982578) (lf 1062952877965000844)) (node (lf 66524816023593) (lf 139104664576213) (lf 66524816023593) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15322cdc2d105ed 0x146a2a6c1a3034e 0x145e2a685170342 0x6222a6c28f04e5) (w 0x144426d459d8092 0x167e288846c89b7 0x168e08585a18946 0x128a244c5030911)) (q (w 0x116c25645a58a22 0x96c22c84aa895b 0x34c11545a788ea 0x16ae28185008b53) (w 0x140c27745ad894e 0xd841b844ef8a02 0x16c618982728b5f 0x13322d9c511090d))) (q (q (w 0xd6c280c5010a06 0x4841ad45b58822 0x16e61bd840c8b6f 0x43c2ddc59f0995) (w 0x16fe28884fe8b7b 0x121a2e0c5110995 0x16fc24a45a58b4a 0x170e152854c8b7f)) (q (w 0x139a23bc45b08ed 0xeae1d5847d09fa 0x61a231c4d108c5 0x55c116447d8286) (w 0x4340c480d309cf 0x117622e846d090e 0x96a236c1c50451 0x13cc23944878342)))) (q (q (q (w 0x2a417d45c58916 0x17260e4800a8b8f 0xbea0ecc1f703b1 0xe7a2e5c289051e) (w 0xec42e6c1930072 0x4322e7c15f035a 0x8c42d445d18b8a 0x5bc0b9843c8b53)) (q (w 0x17561d683d68ba7 0x175e12c85a1021d 0x12ac2ecc4d1099d 0x115622a84968bb7) (w 0x9a22eec5bb06b1 0x12e22efc26502ea 0x1786240826b08a6 0x92c220817704cd))) (q (q (w 0x16c618785b08bc7 0x122a2f2c5db04b1 0x12a40c5848b88ae 0x17a628884948bcf) (w 0x128a2f5c5ad0821 0x17be0ee85ed8bd2 0x7742f8c4590935 0x140c26145f388ea)) (q (w 0x17d617a84710987 0x11c2260c5110981 0x17c40ef451188aa 0x1fc05a45f788ea) (w 0x116e22d848e816b 0x99a0aec15d0325 0x17e6125848f8352 0x14322fdc34b04e5))))) (q (q (q (q (w 0x116423a450d8a1e 0x127c284847a88b3 0x114c2404475827a 0xfec20e4453827a) (w 0x98c0b6822888f7 0x5940054481847a 0x17f616982f8893f 0xe721d5c3ab0279)) (q (w 0xfec20c45ff86c2 0x122624484968c03 0x125e12581b504cd 0x15062b382350a81) (w 0x80a301c5a7021d 0x1714087420388ea 0xa441c444758316 0x79a1c4c3db07b2))) (q (q (w 0x13c2302c0a30386 0x5ec1cf460788ae 0x67c12d460982de 0x1226244818c8c17) (w 0x11e4224c5070891 0x103a306c13d0006 0x169412c460f86f2 0x16fc20946118312)) (q (w 0x7dc299461383ba 0x8c4273461583ea 0x185e0fc841089cf 0x126230cc14306d1) (w 0x7dc12d449988ae 0x18761bd84128c37 0x12a230fc3ad0739 0x10ea22bc4f108ae)))) (q (q (q (w 0xd1c2fd44f1875a 0x76a310c3330bf7 0x8b2311c2570bda 0x5d40c94625864e) (w 0x126426f462782de 0x137e202843a8933 0xf5a16cc2e305b1 0xbac22046298702)) (q (w 0x18b6120843e8c57 0x145c2a8819f0a3d 0x147e0fc85748a2f 0x13722a8c2d10675) (w 0x8c17e44dd8a06 0xb941394503803e 0x18c618484108c5f 0x1062319c379083d))) (q (q (w 0xa7419d4635870e 0x18e60a781ec8c6f 0x12c231dc45503b5 0x112613580030892) (w 0x1832258c3ef0afd 0x3fa0dec1bd037e 0x992021c0430492 0x7140f641bf8422)) (q (w 0x18f60e2822e8c1b 0x4f231fc23d0459 0xb9c21d45e18bc2 0x17962f283568c83) (w 0x13d2321c2bf06b5 0xb4417c44f589a2 0xd2c14d83368c8b 0x171e2d885c68c8f)))))) (q (q (q (q (q (w 0xb3c19a82eb07d5 0x192e18383568c93 0x193617e828b05f1 0x152e2a580490a31) (w 0x10ea2ffc3c70bfd 0xcd2327c43f02f6 0x42a153c33b054e 0x7141f846518132)) (q (w 0xa4414483748ca7 0x76c288810e8cab 0x196611d82568caf 0x95a1f4c3e90809) (w 0xdfc1ee45eb8bd6 0x99232ec4450cb7 0xde41ee465f8266 0x198e2dd835a8cc3))) (q (q (w 0x3640854665821a 0x26418385f48ccf 0xecc1cd46698ca2 0x133e27a84ce8cd7) (w 0x131227ac29d0745 0x76a2f8c1db0be2 0x19b608585118a22 0x19be26984770ca1)) (q (w 0x42a331c6630215 0x5ac31e45f58bea 0x19ce11f865e8ce3 0x9aa33ac6090451) (w 0x170424a44b98972 0x131224ac1db06ae 0xa0417b44c589a2 0x134c25686588b83)))) (q (q (q (w 0x1276257849c8cef 0x8617b802105f1 0x170233cc49d03bd 0x7c0a745c18042) (w 0x42a33dc1e503ce 0x130c179467d8142 0x8c13f467f899a 0xdfc20c468186e6)) (q (w 0x1a161fd843a8d07 0x12dc13546878bf6 0x1a2614d8332896f 0x7aa345c40907d5) (w 0xa6c31045038a06 0x1a3e280840c8d1b 0xcca348c3c1088d 0x2840ed469385ca))) (q (q (w 0x1a5e1cb83328d2b 0xd5a1a3c3470875 0x16b412b46778cee 0x20400546998826) (w 0x1a761bf83d68d37 0x1a7e0f3801f03c9 0x154203dc07b0121 0x94428b455186a6)) (q (w 0x173e1e285ce8a2f 0xa227c44f0005 0x112c001445188a2 0xe22680028897) (w 0x4f2226c4790279 0x12cc135413d88fe 0x9ae25a826a88f3 0x11aa213c50b084d))))) (q (q (q (q (w 0x13cc230446b8a1e 0x1196268846488c3 0x1352233c4af08cd 0x141c241447f8a0e) (w 0x112e284844a8907 0xa23cc50908f1 0x13ac26b400389fa 0x9ae275826a895f)) (q (w 0x12da227c4c9089d 0x128424944b38992 0x114625084508927 0x19a21f4c2e307d1) (w 0x5c0a744a1823a 0x12d600d81ec802f 0x18e225bc23504ad 0x8aa264c0070106))) (q (q (w 0x135611784d182de 0xfc2248c44f0921 0x111a26bc3ed05c6 0x27422844eb8786) (w 0x1a0a279c10f013e 0x92413344fd87fa 0x142620483ee8a0f 0x104a26cc45109b1)) (q (w 0xde4285c25b0b5a 0x143e1ed83d70332 0x18f22d6c2410881 0xe8a268c1c509a2) (w 0x6c005463d82e6 0xea425984e88cd3 0x13a603f800a8753 0x1782350c0a90015)))) (q (q (q (w 0x100432743a7874e 0x1a96200843a8d47 0xbf2264c0890991 0x4a42f246a7803a) (w 0x190617286408d53 0xf5a1c0c38106e1 0xf62355c28d0512 0x16ba356c3db0522)) (q (w 0xd841cd45af878e 0x7541fc46af878e 0xb2a0eac40d0826 0x1ce17882f500e6) (w 0xbc61d7829b0735 0x1752155c2ab00c9 0x5bc1ce43af8782 0x1ac62ed83568bab))) (q (q (w 0xd4c22346b384ae 0x1ade07385508d6b 0x18da35cc0ab0c89 0xf1c223463781da) (w 0x1af614e83368d77 0x1afe1bb828d06e5 0x8b2360c2450881 0x91411546c38482)) (q (w 0x19fe33f83568d8b 0x8aa363c1730459 0x8d435446c981d2 0x17762ee810a8d53) (w 0xebe1478295075d 0x8b2365c3530d21 0x8b2072c16b01ca 0x1b3e11e86cd82c6))))))) (q (q (q (q (q (q (w 0x242368c1c503c9 0x1e606780d100f2 0x9ca068c34506b1 0xe6a1a4c34d0692) (w 0x81c131463d8c7a 0x1b560e781ec8da7 0x9ca36bc38504e5 0x9ca186c311061a)) (q (w 0x9a236cc319062e 0xab42a646db8416 0x82c20f42ad85ca 0x1b7611b82568a9b) (w 0x19aa36fc24d0881 0xed4360466b8536 0x8b404281cc8d83 0xd8a371c2290dc3))) (q (q (w 0x70c0f646e5878e 0xed412784408dcf 0x1bae0b182288dd3 0x6dc1ef46ed838a) (w 0xacc15483328ddf 0x1bc61a586848567 0xb441a982b30619 0x1bce0e2822a8567)) (q (w 0x1bc237ac3b50d09 0x18a159c30d0566 0xeec21e46f1808a 0x1be611e82628def) (w 0x10f237dc1c50cf5 0x1a8c13946fd876a 0x17ec35282728d47 0x43406b84f28d4b)))) (q (q (q (w 0xfa61f4844289e7 0x43a221c50106ad 0x4d413245018142 0x12cc27c83f68dff) (w 0x1c060d9826687ef 0xbe2338c0ed0ce1 0x9ca381c2d5015a 0xebe1d683af0c82)) (q (w 0x13e2320c1c9045d 0x1a3c1ad44f98966 0x9c41dc84de8d1f 0x133e26783d284e3) (w 0x17aa26fc2bf0c86 0xab420c43f587ea 0xb9c20347058876 0x133e267835a8e0f))) (q (q (w 0x20e00f80830015 0x19da384c1570311 0xd142f24677868a 0x8042ae470b8476) (w 0x1c3e1b083a28e1b 0x1aca388c4230aa5 0x1132359c30b0402 0x7ec12b419b8336)) (q (w 0x3a411641fb8466 0xb9c17083ea8467 0x1c4e0b3822c85c3 0x65a38ac36105c1) (w 0x7520cbc19502da 0x6cc28341d589f2 0x1c5e0e4822a89f3 0x142e0d0837b0a15))))) (q (q (q (q (w 0x1c6611680850451 0xcd238dc17507b5 0x4fc0c5471d8bf6 0xbdc04182fa8e3f) (w 0xde409f86128107 0xe221b8c37106ee 0xa941634613835a 0x17be2f7825a8e43)) (q (w 0xa02391c1cb07e1 0xa0617e82f90516 0x1c8a392c2d107e1 0x7d42f7472785a2) (w 0x8d409282588bdf 0x1ca60a786d4824b 0x61a226c4830899 0xe5c34944838b4a))) (q (q (w 0x6c00e83768b4b 0x9e613c82fa8d27 0x1c72395c3090b71 0xe82396c273059e) (w 0x10ec21e83250442 0x189621c86248e5f 0x1cc61d18445066d 0xe3e1c7832b088d)) (q (w 0x189421f82230e61 0x111c18f843e8447 0xe3c11183910442 0xfac04481cb0e5e) (w 0xe8a110c3fb07da 0x1472111c39d0552 0xa541c342a98092 0xe3e05082f2863f)))) (q (q (q (w 0x14f21c8c11f0a35 0x1cbe2b1862581b2 0xe72398c34506ad 0xe42399c3c10762) (w 0xb441f543918242 0x1cde23b810c8e6b 0xe7439cc17b0459 0x63c01a86688e77)) (q (w 0x8b438c86698326 0x19a239ec15b0e33 0xbac202466981d6 0x1d06220873f887a) (w 0x1d0e0a280a703d9 0x135e1f684d70811 0x10423a2c3c5031d 0x1afc13f44438886))) (q (q (w 0x1d1e1b0837284ff 0x9141da873f0d81 0x1d2612286e28e7f 0x1102202c62b0809) (w 0xf14309462b82e6 0xed41ce46138776 0x8b23a5c3c902be 0x100a3a6c15b0c4e)) (q (w 0xafc2be4403880a 0x10161d683d8857f 0xdd23a7c2d50501 0x5cc2d64375878e) (w 0x1d4e1fd843c8ea3 0x1d5617c80210161 0x111400c801f0329 0x1d5e0f581e50d36)))))) (q (q (q (q (q (w 0x1cf23acc5fb0881 0x5ec0bb873d8792 0x1d760af87328eb7 0x3223afc37b07a1) (w 0x8ca3b0c1370052 0x9041314763848e 0x18a61e186288ecb 0x1d9e1bf83c307b1)) (q (w 0x4e23b4c3c10d59 0xe142fd476b869e 0x1dbe16185fa8edb 0x16ba3b8c2c304e5) (w 0x17fa3b9c2950516 0x1dd61fd83b50ba6 0x14ca3bbc2910715 0x14ba3bcc305060e))) (q (q (w 0x1de63bc85870616 0x14b43bdc3070af1 0xa6614c80668efb 0x170617b828d0b81) (w 0x6a43bfc24b04c5 0xde01b818e8f03 0x17323c1c3c9088d 0xdc0ca45cd82d2)) (q (w 0xbdc146841e806f 0x1e1e19e83348f0b 0x1e26105823f04c9 0x166a3c5c0d90a6d) (w 0xf04178459b86a6 0x1a761e1869c85e3 0xd1a3c4c1330f11 0xf04202434787fe)))) (q (q (q (w 0x10161e485cc87ff 0x1c2a188c3110f09 0x4b435945cd8252 0x1ace08c8548825b) (w 0x3ba353c0190d4d 0x1a02385c005000e 0x98a340c5af06c2 0x108c2c447858422)) (q (w 0x1e3600c81ea8b13 0xdce1b986bf0715 0xdda045c08b0bc1 0x1fc058427f84fe) (w 0xe2e0af874486ef 0x8aa3a2c0fb0271 0xeec220478f80fe 0xeec20186f68f23))) (q (q (w 0x1e4e0b982288def 0x103a3cac1a90df1 0x8fc119440f86f6 0x1e5e16880208467) (w 0x9923ccc0e9066d 0x3b4117479b847a 0x1e7e121822c8f3b 0x1b961cf86e50741)) (q (w 0x714368801f03cd 0x1e861a982fc8da3 0xbe417e828b0c5d 0x58c236873e8c5f) (w 0xa2c18e47a3847a 0x1e9e05380cc8f4b 0x107a3c6c01b0f19 0x101a148c291051e))))) (q (q (q (q (w 0x5dc1ce4407838a 0x1e1e16487868f53 0xee01d803f0aa1 0x178201fc5e704a9) (w 0xa8c0aa82870602 0x17412d85b706b2 0x118425184cb00b6 0xb1a02ec4730b3e)) (q (w 0xa1e1ec83dd0772 0xa8e2bd81430aad 0x100413983b90eb1 0x7ac0538138858f) (w 0x92c0da826288c3 0x179e1fd841a8bc3 0x187a3d5c2c104e5 0x90421e461f8782))) (q (q (w 0x28404b852e8f5b 0x99c3b7876a8a5f 0x82c21e841707be 0xeec12581b50bc2) (w 0x105e1dd824b0882 0x48e09381230a25 0x49e29480990ac9 0x14bc29380990ab1)) (q (w 0x15740a1858c8a5f 0xa9c31783348ab3 0x166a2c6c35305a2 0x166a146c28d052a) (w 0x772144c289051e 0x12641b3459b8142 0x18be0d082588933 0x180a350c0a50d41)))) (q (q (q (w 0x13ea301c19f0092 0x18401544938926 0x6bc133402b8526 0x8a40f0818e80c3) (w 0x13ee0b0846c83c3 0x2a3b5c1c507dd 0xcc0ac476f81da 0xd9a3d7c1870316)) (q (w 0xdfc20d47b18286 0x14fe06c853e8f67 0x111a3dac1330a0d 0x6a43da43c5878a) (w 0x1b6427e82728f6b 0x13f632e82c10586 0x1102307c3f30c1d 0x1ab42fd465d876a))) (q (q (w 0x54221cc4390f6f 0x167c08641518036 0x167c10e810a8f73 0x11c410a863a8f77) (w 0x10942c242158216 0x5f408245858aca 0x1ef604681008c77 0x1d4a3dfc3fb087d)) (q (w 0x16242b247c1876a 0xda4142837c8b13 0xd84110428586ce 0xf0c32a862886d3) (w 0x18a61a387aa86fb 0xe2232ac3db0d5a 0x113a3d5c3ad0782 0x72a3e1c04d0096)))))))) (q (q (q (q (q (q (q (w 0xd3c37440898112 0xeb41e083da8f8b 0x1f260af839e8f8f 0x1f2e0b68177073d) (w 0xf6c1ee83bd0dad 0xb061608770877b 0x1c7c0f543bd877a 0x175c25180930b66)) (q (w 0xdc3ab46d784b2 0x1d5e1a78440806f 0x2a3b8c6ad0eb1 0xc8434247cd8146) (w 0x1f3e1da815f073e 0xc7e23d831f0bcd 0x1bda3e7c7cf088d 0x5bc3ac47d182de))) (q (q (w 0xe9434247d38d5a 0xde42f283d1067a 0xe9623d85e705fe 0x156a319c63307a5) (w 0x95a0ecc57303b2 0x7dc29b457383ee 0x124624881c08fab 0x10422f5c42b0bd5)) (q (w 0x1f5e27f8257086a 0x4ec07481670f3d 0x186e0cf861a8fb3 0x139e12c84e70311) (w 0x1f6e251859f0a01 0xaa43ed861b0ae1 0x1f642a785810aae 0x16f41ad461b8226)))) (q (q (q (w 0x55c09f81848fb3 0x34c049822d03d6 0x964086810f0462 0x616256845b08ee) (w 0x10361bc842b0819 0xdc0a2849f0f3d 0xf7222dc0e90c0a 0xd6c15a82bf081a)) (q (w 0x614269850506ae 0x103622d854f033e 0x6540c98145093d 0x103402382a90a9e) (w 0x10362c085710c0a 0x160a01bc145006d 0x5b43cf440d881a 0x127e210857e88b7))) (q (q (w 0x103620680e908b5 0x10343edc3050b01 0x186e089813b0c36 0x104412b843506ad) (w 0x16ac25184cb086b 0x10d23eec4710b3e 0x17a42ec84a309fe 0x186c28e44358936)) (q (w 0x1f7e121822a8c37 0x90c3cf81710209 0xd5a082c13b01d2 0x2fc08241718fb6) (w 0x3d412b40bf8c36 0x1764251867d06ae 0x3d624d85e908b2 0x3ac32084210ab5))))) (q (q (q (q (w 0x762082c1f70016 0x8c40dd83f50b92 0x2a0ecc22d045e 0x10d40ec83f581d6) (w 0x144027813f020a 0x6ac0ad8193031e 0xf742c94105860a 0x96c1bc83cf0332)) (q (w 0xad42d584a30826 0x42c33184710b3e 0x416082858283b3 0xf7605f81130b02) (w 0x37e001846901bd 0x42c0a0804b00ea 0x5062cd81db021e 0x2843ee84350cee))) (q (q (w 0x11a6182855703ee 0x76c06981bb09a9 0x7dc05080f503b2 0xc14234855f0a92) (w 0xf742a785810426 0x2fc09881130ae2 0xf760d5819283b3 0x15122adc165009e)) (q (w 0x17140c645458842 0x55c2e2c10f031b 0x79c117813f0126 0x5ec36341e583ca) (w 0x8b414e8608845f 0xd8c39d461b82d6 0x29c0f5814b02c6 0x1814268861b0016)))) (q (q (q (w 0x52c1b183a28c83 0x29c0f381eb044e 0x3b4197800b0da2 0x1652320c6050c82) (w 0x19040ec45958842 0x7bc33b853c83b3 0x1b323cfc571060a 0xf6a3edc2570462)) (q (w 0x1e7c2c1422f845e 0xa8401784488f3f 0x43407c809f013a 0x71426a80d30216) (w 0x17641ac820f0b2a 0xc0c180859f08d6 0x19dc25184a50956 0x151c32c83450476))) (q (q (w 0x7bc3cf85750b32 0x44c05f813103b2 0x79c053876e805f 0xcbc33a40bf8c0a) (w 0x6542a741d982c6 0x664023813f0306 0x1d603a84908307 0xd641e6829f0751)) (q (w 0x90c3664195886e 0xaa40b3854e8753 0xea607483a8879b 0x10de05085110cf9) (w 0xe7a248c0490bad 0x129636c83b7876e 0x129420e83e70745 0x2140e6832f044e)))))) (q (q (q (q (q (w 0x8ec29e4227805e 0x76611381d88747 0x150c0ad81a10a9d 0x66411883bd0452) (w 0x196412d825707fa 0x167c0dd84a307de 0xcb42ab867d086e 0x19642a2422781a6)) (q (w 0x155c33e859f0946 0x163a113c0d3044e 0x6840a185930ece 0x8a40ad81730a9e) (w 0x96c12b81990462 0x6ec22a84a30b36 0x19f421b84710b3e 0x7640f782270abe))) (q (q (w 0x4ec069802f0226 0x60c33c41d98752 0xbfc1ab85e509a6 0xc041fb8194844f) (w 0x9641ab82a10606 0x143425184cb01f2 0x1774237859f08d6 0x3e611d80a10cfa)) (q (w 0xc0420e83f30329 0x9641ab82ff0606 0x167c28684a30996 0x5ec1ce419588de) (w 0xf9c0b1873a8543 0x140411384d5083a 0x6ec29e823b032a 0x65624f80a109aa)))) (q (q (q (w 0x654113c3450a79 0xbc1d481d90226 0x128c3ed432d8aae 0x6ec05081db0bd2) (w 0x7bc26a855707ef 0x7660ec8113065a 0xa6c1f386d90839 0x8b40bd8609073a)) (q (w 0x5d43b3432d89aa 0xa6c36c44a582f6 0x7660ec85828a1b 0xbb400580270f4d) (w 0x824302841d080e 0x150e053800a8a23 0x1444116850d0c11 0x135409d861b02c6))) (q (q (w 0xef60db83bc8a1b 0x7ac20d814b070e 0x29c18c83170e0e 0x714076800b0a22) (w 0x2fa0a5c2090c0a 0x2fe09d814b0412 0x14320a5c163076d 0xbc1d481d9017e)) (q (w 0x2fe2dd8500805f 0x15c20ecc1630659 0x1dbc268402f805e 0xcb60cf8490862f) (w 0xe1e116825d0325 0x160a1d4c30506ad 0x5c41dbc53d068a 0xafe15f851c8923))))) (q (q (q (q (w 0x153415f837f0af5 0x89c1ac835705fe 0x115426581df0286 0x28428084710b3e) (w 0x89e0dd82a90aae 0x82c11387950a9d 0x4cc08984810b06 0x153a113c20b026e)) (q (w 0xaa41e680d3070e 0x44c280867d008e 0x124426984770aae 0x4dc09982270226) (w 0x1be40b6863e844f 0xf360e2849e870f 0x120401782270b06 0xbe0178227040a))) (q (q (w 0x3f607e80fb0d99 0x1402286c02f0276 0x7dc24a41838306 0x157c2cc80a1060a) (w 0xc8c0ec44958aee 0x160c01784210afe 0x11a4082854e83b3 0x12542c085710426)) (q (w 0xcf4089850d03b2 0x1352082c1bb005e 0xbc08281d98646 0x155c1fb8570820b) (w 0x7bc01781130646 0x41601781d9020a 0xba1fbc2eb080d 0x52c1a840fd81fa)))) (q (q (q (w 0xfdc104841d05ca 0xbc07e8321020a 0xd4632081048297 0xd443cf85950b31) (w 0x3f408281c50226 0x3f601781d90296 0x89c1028323070d 0xc6a017c02f01fa)) (q (w 0x107420d82e5052a 0x4160ad83dc81fb 0x149a0a5c2910531 0x14aa0ecc6150e1a) (w 0x1cca113c6150a3e 0x1084298429182c6 0xb9622b83d08533 0xc6e0ff81fd0279))) (q (q (w 0x7bc3054351890e 0x6160cf84ad030a 0x12b423b818304b5 0x9143c94183888a) (w 0xd3c123862a87ef 0xc8c11644078ec6 0xfec12281730c9e 0x9140b986e088af)) (q (w 0x115e222802f08ae 0x1b32234c2450ea5 0x7340758487848a 0x1114017845708d2) (w 0x11141fb802e88af 0xc8c115446988ae 0x11a412284958882 0x115e222802f08ae))))))) (q (q (q (q (q (q (w 0x1e42234c2450d8d 0xfcc258450d848a 0xe3c20882c907c6 0x60c0dd84c70a0a) (w 0xc1407a81dd03b6 0x160429e80a103ee 0x101c08980f58aae 0x111401784570ae2)) (q (w 0xb641ca83388307 0x3a421f87bf0882 0xb663b1834f048e 0x33405381610d35) (w 0x82436c82730052 0xd2c175822d0122 0x110421e84950646 0x111414e839e8673))) (q (q (w 0x107c3c6814a87c7 0x3b436c86a30016 0x5f41df81770646 0x52e104860508d2) (w 0xce20bec16b0459 0x91410486050296 0x82430282d90276 0x111401782ef0306)) (q (w 0x71423487408297 0xefe12283398456 0xce619c83230d81 0x60c0a58457848a) (w 0x15e20a5c445005e 0x52e0a5818386a6 0x128a234c2ed00f5 0x1edc286445d88ba)))) (q (q (q (w 0x125622283bb036e 0x1dc222ec45d04b5 0xcfc25c4511888a 0xcf41ac43438686) (w 0x8dc050832c8973 0xd741bc87b08a3f 0x147428f85828a4f 0x44c2bc85570ac6)) (q (w 0x151610b81888a3f 0x153c28f87c50275 0x108c2c1451f8296 0x15ea2c7c5630a9b) (w 0x8840f7841b0a4e 0x15fc12b83fb06d2 0x167c21284dd0946 0x14f411a866708e2))) (q (q (w 0x8862b185570142 0x4c42a781130b1e 0xda60a585790a3e 0x147c09880f50af1) (w 0xda62b8811306d2 0x80a20dc14b0ac5 0x96c0c5823902a6 0x54e24684ab04b2)) (q (w 0x10741c2824f058d 0x15fa101c209083e 0x1b5c21282310f7e 0x105432742c78552) (w 0x145c1018319050e 0x4ec1a782c70332 0x153c1048113088a 0x80e1b4841b0a9a))))) (q (q (q (q (w 0x1b642be83b90d0d 0x15fc23d83a50632 0x9642548607084a 0xa1e104853d046a) (w 0x11ec1d683190d0d 0x6842be84250afe 0x80c0988287850e 0x8242a781130a9a)) (q (w 0x1e42101c41b06d2 0x87c3dc42c7849e 0xda612c86110946 0x12fc1a1828300e5) (w 0x16f41ab407388a2 0x114c0f583430126 0x8e40f781ff027e 0xe9612c825b0316))) (q (q (w 0xee6239848b0a89 0xaa41dc82190219 0xee6154811306d2 0xfcc1bc82b50d1d) (w 0xd3c27883ff0f8e 0x148418284230a46 0xee40cc819f0a2e 0x158c2bc81130276)) (q (w 0xee60a5854f0406 0x1ca1ffc2350a79 0x16dc19f809d084a 0x14f418286a90cce) (w 0xda4026804b0b02 0x12ac2cf84c10bb2 0x1ce1ff82590946 0x160c2bf83ad0ca9)))) (q (q (q (w 0x11142be8423084a 0x1f1c2be43698332 0x1cc0d0836887ff 0x44c2b183b90262) (w 0x80c0a585790a9e 0xeb416186288263 0x4c609885708297 0xe7c3e386ad0e41)) (q (w 0x4c2101c445075a 0xdfc20f413186a6 0x67c09086d686d3 0x1c2411643b98092) (w 0xcb423982310916 0x4842ab80a10a02 0x105628e819f0552 0xb642c183cd03c9))) (q (q (w 0x3a409082090c0a 0x116c33041e58a9e 0x7bc2be82b50826 0xc1420686430b6e) (w 0x14140f28581080e 0x3a420a818509a6 0x11142bc82a90a3a 0xd5a0f2c1210a9e)) (q (w 0xaf41a184b30602 0x174229813d0572 0x180c265823903e6 0x67c050859f065a) (w 0x147429e85570a02 0x153c09085790552 0x554012405d83ca 0x16c02c845f057a)))))) (q (q (q (q (q (w 0x3cc06b809f0896 0x434087845d01aa 0xee423184590462 0x2dc205820902a6) (w 0x153c0cf857903ae 0x128c1d240258242 0x13cc239859f0916 0xc142db82bd0686)) (q (w 0x134c012858102e2 0x147429e819f030a 0x79402e85790552 0x166a012c1210a9e) (w 0xd5431940598bda 0x9c031405b85fe 0x1c5c0b0816d0016 0x1761218045045a))) (q (q (w 0x27e090805904b5 0x1c1a06ac4330bd5 0x1ecc20f83190d02 0x15fa06bc37f088a) (w 0x160c074842100ba 0x50c142405d808e 0x35c272835f0af6 0x7cc0cd845308fe)) (q (w 0x15f420581ef03e2 0x50c2bd40d78342 0x15f406b84fd0b36 0x15fc27381990342) (w 0x115426e848b0946 0x11c4239859f0842 0x4842c1805d0a02 0xb6202ec0e90af2)))) (q (q (q (w 0x174123834f0f7a 0x34c0ca405d81d2 0x11140f781f101f2 0x10841a2840b0242) (w 0x19f406984d481af 0x188c25181bb0b3e 0x160c11d80d704ae 0x14f42ab80a10242)) (q (w 0x11040e683f681af 0x128c12c82310f7e 0xc8c075867d0b3e 0x121c2ab812101a6) (w 0x35c24a857d0342 0x4c42a7855700ba 0x50202ec0250af2 0x101c2c187dd086a))) (q (q (w 0x3d418281f701e2 0x155c050805d0b02 0x84c090854f0af2 0x35e122817c80bb) (w 0x33c06382e900f5 0x1ee01380a70d3e 0x3a424f81c50fbd 0x1e7a063c4070b06)) (q (w 0x1ec104858108ae 0x33e07683f480f7 0x2c06784450c35 0x15e4063807b0c0a) (w 0x4c4090802500ba 0xefc33b858281e3 0x7bc1048581060a 0x14f403d80cf01e2))))) (q (q (q (q (w 0x9402e8579018e 0x5fa012c1210262 0x108c2b4405d8462 0x942c7407b8b26) (w 0x108c2b140c78f8a 0x163c090822081e3 0x31c01285790a9e 0x3d6210856a81e7)) (q (w 0x8242c782870ac5 0x4842a780c701e6 0x1f142c740c7804a 0x3e62d7857a81e7) (w 0x153c03987c50a99 0x52c1ff40738242 0x108c2c184250afe 0x6840cc857d0a3a))) (q (q (w 0x31c2b18073033e 0x962a780250af2 0x1ce1da824f0ea5 0x1442012c3530049) (w 0x12240ef40c78776 0x4a409785148263 0x5063ea8546825f 0x52e2ab81f70b01)) (q (w 0x17520a9c1290a79 0x2241f64155888a 0x942b8408987d6 0x8a40dd81de804b) (w 0x5c6190844082c3 0x5f6222839b02aa 0x1bd20bfc1190a75 0x108c2b041858bf6)))) (q (q (q (w 0x66e2128560832b 0x14f20cfc24b0ded 0x36408641cd8232 0x15a4207856c83cb) (w 0x47c28a42218ace 0x1cdc26942398232 0xa162ef80248477 0xa1e2ec84b90881)) (q (w 0x98a16cc1190ccd 0x163c0da820302de 0x94174c285026e 0xd0e3bf8024865b) (w 0x132c1ac833d0cb9 0x4dc15f81130b3e 0x1e2c2a9425d84ba 0x44c12e8501021a))) (q (q (w 0x153c09b82a90266 0xcb41a180250306 0x80a12ec58f050a 0x125c09b825f0fa6) (w 0x165a101c445075a 0x15ba142c4250846 0xd8407ac28501ea 0xec40b787330712)) (q (w 0x111409b81b904ce 0x1abc07a41b98416 0xf6c35683890e42 0x82c0dc84450762) (w 0x6d4012825d0406 0xa416241b9804a 0x1a60348063054a 0xd8c195826f0a11))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc1528375058a 0x5400e81cb00da 0xe402a80070036 0x5e4304815500d2) (w 0x4dc133824b02f6 0x97410581b9088a 0x189411d401b804a 0xd6426685ab0442)) (q (w 0x100c1b082a9057e 0x110421e833d07e6 0x44c09983b502fa 0x153c0f7824b04ce) (w 0x9412e820b0372 0x147200dc58f0036 0xc842f14039823e 0x6c12f87cb0b1e))) (q (q (w 0x6e012844504ba 0x98c367832f0f95 0xbc2bc4055847a 0xcbc36087cb04ce) (w 0x8f436783530646 0x6e00d8025088a 0xbe0f3869f0f99 0x1a60f584610d35)) (q (w 0x556012824b0b1d 0x434248853f0ac9 0xba20bec4590bb2 0x6e6012801b040a) (w 0xd6c0be805b0af9 0xaa408982bf06b2 0x16cc27685d9026e 0x110409f818b091a)))) (q (q (q (w 0xf8c190802f00d2 0x6e40b681770f96 0x4dc0cc82a906a6 0x554132865f04c6) (w 0x6c10284450a9e 0x8142228055004a 0x1c0200dc0250036 0x3f421f4025847a)) (q (w 0x48408e852a80ab 0x1a609a870080b7 0x47c08e81b30a25 0x5f60d9813882ab) (w 0x62e08e81190a49 0x7541bc837b01f1 0x132c2bf864b067e 0xadc21282750b56))) (q (q (w 0x1284238859f0576 0x160439782d90cc6 0x3e604c85630a7a 0x98a0dcc1b304c5) (w 0x6c125826502fa 0x3e42be417d8302 0x60400d852d01f3 0x6d406341cb8852)) (q (w 0x6c3bc83390396 0x5f4103824b0302 0xc2c2c040c78af2 0xd4c063417d8a5a) (w 0x72e10387a2818f 0x60400d818b018d 0xd6a063c5710f8a 0x4ac28a4203857e))))) (q (q (q (q (w 0x1de2091c1230a4a 0x1cbc328412b86a6 0x134c23b82218a5a 0x99a12ec1830477) (w 0xd5a12fc11302aa 0x10942984285876e 0x3a41c342c58a52 0x6e40c0801b0272)) (q (w 0x8ba16cc2650b1e 0x124407481b5088a 0xad410382030306 0x1a41db420386b6) (w 0x6c09583570406 0xb64103858f0302 0x14b404c818280d3 0x6c36780d30216))) (q (q (w 0x1a426984770302 0x60400d825f0b1e 0x4ae3be828480d3 0x9740c0801b06a6) (w 0x1a412481810036 0x62a101c069047a 0x60400d82030492 0x5f41ab406980d2)) (q (w 0x47c08e85128407 0x9760ca8576845f 0x1a606380690ae1 0x31e15482bf0fb1) (w 0x1202126c24d0dfd 0x1fc268425f838a 0x92c3df407f8166 0x158a059c3fb01fa)))) (q (q (q (w 0xb662bf80fd884a 0xbbc05b858f0166 0x1a435d40b3840e 0x1ba407c42e984a2) (w 0xd3c2148307023a 0xc1c08e869101f2 0x94403484290166 0x1d5c09c40b38b1e)) (q (w 0x99413181b302ee 0xbbe11e86ec81f3 0x127c2c1432d8166 0x1d42196c32d0673) (w 0x167c2658357067a 0x11b411580d30ca2 0x904183811d038a 0x67e20b819e8687))) (q (q (w 0x90439f81b30da5 0xc1c08e80c70686 0xcb41a1819f0132 0x81c07c40b38166) (w 0xc4410140f98482 0x167c03384cb005a 0x24c2ee810b056a 0x6cc02080350502)) (q (w 0x3ec09c80ef0e16 0xcec19980d3067a 0x2c0578502805b 0xb442ef802d053a) (w 0xbf40118280805b 0x16ec101403583d6 0xccc069833d0216 0x1cbc08540418676)))))) (q (q (q (q (q (w 0x3be170868a80cf 0xe5c20482eb0665 0xb8207dc4d707de 0x9ec18e83490d2e) (w 0xbf417c82810e16 0x1aec07d81e30b1a 0x162207dc2d1088e 0x1aec33d81c7005a)) (q (w 0x1a405b811d0166 0x3ea016c18104a2 0x1a40168589040e 0xb605980b704a2) (w 0xb207dc13509f1 0x1a4348402d85de 0x10842c1413584a2 0x1b5401187288407))) (q (q (w 0x6cc37c42eb8992 0xb601683388623 0x1a6a18ec2d10069 0x19ec0208335007a) (w 0x2bc04986f505a2 0x167c2658357067a 0x15e4063824d00ce 0x24c12880690302)) (q (w 0x1c941cb8040818f 0x47405b857905a2 0x31c10381e30126 0x4d4059811d016e) (w 0xb41288069088e 0x92c37e40c785d2 0xbe43d282fc826b 0x1c2c2fd86e883c7)))) (q (q (q (w 0xbe417e858d0516 0x94403482d10502 0xba42bc802d018e 0x11ec0be40c78166) (w 0x81c0be424d85fe 0xb405b80c7049a 0x73e0e7867a818f 0x73a126c181015a)) (q (w 0x60412680350992 0x4d201ac25100d2 0x81c12583b50806 0xb40598585006a) (w 0xbbc01ac2e9018e 0x2dc07c873e8167 0xb6059802d006a 0x197a01ac4230a69))) (q (q (w 0x8c0a740b38492 0x2de09b85de8047 0xc7a063c02d0a59 0x2ac18e40f9840a) (w 0x3e41c18184839f 0x1a442c082050bce 0x163c1288069018e 0x31c10285e081f3)) (q (w 0xaa433241858b1e 0x3cc39780b7057e 0x2de0c280c7040a 0x3e405b83050af1) (w 0x2dc10281ce816f 0xba4063825100d2 0x1a408985de80d3 0x1a616c80c7040a))))) (q (q (q (q (w 0x81417481810df5 0x1a41778298816f 0x2dc016c02d0a6a 0x122c38f40b780d2) (w 0x434005847308c2 0x1b9406982a9007a 0x1b3c188819902ee 0x19cc2ef86f902c6)) (q (w 0xb410280b70c0a 0x17440c4403d80d2 0xf4089879a816f 0xb6034802d040a) (w 0x16b436183290dc9 0x1d9412f817702da 0xb40e58069005a 0x1694170402d80d2))) (q (q (w 0xf6168879703c6 0x1e5a00ac0150055 0xf1c387402b86a6 0xde222803680d3) (w 0x8b2063c0810f1d 0x4a433b40f38652 0xb4401e828081f3 0x60604c8666807b)) (q (w 0x14b20c2c16d04cd 0x15f42c0857b0e56 0x1d7c27785b88313 0x73e3c1854e8397) (w 0x123a126c3c90739 0x49c17942518492 0xb42a7425f8aca 0x98a145c783005b)))) (q (q (q (w 0xcca131c2490352 0x56c236429985a2 0x7562d581d485c3 0x102174c11f0c85) (w 0x572177c2d1053a 0xb9c0f1404f809e 0x1c0c0e380ad07de 0x2b42fe415d85aa)) (q (w 0xc46100850a83c7 0xf2403f814f0c19 0x14b203fc339088e 0x1de407382850cde) (w 0xd218ec0d30af2 0x1304179825f0132 0xb2419e83570996 0x15e414e833b066e))) (q (q (w 0xd618e877900fe 0xd5c26685ab0311 0xfbc1f98335067a 0xa120c4c1c705ae) (w 0x2c0c480e30476 0xce403f8579006a 0xd6145805b0ef2 0xa740b587390dc9)) (q (w 0x2b431c407f81da 0x1fc00540ad8386 0x1e0c01a80ad00ff 0x2b40ae8316815b) (w 0x24c02040ad806a 0x574005803d053a 0xd407a86b505a2 0xd6145805b015a))))))) (q (q (q (q (q (q (w 0xf6051814f0dcd 0x1063c1803500fe 0x1fe216842b0bc9 0x111c1e4803d062d) (w 0x3d401ec0350082 0x10c421785e48083 0x108c03f85670396 0x1fc2a6856e80ff)) (q (w 0xa2c2a7825d0342 0xf412e8121007a 0xf403d87830516 0xc1435c8578807b) (w 0xd4020803d05fe 0xf60b2879c806b 0x15ec28582010a59 0x2c0e186c48083))) (q (q (w 0x1fe0a781ea80f7 0x12ca051c0d70069 0x16e41a8835705ba 0xaec2d584a30996) (w 0x198c238859f056e 0x28c03d40ad8216 0x96203dc0cf006a 0x5f402040a38906)) (q (w 0x1062a7828b0ae2 0xcdc164833d0cfd 0x15e4182829d0676 0x10604980410156) (w 0xcf41a786a90a79 0x6842b1829d066e 0xbe416882d881af 0x35c17f83050af2)))) (q (q (q (w 0x15042f240d78a9e 0x15c2076c33d069e 0xd4145804101ae 0xd3c35e404180f6) (w 0x10409081190a76 0x15c2020c0350516 0x53c0f440d78516 0x158c212857f038e)) (q (w 0x80429687cd0016 0x5762a7850b03de 0xc142bc81e30015 0x15e20aec15d05fe) (w 0x3b417f83050e06 0x10942c582d7066a 0xd40ae85670016 0x35c0d0804100f6))) (q (q (w 0x10606b81210a9e 0xbfc18282f90af1 0x1fc04980ac81af 0x15c4069850b03de) (w 0x15ec020828b0a9e 0x2ac17782c480ff 0xb4417540ab8126 0x15e405582f905f6)) (q (w 0x1fc17f83050616 0x754253407f80f6 0x8d43548259067e 0xdec2b1853d084a) (w 0x2ac071800a8157 0xdec26782b70576 0x153c2bd81a10852 0x35c043800a8157))))) (q (q (q (q (w 0x15c403f80ab09d2 0xa2c01a807b0082 0x15f414585710242 0xf240b484f4806b) (w 0xd63c180348083 0x15c203dc12102fd 0xd3c19a407f8242 0x2b61a785468157)) (q (w 0x1602027c3c9009d 0x1f4430f4035806a 0x3b60b7861e81af 0x21e042808707e1) (w 0x3220aec6910069 0x5bc37241658122 0x5ae113855482d3 0x6600e801905f5))) (q (q (w 0x171a00ec1f906e1 0x17cc085417f84f6 0x70e1d687688313 0x1860898061045d) (w 0x1c620e5c3a30b05 0x96c12b81990462 0x78e1d6875883ab 0x4c20f4c5a10c5d)) (q (w 0x1dc22441318286 0xf0c32d407785b6 0x89e1dd871a83d7 0x7aa12ec4010d05) (w 0x42a0f5c69d02ee 0x1be04a80b900de 0x110212fc2af0dc9 0x124c0e0416982d2)))) (q (q (q (w 0x68c2ce41c187f2 0x9ee19184868347 0xed43e5817502e1 0x12d431c4171888a) (w 0x5d40bc806c850b 0x5ae0ec816a855f 0x12aa15bc5c10831 0x6b42a7860b050e)) (q (w 0x1d9c15a851d0722 0xeec0f583bd094a 0x7bc1e1825d0ae2 0x1db421d41eb86d2) (w 0x187a12ec3bb0832 0x15fc212856302c6 0x7ac12e83fb06c6 0x193c19283a083d7))) (q (q (w 0xfec1f583b50ba6 0x91407983a084bb 0x10942b181630d82 0x17ba12ec25d0afe) (w 0x972143c0970236 0x8243be425d876a 0xa341b383570546 0x12ac03d84db0bb2)) (q (w 0xcf412a80730946 0xed43a986850462 0xd742bd85710342 0x1ce1bc81ef06c6) (w 0x1cc2a783c90f9d 0x11ec30083fb0c6a 0x7ac2be825d06c6 0x1b9419086ba80e7)))))) (q (q (q (q (q (w 0x158c1da81630d82 0x1cc3ba857f084a 0x52e0a5857080e7 0x266184809905e5) (w 0x19420f5c15f07b9 0x95c2d4825d8236 0xaee08d84ad08ee 0x8c4121815304ad)) (q (w 0x11140af82a082a7 0xf541b6818e8543 0x96c1e7835a858b 0x16ac25184cb0826) (w 0x59216bc4710b3e 0x1c620b2c26f051e 0x9be0ad823d0352 0x63a16dc20d083d))) (q (q (w 0xa1a0a8c19302a2 0x1d4c37142878342 0x75216ec16d02ee 0xfba0eac1670792) (w 0x592175c62d064e 0x1e6209dc2930276 0x111413741658536 0xa4e2d1825684df)) (q (w 0xbbe2b681f70ac1 0x7820c3c1a1030d 0x1e540d4815b047a 0x86430841e1888a) (w 0x85c0f440b7816e 0x7a60d080b7021a 0x1e62155c2a50555 0x9b40bf42fb869e)))) (q (q (q (w 0x33402f80ca82ff 0x32e07080fe80bf 0x97a070c3f30885 0x784016425f854a) (w 0x9360b3824c83c3 0x382136c4450d69 0x1de4030878103de 0xcf43c0820504da)) (q (w 0xed4125843d0882 0x161c0c080ac80c3 0x15b41ab84d308ee 0x14cc2fc811303c2) (w 0x9b43bc8061067a 0x81412583b50882 0x6bc11c40618f02 0x62c089820504d2))) (q (q (w 0x784030858e815b 0x44c12880ac80c3 0x38607d83b6815b 0x4aa0c0c40500a5) (w 0x10141a98053026e 0x9a4131859f0996 0x1e04056817b006e 0x11143698627040e)) (q (w 0x1522095c0610352 0x602102c56f03ca 0x43c1a98127026e 0x5ec0d482690846) (w 0x11143138047040a 0xdc056878104c6 0x6a40f082070da6 0xb601680610256))))) (q (q (q (q (w 0xf2c13f8693032d 0x26c17a4037828e 0x2140054061860e 0xb6016828a810b) (w 0x14aa056c0c70015 0x128c12b85750c62 0x31e238859f0b56 0x14b42bc80c50105)) (q (w 0x42c0318095013a 0x121400182a9022e 0x16cc0c387af0066 0x5d4251853d0b3e) (w 0xfc12a824302f2 0x15c423681a10462 0x1400683990afa 0x53c00b8023050a))) (q (q (w 0xb41e4836f0a9e 0x4fc22386910426 0x7140f681e703de 0xe82001c4d101a6) (w 0x1344112817b0662 0xe00186ed0ca6 0x54c06781ef0da1 0x45c085859f0946)) (q (w 0x135406985710a7a 0x24c01681c50486 0x8e17080178006 0x68408d85a704b9) (w 0x15f42b8852d0af2 0x2bc0f780230a9e 0x34c05686d1014e 0xc00b86f309f6)))) (q (q (q (w 0x9c2001c02d0d22 0x2ac03d40178696 0xce12386c88047 0x4bc29d81150a35) (w 0x20e1a98298807f 0x93204ac3c70e8d 0x5d416e40a78eb6 0x3161e182c4815b)) (q (w 0x1402067c40b02b9 0x70208ac0df0062 0x76c0e982df00e2 0x26c0fc86170172) (w 0x131c24e84670612 0x8aa038c4c109fe 0x110a05cc24105d6 0x176c1d44117860a))) (q (q (w 0x49e3d481928237 0xfc2095c15f02a1 0x8ba097c2d50392 0xbbc2a9414f8036) (w 0x576173840882a7 0x44c07d8251029d 0x6060fb86dc829f 0xc42027c1ab009d)) (q (w 0x15f4296858102fa 0xd2c0b4417d8af6 0x5a607a829b0766 0x157a07ac7c501e9) (w 0x1f0416c41878e22 0x7062ec8356832f 0x15c20e4c2ff0d61 0x7260f781c904ae)))))))) (q (q (q (q (q (q (q (w 0x72408982af0245 0xa3c14b824f0496 0x8c42fd833d0632 0x92c0394123832e) (w 0x11ea039c123032e 0x17ec03985e7052a 0xa7435b407385b2 0x1ce039858e8247)) (q (w 0x65e29c84230a91 0xb6403986f50b1d 0x7261c7855680e7 0xbfc182802b0af1) (w 0x32e04680ca83a7 0xf641ed80c50739 0xd4c3a740c5888a 0x61411641e1800e))) (q (q (w 0x8161b0808683db 0xd4c166830f05f1 0x89600b83ae840f 0x8ae1a982d10d4d) (w 0x8b638a877304e5 0x96c12b819900b9 0x93613a806080bb 0xdca010c0ef0041)) (q (w 0x12b43eb40ef8292 0x1cc2128c4c70982 0xa7c1d54255860a 0x98e0fc81dc84bb) (w 0x78a136c43909e1 0x8240f341e38386 0x826176863a83cf 0x42a138c02d0ae1)))) (q (q (q (w 0x1c942bf4115822a 0x6a4120873c84ff 0xb40b18748850b 0x5b41fd87848517) (w 0xa3e120802d0ba6 0xb413380ad037d 0x5dc3c240ad8482 0x90401685ad0f7e)) (q (w 0x45c21b855c852b 0xa6608f8520852f 0x146420885bf0d29 0xa5c14c811f060a) (w 0x8a421e81bb07e6 0x82c0bb80d3067a 0x942f1818503de 0x15e4132826703da))) (q (q (w 0x4320c2c02d0482 0x7b621b84770a96 0x99618284110a0a 0x15e413281bb0dd5) (w 0x4dc08982850482 0x99601681ef030a 0x5cc2d6833d022d 0x15e413280d30d86)) (q (w 0x5ce0f781850226 0x34c1d481ed09a5 0x174c19e81bb0c7e 0x5cc1f9862d0172) (w 0xa14016828b0af2 0x7bc0c281370226 0x68c27585908173 0x8a42cd81570ab2))))) (q (q (q (q (w 0x11cc0dd84550916 0x124087865708e2 0x2e42ae85210142 0x9042bc81ef0416) (w 0xa14016854f0036 0x1260c281370226 0x10f407983e70741 0x1d940b681770b5a)) (q (w 0xa2c12080490902 0x6cc3a282948093 0xa3c31f80ad0eca 0x4d2056c28b0092) (w 0x124056821107f6 0x582024c02d0516 0x1714238815708aa 0x15fa056c143021e))) (q (q (w 0x1ad402440b987e2 0x55e1e4874c826b 0x62a0b0c1e10afd 0x6bc36d414f829e) (w 0x5de0d6838a82e7 0x15fa0c2c5ff0afd 0xfb42bf41a385a2 0x7b61b0857e83c3)) (q (w 0x15fa105c5c90afd 0xfec2bf426587ca 0xa2e166857e850b 0x15fa147c2cf0afd) (w 0xff42bf41c5838a 0x71e0e3857e852b 0xd8a14bc5510afd 0x19242bf429987c2)))) (q (q (q (w 0xa961a3857e853f 0x15fa157c2b30afd 0x1cb42bf42b38e4e 0xb361f0873e858b) (w 0x15fa167c4d70afd 0x1cd42bf402b8056 0xb561f086f685a3 0x15fa16cc7530afd)) (q (w 0x1c8c2bf42dd8ed6 0xee01d857e85bf 0x15fa170c6ed0afd 0x16342bf42898512) (w 0xbae1f086e485cf 0x15fa146c28d0afd 0x2242bf406980d2 0x67e1f0819e8113))) (q (q (w 0x35a177c6f50afd 0xf8400b40d787c2 0x21e043857e802f 0x15fa041c0830afd) (w 0xc2bf4095812a 0xc26268857e8007 0x5a212fc3e104bd 0xf8407a416987c2)) (q (w 0x74e0e9857e81eb 0x15fa091c1230afd 0x8142bf412f825e 0x8b6116857e840b) (w 0x15fa185c6710afd 0x81c2bf43118c8a 0x86010857e840f 0x15fa112c3e10449)))))) (q (q (q (q (q (w 0x17dc088422b8456 0x29e0f680a6862f 0xa26146828907ad 0x15e42c0814b022d) (w 0xfc21e83f30512 0x1ab40db81b502ea 0xcf41dd81d70782 0x1eaa01fc5fb069e)) (q (w 0xeec01f844102ea 0xfc220816f030a 0x1c141ef403f8776 0xd2c0ba86a5070a) (w 0xfc177828505b2 0xb0c377403f8776 0xa6414880728513 0x7c09d428d807e))) (q (q (w 0x6b416d814d000e 0x1a743b3837d055a 0xe1414481d7051a 0x67c1a783bb0bf6) (w 0x14340394007807e 0xa6406b4007800e 0x31a00fc03f000e 0x15e428080cd02d6)) (q (w 0x11c00a870b016a 0x3140c8871d05ee 0x67c0eb820f00f6 0x89c12782450462) (w 0xe741b6836b044a 0xbb41f983d902de 0x1ab400b827305c6 0x7c1e183bb04da)))) (q (q (q (w 0xfc00382d502ea 0x19c00d80c6802b 0x91411880a1088e 0xf0c13683f3049e) (w 0x1c16a8175003e 0x15e401f819f002a 0x19e1a982f6802b 0x2d60eb842502a5)) (q (w 0x19c05a807b0029 0xdac136827305c6 0x1ab41ec839d044a 0x5d40b7801f0786) (w 0x5c16a8245049e 0xeec01f819f000e 0x560948538800f 0x2e200bc6ab0701))) (q (q (w 0xbb4234809100fa 0x18bc0d082e4803f 0x21c04082e6807f 0x1f6159806784fe) (w 0xeb4152801704e5 0x15ca00bc1ed05e2 0x4cc02140878236 0x10e01680050162)) (q (w 0x2c402180bd0165 0x16073802d000a 0x402021c09b04c5 0x78a048c34901c6) (w 0x96c2b981990462 0xec43e440b183ee 0x99c09b80528167 0x64c0bd829d0292))))) (q (q (q (q (w 0x5440c28069031e 0x84400d81a902be 0xb041ed4069805a 0x2f60f682ce816b) (w 0x7b404a860f03c1 0x76c0ee81bb027e 0x9e204ac4550b56 0x3161a98273045a)) (q (w 0xd4c13e81a305f9 0x31414582f8818f 0x9fa062c353045a 0x88c01d82e7010a) (w 0x7b41e380c7018a 0xcbc38980728077 0x111409587cb02ea 0xa5425840858036))) (q (q (w 0x1ab414c81c704e6 0x51c0a2800b0712 0x5dc0d6829b0656 0xec42e780b30eba) (w 0x57c09340b3888a 0x7b4077804100a6 0x9c42ab4053888a 0x198c26f80a1034e)) (q (w 0x16042be830506f6 0x15e42bd872f0a3a 0x14c15f823906a6 0x155a029c0fd0036) (w 0x15e4059c0a10166 0xb2a062c01b06a6 0xd9413b8001084a 0x11e425e84bb0c26)))) (q (q (q (w 0x12441d4833f04d6 0x167c26184cb05e6 0x31408585f508e2 0x6c11c82b9057a) (w 0x1cbc29e856300a6 0x15e42c083050a3a 0x2cc331400186a6 0x1cbc2c083050002)) (q (w 0x8e41a9857900a6 0xd6a000c0730036 0x22c07b4053860e 0x4940fd8057034a) (w 0x128c237846b046a 0x8e402940578b3e 0x15c2045c3530af2 0x1cbc1108057092e))) (q (q (w 0x14f415c82bd0ac6 0x15e404582bf0922 0x403981390472 0x8ec2bc405786a6) (w 0x22e1a980010472 0x404580570a59 0x4dc0b940578a3a 0x11c06981568117)) (q (w 0x10a059c5010cfa 0xd4c18840c58286 0x160048004818f 0x6fa004c3c903d5) (w 0xf2409540cd805a 0x3be1e580ee81af 0x1f207bc1a30669 0x9c1554101825e))))))) (q (q (q (q (q (q (w 0x148c07d85768237 0x47e359811f0242 0x4962b181e50a79 0x1764179878706ad) (w 0x49e25184ab0982 0x1bc17a80110229 0x119422c84c50176 0x4604b86950936)) (q (w 0x2ec037800f01bd 0x7e4296400f8062 0x7b416f406f8b02 0x37e09085608177) (w 0x3ee11780fb0315 0x2c08380c30031 0x1bc41a48353008a 0xd4c005802702fe))) (q (q (w 0x3042e5806c8187 0x39c08180ff0692 0xd4c02280c3000a 0x44c124826101f6) (w 0x2441898760800b 0x92400280a5011a 0x160d9811301f6 0x65a036c1130e01)) (q (w 0x1b400281190496 0x1601c806d047a 0xe603582b100c5 0x16c1c8811b0b61) (w 0xac00281130106 0xc4c02d40638456 0x1ec01580630692 0x5fc1a44063800a)))) (q (q (q (w 0x141a9805b00f6 0x1ec1a9816480d7 0x18c2d880f5000a 0x1402d807b00d6) (w 0x11400c806480c7 0x1ec1c8802700c6 0x14089835300b6 0x196002839080c7)) (q (w 0x14032802700b5 0x5b412f802a804f 0x640bf82730072 0x9c05480c9011e) (w 0xd4c031807b00b6 0x6608980050722 0xc3c2e182ad0665 0x14031805b0032))) (q (q (w 0x5a40d1402786a6 0x1402d80190b62 0xab403d8799004e 0x16c00c830f0b86) (w 0x661a9800500c6 0xb4c0718023023d 0x8e002807b06a6 0x9e1a9864d04e5)) (q (w 0x66a01cc0a502c1 0x5607a8425002a 0x108c01181230015 0x1400a807b01be) (w 0x39400540158032 0x44c02282430196 0x1ec02d80150032 0x14a002c0050722))))) (q (q (q (q (w 0x1ca00ac2b50bb2 0x182417040198d82 0x1dea011c4d5065e 0x160a022c52d06a6) (w 0x14e07e8421059a 0x2c428780150955 0x4200ac445075a 0xb2416e40638376)) (q (w 0x141404c863107e6 0x8040e282bb098e 0xfcc1a784f080cb 0xad416085b500ae) (w 0x11141d682a50a1e 0xb5c3e2822080d7 0x60c100806b0afa 0x15c402280530b02))) (q (q (w 0x10b408b406b805a 0x1b610080d5025a 0x1140358583032a 0x1ae0c18581005a) (w 0x14c03580650ae1 0x16c0c18581005a 0x8742f84065805a 0x11c413a867d00c2)) (q (w 0x11140f68095003a 0x76a00ec1f90136 0x141427f849d0f76 0x11140f6837080d7) (w 0x3e12a800e811b 0x9d40dd85f100c1 0x26c0f6808d059e 0x1684059406183f2)))) (q (q (q (w 0x1942ab408f83aa 0x234038824c8123 0x15ea00ec1f9003a 0x104c003857d06f6) (w 0x7e400e856300d6 0x1142c0858f0852 0x14c1a9852f0af2 0x1602003c09100ca)) (q (w 0x18a00ec429003a 0x742c180bd01f2 0x5f42a740638426 0x542be82d70166) (w 0x18c2c0806d0b06 0x15e4029804503b2 0x1c03283530a5e 0x11400e40158122))) (q (q (w 0xd4c297857900a6 0x160200ec09100ca 0x14c022801d00c2 0x7604883530af2) (w 0x10a030c0490ae1 0x63c238813f08aa 0x11140b381b10166 0x176400785008087)) (q (w 0x62424d846508b2 0x15ec0fc82a3018a 0x15f42d5861c801f 0x153c059804308e2) (w 0x160c2b8857b001e 0x742c081f900c2 0x14bc2bc8045002a 0x1c109806506a6)))))) (q (q (q (q (q (w 0x1e296811d0122 0x9ec00c400f80e6 0x80c0078007002b 0x3c0e280228033) (w 0x152007c019088a 0x1c1a98285048a 0x6ec07484d4803b 0x7d407c80110a7a)) (q (w 0x160c10985570ae2 0x3c039820d003a 0x6400380450306 0x108400a8582801f) (w 0x16c007401180e6 0x1be40f7866c801f 0xcbc11487cb0376 0x155c11e816301a6))) (q (q (w 0x1c03984450d9e 0x3c1a9802d0a5e 0x1c0a7800e800f 0x4402940078a5a) (w 0xa0c0098076801f 0xbd41c781dd06b6 0xd0406e85e90bb2 0xa4c25184ab04a2)) (q (w 0x7dc11b8181010e 0x2e4040805e8023 0x1d2c00f815d0016 0x3bc1958009041e) (w 0xdc3ae80890082 0xd4c22281ed0c7a 0x1c000801b001e 0x824204401380e6)))) (q (q (q (w 0x1d2c1ce832f0642 0x57c01b80890542 0xd4c22281ed0c7a 0x4c003801b001e) (w 0x167c092401380e6 0x5e40f7805d0946 0xc840e38441005e 0xe7c02380510016)) (q (w 0x57c1da8009009e 0x1114000807b0ae2 0x1f14003801b001e 0x2842ab40098b1e) (w 0x6c0b880d6802b 0x4e0048013000e 0x158c2c083050021 0x6542c183530af2))) (q (q (w 0xd4c2bc8015030e 0x2600985830012 0x160c004842301bd 0xc22004c0730026) (w 0x1d0c005801181d6 0x6c00781c5007a 0x3c0534013800e 0x6600480070036)) (q (w 0x144334820b09a9 0x56c2ad81050356 0x1c00d800f088a 0x155c0a5808e803b) (w 0x15e4003801b0ae2 0x7e004801306a6 0x4c00c8085000d 0xe42009c01f0012))))) (q (q (q (q (w 0x260048013003a 0x6bc09b806904d1 0x6c00784450002 0x6a000c009000e) (w 0x400480070f6a 0x22c3da80568003 0x24003801b0002 0x6c13780088003)) (q (w 0xd7a000c001000e 0x43c1400789b2 0x3e00086908013 0x153a009c0010789) (w 0x422340198012 0x5a00ec3c70037 0x81405d4017878e 0x40f6829f051e))) (q (q (w 0x8e1738578803f 0x94c3af825d07a5 0xbe1bd81fd03fe 0xde00080af019d) (w 0xf62a3834f058d 0x49a020c03705cd 0x34c12c86110212 0x70c16240438002)) (q (w 0x10c0cc80010c8e 0x33c0e980410af2 0x153c10f821901a6 0x3b2020c0010026) (w 0xeb4278844104ca 0x364020803c8087 0xc6c34c403d8b1e 0x15f42bd837b089e)))) (q (q (w 0x37406781d3001a 0x8642c0800101b6 0x158c07e801d007a 0x24c0508022801b) (w 0x14dc01ec6230047 0x7dc01e40418282 0x155a01ec599030e 0x72426384ad0ae6)) (q (w 0xb242bc8581060a 0xf41a780ab01ee 0x87410c800d0082 0x3f4069856301b2) (w 0xd8002 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,223),(1,122058341539954),(2,1761313),(3,513464784553852934),(4,175),(6,9150422798264711774235),(7,241),(8,102816619323506),(9,1974447),(10,12214525975),(11,139104396042354),(12,46),(13,238),(14,231),(15,1040448624394682482),(16,623996741539576004203577925746),(17,84670046199831),(18,106115422748817),(19,968390482211733654),(21,118761685311602),(22,1581239),(23,911161350079068965054987083833),(25,139100771729565),(26,9150666050929243381894),(27,1035946124077359225),(28,1035946122064060530),(29,127008022642802),(31,34156139369243294849949728),(33,1139543211641561202),(36,139102583791803),(44,1445703312900284454),(51,124259243548786),(55,136349642858551),(57,2039994),(58,34456525915544701768908806),(60,65289816507427531120648328),(62,1017931725769457778),(63,1572897),(65,120960709116018),(79,3210026233591258021926),(81,19647258394225192691089440),(85,1139532765609566362),(86,465521975853646970280332148750),(90,8892402629995918655633),(91,19647221500737045271937038),(95,1589818500908843022),(99,118761685434482),(102,1116998823077740696),(104,1585335793680121885),(112,138551418298461),(120,1523837),(121,995407130697097386),(125,12953255969),(126,1523827),(128,1017931725500735602),(152,31131869222130632009891854),(154,139104194404539),(158,27112407080),(165,136352328237113),(170,106114751594529),(178,999920077314154653),(190,74962256289173870957944864),(191,999917328266371207),(196,2066283055127843782678),(198,1292558934397468686),(203,138550948626460),(209,14430134386),(220,106115490054289),(222,2176963526717463412742),(224,235851418894368),(225,139104395796656),(226,102816619585650),(229,138548934615101),(230,1277985),(231,1818670),(233,74225155981401),(241,139104395690160),(243,1121496924475826326),(244,34154552746581075112968206),(246,15504007282),(259,968391028141899890),(266,18438295717155610491568150),(278,127008157302898),(281,106115422830749),(284,10470162465),(320,8486502191235264069766),(322,139104933027954),(323,4169256924873861939225),(329,2398346976348357214230),(331,118211057238130),(337,126456051392551),(338,139104060350578),(339,122059885224090),(340,9664061455),(343,1139547609486778482),(347,75264635318068610969821394),(351,16107307089),(360,134155586953330),(364,1139547610761625714),(372,193521630511121),(373,129755929460851),(381,1139532765072941213),(389,102816619257970),(390,136903762043084),(395,2029367048981885141006),(420,14832697501),(443,819740354534367366),(467,37783101318056363772248104),(500,76473708738656327737770163),(519,13872496542763753201720),(531,219910647988282),(550,20065976360),(554,3449143),(570,1771099121151471960078),(571,3547423),(574,11142297321521979711530),(581,3481903),(584,12987642871347533242400),(588,1400676665629884454),(590,3547447),(598,3547457),(599,3285347),(603,11806208973589243494429),(621,3383655),(640,1288077325875019790),(643,106114684551325),(645,299615645461891771489036132384),(663,117659959230487),(673,824242854582960266),(711,2064570),(719,3383583),(728,119311441690777),(742,562998336295403549),(756,3383607),(765,16980353224),(771,3481969),(780,13208332681418425950255),(784,1139532765609935048),(795,122059885076619),(805,1585317652208025625),(806,999917328870744214),(817,396360749821411350),(821,139104194674893),(836,122060556353741),(838,1139532765609959624),(848,118207768879242),(863,1071983720075436198),(864,16980345019),(869,1974487),(876,136903761952921),(879,1139540462862344349),(901,102265051635847),(912,114912589840528),(919,12483526683),(923,238046415110158),(938,67103352950441142543122578),(945,139100771664029),(958,14362542169),(964,1121502422637977753),(976,118211594469526),(982,1139544861982597307),(993,222654258888719),(994,2072733),(995,139104395854000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2569663,get4 s2569663 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2569663 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xcca01ec2150525 0x2d42fd87210086 0xa941e081c30f8e 0x962020c001075a) (w 0x102021c0b7042e 0x167c25180430332 0x3f4009854f021a 0xaa40db80408087)) (q (w 0x158c009854f0086 0x9a009c0fd001a 0xdc103817f0d1a 0x153c2c0817d006a) (w 0x9e00081a30012 0x42be81e9039d 0x128c0178258806f 0xbe239859f0c0e))) (q (q (w 0x42c04e87c30279 0x142c0fe81ff005e 0x153c0d0803503a6 0x16042be857b0012) (w 0x158c0138579006e 0x3400e80130002 0x16c2009c58f01fa 0x31c326852d0d1a)) (q (w 0x158c01e8093012e 0x40d1855703ee 0x52c00a803c804f 0x9c2bc85570ac6) (w 0x3f4009800d0b02 0x134c25684b6802b 0xcf41a68357032e 0xbfc2d8829b0106)))) (q (q (q (w 0x25c2bc8535018e 0x7dc01e80930142 0x542b785990abe 0x3c407e800d0026) (w 0x362b881210ae2 0x68c14282af056d 0x434440138002 0x28401d8578802b)) (q (w 0x1e2013c0fd0126 0x7bc03781370052 0x1cbc3318189057e 0xc1435f813f0f8a) (w 0x19ac2bc822d04e6 0x7b400f801700fa 0x9c2c0858f078e 0x155c039802d01fa))) (q (q (w 0x86c0c64017805a 0x73200fc3170222 0x5c013c58f0f8a 0xa61a786de802f) (w 0xbe23e819d0379 0x15ea01ac0d30045 0xdec24c40378262 0xa8c2c0800703be)) (q (w 0xdc026857d0af6 0x87c01a821d00e6 0x1e21280dd01b6 0xe4c2d880290a69) (w 0x68c1a48083002a 0xa438582808053 0x1f40d180c70c9a 0x25c00b802d0046))))) (q (q (q (q (w 0x405085790126 0x15ea011c423084a 0x12c2be821b005e 0xa8c00f81df009a) (w 0x11cc245847108aa 0x1c011854f0216 0x5c004854f005a 0x1e013802d0aae)) (q (w 0x10942c781b50081 0x74403a4007800e 0x50c02681df03ba 0x1c2b140098062) (w 0x42c004810e800f 0xa9a004c477093a 0x431040178002 0x8e0008754803f))) (q (q (w 0x2aa013c0010c6d 0x400140298002 0x8600080208007 0xbea017c00102c9) (w 0x24c3d040018002 0x136c0ee861904ea 0x32018c1430bd2 0x84c003c073000e)) (q (w 0xd609a8006801b 0xd3c014839507d1 0x3a412380010066 0x8cc0034001800e) (w 0xce0b180068053 0x1a01bc23f000d 0x904003403b838a 0x1061228006807b)))) (q (q (q (w 0x1a021c00d084d 0x1d8c00340458d82 0x9e0138006808f 0x1a026c789000d) (w 0x3cc003404f8f5a 0x96012800680a3 0x1a001c003000d 0x12400340538616)) (q (w 0x15605680068093 0x1a02bc00d02b1 0x44003402f805e 0x260068008800f) (w 0x68c08080210015 0x4602c8256801b 0x11a010c44d00ad 0x14417540018002))) (q (q (w 0xcc02083b5008a 0x8e2022c4210b06 0x141a023c113004a 0x44c023804d02aa) (w 0x68415180a2808f 0x15e151828680a3 0x155a02cc0450005 0x742b8852d00ae)) (q (w 0x164007857d0032 0x16601e80cc80af 0xd4027838d05a1 0x103c2c0404f8092) (w 0x6e2018c03109fe 0x13c1f9803103de 0xd7c02c81390af6 0x40d18043095e)))))) (q (q (q (q (q (w 0x15f401e84290032 0xf1c0248013001e 0x155c02b8045006a 0x19a000c057005a) (w 0x8c1bb8297072e 0x15c01680c70056 0xd5a009c0450346 0x11404b800909a6)) (q (w 0x5419e852d0032 0x15ec00982ff061a 0x11400d801d0346 0x4e02b802d0aae) (w 0x138c1b3837b0b01 0x50c02280970012 0x341ae852d0032 0xb40d180270af6))) (q (q (w 0x3c2be801d0002 0x155c009804500ae 0x1472009c057005a 0x134c174864b01c2) (w 0x15f42bd877d0012 0x15c2bc80450032 0x400785570a5a 0x15c01680130a5e)) (q (w 0x602b80fb003a 0x11402083b505b1 0x31c01386a08027 0x11400083150346) (w 0x8e151809e8037 0x68429e85cd0b05 0xe9c01f402b8ae2 0x107c1bc85830396)))) (q (q (q (w 0x8c0f781f303e2 0xac0d083030602 0xc600c857d0ae2 0xc417f802b0af9) (w 0x4c00d85790032 0x142015c557003a 0x13dc1e884310042 0x160c23a80090096)) (q (w 0x107c1bc82a30af6 0x8c0f781f303e2 0x11400c85710342 0x6c00e85790026) (w 0x4e00d85790142 0x15f2010c34d005d 0xac01086d90026 0x150a009c5570002))) (q (q (w 0xec0f38053000e 0x4a003c0450002 0x31a003c007001e 0x68c01380010d42) (w 0x7042704013808a 0x2a43d082750c32 0xcf4006800b06ba 0xc4c14d8015003e)) (q (w 0x15ec00982ff0b62 0x1140d18039004e 0x7400c80070002 0x6840a58022803f) (w 0x15f42bc80190ae2 0x155c003801d003e 0x78c2168582803f 0x66411885050822))))) (q (q (q (q (w 0x8c0088009060a 0x52c151857b0b02 0x28402280190ae2 0x1c00f86cb0af2) (w 0x1140018557003a 0x16c41a580148007 0x402281a30026 0xe03f8002800f)) (q (w 0x1e00180070091 0x400181370049 0x132c068853c8013 0x4615485010b3e) (w 0x160c15f85790aae 0x134023800f0036 0x1c001802d0002 0x1862007c0190012))) (q (q (w 0x34c13a873709c6 0xd7405480170f42 0x4c006800b0b62 0x68c01c80270af6) (w 0x402280050aae 0x6400482a9000e 0xc016801d001e 0xdc02a857a8003)) (q (w 0xafc15480110142 0x7400180190012 0x15e400385830aae 0x6001802d0002) (w 0x8e4002c0330051 0x600180090002 0x1242002c0050005 0x241548007017e)))) (w 0x3c36585790032 0xb42ab8001000a 0x2400282390006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h39 h55 h59 h61 h79 h86 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2569663 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1413,Z3003,(R u1 Z9 1)⟩,⟨(R u65 Z446 65),(R (R Z1795 u97 97) u103 103),Z3496,(R u65 Z446 65)⟩,⟨Z720,(R u48 Z2224 48),Z3860,Z720⟩,⟨Z1129,Z2679,(R (R Z4112 u39 39) u103 103),Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1478,(R u63 (R u61 Z3125 61) 63),(R u65 Z129 65)⟩,⟨(R u15 Z531 15),(R u34 Z1918 34),Z3613,(R u15 Z531 15)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u109 Z2304 109),Z3916,(R u48 (R u15 Z787 15) 48)⟩,⟨Z1191,(R (R u117 Z2751 117) u125 125),Z1191,Z1191⟩⟩,⟨⟨(R u86 Z276 86),Z1530,(R (R Z3227 u125 125) u128 128),(R u86 Z276 86)⟩,⟨Z605,Z2053,Z3716,Z605⟩,⟨Z934,(R u48 Z2343 48),Z3955,Z934⟩,⟨(R Z1260 u17 17),(R u127 (R u117 Z2834 117) 127),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z386,(R Z1653 u95 95),Z3395,Z386⟩,⟨Z650,(R u98 Z2145 98),Z3791,Z650⟩,⟨(R u86 Z1057 86),(R u117 Z2525 117),Z4050,(R u86 Z1057 86)⟩,⟨Z1369,Z2912,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1430,(R (R Z3017 u90 90) u114 114),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z3539,(R u65 Z452 65)⟩,⟨(R u15 Z735 15),Z2233,Z3868,(R u15 Z735 15)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2697 u84 84) u114 114),Z4123,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z185,(R (R Z1495 u95 95) u125 125),Z3177,Z185⟩,⟨Z547,(R u98 Z1937 98),Z3617,Z547⟩,⟨(R u48 Z793 48),(R u109 Z2311 109),Z3924,(R u48 Z793 48)⟩,⟨(R u86 Z1210 86),(R (R (R Z2776 u22 22) u50 50) u53 53),(R u86 Z1210 86),(R u86 Z1210 86)⟩⟩,⟨⟨(R u15 Z308 15),(R u86 Z1540 86),Z3317,(R u15 Z308 15)⟩,⟨Z613,Z2064,Z3756,Z613⟩,⟨Z962,(R u109 Z2362 109),Z3960,Z962⟩,⟨Z1280,(R u127 (R u117 Z2847 117) 127),Z1280,Z1280⟩⟩,⟨⟨Z403,(R (R Z1657 u95 95) u128 128),Z3445,Z403⟩,⟨(R u109 Z654 109),(R u98 Z2158 98),Z3816,(R u109 Z654 109)⟩,⟨(R u117 Z1065 117),(R (R Z2620 u55 55) u59 59),Z4061,(R u117 Z1065 117)⟩,⟨(R Z1391 u123 123),Z2948,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1444 u84 84) u90 90),(R (R Z3094 u59 59) u64 64),(R u1 Z92 1)⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1837 98),Z3560,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2257,Z3881,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1178,(R u117 Z2730 117),Z4163,Z1178⟩⟩,⟨⟨(R u1 Z205 1),Z1500,(R u61 Z3186 61),(R u1 Z205 1)⟩,⟨(R Z559 u79 79),(R u98 Z1944 98),Z3632,(R Z559 u79 79)⟩,⟨Z814,(R u109 Z2320 109),Z3937,Z814⟩,⟨Z1217,(R u117 (R u86 Z2783 86) 117),Z1217,Z1217⟩⟩,⟨⟨Z332,Z1606,Z3327,Z332⟩,⟨Z617,(R u109 Z2102 109),Z3763,Z617⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2381 u112 112),Z4030,(R (R Z967 u81 81) u84 84)⟩,⟨(R u18 Z1290 18),(R (R Z2881 u55 55) u64 64),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1739 98),Z3463,(R u1 Z414 1)⟩,⟨Z671,(R (R Z2191 u47 47) u59 59),Z3829,Z671⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z2641 u123 123),(R (R Z4067 u39 39) u103 103),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1395,(R (R Z2964 u123 123) u125 125),Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u61 Z1457 61),(R (R Z3118 u123 123) u128 128),(R u65 Z125 65)⟩,⟨(R u15 Z519 15),(R u98 Z1841 98),Z3577,(R u15 Z519 15)⟩,⟨(R u48 (R u15 Z781 15) 48),Z2269,Z3901,(R u48 (R u15 Z781 15) 48)⟩,⟨Z1182,(R u117 Z2739 117),Z4167,Z1182⟩⟩,⟨⟨(R u65 Z233 65),Z1512,Z3223,(R u65 Z233 65)⟩,⟨Z588,(R u48 Z2026 48),Z3641,Z588⟩,⟨(R (R Z825 u79 79) u112 112),(R (R u109 Z2327 109) u125 125),Z3945,(R (R Z825 u79 79) u112 112)⟩,⟨Z1228,Z2793,Z1228,Z1228⟩⟩,⟨⟨Z374,(R (R Z1630 u31 31) u64 64),Z3337,Z374⟩,⟨(R u15 Z621 15),(R Z2114 u97 97),Z3774,(R u15 Z621 15)⟩,⟨(R (R (R Z1048 u17 17) u22 22) u53 53),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4039,(R (R (R Z1048 u17 17) u22 22) u53 53)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2907 u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),Z1780,Z3488,(R u65 Z434 65)⟩,⟨Z695,(R Z2219 u123 123),Z3848,Z695⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2647,(R (R Z4103 u39 39) u103 103),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1404,(R Z2990 u50 50),Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1418,(R (R Z3013 u90 90) u114 114),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R u34 Z1800 34),Z3517,(R u65 Z447 65)⟩,⟨Z721,(R u48 Z2228 48),Z3861,Z721⟩,⟨Z1135,Z2681,(R (R Z4113 u39 39) u103 103),Z1135⟩⟩,⟨⟨(R u65 Z130 65),Z1479,(R u63 (R u61 Z3128 61) 63),(R u65 Z130 65)⟩,⟨Z541,(R u34 Z1923 34),Z3614,Z541⟩,⟨(R u48 Z790 48),(R u109 Z2306 109),Z3917,(R u48 Z790 48)⟩,⟨Z1192,(R (R u117 Z2752 117) u125 125),Z1192,Z1192⟩⟩,⟨⟨(R u86 Z281 86),(R u86 Z1534 86),(R Z3228 u125 125),(R u86 Z281 86)⟩,⟨Z607,Z2056,Z3719,Z607⟩,⟨Z935,(R u48 Z2344 48),Z3957,Z935⟩,⟨Z1273,(R u127 Z2837 127),Z1273,Z1273⟩⟩,⟨⟨Z400,(R (R Z1654 u95 95) u128 128),Z3397,Z400⟩,⟨(R u109 Z651 109),(R u98 Z2151 98),Z3792,(R u109 Z651 109)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4053 u39 39) u103 103),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1370,(R u61 Z2931 61),Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1439,Z3071,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z472,(R u98 Z1827 98),Z3540,Z472⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u48 Z2242 48),Z3870,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2699 u84 84) u114 114),Z4155,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1496 u95 95) u125 125),(R u61 Z3183 61),(R (R Z190 u66 66) u84 84)⟩,⟨Z548,(R u98 Z1938 98),Z3618,Z548⟩,⟨(R u48 Z795 48),(R u109 Z2313 109),Z3925,(R u48 Z795 48)⟩,⟨(R u86 Z1211 86),(R (R (R Z2778 u22 22) u50 50) u53 53),(R u86 Z1211 86),(R u86 Z1211 86)⟩⟩,⟨⟨(R u15 Z314 15),(R u86 Z1541 86),Z3319,(R u15 Z314 15)⟩,⟨Z614,(R (R Z2089 u33 33) u45 45),Z3758,Z614⟩,⟨Z963,(R u109 Z2363 109),Z4017,Z963⟩,⟨(R (R Z1282 u81 81) u90 90),(R u127 Z2850 127),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z404,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3452,Z404⟩,⟨(R u109 Z663 109),(R u98 Z2160 98),Z3823,(R u109 Z663 109)⟩,⟨(R u117 Z1069 117),Z2623,Z4062,(R u117 Z1069 117)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1447,(R (R Z3096 u59 59) u64 64),(R u1 Z104 1)⟩,⟨Z512,(R u98 Z1838 98),Z3561,Z512⟩,⟨Z777,Z2258,Z3895,Z777⟩,⟨(R Z1179 u95 95),(R u117 Z2732 117),Z4164,(R Z1179 u95 95)⟩⟩,⟨⟨(R u1 Z206 1),Z1501,(R u61 Z3187 61),(R u1 Z206 1)⟩,⟨(R Z560 u79 79),(R u98 Z1948 98),Z3633,(R Z560 u79 79)⟩,⟨Z815,(R (R u109 Z2323 109) u125 125),Z3938,Z815⟩,⟨(R u86 Z1222 86),(R u117 Z2787 117),(R u86 Z1222 86),(R u86 Z1222 86)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1617,Z3328,(R (R Z348 u79 79) u103 103)⟩,⟨Z618,(R u109 Z2103 109),Z3764,Z618⟩,⟨(R u18 Z972 18),(R u127 (R u109 Z2420 109) 127),Z4034,(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),(R (R Z2884 u55 55) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z421 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3464,(R u1 Z421 1)⟩,⟨Z679,(R (R Z2193 u47 47) u59 59),Z3830,Z679⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2642 u123 123),Z4076,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1399,Z2965,Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u61 Z1465 61),(R (R Z3119 u123 123) u128 128),(R u65 Z126 65)⟩,⟨Z522,(R u117 (R u109 Z1886 109) 117),Z3578,Z522⟩,⟨(R u15 Z783 15),(R Z2271 u112 112),Z3903,(R u15 Z783 15)⟩,⟨Z1187,(R (R u117 Z2747 117) u125 125),Z1187,Z1187⟩⟩,⟨⟨(R u65 Z237 65),Z1516,(R (R Z3224 u125 125) u128 128),(R u65 Z237 65)⟩,⟨Z590,(R u48 Z2028 48),Z3644,Z590⟩,⟨(R (R Z827 u79 79) u112 112),(R (R u109 Z2328 109) u125 125),Z3946,(R (R Z827 u79 79) u112 112)⟩,⟨Z1235,(R u86 Z2794 86),Z1235,Z1235⟩⟩,⟨⟨Z377,(R (R Z1631 u31 31) u64 64),Z3339,Z377⟩,⟨(R u15 Z630 15),(R u34 Z2122 34),Z3784,(R u15 Z630 15)⟩,⟨(R u86 Z1051 86),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4047,(R u86 Z1051 86)⟩,⟨(R (R Z1364 u31 31) u59 59),(R Z2909 u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z440 65),Z1781,Z3489,(R u65 Z440 65)⟩,⟨Z701,(R Z2221 u123 123),Z3849,Z701⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2652,(R (R Z4108 u39 39) u103 103),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1406,Z2992,Z1406,Z1406⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1426,(R (R Z3015 u90 90) u114 114),(R u65 Z24 65)⟩,⟨(R u65 Z449 65),(R u34 Z1802 34),Z3521,(R u65 Z449 65)⟩,⟨Z722,(R u48 Z2229 48),Z3864,Z722⟩,⟨(R Z1150 u31 31),Z2690,Z4121,(R Z1150 u31 31)⟩⟩,⟨⟨(R Z165 u2 2),Z1481,(R u63 (R u61 Z3137 61) 63),(R Z165 u2 2)⟩,⟨Z542,(R u98 Z1932 98),Z3615,Z542⟩,⟨Z791,(R u109 Z2307 109),Z3918,Z791⟩,⟨Z1199,Z2753,Z1199,Z1199⟩⟩,⟨⟨(R u86 Z287 86),(R u86 Z1535 86),(R u127 Z3260 127),(R u86 Z287 86)⟩,⟨Z610,(R (R Z2058 u103 103) u112 112),Z3722,Z610⟩,⟨Z960,(R u48 Z2345 48),Z3958,Z960⟩,⟨Z1274,(R u127 Z2841 127),Z1274,Z1274⟩⟩,⟨⟨Z401,(R (R Z1655 u95 95) u128 128),Z3437,Z401⟩,⟨Z652,(R u98 Z2154 98),Z3800,Z652⟩,⟨Z1063,Z2594,Z4054,Z1063⟩,⟨(R (R Z1389 u95 95) u123 123),Z2946,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1441 u84 84) u90 90),(R (R Z3092 u59 59) u64 64),Z88⟩,⟨Z486,(R u98 Z1828 98),Z3542,Z486⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2252,Z3874,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u117 Z2727 117),Z4156,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1497 u95 95) u125 125),(R u61 Z3184 61),(R (R Z191 u66 66) u84 84)⟩,⟨Z554,(R u98 Z1942 98),Z3619,Z554⟩,⟨(R u48 Z796 48),(R u109 Z2315 109),(R (R Z3928 u39 39) u103 103),(R u48 Z796 48)⟩,⟨(R u86 Z1212 86),(R u117 Z2781 117),(R u86 Z1212 86),(R u86 Z1212 86)⟩⟩,⟨⟨(R u15 Z317 15),Z1542,Z3321,(R u15 Z317 15)⟩,⟨Z615,Z2093,Z3760,Z615⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2364 109),Z4019,(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2875,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z405,(R u98 Z1735 98),Z3460,Z405⟩,⟨(R u109 Z664 109),(R u98 Z2163 98),Z3826,(R u109 Z664 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2624,Z4063,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u61 Z1454 61),Z3111,(R u65 Z115 65)⟩,⟨(R u15 Z513 15),(R u98 Z1839 98),Z3572,(R u15 Z513 15)⟩,⟨(R u15 Z779 15),Z2259,Z3896,(R u15 Z779 15)⟩,⟨(R Z1180 u95 95),(R u117 Z2736 117),Z4165,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1503,Z3196,(R u65 Z231 65)⟩,⟨(R Z564 u79 79),Z2011,Z3637,(R Z564 u79 79)⟩,⟨Z817,(R (R u109 Z2325 109) u125 125),Z3939,Z817⟩,⟨(R u86 Z1223 86),(R u117 (R u86 Z2788 86) 117),(R u86 Z1223 86),(R u86 Z1223 86)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1628 u31 31) u64 64),Z3333,(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z619 15),Z2106,Z3765,(R u15 Z619 15)⟩,⟨(R u18 Z984 18),(R u48 Z2446 48),Z4035,(R u18 Z984 18)⟩,⟨(R u18 Z1303 18),Z2904,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z423 1),Z1746,Z3465,(R u1 Z423 1)⟩,⟨Z681,(R (R Z2195 u47 47) u59 59),Z3831,Z681⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2645 u123 123),Z4077,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1400,Z2966,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u61 Z1466 61),(R (R Z3120 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R u15 Z525 15),(R u117 (R u109 Z1898 109) 117),Z3579,(R u15 Z525 15)⟩,⟨(R u48 (R u15 Z784 15) 48),(R Z2275 u112 112),(R (R Z3906 u39 39) u103 103),(R u48 (R u15 Z784 15) 48)⟩,⟨Z1189,(R (R u117 Z2748 117) u125 125),Z1189,Z1189⟩⟩,⟨⟨(R u65 Z238 65),(R u86 Z1528 86),(R (R Z3225 u125 125) u128 128),(R u65 Z238 65)⟩,⟨Z594,(R u48 Z2029 48),Z3703,Z594⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2329,(R (R Z3949 u39 39) u103 103),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1236,(R u86 Z2795 86),Z1236,Z1236⟩⟩,⟨⟨Z378,Z1646,Z3341,Z378⟩,⟨(R u15 Z632 15),(R u34 Z2134 34),Z3787,(R u15 Z632 15)⟩,⟨(R u86 Z1052 86),Z2488,Z4048,(R u86 Z1052 86)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z2910 u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z441 65),Z1792,Z3491,(R u65 Z441 65)⟩,⟨Z713,(R Z2222 u123 123),Z3854,Z713⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z2673 u50 50),(R (R Z4110 u39 39) u103 103),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1407,Z2994,Z1407,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1427,(R (R Z3016 u90 90) u114 114),(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u34 Z1814 34),Z3536,(R u65 Z450 65)⟩,⟨Z723,(R u48 Z2230 48),Z3866,Z723⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2696 u84 84) u114 114),Z4122,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z172,Z1490,(R u61 (R (R Z3149 u45 45) u53 53) 61),Z172⟩,⟨Z546,(R u98 Z1936 98),Z3616,Z546⟩,⟨(R u48 Z792 48),(R u109 Z2309 109),Z3923,(R u48 Z792 48)⟩,⟨Z1202,Z2767,Z1202,Z1202⟩⟩,⟨⟨Z300,Z1536,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z300⟩,⟨Z612,(R (R Z2059 u103 103) u112 112),Z3724,Z612⟩,⟨Z961,(R u109 Z2361 109),Z3959,Z961⟩,⟨Z1277,(R u127 (R u117 Z2843 117) 127),Z1277,Z1277⟩⟩,⟨⟨Z402,(R (R Z1656 u95 95) u128 128),Z3439,Z402⟩,⟨(R u109 Z653 109),(R u98 Z2157 98),Z3813,(R u109 Z653 109)⟩,⟨(R u117 Z1064 117),(R (R Z2616 u55 55) u59 59),Z4059,(R u117 Z1064 117)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2947,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1442 u84 84) u90 90),(R (R Z3093 u59 59) u64 64),(R u1 Z89 1)⟩,⟨Z498,(R u98 Z1836 98),Z3543,Z498⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2253,Z3875,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1177 u95 95),(R u117 Z2729 117),Z4157,(R Z1177 u95 95)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1499 u95 95) u125 125),(R u61 Z3185 61),(R u1 Z195 1)⟩,⟨Z558,(R u98 Z1943 98),Z3620,Z558⟩,⟨(R u48 Z797 48),(R u109 Z2317 109),Z3929,(R u48 Z797 48)⟩,⟨Z1216,(R u117 Z2782 117),Z1216,Z1216⟩⟩,⟨⟨Z329,(R u86 Z1546 86),Z3325,Z329⟩,⟨Z616,(R u109 Z2096 109),Z3762,Z616⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2365 109),(R (R Z4022 u39 39) u103 103),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2878,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1736 98),Z3462,(R u1 Z411 1)⟩,⟨(R Z665 u79 79),Z2170,Z3828,(R Z665 u79 79)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2633,Z4064,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1394,(R (R Z2961 u123 123) u125 125),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u61 Z1456 61),Z3112,(R u65 Z117 65)⟩,⟨(R u15 Z518 15),(R u98 Z1840 98),Z3575,(R u15 Z518 15)⟩,⟨(R u15 Z780 15),Z2265,Z3900,(R u15 Z780 15)⟩,⟨(R Z1181 u95 95),(R u117 Z2738 117),Z4166,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1504,(R Z3203 u64 64),(R u65 Z232 65)⟩,⟨Z565,(R u48 Z2025 48),Z3639,Z565⟩,⟨Z820,(R (R u109 Z2326 109) u125 125),Z3944,Z820⟩,⟨(R u86 Z1224 86),(R u117 (R u86 Z2789 86) 117),(R u86 Z1224 86),(R u86 Z1224 86)⟩⟩,⟨⟨Z369,(R (R Z1629 u31 31) u64 64),Z3335,Z369⟩,⟨(R u15 Z620 15),(R u109 Z2109 109),Z3771,(R u15 Z620 15)⟩,⟨Z1023,(R (R u48 (R Z2458 u47 47) 48) u64 64),(R (R Z4038 u39 39) u103 103),Z1023⟩,⟨Z1341,(R Z2906 u128 128),Z1341,Z1341⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1769 u33 33) u39 39),Z3467,(R u1 Z424 1)⟩,⟨Z692,(R Z2217 u123 123),Z3832,Z692⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z2646 u123 123),Z4078,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1401,(R Z2989 u50 50),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u61 Z1467 61),(R (R Z3122 u123 123) u128 128),(R u65 Z128 65)⟩,⟨(R u15 Z530 15),(R u34 Z1917 34),Z3582,(R u15 Z530 15)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u109 Z2303 109),Z3914,(R u48 (R u15 Z786 15) 48)⟩,⟨Z1190,(R (R u117 Z2750 117) u125 125),Z1190,Z1190⟩⟩,⟨⟨(R u65 Z239 65),Z1529,(R (R Z3226 u125 125) u128 128),(R u65 Z239 65)⟩,⟨Z603,(R u48 Z2031 48),Z3706,Z603⟩,⟨Z917,(R u48 Z2342 48),Z3950,Z917⟩,⟨Z1247,(R u86 Z2799 86),Z1247,Z1247⟩⟩,⟨⟨Z384,Z1649,Z3352,Z384⟩,⟨(R Z643 u45 45),(R u34 Z2137 34),Z3789,(R Z643 u45 45)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4049,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2911 u128 128),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1794 u97 97) u103 103),Z3495,(R u65 Z443 65)⟩,⟨Z718,Z2223,Z3858,Z718⟩,⟨(R u86 Z1126 86),Z2678,(R (R Z4111 u39 39) u103 103),(R u86 Z1126 86)⟩,⟨Z1412,Z2997,Z1412,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
