import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2454419 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136355683172466) (lf 90119) (lf 90119)) (lf 102815948431499) (lf 1540279456911474758) (lf 3195173)) (node (lf 113809185431687) (lf 101167352135846) (lf 14832803997) (lf 3309923)) (node (lf 101715631349911) (lf 1876181) (lf 136904835670185) (lf 128653061865496)) (node (lf 2214830105) (lf 14832771277) (lf 16443416757) (lf 16241770610))) (node (node (lf 10134560903) (lf 15906218125) (lf 53332287348809) (lf 3522871)) (node (lf 720655664502898824) (lf 136901614297257) (lf 12986944727638820388896) (lf 3506545)) (node (lf 10404224881745549475850) (lf 118210990497927) (lf 129207851638955) (lf 136349911810076)) (node (lf 1008894837821505680) (lf 1071970524325265550) (lf 942187) (lf 123157785346106))) (node (node (lf 110511187435657) (lf 133603213615283) (lf 136903762043081) (lf 3293509)) (node (lf 116560313385109) (lf 103916399583387) (lf 827491) (lf 3277179)) (node (lf 85837127663781805736280084) (lf 15638012103) (lf 16040911023) (lf 1425443)) (node (lf 1482921) (lf 1008921229322191048) (lf 140753864720572) (lf 123159127523406))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 14832722075) (lf 3342675)) (node (lf 100615985504407) (lf 12684992669) (lf 128108608643239) (lf 15436218470)) (node (lf 1288047087694594062) (lf 15772278987) (lf 134156727894194) (lf 15704342563)) (node (lf 100617059360903) (lf 7852466261) (lf 3350935) (lf 126458870415456)))) (node (node (node (lf 1335431) (lf 129205167055019) (lf 1540278906820018198) (lf 3162407)) (node (lf 96217938911371) (lf 1515577) (lf 123709890928797) (lf 3457383)) (node (lf 119309428072601) (lf 56630151028807) (lf 1925227) (lf 10940022812)) (node (lf 88521357631641) (lf 15906480269) (lf 1693419988130267192) (lf 113261912113206))) (node (node (lf 13355835527) (lf 96218677297294) (lf 66526426882073) (lf 3522875)) (node (lf 936836693155233928) (lf 833265998702641304) (lf 1153045214430625952) (lf 3309941)) (node (lf 102814874558603) (lf 127007486173319) (lf 1062978719843958954) (lf 100066161770526)) (node (lf 417827) (lf 53331750412361) (lf 17248985325) (lf 128655343566906))) (node (node (lf 1812062219) (lf 1089973376486105250) (lf 123709622493337) (lf 3342663)) (node (lf 47830433718291) (lf 103366643761306) (lf 1876195) (lf 10201727000)) (node (lf 103914386186389) (lf 15638143177) (lf 860241) (lf 12482723875)) (node (lf 1876149) (lf 47834460741651) (lf 2097390) (lf 128656685744206))) (node (node (lf 112710479126669) (lf 16443154581) (lf 14765605018) (lf 3490135)) (node (lf 118209782161559) (lf 175925887434784) (lf 1071984270166999238) (lf 85772107743256)) (node (lf 720663361889681550) (lf 1053955576194228362) (lf 66528306159701) (lf 16643981347)) (node (lf 6715398561535624495238) (lf 14564368595) (lf 3547567) (lf 15436914790)))) (node (node (node (lf 1006706695) (lf 8633913991695816810658) (lf 118761685926086) (lf 3162419)) (node (lf 113810124955783) (lf 8120639543) (lf 14832803997) (lf 3342697)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 131407546245323) (lf 10469531676)) (node (lf 123705863954585) (lf 1504246261309063182) (lf 136905641238745) (lf 15369420854))) (node (node (lf 7305658333200028598407) (lf 130853629116558) (lf 53332287234073) (lf 3440961)) (node (lf 5570207763) (lf 1116994424494424216) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 10671579275) (lf 1035945575462789254) (lf 15906726093) (lf 117658348077086)) (node (lf 1466531) (lf 6510223433) (lf 17248919741) (lf 14362001475))) (node (node (lf 11476770955) (lf 3825639445) (lf 136904298930329) (lf 3391821)) (node (lf 30238650327059) (lf 4094124085) (lf 1892455) (lf 1425552)) (node (lf 8117288054694580748428) (lf 1663051) (lf 7852679251) (lf 13825761358)) (node (lf 1324087979878400006) (lf 133605092925651) (lf 3162371) (lf 14362124374))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 53332555767837) (lf 3375457)) (node (lf 118209782145159) (lf 811075) (lf 1071983720075411622) (lf 100065759117336)) (node (lf 87421510402190) (lf 6241787981) (lf 16712114419) (lf 1425475)) (node (lf 12416524425) (lf 14832836821) (lf 3391773) (lf 16242221170)))) (node (node (node (lf 2617434119) (lf 12684992683) (lf 118211594469526) (lf 3359031)) (node (lf 7600842271574581174410) (lf 8120639513) (lf 1585320401323098192) (lf 3375473)) (node (lf 17044376608779) (lf 118211393167559) (lf 130307900137643) (lf 15369207836)) (node (lf 123705863938193) (lf 1071971074416656582) (lf 1153058410180968664) (lf 136351656640566))) (node (node (lf 92919001325703) (lf 63225610018867) (lf 119311441764505) (lf 3547567)) (node (lf 5570256915) (lf 3959840795) (lf 1053968771944571042) (lf 3539321)) (node (lf 1286173) (lf 5973352521) (lf 16040943847) (lf 126454441230366)) (node (lf 1384611) (lf 114912858284177) (lf 16443482301) (lf 15704342595))) (node (node (lf 13624270987) (lf 12685058227) (lf 9150562459341049888920) (lf 3490127)) (node (lf 47830836371463) (lf 12685107381) (lf 1612345848116068390) (lf 13825605710)) (node (lf 8117414157133615890572) (lf 129206509478091) (lf 134706483716307) (lf 15033720928)) (node (lf 127005338443943) (lf 5973385299) (lf 3260675) (lf 133055269191766))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 15101305037) (lf 3490145)) (node (lf 963870386419851398) (lf 1745097) (lf 13282196222757368004680) (lf 117657945423896)) (node (lf 53328528793629) (lf 14027432139) (lf 16443662517) (lf 1425509)) (node (lf 1400875) (lf 16443416725) (lf 3473695) (lf 133056342933606))))) (node (node (node (node (lf 155655) (lf 129205167038635) (lf 12617969311018801217558) (lf 3260709)) (node (lf 96217938927759) (lf 101167352135830) (lf 1810637) (lf 3342691)) (node (lf 119307817394327) (lf 125358554317000) (lf 1117020816129425608) (lf 133051108442136)) (node (lf 53328528777241) (lf 15906513101) (lf 9150688575524852891828) (lf 16644423800))) (node (node (lf 13355786375) (lf 1062952877763674252) (lf 66526963769431) (lf 3359035)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 1153045214430691536) (lf 3539313)) (node (lf 87421711769739) (lf 127007083520135) (lf 1071986469458690250) (lf 10603487262)) (node (lf 1008894837821472912) (lf 1712209) (lf 942139) (lf 12483076154))) (node (node (lf 110512261243017) (lf 133603213631667) (lf 119311441666201) (lf 3342661)) (node (lf 116560313417877) (lf 102816351084699) (lf 860261) (lf 3342715)) (node (lf 85837127663781805736280076) (lf 13490512009) (lf 16040714415) (lf 1425571)) (node (lf 1876137) (lf 941365585509941392) (lf 140753327849660) (lf 13825253454))) (node (node (lf 42333143932939) (lf 16443187381) (lf 14161633435) (lf 3359063)) (node (lf 118208171548823) (lf 851282596235411612) (lf 131407143526599) (lf 15704653930)) (node (lf 1288047087694561294) (lf 13893197963) (lf 134156727763122) (lf 15704809578)) (node (lf 127005875364007) (lf 5973385237) (lf 3449251) (lf 128657893703776)))) (node (node (node (lf 1335435) (lf 129204361715851) (lf 119311441748167) (lf 3211559)) (node (lf 113810124955787) (lf 3825655861) (lf 15101305037) (lf 3506535)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 7315742819) (lf 11678220316)) (node (lf 88521357631633) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 117659958689846))) (node (node (lf 11208417415) (lf 130853629149350) (lf 66526963769429) (lf 3277117)) (node (lf 936836693155217544) (lf 1116994424628740264) (lf 1153045214162190496) (lf 3342709)) (node (lf 10537361547) (lf 127008023044231) (lf 1071985919098699946) (lf 102265185058846)) (node (lf 811043) (lf 5436465225) (lf 17248985309) (lf 133053390143546))) (node (node (lf 5033287691) (lf 1482805) (lf 136903762026649) (lf 3162443)) (node (lf 30238650343447) (lf 846779546229620890) (lf 1908965) (lf 10470162460)) (node (lf 121506572230805) (lf 14564270217) (lf 202317388120144) (lf 12483584058)) (node (lf 1026919682631073954) (lf 63227757748243) (lf 2105593) (lf 133054732320846))) (node (node (lf 774704907479523466) (lf 1499191) (lf 120960373571738) (lf 3539287)) (node (lf 100615985488007) (lf 581699) (lf 1071984270166999206) (lf 86871619387416)) (node (lf 87971601793174) (lf 1679437) (lf 66528306159669) (lf 16644333688)) (node (lf 8486285992611741450374) (lf 14832804051) (lf 3424537) (lf 15704342629)))) (node (node (node (lf 1543626759) (lf 8633859947400709554314) (lf 972895731106496662) (lf 3277107)) (node (lf 113811198697607) (lf 66524279136281) (lf 14832738461) (lf 3244397)) (node (lf 7969822190145161560200) (lf 98530627489893313900199942) (lf 131407546245291) (lf 113260167282716)) (node (lf 123705863954577) (lf 1504246261309030414) (lf 136905641238713) (lf 126456051843126))) (node (node (lf 84122371432583) (lf 1071952929991475342) (lf 66526963769369) (lf 3473729)) (node (lf 3422740499) (lf 1531963) (lf 106994141352965631956762658) (lf 3449251)) (node (lf 12550660251) (lf 1646665) (lf 15906726061) (lf 123155906297886)) (node (lf 1859747) (lf 123709085573325) (lf 17248788669) (lf 15033172035))) (node (node (lf 13624254603) (lf 7852204085) (lf 136903761928345) (lf 3359055)) (node (lf 47830836371475) (lf 4094124061) (lf 57731273252903) (lf 12214992950)) (node (lf 8117414157133615939732) (lf 43435877294091) (lf 7852679219) (lf 14362001443)) (node (lf 1324114368157466630) (lf 16309199059) (lf 3187075) (lf 15369683030))) (node (node (lf 43432789794827) (lf 1396146674501730326) (lf 53332555702301) (lf 3408225)) (node (lf 819742003801809030) (lf 696397) (lf 1908841) (lf 102264782405656)) (node (lf 1318945) (lf 5436448781) (lf 136905641320661) (lf 13825851470)) (node (lf 15637881001) (lf 16443449557) (lf 3359007) (lf 16643981413)))) (node (node (node (lf 4764917767) (lf 15906218155) (lf 1777753) (lf 3424567)) (node (lf 7600842271574581174406) (lf 101717107974297) (lf 1585320401323098144) (lf 3441009)) (node (lf 32437673631771) (lf 127007486189767) (lf 131407411962059) (lf 126454307012636)) (node (lf 123705863905425) (lf 936862535504150670) (lf 1153058410180968632) (lf 12482797626))) (node (node (lf 110511187370119) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3178821)) (node (lf 5570453523) (lf 11584825526706189451290) (lf 1089997568963535010) (lf 3187075)) (node (lf 33537051025429) (lf 7047094345) (lf 16040943823) (lf 128653464518686)) (node (lf 1417379) (lf 123709085573265) (lf 15906611389) (lf 16241279043))) (node (node (lf 11476885643) (lf 12148170901) (lf 9150593986187708924056) (lf 3539279)) (node (lf 47832447049751) (lf 12685107373) (lf 1612345298024710182) (lf 14362476630)) (node (lf 1302559) (lf 113813212455051) (lf 134706483585203) (lf 1876003)) (node (lf 100616656707719) (lf 6241820755) (lf 3285391) (lf 136353804124246))) (node (node (lf 113809185431691) (lf 101717107859607) (lf 1843421) (lf 3514795)) (node (lf 1253401) (lf 1876169) (lf 136904835915977) (lf 123155503644696)) (node (lf 2214846489) (lf 14832738507) (lf 134706483601589) (lf 1876142)) (node (lf 102816082665643) (lf 9003002018649834406036) (lf 3490079) (lf 136354877866086))))) (node (node (node (node (lf 9518817198302440800262) (lf 129204227498123) (lf 1540279456911474710) (lf 3309861)) (node (lf 113810124972175) (lf 101167352037526) (lf 1810589) (lf 3359079)) (node (lf 119309428007063) (lf 1630279) (lf 1049465172316979368) (lf 136349643374616)) (node (lf 6509830173) (lf 14027432077) (lf 2039929) (lf 102266795671606))) (node (node (lf 10134610055) (lf 96218744414351) (lf 53332287348761) (lf 3440955)) (node (lf 936828446616682632) (lf 136901614280857) (lf 1013430876934635680) (lf 3195253)) (node (lf 102815008792731) (lf 127008023109831) (lf 1071986469458690218) (lf 10940039198)) (node (lf 1008894837687255184) (lf 53331750412365) (lf 876603) (lf 15369453626))) (node (node (lf 900812294652502150) (lf 837769598330101922) (lf 136903762043033) (lf 3162439)) (node (lf 1237015) (lf 103366643826858) (lf 893029) (lf 3416479)) (node (lf 103914654638235) (lf 14564335817) (lf 1076488969238724782) (lf 12214255651)) (node (lf 1482925) (lf 1728595) (lf 134156258083004) (lf 15369617486))) (node (node (lf 86321394720907) (lf 12685058197) (lf 14765670602) (lf 3424599)) (node (lf 100615582834823) (lf 499769) (lf 131407143526567) (lf 16241524850)) (node (lf 1288046537603203086) (lf 129206509461643) (lf 133605831098546) (lf 16241279011)) (node (lf 127005338427527) (lf 7852499029) (lf 3482023) (lf 133055940280416)))) (node (node (node (lf 10872766598) (lf 129205167022219) (lf 119311441748119) (lf 3309863)) (node (lf 113811198697611) (lf 66524279136309) (lf 123709890863261) (lf 3539303)) (node (lf 7969714099905612644488) (lf 47834057990151) (lf 7315742795) (lf 100066027552796)) (node (lf 123705863954589) (lf 1695823) (lf 1693419987324829752) (lf 123157516910646))) (node (node (lf 13355901063) (lf 1071952929991475342) (lf 53332287332377) (lf 3350935)) (node (lf 1812111379) (lf 1116994424628740248) (lf 1859683) (lf 3252619)) (node (lf 12550643867) (lf 963883583378350214) (lf 1941613) (lf 10603749406)) (node (lf 1368227) (lf 6510223439) (lf 17248985277) (lf 136351925076026))) (node (node (lf 5033517067) (lf 4094074931) (lf 136904298930377) (lf 3293515)) (node (lf 47830836387863) (lf 102816283967642) (lf 1941733) (lf 10604380190)) (node (lf 103914386186381) (lf 15638012041) (lf 1990771) (lf 1335363)) (node (lf 1368103) (lf 12470512450370236071954) (lf 2105569) (lf 136353267253326))) (node (node (lf 918828891648401546) (lf 31339772698647) (lf 14094516378) (lf 3244381)) (node (lf 118208171532423) (lf 614467) (lf 1044962122311188646) (lf 10939990040)) (node (lf 87971601793166) (lf 6241755211) (lf 66528305913909) (lf 12215238710)) (node (lf 12416524455) (lf 16443416787) (lf 3522841) (lf 15705350250)))) (node (node (node (lf 2617368583) (lf 8633913990596238000266) (lf 118761685926038) (lf 3309875)) (node (lf 113811198828687) (lf 3825639449) (lf 1843297) (lf 3342701)) (node (lf 1269787) (lf 98531217785703672605851654) (lf 130307900334283) (lf 117658213859356)) (node (lf 88521223381137) (lf 1504245711217672206) (lf 141303956185305) (lf 128655075131446))) (node (node (lf 92918464454791) (lf 1466419) (lf 123709622509781) (lf 3506497)) (node (lf 5570224147) (lf 4094124083) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 12550627467) (lf 5436416071) (lf 15906480301) (lf 10604027934)) (node (lf 434211) (lf 114912858316945) (lf 16443613405) (lf 1876035))) (node (node (lf 10403045515) (lf 7852236853) (lf 9150593986187843240136) (lf 3440975)) (node (lf 47832446984211) (lf 4094074909) (lf 1612345848116297798) (lf 12483428410)) (node (lf 8117414157133615939724) (lf 12175328511995280900106) (lf 64329148555347) (lf 14362632278)) (node (lf 100617059377319) (lf 16309215443) (lf 3195139) (lf 126458199326806))) (node (node (lf 43432789794823) (lf 1396146124410372118) (lf 1567303803253391388) (lf 3440993)) (node (lf 963857191877664902) (lf 11953940565911115726914) (lf 8121032807) (lf 10201096216)) (node (lf 18144022470681) (lf 7315628109) (lf 136905641320629) (lf 14362722390)) (node (lf 15637749897) (lf 14564368533) (lf 3408159) (lf 16644874360)))) (node (node (node (lf 4765048839) (lf 12684992653) (lf 53332287348821) (lf 3473719)) (node (lf 7600842271574514024582) (lf 136901614297269) (lf 1585320401323032608) (lf 3457393)) (node (lf 32437673615379) (lf 113812943986823) (lf 131407411962027) (lf 128653330300956)) (node (lf 725166411895472272) (lf 1071971074416656526) (lf 1153058410180837560) (lf 113262180548666))) (node (node (lf 110512261111943) (lf 102816619602099) (lf 136904298930391) (lf 3195205)) (node (lf 99516339658901) (lf 103916399648939) (lf 1089999767986790562) (lf 3219847)) (node (lf 51131384569883) (lf 14027399367) (lf 16040943791) (lf 133051511095326)) (node (lf 1482915) (lf 123709085556881) (lf 140753864851676) (lf 16643981379))) (node (node (lf 13624369291) (lf 16443154611) (lf 14832787659) (lf 3162451)) (node (lf 47832446984199) (lf 12685107357) (lf 131407277777123) (lf 15033565280)) (node (lf 17044242358287) (lf 15772262603) (lf 133605898215603) (lf 15435874339)) (node (lf 127005875314855) (lf 7852433491) (lf 3293443) (lf 15033213024))) (node (node (lf 87420906365063) (lf 100617327796375) (lf 15101304989) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 136904835915945) (lf 15369175064)) (node (lf 53328528793625) (lf 15906480331) (lf 16712114389) (lf 15436464230)) (node (lf 96218878664843) (lf 1761367) (lf 3522847) (lf 133056611369066))))) (node (node (node (node (lf 1138823) (lf 102816082649227) (lf 1540279456911376406) (lf 3326245)) (node (lf 113811198713999) (lf 100617260679318) (lf 15101305045) (lf 3424615)) (node (lf 119309428007061) (lf 47834058006599) (lf 1117020815994978472) (lf 86871887822876)) (node (lf 6509830169) (lf 15906611405) (lf 1693419988130267224) (lf 12214362166))) (node (node (lf 11208351879) (lf 131403384971407) (lf 66526426882121) (lf 3473723)) (node (lf 936836693155233932) (lf 136901614182553) (lf 1153045214430691488) (lf 3277173)) (node (lf 10671595675) (lf 118211393151111) (lf 1071986469458493610) (lf 11678236702)) (node (lf 319523) (lf 5436465229) (lf 207815348928570) (lf 126456320278586))) (node (node (lf 1138699) (lf 1089971177462849698) (lf 136904298930389) (lf 3293511)) (node (lf 17044108140563) (lf 103366643826842) (lf 958565) (lf 3383707)) (node (lf 121506840682651) (lf 15638077641) (lf 893033) (lf 12215148598)) (node (lf 1876141) (lf 63227757764691) (lf 2105583) (lf 126457662455886))) (node (node (lf 95118293082253) (lf 16443220149) (lf 14765670554) (lf 3473751)) (node (lf 118207768879239) (lf 466977) (lf 127008828350631) (lf 16644178040)) (node (lf 720663361889681550) (lf 15772246155) (lf 2007157) (lf 16241680498)) (node (lf 127005875298439) (lf 7852433429) (lf 3514795) (lf 136354475212896)))) (node (node (node (lf 1105927) (lf 6862972516324592599178) (lf 118211661586583) (lf 3326247)) (node (lf 96217938911367) (lf 3825655833) (lf 15101304989) (lf 3211625)) (node (lf 7969822186296669536392) (lf 56630151012359) (lf 7181459531) (lf 102265050841116)) (node (lf 88521357598865) (lf 1504246261309063238) (lf 141303956283577) (lf 12214640694))) (node (node (lf 13356032135) (lf 130853629149326) (lf 66526963769417) (lf 3375425)) (node (lf 3422724115) (lf 1116994424628641944) (lf 63229100089443) (lf 3375481)) (node (lf 102815008776331) (lf 1035941177416278150) (lf 1639370194860933196) (lf 113260301500446)) (node (lf 1400995) (lf 6510223437) (lf 17248919773) (lf 13825065027))) (node (node (lf 10403029131) (lf 7852171315) (lf 123709622395033) (lf 3342667)) (node (lf 47832447000599) (lf 1548349) (lf 2007269) (lf 1335440)) (node (lf 121506572230797) (lf 8560262142083443769480) (lf 7852679267) (lf 13825064995)) (node (lf 56628540137479) (lf 14430150867) (lf 17249018081) (lf 123159664394326))) (node (node (lf 918828892453707914) (lf 1396146674501828646) (lf 1810525) (lf 3318163)) (node (lf 118209782210711) (lf 680003) (lf 1071984270166769830) (lf 11678187544)) (node (lf 87971601760398) (lf 7315497035) (lf 13724904574675183108148) (lf 12483674170)) (node (lf 15637749927) (lf 14295916693) (lf 3244315) (lf 16241279077)))) (node (node (node (lf 4764852231) (lf 8633913991695749628042) (lf 118761685827734) (lf 3326259)) (node (lf 6420178585566483398790) (lf 8120639541) (lf 53332555800657) (lf 3285391)) (node (lf 17044376608787) (lf 98531217821732469624815622) (lf 130307900334251) (lf 123155772080156)) (node (lf 123705863938201) (lf 114912858300615) (lf 141303956185273) (lf 133053121708086))) (node (node (lf 110510650499207) (lf 32439284441139) (lf 136903762043093) (lf 3522881)) (node (lf 3422773267) (lf 4094124059) (lf 133606435250403) (lf 3506553)) (node (lf 837756402579759242) (lf 7047028807) (lf 1067481769849749676) (lf 15369224222)) (node (lf 160535408967714) (lf 123709085573321) (lf 16443613373) (lf 15435874371))) (node (node (lf 11476787339) (lf 12416622771) (lf 8265118743802991411352) (lf 3457359)) (node (lf 30238650327047) (lf 1423171021246464028) (lf 1612345848116297766) (lf 1179715)) (node (lf 8117414155484147122316) (lf 13893214411) (lf 7718199347) (lf 15033172003)) (node (lf 96218610196615) (lf 133055269994707) (lf 3227907) (lf 128657222615126))) (node (node (lf 87420906365067) (lf 101717107957927) (lf 15101305045) (lf 3473761)) (node (lf 963870386017198214) (lf 1679561) (lf 8121032777) (lf 113259898847256)) (node (lf 2214846493) (lf 100344827939109294114947084) (lf 16443662549) (lf 15033811040)) (node (lf 1044936279962468488) (lf 16443482325) (lf 3440927) (lf 128658296356966)))) (node (node (node (lf 9597689991) (lf 15906349229) (lf 66526426882133) (lf 3506487)) (node (lf 88520417992845) (lf 101717107875993) (lf 1585320401054597152) (lf 3482023)) (node (lf 32437673615371) (lf 127008023060679) (lf 131407411765419) (lf 133051376877596)) (node (lf 1008894837821505688) (lf 1071971074416623758) (lf 1153058409375531192) (lf 117660227125306))) (node (node (lf 92919001391241) (lf 133602945179827) (lf 123709622509721) (lf 3227973)) (node (lf 117108525703317) (lf 103916399648923) (lf 1876069) (lf 3244411)) (node (lf 51131384569877) (lf 14564270279) (lf 16040911055) (lf 136350046027806)) (node (lf 1417385) (lf 123709085524113) (lf 140753864851644) (lf 117661569302606))) (node (node (lf 13624500363) (lf 12685090997) (lf 14832787611) (lf 3293523)) (node (lf 87421443301511) (lf 12685058205) (lf 128108608643271) (lf 1876112)) (node (lf 1288047087694594070) (lf 13758980235) (lf 134156727894226) (lf 15436374118)) (node (lf 127004935774343) (lf 6241853525) (lf 3326211) (lf 15369764960))) (node (node (lf 96216999387271) (lf 828762948696850582) (lf 1810645) (lf 3260771)) (node (lf 84628054252200188107210760) (lf 1876173) (lf 128108608430249) (lf 126454038577176)) (node (lf 6509830175) (lf 13758980237) (lf 16712114357) (lf 15704899690)) (node (lf 129204361732267) (lf 48934106488855) (lf 3178789) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba401c3d50821 0xeb41c74805898a 0xbac17884d4900f 0x69c0d584d69013) (w 0x20361a283029017 0x203e1d0833d0739 0x1b1c34248118b8e 0x17ce36385f29027)) (q (w 0x205e0af88158c5e 0x20663f084f50fcd 0xe7204bc057012d 0x17a431b481b876a) (w 0x148c2ac84648c6f 0x207e35986b0903b 0xd1422d48218c62 0x209625b84e89047))) (q (q (w 0x1aba413c4430605 0x20436848298be6 0x1acc33a482b8126 0x20be24f882d8d62) (w 0x5fc24f48318b16 0x20d627a85869067 0x1aba41bc5f30ce1 0x1ac42c548398d8e)) (q (w 0x1b1c33846b18bc6 0x20f640986ae9077 0x20fe27a883509aa 0x1a22311c6c70c45) (w 0x20e430c46898bca 0x171c1b085229083 0xd8423248438b52 0x16ac4218559108b)))) (q (q (q (w 0x211e0f785069087 0x1192424c82b0741 0xde4406484b87aa 0x1b8a427c39f109b) (w 0x1b1c34c48518102 0x21561dc86e290a7 0x215e18183b50dc5 0xed61da83b90605)) (q (w 0x133c2e383990dc6 0x133c19e885690b3 0x1b8c043877e90af 0x171c42c8857073a) (w 0xc7400648578aee 0x133c1b183570606 0x216642b87630aee 0xde442ac8550605))) (q (q (w 0x133c2e38851073e 0xd6c42a839e90a3 0xd6e26785c700b2 0x3242ac82d0b15) (w 0x215c42c885106b6 0x17f21adc7630aee 0x1ab434945fd8bd2 0x14be17a852f0c7e)) (q (w 0xa0a349c2090465 0x45416448518486 0x216612182c490af 0x1caa42dc3050741) (w 0xd6a42ec7270412 0x39c20b435b9086 0x213e42783a09087 0x77427781f30501))))) (q (q (q (q (w 0x5fc36e485f8b8e 0x171c0f284ee90c3 0x21960d8800c90c7 0x1842433c19302dd) (w 0x3bc0b846118d76 0x21ae148826e90d3 0x21b619e8345082d 0x21be2a588530d09)) (q (w 0x21c60be80cb02c5 0x16fa439c2570489 0x18ba43ac2190436 0xd8438e46238c46) (w 0xfa442648778e26 0x11a423384a70952 0x21ee0f184ea90f3 0x158a43ec4450b3d))) (q (q (w 0x20540b1487f8ae2 0x220e071816a9103 0x32442c7270eea 0x222604488878eaa) (w 0x1db43a380890019 0x223614f810a9117 0x18d4447c67b0cf1 0x195a449c49d1123)) (q (w 0x19ec32c46578d3e 0x178e2f1861a8cb3 0x3230dc8370939 0x4b43a5869f8256) (w 0x1d663ac800c912b 0x48c3a5c74b0019 0x121c1db8302912f 0x173425384ab0916)))) (q (q (q (w 0x226e19283989133 0xc0c24583b30951 0x173444c844f0892 0x227e2438302913b) (w 0xd5c23448a18916 0x10e441348a38906 0x229623d8878904f 0x133426782e30b7d)) (q (w 0xc0a453c1c70392 0x1b1c30c48a98766 0x22b607188869157 0x18ba457c8210b15) (w 0x179c30f48b19156 0x22d62fd82731167 0x22de26684cf0b79 0x11ec2548465109a))) (q (q (w 0x199635986649173 0x22f620388bb8bee 0x1abc45fc6c70cc5 0x17da461c4071183) (w 0x1d1c00648c58bc6 0x231e33286548e8f 0x23263c582910fb5 0xc0a465c1e3050d)) (q (w 0x108c3cc48cd8906 0x19c2467c78d0f16 0x179c2fd48d1917e 0x1e3414887e68bcf) (w 0x8ec2ed86128bf7 0x1d540e545db8c06 0x18ec17a47558fa6 0x133426785be91a7)))))) (q (q (q (q (q (w 0x6dc2f0860691ab 0xbd412886430bc3 0x181e044816c84a3 0x158246bc5710b39) (w 0x236e26488d9899e 0x2376163805b0589 0x1d6246fc13302e1 0xa1a470c777040e)) (q (w 0x8aa471c1ad0362 0x2240b848e58412 0x82429348e7825e 0x23ae04a817091d3) (w 0x1582476c5430b91 0x12dc29248ef8ae2 0x23ce0f1823091e3 0x19c447ac6c70ca5))) (q (q (w 0x166247cc39311ef 0x195c2fc48fb8ae2 0x23fe344866691fb 0x1192480c6b30ca9) (w 0x1504277490386c6 0x78c119490583c6 0x1c7c16987aa920f 0x242e27a84d89213)) (q (w 0x32486c7430019 0x1d4400648e391c6 0x243e12d80c28ea3 0x244626484cf0abd) (w 0x234489c207045d 0x7ae0d681ea922b 0x1e9c39c811b0e35 0x132c267859a922f)))) (q (q (q (w 0x17962f2869c9233 0x1a763ba84230f05 0xab248dc329073d 0x282156c2af0382) (w 0xaaa157c05100ae 0x104a48ec1bf038a 0x20b4250491f904e 0x24860f9834e8943)) (q (w 0x32491c6af0b19 0x97c163492581da 0x7ec117492784ae 0x24ae35d85d09253) (w 0x24b60db80050bfe 0x162a497c4f30b11 0x10cc2c545698ad2 0x24ce16782c69263))) (q (q (w 0x17462e985d10009 0xe7a2e9c33d0661 0x174c1ce4935805a 0xb3c17445d38742) (w 0x24e6163862f126f 0x24ee14782910e09 0x1db2311c62305d1 0x4cc233493d8522)) (q (w 0x250602f82cc927f 0x4b434f8093041d 0x17a4314469f80ae 0x18a6149858a8bd3) (w 0x24c24a1c2910f99 0x10cc25089318526 0x6cc26484ba8943 0x2516048816e8977))))) (q (q (q (q (w 0x251e02d805d0a55 0x1b724a4c3610741 0x8243bb494b80fa 0x15c02c852a929b) (w 0x254627a858c929f 0x8c2429c8530ca5 0xb3c2e04953805e 0x11fc46649558ace)) (q (w 0x160a4abc465119b 0x22c4138495987e6 0x117c164495b85d2 0x257e18c88cc92bb) (w 0x25862e182670b79 0x160a4b1c219045d 0x25962e185bd04ce 0x1dda4b3c3ed07ad))) (q (q (w 0xee40d24969845e 0x25b61fb85c292d7 0x1b4232ec6bb0cb9 0x192a4b7c095010a) (w 0x13cc2c6464b8d76 0x25ce49b82c692e3 0x105a4bac02b02e1 0xf5423649778632)) (q (w 0x25ee359868692f3 0x14fc4bec3250741 0x226e29f889a92ff 0x10624c0c4790605) (w 0xc0a4c1c02b005e 0x21b420a898587e2 0x20e432949878702 0xfcc1a583028ca7)))) (q (q (q (w 0x10d421d83029073 0x262e19384189313 0xac24c6c44d0605 0x10a42c5498f837e) (w 0x16740f985049323 0x159c2c449938b32 0x265e1058232932b 0x22a24ccc36708d9)) (q (w 0x2541d048a9876e 0x7b40f5499b8a86 0x1bb6376800c933b 0x18ea4cfc5e304e1) (w 0x18ee17a80051256 0x24ae2a0853d0971 0x5b20dcc1b90019 0x12b42b049a180ee))) (q (q (w 0x269612182869347 0x269e254884d094d 0x129a4d4c2430599 0x16f24d5c4a9068a) (w 0x14042cc49ad87e6 0x64c0b649af8b8e 0x132425c49b180ee 0x26ce19f832c8973)) (q (w 0x10524dac67b0d41 0x64c36849b787aa 0x120c1ae84689373 0x210e41388429377) (w 0x119c4dec3f70abd 0x26643bf49bf87a6 0xd841cc49998b42 0x11f423349c18a76))))))) (q (q (q (q (q (q (w 0x2716212849a9387 0x16624e3c47b0b81 0x16724e4c5010882 0x10524e5c59903e6) (w 0x6da4e6c419067e 0x93c2a985db8bb6 0x23c629c88f0939f 0x57c4e8c8bb0809)) (q (w 0x25f62e3897c93a7 0x27562e3822f0da1 0x57c4ebc8370935 0x25e4232811508de) (w 0xdec23349d987aa 0xafc09b49db88da 0x277e066815e93bb 0x13ba4f0c2430ac9))) (q (q (w 0x16f24f1c347067a 0x1741b449e5843e 0x58a4f3c46708ca 0x160a4f4c271118a) (w 0xba24f5c25d0ab6 0x6641e148af915e 0xbf417c84a3094e 0x27be09982c693db)) (q (w 0x157c27985670b0d 0x23dc24c49f189d2 0x127a4f9c3ad0722 0x27de20389f591a2) (w 0x269a4b2c5c712c9 0x112418149a78b8e 0x111c4c649f9889e 0x340fe81ca931b)))) (q (q (q (w 0xb124fdc1e503b2 0x127a4fec25d04ce 0x46c0af49ff906e 0x10cc417858c9403) (w 0x172c3f3482f89ea 0x33421288bc9407 0xf3c1814a0593be 0x29c00f8044940f)) (q (w 0xc9420c40458156 0x282e2a1822e9413 0x283602e80550739 0x148a507c2990b19) (w 0x63c0b74a118a62 0x19e64da86789427 0x26d62e383571035 0x1582302c605036d))) (q (q (w 0x4940b64a158486 0x5fc3938085142f 0x49c0b64a1982e6 0x287611a85629437) (w 0x59e03b818f02cd 0x287e24f88f7071d 0x9c4459c8b30cd1 0x9c42b38a1c9443)) (q (w 0x66c3684a1d8b16 0x231646282709447 0x13d426a4a2582be 0x28a64ff815e944f) (w 0x57a515c3ad0a95 0x28b606d88bd917a 0x182517c1850e15 0x8344d44a3180ca))))) (q (q (q (q (w 0x28d61d4849e9467 0x28a251bc1790e15 0x5f43774a39819a 0x28f614f82849477) (w 0x5fc3934a3f83b6 0x290e05286d09483 0x1272522c6790a95 0x190c17a4a47875a)) (q (w 0x29261d684988c87 0x4540968a3702bd 0x292e14c882e946f 0x1632526c0e90ddd) (w 0x20f627a84d5107a 0x135230cc83b0c31 0x1ec368483b90de 0x293e149858c90df))) (q (q (w 0x27da528c3bb0da1 0x20ea529c0cf030e 0x19a241dc4f5075a 0x64c1e146698cf6) (w 0x19ee2e384a70946 0x128c253819b0785 0x288c2534a558b8e 0x296623f846494af)) (q (w 0x188252dc17302d9 0xe8c2a546218c72 0x295e52b86ee94bb 0x297e208802d0829) (w 0xe62530c3a30731 0xe82531c39d0052 0x29964c58327004a 0x1454533c5770abd)))) (q (q (q (w 0x19e424c4a5994b2 0x29ae27a8a698a96 0x295a536c0350149 0x9d252bc41b0852) (w 0xcbc2084a6f8c42 0x298c1984a7194be 0x2145204a738732 0x10f42514a758da2)) (q (w 0x173c2e44a778b9e 0xe1c1be846494f3 0x1dec52c830314f7 0x29f61d68a6894b3) (w 0xc0a53fc0db02bd 0x1dec52c83d30a62 0xe1c1c184a294b3 0x2a0e09987269503))) (q (q (w 0x1162507c6af141d 0x288c3774a859446 0x2a1e1e983029447 0x15bc320866f0d51) (w 0x19942024a8985ea 0x13cc53e4a8b8cea 0x2a360ee84ea94fb 0x18fc17a4a8f89fa)) (q (w 0x13ac017832c8c7f 0x13c2549c4e91523 0x211c2784a958652 0x13cc2a5484789d2) (w 0x2a6613382c6952f 0xba2511c4291445 0x15c42de4a9b8c6a 0x28ec3934a9d8b96)))))) (q (q (q (q (q (w 0x2a7e29d85c89477 0x11e42324aa194e2 0x233454e4aa386ba 0x14160f78504954b) (w 0x128c553c3bd0da1 0x2aae06686ee9553 0x234424c4aad880e 0x190417a4aaf880e)) (q (w 0x159c256855e8c83 0xc0c1ae89569563 0x20b42c34ab38ef6 0x2ade49e82e8956b) (w 0x24940b7807d0019 0x1c9c38586d10246 0x5cc0bf8185110a 0x1272442c3fd0e86))) (q (q (w 0x23e424f492591ee 0x286650c870a91f3 0x2a7255cc13508d9 0x2aee5598a5908fe) (w 0x2af6066817d13ed 0x20d255fc0db04e1 0xc2c329c8070ca6 0x1dcc53887750d3a)) (q (w 0x1e0c232835106c2 0xfcc2b3877d1576 0x161a560cab307ee 0x13d421480cd1186) (w 0x1dcc37787270616 0x172429d8a550cf6 0x2b043bb8aa10eea 0x1df455d878305fa)))) (q (q (q (w 0x2acc1fb83f30ace 0x157c28d84648cf7 0x19ec55985c907e2 0x1ddc34e8a489187) (w 0x19c4232846f08ee 0xc2c26a86850d8e 0x1dcc538877509ea 0x2acc3be853b0a36)) (q (w 0x157c2568abb0f06 0x19ee2e488c30cf6 0x2932342ca270ef9 0xba2461c93d0532) (w 0x287a526c58d1042 0xc2c1d6870b030a 0x17141a887730292 0xfec2328467108a))) (q (q (w 0x1a743be8a5908fe 0x19ec3ba85cd0eee 0x2acc2bb8abb1566 0x201c480868694ab) (w 0x1dcc18586878d0a 0x2114256877706a2 0xfc42af85cd08ca 0x1df43ba8a5507e6)) (q (w 0x19ec55d87831566 0x24064228a708cf7 0x28a252ac43508ee 0x314076872702fa) (w 0x1a1c00683050832 0x1bbc1a88367022a 0xfc4413846508ce 0x1dcc53883ad0836))))) (q (q (q (q (w 0x1e0c17e877b0e86 0x19ec52a87771576 0x29562af84ad1566 0x2acc52a847f1089) (w 0xfcc1fb890094ab 0x19ee559867b14aa 0x12aa480c4870b79 0x16f252ac4a907e2)) (q (w 0xc2c4034aa19142 0x6fc2838a929567 0xb0c006820f14be 0x3255dc05f08ce) (w 0x15cc4238abb0652 0x15942af83f307ee 0x15ce3bd874300be 0xc0a3a1c5cd0b85))) (q (q (w 0x1dec2b98abb86ba 0x23c425b85390a46 0x10422b9ca590cf6 0x1540b7467b864a) (w 0x15645504ac182d6 0x171c2b98a590ef6 0x2b1646084009587 0xe4a563c299115d)) (q (w 0x156c5504ac9860a 0x2aa2565c5c70ef6 0x15c43c14aa988f2 0x198c36386af106a) (w 0x159c554841b0802 0xc0c1858acb0ac2 0x1dec1ea83d30eea 0x1df42b983c514b2)))) (q (q (q (w 0x2b0c29d87730b8e 0x1b1e2e68aa08cc7 0x92225cc1b30971 0x6b40f442498362) (w 0x160e267858283d3 0x91a25ec1b30979 0x6bc10742478362 0x8460d78210841f)) (q (w 0x84a10ac1af0429 0x6c41224213835e 0x85e0d78216848b 0x140a29bc4cd0a6d) (w 0x132c28345038996 0x6c60d888728a0f 0x256241cc4cf1071 0x6cc4954873899e))) (q (q (w 0x256626789ea9257 0xc5a2b7c4c70add 0xbb41aa431785d6 0x13e626184f886ab) (w 0x74211dc1a90475 0xbbc1e641d1834e 0x74e0d381d2879b 0xc4a18ac2eb0629)) (q (w 0x6ac259431385d6 0x12c60d584b08967 0x245225ac1ab0969 0x2244cb49eb8a86) (w 0x28fe0728a3e932f 0x22e23b5c76b0019 0x6bc34f48b98b9a 0x27b624489ec8d3f)))))))) (q (q (q (q (q (q (q (w 0x27ea4e7c4c7139d 0x109452949fb835e 0x17762ee800494a7 0x122efc5df0009) (w 0x175c00245d58baa 0x162ec80048baf 0x6da2ecc5ff036d 0x180c0db45ff8c02)) (q (w 0xbd631e82f4836f 0x169a1bbc65106ed 0x1b042d346018d7e 0x169e36185a68c07) (w 0xdda2f8c6c50be1 0x1acc2f543778d8a 0x17b631c85ec8bd7 0x182231cc6bb0c89))) (q (q (w 0x1af435246098d76 0x175635e85d48c7b 0xbd22ffc6bd0bfd 0x1ab42eb42f58d7a) (w 0x18fe356863e8baf 0x12322c6970cfd 0x1a5c0db40058d2e 0x191e3378646836f)) (q (w 0x197a326c66f0c99 0x19bc2ee46518cde 0x190633786408bbb 0x185a307c62d0c1d) (w 0x18b42ef46178c5a 0x6b60d6800c8bbf 0x320dec1bd0019 0x6bc00641b38366)))) (q (q (q (w 0x6ee0dd800c835f 0x32316c74d0019 0x1d7c006465f8e4a 0x19fe3b3800c8cdf) (w 0x3234bc7090019 0x1b3c00646a58ec6 0x2600481ca801b 0x12ca005c00b0395)) (q (w 0xbc425841cb85e2 0x12ce17884b48963 0x12c20e5c4c10395 0x130425944b18982) (w 0x12d626484bc8967 0x256225ec4c91255 0x17344e346ad87da 0x1aee29e89968d67))) (q (q (w 0x281235ec1a9139d 0x2a1c2b946bf82fa 0x107c32046c18ef6 0x2b1441a46c3884e) (w 0x148c2ac86c68d8b 0x29643bd866306ba 0x1722331c6c10ae6 0xbc0d646cf8a72)) (q (w 0x1dec1ae8a868e13 0x296425b85230ae6 0x2432331c6630a72 0x9e40d847258246) (w 0xb9617285888e9b 0xc0c3afc3d314cd 0x198c25c877b0ec7 0x24ae01382868ecf))))) (q (q (q (q (w 0x2566005800910c9 0xba24cbc9b90e4d 0xecc2a249c785a6 0xb1c10c8212939f) (w 0x1852533c2cd140b 0x2b1c37746158bba 0xafc0a281370322 0x15943c185c3059e)) (q (w 0x15c40b9855f0ace 0xde425484a30836 0x157c232835f06fa 0x2a1e23c84b913b6) (w 0x1722550c35f08d1 0x288420249cf939e 0x11640c8872701b6 0x12a4251893d0836))) (q (q (w 0x8d4121876d139e 0x1d9c23c82fd0cc6 0x1e0c1ea8775078a 0xc2c52b86c4939f) (w 0x295e3be83b30ee6 0x23062c588c10809 0xa0c3b6893d01b6 0x4240c881030e4e)) (q (w 0x12a4251841b08b2 0x273c2b0856714ae 0xf1423c82fd0972 0x1d9c54383d50eea) (w 0x1dba4e7c7830cc6 0x1dfc4e78a578b4a 0xa3c13849cf8cc6 0x33c202866b0c42)))) (q (q (q (w 0x158411a82430eda 0x1bbc2d2876f0ae2 0x273c554841b08a2 0x2a1c1e283d50eea) (w 0x1d9c33184b90efe 0x273e1ab8a728ecf 0x26f23b3c5cd0ecd 0xfb42b249bd87d6)) (q (w 0x23f40b04a738ac2 0x1c9a554c395150f 0x14fc2e44ac382c2 0x279a563c773158b) (w 0x1dec1818477071a 0x87c29b46638cc6 0x24064808acb8b82 0xf4c3b38663158d))) (q (q (w 0x177a331c77b0606 0x1734331476781a6 0x2b360f985068cc7 0x12a2567c8dd0425) (w 0x2b4624683bd0332 0x2432569c5671429 0x158a56ac00b0012 0x13ba56bc235078a)) (q (w 0x2b6e2798ad9839a 0x2a9c3314add860a 0x2b7e0388160954f 0xa024d1c2351345) (w 0x79c4864ae189c2 0x12a417e8a8495c7 0x198c55384790946 0x2b96078890c950b)))))) (q (q (q (q (q (w 0x170c2b382cf115d 0x119414c837d0d8e 0x2a1421f83d50dde 0x12a425181730836) (w 0x1e0c33184790ef6 0x49c3934a85954e 0x2a9e0c0817b0e16 0x119a542c5cd1509)) (q (w 0x1014573c115078a 0x90c50289a895d3 0xf541bc8464940b 0x274a575c47914ee) (w 0x4544cb8aed819a 0x106c22886ef02e6 0x11a425484a3078a 0x2a741be838308ca))) (q (q (w 0x2a142e78aeb0eea 0x1062331c66308f2 0x1dec44f4a858656 0x2bae182838e913f) (w 0x1c9a460c0cf1181 0x20541744aef81de 0x152c429838e902b 0x2bc6296852290a7)) (q (w 0x1c9a579c3ed0b81 0x2bac2084af582be 0x2bde062841695d7 0x152a57cc0cf0809) (w 0x2bf62de8afb8a5a 0x230257fc0270359 0x25542c548c18526 0x2c0e3578b0185d2)))) (q (q (q (w 0x2c1633588bf0c6e 0x11a2583c07d02dd 0x2c2e3938b098266 0x1dfa586ca5f1219) (w 0x1745864b0f8b42 0xf3c588c46508ce 0x227c3bd83031627 0x17dc2a886b0962b)) (q (w 0x1012358c9df15da 0x119c1e28b17960a 0x33414c86b1022a 0x64c0cd87270dde) (w 0x5cc33187810786 0x128c58a87751446 0x128c528889f094e 0x298c4864a23913e))) (q (q (w 0x2c562318a0d14a3 0x288e3c185cd1445 0x1dba58cc6c30d01 0x1ac439381330b46) (w 0x119c08a8299154e 0x11243ba86ef0836 0xc0c511843507d2 0x1e043c1889f0ef6)) (q (w 0x39c4864a238cc6 0x2c6e098890c954f 0x15f4565cacb0b79 0x14cc12f8ad4963b) (w 0x272c2ce85bd0b82 0x119a58fc77b0afa 0x111c58f4b21822a 0xc0c44f8a230b9e))))) (q (q (q (q (w 0x198c3c08b0f0ef6 0x288e2be85bc913f 0x2c8e1e2835108c9 0x1352592c11514fd) (w 0x99c2c14b278616 0x45411a82c684cf 0x2cae18284189653 0x170a596c0290831)) (q (w 0x2b52133c5bd04ce 0x5c18b4ad58ef6 0xeb41c88807165f 0x2cce0e684ea9663) (w 0xc0a59ac0750c75 0x1812249c4910926 0x18dc32d4b37852e 0x26b61f889ac9673))) (q (q (w 0x61c1744b3b84ce 0x61c44286ee967b 0x2cfe0718416910b 0x13c25a0c269021d) (w 0x2cbc1c74b4383ce 0x14e44124b2f8722 0x101c0098394904b 0x12dc2914b45861a)) (q (w 0x15ba5a4c539168f 0x157a5a5c58d04a6 0x161a5a6c57707a2 0x15e42b04b4b9696) (w 0xdc41b6838e969f 0x12c00985de96a3 0xf32009c393071e 0x2d4e2008407016a)))) (q (q (q (w 0x2d41e680130cc1 0xda205ac401080e 0xc8c4864b5586fa 0x16403e890c96af) (w 0x11d25acc16d08d2 0x2c3223ac63f0cda 0x11941b3835d104e 0x39c20c463f8ef6)) (q (w 0xd525adc32b0cdb 0x2d761c9838f0096 0x243407680e71475 0x2a160788a849477) (w 0x2d7e06280e315e9 0x152c1bac3750a5d 0x14245b0c4f50a5f 0x2d8e3c187710ef2))) (q (q (w 0x1a42588c3d51621 0x28c36846918bc2 0x24340b9805100ae 0xd0c19e83230936) (w 0x14ac3328a590cea 0xf1422e8401168e 0x126a028c305096e 0x104a1a1c2e91122)) (q (w 0x11c4964aa7954e 0x2d9e18f88cc96cb 0x18fe3bd84110c7e 0x177a5b4c12b12f1) (w 0x17f4321816100e6 0x287c33e80d3060e 0x5e4007849f1452 0x1c9c486847108e6))))))) (q (q (q (q (q (q (w 0x45409681330e16 0x1194233835106ce 0x1d043b8877908de 0xcc0f3803096d7) (w 0x29fc36880c50eda 0x1c9c4868071146e 0xd9c08a813313e6 0x2db6232846706a2)) (q (w 0x168c3b781351331 0x13cc57184ee9333 0x2d0c4864ae38b0e 0x118416485211687) (w 0x79c1434b6f8a72 0x11b429382c3121a 0x17242d785b316de 0x4b45174b6f8a72))) (q (q (w 0x10125b6c46716da 0x2b8c5b78551018a 0x1dfc29c85a30ede 0x21aa5b7c9990b42) (w 0x16342a984f315b2 0x2b663b6893d0b16 0x18842fe8b6d16de 0x207c33888bf0cfa)) (q (w 0x1dbc5b584990cea 0x1dfc29c83ad0b46 0x2d5c4664b6d8b42 0xc14403835108ca) (w 0x19c447a899916da 0x1dbc3bd8b6b0932 0x16843bf83ad0b46 0x1c9c099816a96af)))) (q (q (q (w 0x127c41980c502e6 0x22fc5b6c88f080a 0x13ba5b7c6af0d6e 0xbe40f38a3f0a0e) (w 0x2db25b8c3d7121a 0xd9c2344b6d8cd2 0x2b625bac13516e7 0x2b662d0877f0a72)) (q (w 0xd9c5ba85af0a4d 0x2dc45bbc5c9041a 0x1dfc29c878315b2 0x1e042d1876f0b42) (w 0xd442378b0a96e3 0x19d440384991066 0x100433386650cae 0x2db430f8b71060a))) (q (q (w 0xeb45ab83c516de 0x1dbc3c187750d3a 0xdda585c7810b46 0x1744239835300c6) (w 0x190418680c905ae 0x181420084050c56 0x154427b85d9036e 0x16342b482550a8e)) (q (w 0x22fc40f82e90b16 0x19c433986750c6e 0x61c14c849f0cfa 0x1de41d68b0b0dde) (w 0x1dd43c187410ee2 0x18e3c085a30d3a 0x207c20085511069 0xc363388675117e))))) (q (q (q (q (w 0x199c2a786890d09 0x2dac1e284010d8a 0xc2c1d6830d0932 0x1dd43c180630efa) (w 0x1dfc2d1876f0d3a 0x11aa031c7810b42 0x193a186c13506ce 0x160a1bbcb5d0026)) (q (w 0x29fc393454784ba 0x1c41a883908ce7 0x1c9c099817108d2 0x1c9a585c0c501b6) (w 0xf142338133146e 0x23d445f8b0b080a 0x2c2e33e86710bfa 0x20925abc32309e1))) (q (q (w 0x79c5ab4b6b89e6 0x2d5e29c84b7121a 0x10042a5830516d5 0x19c433b88bf0bca) (w 0x1ae40e68a6e96d7 0xc8c06d89f109e2 0xc3411a88650eda 0x12dc2b9856513c2)) (q (w 0x2d5c122430d8a72 0x11942af825d06ce 0x27c625b85730aca 0x13ac14283231599) (w 0x29be0f380eb09e2 0x29bc4868b1b16e5 0xd9c5a14a6f8a72 0x14b42008b47060a)))) (q (q (q (w 0x20cc3388b6b117e 0x1a743ba8a6f0e4e 0x29be1e28539096e 0xc8c278802712e9) (w 0x12dc1ae84630d82 0x14cc10749758a72 0x24344ba8b470a56 0x11a24bac539096e)) (q (w 0x27c44ba83670262 0x20cc06d8a8a92eb 0x29bc3b689750e4e 0x1a743ba89f1078a) (w 0x119c1868a8292eb 0x20941918a92861b 0x243449e858d09e6 0xc341e28a6f16de))) (q (q (w 0xe341d6897516ea 0x12dc34e87750f06 0x13aa186c53900c6 0x17224bac4f10682) (w 0x12dc29c855f0b56 0x20942968a7c93e3 0x27c422e8051168e 0x1dd429c830d08de)) (q (w 0x2692028c0630d3a 0x314186c76d03ce 0xeb424f8a291616 0x2434385872702f2) (w 0x45409a812d0266 0x1dfc2d2876f08ce 0xb3416d821294df 0x1a74537877494fb)))))) (q (q (q (q (q (w 0x29f2537c05100c6 0xdf42de85c30ab6 0xc3253ec36908c6 0x5e44e980c501b6) (w 0x4b4099870b0e4e 0x243453e8469022a 0xf143bf85a50ede 0x29f60c786d0861b)) (q (w 0x2a0e0b8816d01ee 0x101449e817f1609 0x1db4541872701b6 0x11a402f80591352) (w 0x1e0c1868007026a 0x16943b7869d0eea 0x13ba186c3c50efe 0xb4566c28912e2))) (q (q (w 0x90c0f389a50502 0x4d44a084689637 0x25061218b1b121a 0x11a403b836b06d1) (w 0x4cc0b686d108ea 0x1c9c0b9818507ca 0x20cc24f849909ee 0x24f4585858d0b16)) (q (w 0xeb45b789410eda 0x1dc43bc830d0b8e 0x1a743ba8783071a 0x1443bf85a50ede) (w 0xc360318a6f078a 0x29be2e0855b058d 0xeb414488550931 0x158c27285670502)))) (q (q (q (w 0x21562e4824313c2 0x1c9c0bc89d714fd 0x9d24ebc1150266 0x162c14681d30476) (w 0x184c30683cd07ba 0x177c00285dd0cc2 0x57c2028b45022e 0x188447a88bf103e)) (q (w 0x19f433886750bfa 0x1c9c0bc80db0936 0x1c02380591506 0x275c236835106d2) (w 0x1d043b888550eda 0x1a743ba8783071a 0x1dbc03184d10a9a 0x1c2c241846f0b4a))) (q (q (w 0x1443bf830d090a 0xb2402f8368800b 0x90c3b689d708da 0x142d585b30ac6) (w 0x18c34e8775071a 0x120c23785a50ede 0x1dfc18684850e16 0xa2454d400580a2)) (q (w 0x6141d6828116da 0x16e42e4856109ca 0x90c16382cf0b66 0x126a146c4850e16) (w 0x29f40b546139516 0x33c06d86ef0e4e 0x19c445f8405018a 0xa343b683ad0932))))) (q (q (q (q (w 0x11bc00283c508be 0x1dfc2d2876f061a 0x18c34e877500a2 0x1461d68a1e800b) (w 0xd443438ab10ca5 0x1df4185877d08ca 0x1dd434e8063000a 0xd44559428d8f06)) (q (w 0x10041ee8834861b 0x23d445f881f016a 0xeb424c86710cea 0x4b416346538616) (w 0x29f6237865293af 0x1e0c3a08771051a 0x1df4031854d0d3a 0x11a2146c775000a))) (q (q (w 0x19345ae430d861a 0x194c2598b510d02 0x1d043b88685075a 0x199c34486570a9a) (w 0x1df418583c50802 0x199c32b830c8c9b 0x18ee039863a861b 0x5845a884710752)) (q (w 0x5e4069849b093e 0x1c2c393800f146e 0x4d40968133121a 0x16943b7830d022a) (w 0x1d043b887790c9a 0x199c32b866b0bfa 0xf1420086650cea 0x18c3c1877d0616)))) (q (q (q (w 0x1dd4002869d051a 0x1534002877d14fa 0x1e0c3a0877100c6 0x1062002c69d0eea) (w 0x287c5148305018a 0xd44385872702f2 0x119408a812d0266 0x2b34142406388ce)) (q (w 0x207c56c80f103ce 0x127c33e86750c42 0x1dfc29c832b110a 0x18240e8428d8b42) (w 0xa442ec84d7061b 0x20d42c6854f0ad6 0x19c433a8813103e 0x1df427a8885093e))) (q (q (w 0x1de4486800f051a 0x2dd41d687830e82 0x16843bf85a30ede 0x1272326c0050f02) (w 0x23d433b869916c6 0x104c182838f0cae 0x1c9c486817901ce 0x4cc1a8877d0e16)) (q (w 0x119c232863f025a 0x105a31fcb75075a 0x96412346538656 0x29f616682c9146f) (w 0xc0c541c321082d 0x243420d877b0a62 0x1dfc2d1876f16ea 0xc0a545c7810b42))))))))) (q (q (q (q (q (q (q (q (w 0x148c1ae88430642 0x194c25d8a8b12ca 0x18fc1e7890d01ce 0x10bc21584330dde) (w 0x1dfc5ba864d0836 0x1e042d185a10ede 0x18fe00287830ef6 0xeb40768a290e4d)) (q (w 0x10640628a3b121a 0x16943bf8573067e 0x18a326c1150836 0xf54588841b075a) (w 0x119402e864d0ede 0x18fc1ea8b1108ce 0xbcc5a54063800a 0x178434a86ab100a))) (q (q (w 0x207c41a858d04a6 0x13d424c8a690cea 0x186e30d815e8c7f 0x38c393811b02f2) (w 0x10cc20a86ef018a 0x1c2c1d6863f0836 0xf544f884850efa 0x168c2d287810efe)) (q (w 0x193623787410ef2 0x1a562d086cf0efd 0x1764304829103a1 0x163434284d7061e) (w 0x20d427a854f0ad6 0x1d043bc86950efa 0x28a45778ad8861f 0x3f4417813b0efa)))) (q (q (q (w 0x31446186ef05d2 0x221420884190886 0x153c41a4695875a 0xc1418f86850efa) (w 0x1884409881f0d2a 0x19c433a86370bda 0x1a561d684990cfa 0x1bbc55383211219)) (q (w 0x266434a841b0866 0x834146890c8d2b 0x16bc29185270976 0x1e042d0877f0b8e) (w 0x19d4409881f061e 0x1e0423784990ce2 0x8d4138428d875a 0x16ec33e82cb0c42))) (q (q (w 0x1db40c28527093a 0x31407488c3041a 0x14e44218417121a 0x2432187c46f0ef6) (w 0x14b4294820d1086 0x1df425d84f50a96 0x19dc2f2877b061e 0xc3e2378185093a)) (q (w 0x83427a8afb0a51 0xc7c486877d0976 0x19dc2f2830f0642 0x10cc3778185093a) (w 0x117422f828d0836 0x121438583ad0d2a 0x16843bf88cd0906 0x1dbc237877b0f02))))) (q (q (q (q (w 0x1e0c00280630c9a 0x1db41498270851b 0x1db2187c2350486 0x20d4250877d10aa) (w 0xc3c2b185670b56 0x19d40c18621103e 0x31424c86ef0cfa 0x104420c841b0886)) (q (w 0x1dfa0c1c3ad08de 0xd9c34388530a16 0x243409a897906a2 0xc8418f877d09ea) (w 0x12143858183060a 0xa341ea83ad119a 0x1dec031864d0ede 0x1582002c0050f06))) (q (q (w 0xb22031c5790482 0xf5c55141838252 0xefc368428d85fa 0x2ab2250c4a3061f) (w 0x99a326c41b089e 0x12a444f838305fa 0x1ddc23d85cd1356 0x14c45874687800a)) (q (w 0x143bb85cd04ce 0x1ddc44f82fd0f02 0x17342504695800a 0x1a540028777100b) (w 0x230e1b4846890ab 0x1ac24f8c3d713cd 0x2c144cb80cd15d2 0x1bbc2e681730532)))) (q (q (q (w 0x143bb8695089e 0x1e0c34388550836 0x1282343c7750f02 0x1a542e686870876) (w 0x1ddc23d80050eee 0x2aac20244a1800a 0xa02343c41b089e 0x11ec4d546958486)) (q (w 0x1ddc25086630b9a 0xb6c56a4855800a 0x25564aa82e8932f 0x1ddc25088050cc5) (w 0x22fc5074805800a 0x1c9c27a830b0c9a 0x1e0c42a841b1372 0x113c377843b0eea))) (q (q (w 0x1ddc2508663100a 0x24f4582464d800a 0x11a41b4805f1352 0xf143438aed022a) (w 0x5cc17b85cd13ce 0x1bbc21d87750836 0x16943b78663089e 0x19343be88250efe)) (q (w 0xcfc1a489b90e4e 0x198c3c1838d100a 0x215400287770942 0x19362f086aa8943) (w 0x1cc49648058ade 0x1ddc23d84a090ab 0xa241744005800a 0x2d7432588d28943)))))) (q (q (q (q (q (w 0x49c0c58b589373 0x9403b890c941f 0x7a2545c16b02da 0x2a6e27584e9005e) (w 0xa1c14282570491 0x2aae20d849e954f 0x87c556c37d0a6d 0x2a0a558c5c10b7a)) (q (w 0x91c18180ef0882 0x9642be890d07ae 0x144416482cd0b7a 0x172c3bd85c90a3e) (w 0x26ec5ba846708d2 0x2c3228fc0050266 0x1c456449999332 0xb22564c171082e))) (q (q (w 0x243410685290b76 0x266422e8ac901da 0x1dbc09985a10efe 0xf5c23649998b46) (w 0x23d43ba8ab306a2 0x2b2422089989593 0x1b3c25d877d0266 0x11fc2e585a30ede)) (q (w 0x1dfc3bd88cd075a 0x266647a87810b42 0x12740b98a8b0da1 0x11bc1d689990ce2) (w 0x1dbc3bf81330a3e 0x1439385a30b42 0x102228fc7770f02 0x18ea1e5c3cb01a6)))) (q (q (q (w 0xe541e383a9074a 0x2d141e58401071e 0x10dc18143c78616 0x16c10744378882) (w 0x266607886528c77 0x2a2e274833f1525 0x114c564c44b0605 0x4540be8a38959b)) (q (w 0xfa4225846b0dde 0x2c8453f444b8836 0x2cd256cc3c51473 0xf1c1ca841d00e6) (w 0xe941d4830b0796 0xfc41c0880c874b 0xd4422e8aea878f 0x2ba61eb8464901b))) (q (q (w 0x1b3a575c25f15a9 0xa9c56a4aef8b96 0x13cc2cc859f0afe 0x109421086ef0a5e) (w 0x1de424e849f07be 0xe3a297c5cb0ee2 0xc2c3348659074a 0x13cc2c88afc874b)) (q (w 0xa742cd4afb8b96 0x284257ec5cb0afe 0xb6c2e14a1186ba 0xb642e04b0b8a66) (w 0x12586c5cb0afe 0x19dc2974b1b95de 0x2acc1d286570d42 0xeb43a087710ef2))))) (q (q (q (q (w 0x1bbc529876c874b 0x2ba2297c2a70542 0x1e0458f83a506a2 0xe963ba85cb0efe) (w 0x1df2590c06f0149 0x172c5858b1b074a 0x5fc00287770efe 0x14a21d2c76f0eee)) (q (w 0x26ec29885c30582 0x91c1624b3586ba 0x144c5a2c5b71687 0x1c405086d0968f) (w 0x5fc44082e896a3 0xb74037819f16a2 0x17245a385c3059e 0x7c4377876d0196))) (q (q (w 0x167c14482a70542 0x2dd459a83030a02 0x2b541d28b131396 0x56c3bd8b0b161a) (w 0x2c6c25d80050b96 0x168c3b785a10efe 0x2b521d2c7770f02 0x14a4101852f8a5e)) (q (w 0x16642cf857f0b6a 0x2d741b78a970b96 0x1cc03a85df0c9e 0xe3c1c983cb06a2) (w 0x1df43a087710616 0x19c445f88f51636 0x5e424e86770bca 0x1dfc1d684850e16)))) (q (q (q (w 0x290a1e5c46f000a 0x80c106807100de 0x14b4062852902c6 0xd341a38a97082e) (w 0x2d4443848818682 0x7c4377819f0eda 0x2b5403782a70542 0x16d42948203041a)) (q (w 0x22042cc859f0afe 0x17941e58775101a 0x19c433b85fd11ea 0x1c2c0bc849d0cfa) (w 0x23342418485075a 0x2c6c25d83a508de 0x147c0ad87770ef6 0x16843bf85a30ede))) (q (q (w 0x5e600287810b96 0x166c51485b710ad 0x1bbc0f6817d019a 0xc0c19f845309de) (w 0x14c428a85170896 0x13f429c841b0ef6 0x2c342e58b0b15aa 0x1bc03880a483e3)) (q (w 0xd9c42683911072 0x11aa1d2c35106ba 0xe9429382c107ae 0x20cc33888f50da2) (w 0x16f42e189ad05ba 0x13f454583ad03e2 0x106c1c6877b0a72 0x2c342e58b0b15aa))))))) (q (q (q (q (q (q (w 0x2b220f8c775000a 0x2af43778453166a 0x1df425d830b075a 0x172c3bd877503e2) (w 0x12ea0f8c41b000a 0x2cd42e483a58a72 0x1dec0f884370797 0x1df20f8c0050b96)) (q (w 0x1dd455e830b0d9e 0xeb422984410dde 0x5e420d81f1119a 0x16843b7877f0b96) (w 0x1dec3bb851f0b46 0x227a0bcc781000a 0x11ec25183cb061e 0x168c2d0876f0efe))) (q (q (w 0x5e400285cf0f02 0x26341468b0e83e3 0x140f8843d0ef6 0x2bc20bcc78102f2) (w 0xb842e141f186a2 0xa842cf428d8a66 0x227a1e5c4fd061f 0x29da225c2f905fa)) (q (w 0x1db2235c37906f6 0xa8415386ef019e 0xb7c1708ad48a2f 0x16d629a85c28a3f) (w 0x203606280ef15e9 0xcfc545840b0ae5 0x15ce41284b70a72 0x20e63bd8a591549)))) (q (q (q (w 0x152c42bc6790939 0x147c5174871910a 0x227e065815e9103 0x29a24d6c4831539) (w 0x233454e83ad0a5a 0x106c3bd84f30692 0xf5453d8436945f 0x614447849e9487)) (q (w 0xeb457d870b0d42 0x1a8620d84fd0a3e 0xb1a1c0c3810605 0x110441c4a598486) (w 0x2d72534c179000a 0x4c05a864f05e6 0x19c406488f5117e 0x14ba064c499155e))) (q (q (w 0x2a742e0853304be 0x1df418580c908de 0xeb4377859b0ae6 0x1dd441c84530692) (w 0x1d043b8850914d2 0x106c3bb854d071a 0x5e400285710b96 0x10dc52189ac8193)) (q (w 0x15ce09982c88a5f 0x2b54393887505b6 0x1db4138851701b6 0x172c11a82570486) (w 0x2b5241cc2890ae2 0xc0c54e8b0d0a6a 0x17224d6c77b119a 0x33c3b689a509ca))))) (q (q (q (q (w 0x145c4d684530dde 0xf141f48405018a 0x22fc41c85610ac6 0x106c33e86710c42) (w 0x14bc3ba85710b96 0x16943b78a490ef6 0x106c3bb8a2f0b36 0x140bc85710b96)) (q (w 0x10124d6c0c90efe 0x22ac45f827115ae 0x1db40c382e90c5e 0xa9c28b82a10dde) (w 0x166c144825f15aa 0x1704167821f0d42 0x1ddc4d6846f153a 0x1dd42b885cb0836))) (q (q (w 0x1dec00281790a5e 0x135428788068a2f 0x1dbc41c859b09e6 0x188432b86890b4a) (w 0xf14200866b0cce 0x12e4185855f0ac2 0x14bc3ba85170efa 0x172c2b880c90efe)) (q (w 0x140bc877b0836 0x249440340c98eee 0x19c0504517875a 0x1c2c50b87268d43) (w 0x20e60b9818502fe 0xb3c440889305d1 0x61442b48818512 0x1214296870b0a96)))) (q (q (q (w 0xeb444085c10b7e 0x13cc2ce89cb0eee 0x5e406485710b32 0x265a42bc0050b96) (w 0x87c575488184be 0x215c2378a9d0b82 0x172c2b889cb0b3a 0x32600281790192)) (q (w 0xd1c42bc47b0945 0x173c22685710b32 0x140bc80c90cc6 0x2140c5816c800b) (w 0x1454f87728193 0x14fc19284e882f3 0x265e1f488449127 0x26b6038896f1585))) (q (q (w 0x2ba250bc53b161d 0x5e45874a2f86ae 0x86c1074a438f02 0xbe42be89929493) (w 0x20403d890c9327 0x944b7809694d3 0x2a2e53486d0812f 0xfb44224a978742)) (q (w 0x109457c4aaf87ee 0x2b1e0028ac69587 0x28ba564cb1d0605 0x288c1814a2f85fa) (w 0x1c940b64a23919a 0xe8438587270652 0x5cc53a818502fe 0x29d441c47258b8e)))))) (q (q (q (q (q (w 0x29d61dc86d09073 0x172c5214ad78606 0x2bae08a89ac9487 0x1e02578c49308d1) (w 0x29d44664af5961e 0x100400d831494eb 0x14c4133401b880a 0x28ec20b4af98606)) (q (w 0x2bee02b839c9477 0x2c6e29d83650a56 0x17124cbc3f1132d 0x2bac2344b1d8d5a) (w 0x25c2934b4786c2 0x23342d7886d0772 0x127433e85fd168e 0x25f429d877b110a))) (q (q (w 0x1dcc1b0889b0746 0x25e0bc8777000a 0x14ec1b08b1b14a1 0x1df427a887092fb) (w 0x148c4be83a30a5a 0x1ddc1b080970976 0x1dcc29d8a430f06 0x2c542344097800a)) (q (w 0x21c61b0853b108a 0xd841cc831b119a 0x143b9853b0ef6 0x10044d6885a92fb) (w 0x211423483c5022a 0x29d442dc3610a76 0x19f42fe877b0e4a 0x126433888bf06c2)))) (q (q (q (w 0x25f400287730746 0x16bc43847258eea 0x25f629d83610a46 0x14b44be83a314d5) (w 0x1df425d83610a46 0x5e404b869d0e4a 0x1ddc00287730a76 0x211a04bca430f06)) (q (w 0x9c48641798692 0x14fc44d839f06c6 0x20b424d4725864a 0xd8c4138a3a905b) (w 0x1bbc3bd839906ae 0x25c587489b830e 0x4540b040978f02 0x26b606d816292fb))) (q (q (w 0x243251dc5490b19 0x20e43b74a43863a 0x1dcc2e58a9e94a3 0x172c5624a6b800a) (w 0x2c6e1ea855e94eb 0x143b98a750972 0x25c3c18a6b0ae2 0x2d461c18b1494eb)) (q (w 0x237a5abc5cb158d 0x36c3938b5992de 0x1dbc06282430eda 0x15841e285a5080a) (w 0x22fc5ab84b90abe 0x15c400287730ce2 0x26125aeca6b0efe 0x16945284b6b86f6))))) (q (q (q (q (w 0x1dd45ae8a518936 0x1e0c535877f14ea 0x25c3bb80050ee6 0x1c9c0c389d894eb) (w 0x2b9407786ef06c6 0x314002877301d2 0x226c1d1849893b3 0x207c49e8a1c95cb)) (q (w 0x1db433e86750c42 0x2874572849a943b 0xf5450480c513b2 0x25c53a8777064a) (w 0x287600287730a7e 0xc6c41283470731 0x12dc1b08a110d82 0x2a2c1cf46c18a7e))) (q (q (w 0x143b9853f1517 0xe84575846c95cb 0x2db627984ee96bb 0x24f44358adb0b19) (w 0x2b6e11a82430eda 0x159c2c58ae31279 0x14fc5ae83630ac6 0x2b5a571c0050ee6)) (q (w 0x2b8c1e98a9706f2 0x17f43bd8ae515b6 0x19d440f867d0c42 0x16943b7853f1072) (w 0x143b986c10efe 0xf14481890c9073 0xca418d8401119a 0x19c445f8839060a)))) (q (q (q (w 0x20e600287730ef6 0xe7419483631219 0xe8c3688a69073e 0x28743ba88390932) (w 0x1ddc00287730a7e 0x18fa41cc09714ea 0x14241b0830514c2 0x157c25684b90d0a)) (q (w 0x204c40f88350ace 0x1d043bc86710cea 0x209a342c77d0a9a 0x23341ce8b1106ae) (w 0x226c368831914d2 0x12640c383a30dde 0xf543bd86850936 0x223c442849a9137))) (q (q (w 0x157c2b388350d6e 0xf5444d853b0972 0x22163be80050ee6 0xc3244dc1851431) (w 0x142c26b85d904da 0x1d043bc863f0a96 0xe8c545430d89ea 0x94c1828311061a)) (q (w 0x20d42c684050802 0x204c2f2881f078a 0x19dc33a8685117e 0x153400287730ce2) (w 0x1dfa129c77d09ea 0xe743b783610b4a 0xe8c3688a691136 0x1dcc129849b0932)))))))) (q (q (q (q (q (q (q (w 0x94e4428775000a 0x159c2b082431279 0x169441a858d0ede 0xc3627a8675103e) (w 0x14ec3bf84b914a2 0x29d441c877d04a6 0x25c3bb80050ee6 0xc46535878284a7)) (q (w 0x170231fcb570f05 0x16943b7888112ba 0x158412b8ad510ea 0x1dfc31f84b90abe) (w 0x15c42ce89cb0622 0x106c04b87830b96 0xd6440d431184a6 0x200c4af8b108c7f))) (q (q (w 0xc442c2869d0ef6 0x143b982530836 0xe6204bc0970eee 0xbf422a425386b2) (w 0x964122431185ee 0xe661678ab686b3 0x127a22ac6410d51 0xe8233bc54b0cf2)) (q (w 0x22fc42d46798652 0x127c33e86710bfa 0x11bc43883a30eee 0x1a160028773012e) (w 0x127a0bcc17909d1 0xa9c2cf4741956a 0x194a40dc4fd0ef3 0x17cc01286711556)))) (q (q (q (w 0xe8402a8b47121a 0x21c41b083a308d2 0x14fc04b846f0eee 0x20e60028773064a) (w 0x260c08a880d03d1 0xe82406c4671412 0xc0c1ab88a315d6 0x14fc3bd880d079e)) (q (w 0x1541d0480d864a 0xac1ab88a3121a 0x106c58984170606 0x20342f98671093e) (w 0x1c940f783a3068e 0x20e425a889309e2 0x11bc3bb877b064a 0x143b9853f012e))) (q (q (w 0x1a742e58b1e8e4b 0xd843428ae90836 0x1dcc04b846f0eee 0x2c3c3928775000a) (w 0x14b452247258f02 0xd841d18523093e 0x1e0c27a8b0f10e2 0x143b985c90b96)) (q (w 0x12ec04b846f0eee 0x20363c087250efa 0x1e040028a170ee5 0xe0c181480d901a) (w 0x21b42fe8b5e9073 0x11a418186a3022a 0x21c41b08a1116c6 0x143b9846f0ef6))))) (q (q (q (q (w 0x10cc58986ef161e 0x172c3c1869d085e 0x1df43c0846f0b92 0x125c20d87250976) (w 0x25c40683df0eee 0x143b98781142e 0x162414b85e087bf 0x1c9617e8536892f)) (q (w 0xe7c406c3a31451 0x243407680250e4e 0x14fc1928a09018a 0x20a4498485b822a) (w 0x2764393876d02be 0x243420c80ed018a 0x157c22d85670632 0x1bbc42d84b9169a))) (q (q (w 0x1e0c1ab8115104e 0x11944818467108a 0x2c441ea841b0a5e 0x25c23787770ef6) (w 0x216e002877307be 0x14dc4518b5114f5 0x15c454e85c1043e 0x1192442c6c10a7e)) (q (w 0x224e1ab88a3162a 0x224c181831b1515 0x14fc04b846f0ef6 0x2a2a449c0050ee6) (w 0xf4c481890d0652 0x14fc04b846f1126 0x226e002877307be 0xe0c2e289410731)))) (q (q (q (w 0x1dfc2d2876f0a7e 0xe5c56d495f8d82 0xe5e29f84650ac6 0x257c1cb83d315ad) (w 0x188440f85a50ede 0x127c33e86750c6e 0x1ddc3bd889b0746 0x1e0c3bf809708de)) (q (w 0xf7c3608ac70b96 0x24f21cbc0050ee6 0x16942c5876f1282 0xe8c24f8675103e) (w 0xe5c2b385771126 0x1ddc56385cb0f06 0x1dfc29f809708de 0x143b983df0d82))) (q (q (w 0x1a742e58884872f 0x1ddc0028773072e 0x216c1ef809708de 0xe7c1b18a42872f) (w 0x26d418183b91022 0x1b063bd83d314d2 0xee4442c31d073d 0x15dc1818a69121a)) (q (w 0x1194481855f06ae 0x12e42e486d10d82 0x25c237877b0d0a 0xe5c002877307be) (w 0xb8a1dcc85b0eea 0x147c1528881043e 0x272c2ce86ef0b82 0x10942b88a9d0b96)))))) (q (q (q (q (q (w 0xa963ba841b0d3a 0x14dc45182bf14ad 0x16f42e08561043e 0x147e3bf80050ee6) (w 0x45409986730ed9 0xe62339c46713c2 0xd8c23182c7140a 0x1b1453483050736)) (q (w 0x17f433983c50ab6 0x1ae41d186d10c6e 0xc3441a876f093e 0x159c2b887830b4a) (w 0x1dfc25c85c70a3e 0x1df415286850772 0xf7c42d8775072e 0x11bc3bb80050ee6))) (q (q (w 0x209c59f42a5812e 0x11bc5078a40861b 0x1c2c3bb82a5012e 0x1b443bb82a5030a) (w 0xa9643282c6812f 0xc661ea83190821 0xe5e2e688a115f1 0x22a423d887115e9)) (q (w 0x1dcc04b877b0896 0x17342e44399800a 0x2d621efc0970773 0x1a1c2028727018a) (w 0x17f445f8673078a 0x169435c86af0ede 0x12e428f8567106a 0x1dd41ef853f0efa)))) (q (q (q (w 0x198c226843b0f06 0x106c0b9877f0732 0x11ec25184a910e2 0x25c22588a90b9a) (w 0x163bd80050ee6 0x27a204bc57f0b39 0xecc4c643998196 0x112e070816e87bf)) (q (w 0xc0c060844307ad 0x198e1bf806c8a3f 0x6b2339c4b7108d 0x79425c46858056) (w 0x1a7610486878462 0x12b42aa855f0f2d 0x100426a8567078a 0x1e6446784f5106a))) (q (q (w 0xc9c3c9878b0b96 0x171c1cf83050652 0x207c3178813117e 0x8c43b645558c62) (w 0x1dbe041876c8d83 0x16843c583d50f2d 0x127c33888bf080a 0x1e543c480c5075a)) (q (w 0x1641b3836302e2 0x11bc2338469078a 0x16cc164477b8262 0x25e4233877f80be) (w 0x1dfc236485b87aa 0x1e2c20283c508ce 0x16943cb878510b6 0x834164477f8b42))))) (q (q (q (q (w 0x1e5c2d187850b66 0xf14202878b07aa 0x1e541b3846d08d2 0x4c40b880c50efe) (w 0x1dec24d8671117e 0x8ba3bdc7471116 0x1dfe2e3876d1116 0x1e2242dc20b0a4d)) (q (w 0x4c43a34871875a 0xdcc1f182509103 0x105a0a0c1430282 0x17344674143887e) (w 0x20c36942518b96 0xa643cc43738eda 0x222e07186f087c7 0x106420d830511f1))) (q (q (w 0x8241664893882a 0x24362e587989137 0x1e6446784331115 0x12dc295488b892a) (w 0x1d1c02d877e927b 0xdcc2e386c10056 0xdcc2e386c08eff 0xa6448646c18056)) (q (w 0x1bc40b9863705d2 0x1c343c282d3031e 0xdcc3bf816f0316 0x10cc48649418da6) (w 0x15543c4490d893e 0x1e6414c82e9075a 0x1bc448683a30b96 0x219c3c68881031e)))) (q (q (q (w 0x1c343c282d302e6 0xdcc3bf816f0316 0x4cc4a0867d0da6 0x105c1f4884e8aab) (w 0x1dfe2e3898b064e 0x5c2440c1230e8d 0x1b061b985550d82 0x15540b681930da5)) (q (w 0x222c3bd490d86e6 0xdcc0b6817302e2 0x1b042aa890d0f1a 0xa641a143738b96) (w 0x47c2ef45558866 0x21c11746c1823a 0x222e29082328ef7 0x24362e381e509e2))) (q (q (w 0x250624684890605 0x257e168829505d1 0xb324dac13308d9 0x1d1a4ecc2c904b2) (w 0xb22502c7910016 0x245024a0f825a 0xfcc1f4855e940b 0x286603f8230942f)) (q (w 0x285a50ec2090591 0x2341d04a41896e 0x291612c85c09487 0x2602528c8d11065) (w 0x764275498187e2 0x4940c6816c94af 0x248e45f892294c3 0x282a535c02b0461))))))) (q (q (q (q (q (q (w 0x23dc1c84a75812a 0x115622a8b4a91ef 0x12a2502c7911409 0x21c1184a8b8776) (w 0x20403d8746952f 0x9042ba85609557 0x2ad60ec822a8aeb 0xc0a55bca0d0e8d)) (q (w 0x15ba563c8a30636 0x152a56ac24f0d52 0x19641d3838f06de 0xdbe40986990d16) (w 0x119a56bc1cd0459 0x9741234adb919a 0x2b96342841695c7 0xb22575c02510c9))) (q (q (w 0xfac1c048e191c2 0xe0619e846d08d2 0x15942af825d0489 0x105419f832e95eb) (w 0xf542b2432f8832 0x157c12e856495f3 0x9142b24b0f87aa 0x29f2587c3d5161e)) (q (w 0x82c1174b11840e 0x2c560f082309627 0x8c258fc1e30509 0x6b41194b3f8a86) (w 0x7bc0f44b47835e 0x1d620f4c4e909e2 0x14fc48d4b4b8262 0x14ac52485229237)))) (q (q (q (w 0x2d461a484ee9493 0x13c2420c84104e1 0xe041ce4b57864a 0x4c40b643818742) (w 0x2d7e18f830296bb 0x13ba5b1c3610a55 0xd0420b4b6f864a 0xa42784b718692)) (q (w 0x12142344b73804e 0x3ac4434b79824e 0xf5c1f5846896f7 0x1c07b4b7d9572) (w 0x2e062b3883496ff 0xa1414080eb10c9 0x2e161f583d69707 0x2b6a5c3c4b90ac1))) (q (q (w 0x2b6a5c4c30307a6 0x2bce17c847f15e6 0x28525c5c5350e85 0xaf41224b8d8ae2) (w 0x16fc1bd82590a52 0x14a21bdc5310b7a 0x16f42df845d057a 0x25762dd895c971f)) (q (w 0x11a25c8c5110b91 0x25764ae85c1057e 0x2e444ae85130b91 0xd242cd81b1171e) (w 0x15842af837b0606 0xdee50b85cb0ae2 0x7242668b8f0489 0x15c42b0855f06f6))))) (q (q (q (q (w 0xb6c2df437b8b96 0x95c26589590a66 0x16744e585990362 0x15c42b0837b0b96) (w 0x14941be852a86f7 0x25761d686d88a27 0x19da5c7c2090009 0x23dc24f4677875a)) (q (w 0x14f400248f7875a 0x2e4e06d84049723 0x1c4a5cacb910b91 0x2e5e3ce872f0236) (w 0x2dcc5ccc1e50461 0x27a606d89e89737 0x19fa5cec3ad0721 0x2e7e3f8800b0012))) (q (q (w 0x1e9400580090e95 0x2e8e09982cc9743 0x37c5d2c08f02dd 0x6bc0d6822a974f) (w 0x279a5d4c00b0012 0x15457f4bab8a86 0xb2457fc22f0456 0x197a5d7c1fb175b)) (q (w 0x2ec639b80090016 0x2ece0f080e5050d 0x7aa416c82d0b15 0x7ae0b78945012a) (w 0x13c24a2c9750659 0x12dc2754bb5896e 0x2ee612f82c4976f 0x2c1a5ddc1ed0455)))) (q (q (q (w 0xb6c5a14bbd831e 0x25b64b68582977f 0x17042df83870a6d 0x2f0e2e388751783) (w 0x170c5e2c21b0a6d 0x2f0c2e382fd07ee 0x2f262998524978f 0x2f2e0fd89630591)) (q (w 0x23c04480830019 0x95e12b8bb8979b 0x15825dcc1ed0451 0x10cc3744bcf897a) (w 0xc8422d4bd18e42 0x2f562a0832e97a7 0x2f5e23689db06d1 0x3b45ecc08f02e1))) (q (q (w 0x81c09981af17b7 0x2f7e0f0828697bb 0x13ba5f0c37d1311 0x15c1644be38a72) (w 0x2f9e097816d17cb 0x2bae0b68aeb058d 0x1e225f4c5710b7d 0x2f9c5754beb8616)) (q (w 0x1a4e29e869295d7 0x3ca5f3c2090a55 0x28625f6c41514be 0x1e432f4bef83ae) (w 0x1fc1144bf180fe 0xc0a5fac1d717e7 0x29aa5fbc3bd077e 0xd242824a6b804a)))))) (q (q (q (w 0x11a2282c59b0b3a 0x2fee1b38bf98256 0x1ee03d80810cbd 0xe3a5fec0410219) (w 0x283a463c401118e 0x23342e14a0f85ba 0x300602e813697ff 0x300e2bf82d90b7d)) (q (w 0x2092602c12d08cd 0x13aa603c349067e 0x82c3934c0989fa 0x197c1b28c0b8a56) (w 0x8c2606c4b70a72 0xca46064c0f83b2 0x30360f982848653 0x30465d881ff0e4d))) (q (w 0x157c2bd8245181a 0x2a4c1ae830307a6 0xcac191802f005a 0x12dc29c87370cbe) (w 0x2bdc05f0652 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,174),(4,1026919682631073927),(5,1026919682631073931),(6,9664807046),(9,8296332496021207130562548075782162),(13,846849518089030855946956030024),(34,62871522074282909435568268),(40,3579064710502537543712),(49,133605830910133),(61,932331994016243742),(75,1153058408301527221),(90,465561775529080436816030842123767861755938),(100,932332544577454225),(160,25942769225122153660684405521167855158816384720922),(161,1013428126947156118),(179,5866758253904959512715),(188,74962182506742967994884294),(193,846779545692643467),(214,11208310918),(215,11476746374),(216,102266998014131),(217,15234842758),(219,220458792681506),(220,11342528646),(221,11610964102),(222,12147835014),(229,194621209362531),(232,161631833481222),(233,161635054706694),(244,71939609680754869359984774),(245,69520872336584250657857686),(248,1071985919097937995),(263,837765199746654346),(264,1053944579064430763),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(285,11289920815357093109778),(290,102266796671155),(291,133053122248883),(292,133053390684339),(296,1157542764192931894),(297,8781708639361281138886),(299,102816753819818),(307,9445849991503624765652),(326,1153050711988478109),(338,846779544618745990),(342,136351858475160),(343,770203506942501000),(370,1693419988130267197),(378,14499591248083033849922),(390,8412683683694915084441),(391,9445854489604351516841),(392,1117015867454570701),(393,12027664488512367419398),(394,12027736546106405347334),(395,12027736550504451858438),(396,1094493471136932041),(404,73450914551748692584677406),(407,8486470663288824971398),(417,3579082729847909711904),(426,1486246156249423882),(428,103916332564659),(429,1157559810717769834),(439,1616849446132883526),(441,141299459285046),(442,32947139744653367101161538),(443,55497418957532510145617503549334413330),(445,1121529913650462902),(448,8781677113613797769358),(459,74962330098709956113629384),(460,16926990841650492131713038),(466,133056947904739),(474,1026937277300465809),(476,1949921),(483,125359158403281),(485,9445854489054595702953),(486,1522279351851835410),(495,9187505493132019638479),(497,1116992766971658265),(539,1121521666105204940),(549,824246703410585742),(554,62476170255734852596722090179832643650),(565,1121520016703463627),(570,30226576963107594317611036),(585,125359158263965),(587,123626537552138596262903842),(592,175934276075552),(600,194620672491619),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,16040878255),(636,1621361843598311496),(641,136355080093896),(642,77380440032889742755823783),(643,136355079848104),(649,1071985919098724522),(651,3579082724901047025696),(655,599231895792683894037250736277),(663,1121529913180627159),(667,130307833036972),(675,1117027414004367539),(682,4464548965583128100889),(692,13872496542212319518776),(695,1675403390463148084),(697,103366643761311),(698,1121529913046163637),(701,40380067310213336259835805778939461662),(705,1117027414004367540),(723,224308023345210),(730,1153042464644759725),(744,14351864145614343323654),(745,71939572733228475556675718),(746,14499438098204019736582),(747,14647012050793696149510),(748,213311967100962),(749,34458075469069042502090770),(750,14942159955973048975366),(751,15089733908562725388294),(752,224856839192610),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(757,3449113),(758,3547417),(760,3416349),(761,3383583),(765,1117015865104793657),(766,3547423),(767,216060746170402),(768,217710953578554),(769,219909976834106),(770,222108060123170),(771,788217906391629963),(772,3186983),(775,3350823),(776,3186995),(777,29319845722928921511723030),(778,11326598117525976858630),(779,3350835),(780,2892087),(781,29319845686869884500394006),(784,3547447),(785,173177108365344),(788,13872496542762075086873),(790,9262121027),(795,3547457),(796,3187015),(797,837765199746654363),(798,3219829),(799,8781708638811390615694),(800,14942313105852063088706),(801,15052993570294320398402),(802,3285347),(803,3318087),(805,3187019),(806,205065629892642),(808,3318099),(809,1040450275608019079),(811,3481935),(812,3514703),(814,3187027),(815,86870680715294),(817,914325292021031050),(818,3449175),(820,3514711),(822,968389381894381703),(823,126453099315302),(825,614091710510798857079403118790),(827,3984965147614729855008),(828,8781690624412679782535),(829,1040450275608510671),(831,133050169081970),(834,11208417418),(835,8781704146204866232455),(836,3481959),(840,198468560125986),(841,1058448728514674830),(842,1094477526137757862),(843,85771169087516),(846,71939461931149249093943431),(847,7637726759670443630735),(848,6383294111765278867592),(850,128652122570858),(854,136355885244595),(856,2454456314850465775970684909076505),(857,16376406204),(861,1058442130840871051),(862,64325322956818),(863,3579060201952221806617),(864,123615100291544634567647238),(865,122408203798455938494070850),(866,36574286151886779120762950),(867,1099008066753142984),(871,17181794535),(886,83572145831960),(900,13356032138),(914,130307833110700),(928,36574286156395326617550880),(929,129757473374396),(931,100064820248630),(933,102263843504186),(934,102266997989527),(936,113258959781966),(938,963869287847886934),(940,123154564431968),(943,16309305557),(945,1094500068944871624),(947,1012661248707141040212998701062),(949,136348703965304),(951,819742553087795254),(956,9445854489604351402137),(957,1071970522513096849),(959,77681896593925265436033159),(1025,133605160050886),(1026,4317051578586774274082),(1027,1504255607157899334),(1028,196819561537603),(1029,196819561537571),(1030,63169953139549035506647062),(1031,1071970524325290126),(1032,1157538917245329550),(1033,3383655),(1034,157783945576480),(1035,1445673074652561430),(1036,1117019166458323040),(1037,9445854489054595588249),(1038,74055672641002329251479754),(1039,3449209),(1040,3088705),(1041,9150593986187708997784),(1042,1094503917638443206),(1043,1026940026482163865),(1044,3088671),(1045,13892706439),(1046,36574286124867380446691360),(1047,36573806509514864780902425),(1048,36574286124865180886564896),(1049,1585320401054597151),(1050,1693419988130259032),(1051,2892063),(1052,1067478470241165512),(1053,36573991003987097997140038),(1054,4464575990481306566712),(1055,4464634540025912688710),(1056,1697887849535651862),(1057,8412683683694915035271),(1058,129207381934287),(1059,74962182506742967994745030),(1060,1071970524325265543),(1061,133605428486346),(1062,1026940026280878283),(1063,71939498959765728715653262),(1064,1094477526137757846),(1065,3984965138268276998214),(1066,2028436574840568770642637335158790),(1067,140752589619408),(1068,1094478076094898346),(1069,8781713157803979694219),(1070,1058439931279917086),(1071,9482666894264565645481),(1072,123154966257695),(1073,9482671416007141482631),(1074,12013617286),(1075,1013397337400287374),(1076,968374535870169230),(1077,1396182408629731366),(1078,118211527385238),(1079,113811131588747),(1080,927841585306673206),(1081,1117027414004408500),(1082,140753864335531),(1083,914316493377355804),(1084,9445759910164154286234),(1085,8781695141208057634991),(1086,9445854489604284416153),(1087,136905506832562),(1088,6715331001493094449206),(1089,968361891486449817),(1090,8781587041621183152263),(1091,117657006293078),(1092,7895994680903250002006),(1093,71939757259213806973010062),(1094,55314591967526261657600136),(1095,3514721),(1096,2892097),(1097,532377691032703401500782886926),(1098,86322065752122),(1099,6862904954082770862138),(1100,1026944424595808416),(1101,1058448728716075162),(1102,1026944423991443609),(1103,10551785325735635533849),(1104,125359426871496),(1105,13893214362),(1106,1153046864033218714),(1107,140752857809052),(1108,1026944424327389391),(1109,3383607),(1110,5866753749205015117910),(1111,4464634531777025081376),(1112,2629943),(1113,2810167),(1114,1292563883072208918),(1115,17181745372),(1116,1013429227398774944),(1117,2810143),(1118,26599578080260235488083990),(1119,3383639),(1120,36574286084332234618626073),(1121,8634067131677480796298),(1122,1292563883072307222),(1123,26599578134329822517215302),(1124,1117010367546572857),(1125,1040432131183337622),(1126,15302631624),(1127,9150593984536427307062),(1128,2892119),(1129,14315123807345938333762),(1130,17181745340),(1131,1153058410113728696),(1132,133606032556210),(1133,16309330098),(1134,103366643826827),(1135,102815008735374),(1136,8264988124566497837152),(1137,100615381401734),(1138,1071985916481233062),(1139,842269348257251467),(1140,8781713157803979792559),(1141,932341340804694166),(1142,17181565103),(1143,136905506963634),(1144,1094504467595583658),(1145,1071983717189542030),(1146,3383631),(1147,3579064710502537232398),(1148,29319698112943135964528654),(1149,1153058410113859800),(1150,2744607),(1151,2941271),(1152,77380255520410260070899916),(1153,120960373612683),(1154,1044962120432017583),(1155,8781690611216728539278),(1156,1089973374874959933),(1157,1612355193964904486),(1158,636372213107897922403729260679),(1159,116560246309013),(1160,16309330130),(1161,1071959527396589707),(1162,1071970523318444171),(1163,8486340030308973068315),(1164,140754200338616),(1165,1040445877024571527),(1166,136351858475181),(1167,68916704763853643288092822),(1168,65289669010057027776749704),(1169,1544801199621603384),(1170,1508759207657734176),(1171,102816753819802),(1172,1071959527396843662),(1173,824256598411174023),(1174,30225580694789332557447174),(1175,1693481561117065272),(1176,13872496542762679066649),(1177,102816283836477),(1178,8781587041617827709063),(1179,175934544478240),(1180,15200959387733858910240),(1181,136349642858551),(1182,8966189605742276329642),(1183,120960373448863),(1184,1026944424931295389),(1185,1117005962520502327),(1186,589329282504815960586850713734),(1187,1071985919098314891),(1188,1071985917823598734),(1189,1008893737303072864),(1190,1058469070285135968),(1191,1071985919098216587),(1192,1693419987257720888),(1193,1071966124466356359),(1194,11807069249632851132448),(1195,125358420082888),(1196,1026919683100868776),(1197,2213861520664204410902),(1198,113259362132049),(1199,1441184319908610073),(1200,140753327849653),(1201,1071960626908471438),(1202,74962330116728752871014612),(1203,134706416500947),(1204,1071979868026159200),(1205,67707557569797678966210712),(1206,77380403143911792570761396),(1207,13892837519),(1208,1693481561116835896),(1209,11806758478171301412896),(1210,1071983720075436198),(1211,972895730905194646),(1212,133605092835482),(1213,3449191),(1214,1288114707726852110),(1215,1040449725315760270),(1216,1026944424931434696),(1217,118211594215559),(1218,1026942225639637192),(1219,8412710711340798976150),(1220,1026944424662982860),(1221,968389382498336903),(1222,1121521666642092236),(1223,1116994424494465176),(1224,13872496542762007986201),(1225,9445854488505645465813),(1226,1693488158186733624),(1227,129207180632271),(1228,1040450275608289415),(1229,932356186829086879),(1230,1035929630799093894),(1231,1896046233139953686),(1232,720663361889640587),(1233,134156726853683),(1234,1094477526070509718),(1235,72241730450702581410390176),(1236,1094477526070542490),(1237,1153045214430568608),(1238,10551929453568162258958),(1239,9187577558422571786409),(1240,1013397337668722827),(1241,977398780709625990),(1242,115462278439071),(1243,133605160050838),(1244,55497419007051623021921723318199173186),(1245,15772262554),(1246,133605831188693),(1247,133605831123098),(1248,129206576603334),(1249,123709152272538),(1250,12986944727638752886809),(1251,1441184320109936669),(1252,9445854496201354322089),(1253,1153058410180837545),(1254,118211594494102),(1255,71939572733229025648550088),(1256,1292581477406097430),(1257,26599578134303431016529942),(1258,141298653855886),(1259,103366643826845),(1260,102816485294234),(1261,14094540954),(1262,6973675491067398676618),(1263,10551929440923711389721),(1264,1094498968359362743),(1265,1071983718934585510),(1266,1153055659790934189),(1267,1053963273178300620),(1268,26296202859679909463449614),(1269,113812004266123),(1270,9445746394417000464541),(1271,103366643826847),(1272,73148646153821141134328012),(1273,3579082729849184927758),(1274,1544788004408262688),(1275,29319698144468883111936022),(1276,1026944424662892697),(1277,8523422681736645271719),(1278,134702725243050),(1279,1292586425275514912),(1280,10551803340134145040406),(1281,141302277537888),(1282,819754099772031030),(1283,1026938926702100680),(1284,1040449725517127830),(1285,113811198918798),(1286,1071971074416271499),(1287,12550750365),(1288,130857656139981),(1289,716156463458951310),(1290,1099011914909311159),(1291,133605831155925),(1292,1071952929722867847),(1293,87971601817742),(1294,1058449279075868826),(1295,29319698112943136233275424),(1296,1544765462205054998),(1297,9445854491804180250824),(1298,16926990841650492131721238),(1299,1612355193965133894),(1300,29319698112917294823981078),(1301,1657384043480358991),(1302,26599578080272879938953242),(1303,1089992070465708237),(1304,61057026490673648194666635),(1305,8966176068551893532811),(1306,12986944725439193096224),(1307,133053592027315),(1308,86446313615642172389064735),(1309,1693419986251030584),(1310,824251651682672790),(1311,100616656593031),(1312,1094503917571219669),(1313,8781582535272575656075),(1314,1153055659790868659),(1315,1585320401323024416),(1316,71939757254709658328088714),(1317,4464575989931013570585),(1318,4464580488581496635424),(1319,13872496536165005320217),(1320,1544788004408262687),(1321,3579060207452397428761),(1322,1153045213960863904),(1323,8781695141208057569449),(1324,1094478076094898330),(1325,87421510336545),(1326,202324166148200),(1327,118761685926023),(1328,1013412731167154318),(1329,1071971074416656519),(1330,8781618568468245332103),(1331,8633918497494601515146),(1332,113811131605135),(1333,130853628993671),(1334,7674606722724322705543),(1335,77380218563864019139518618),(1336,8486475169637500305608),(1337,133605831123122),(1338,113811198918815),(1339,1121520017039089872),(1340,16712057057),(1341,15906521293),(1342,1089973926376063130),(1343,10551929453568162258970),(1344,1153051811836002509),(1345,972895730502123655),(1346,1040449725516931207),(1347,1508723469435748366),(1348,289712427268365160154757873716),(1349,9445746396615620690065),(1350,8781695141208057634985),(1351,9187550532427431993513),(1352,589329584920792352575284904135),(1353,71939646596776410226475208),(1354,8781690634858375987335),(1355,1071970522513064081),(1356,1103484725191131290),(1357,71939646596776408078729384),(1358,136905507045596),(1359,17181794511),(1360,120960037634187),(1361,129207717478605),(1362,1121529913717588168),(1363,1089973376687325334),(1364,23879015370781403396653070),(1365,932345188155777078),(1366,130307833028780),(1367,134705946730703),(1368,1153055660730712267),(1369,12322888965331752706122),(1370,1071983716652630185),(1371,71938761044950287895281718),(1372,115462278439051),(1373,1058471270986375368),(1374,29319698144468883111927833),(1375,11437373169657520209951),(1376,87971601760395),(1377,12618009843415447429145),(1378,17181761743),(1379,8523422699330979029146),(1380,77380439987852646433784008),(1381,1153055660730712268),(1382,1121521666105114777),(1383,70729097265498520043225259),(1384,1153045213423575185),(1385,1094498966815826037),(1386,1819518578539003955),(1387,1071952929991278631),(1388,86446313061697219199238175),(1389,125358420066458),(1390,1071983711954198567),(1391,1288108110657085466),(1392,8597223194669492920498),(1393,134706416238771),(1394,972895730300936330),(1395,14764630043),(1396,1089992070465749194),(1397,6936818032816711483543),(1398,26599578134303431016529945),(1399,16712032487),(1400,1026931779137937562),(1401,1153046863228141722),(1402,1094498968359354550),(1403,118761685827607),(1404,133605831139506),(1405,8781587041621250498699),(1406,136904768413877),(1407,130853629149339),(1408,931027633053898961241789366304),(1409,1020159315882446341034526310432),(1410,103674834755778635402510368),(1411,720663361621205127),(1412,120959836577951),(1413,1153050711988592813),(1414,136903963140277),(1415,1094498968694898870),(1416,8929066404873044705419),(1417,1071985915675656331),(1418,1071957328373334151),(1419,5192841588725366258009208676155414),(1420,107296631053273073810243650),(1421,134156727894231),(1422,9150648031032437604531),(1423,1040432681274695830),(1424,515044717905901143068024848520),(1425,14764630091),(1426,10552235715936553009183),(1427,13208337187768711700559),(1428,103366642786331),(1429,118211594076231),(1430,968389378673074311),(1431,827042477460455760500823244872),(1432,827042477460505303395259203656),(1433,1071984270166999079),(1434,9445791435911302062267),(1435,1819520776622514210),(1436,2744641),(1437,9445849991503624765657),(1438,1441205211099496473),(1439,113811198886030),(1440,74054676273597726984421512),(1441,8929070911221921120426),(1442,74055635742983640613028010),(1443,1071952928112197766),(1444,1094504467595583690),(1445,1008893738108371040),(1446,133605831139541),(1447,133605830860978),(1448,8781690629910171271334),(1449,103375628089503363965288518),(1450,1067481768373346442),(1451,8781690634858913194150),(1452,113812004135062),(1453,1040449725516685447),(1454,87971601694859),(1455,8523422700980582056135),(1456,61146942240142593863819813062277922882),(1457,1071985919098740906),(1458,42013861877689270721986566),(1459,1040456873080971463),(1460,1094492920508293259),(1461,1026942225639629000),(1462,1071983718196101225),(1463,8781695141207319634086),(1464,128107534688406),(1465,1071983720074961031),(1466,129207381745803),(1467,130857655820427),(1468,13557293213),(1469,7896030709700805869654),(1470,8929188013058905292939),(1471,963870386017198219),(1472,1693488158186725464),(1473,828762947891486858),(1474,133055739773139),(1475,1099011915446534322),(1476,1094500067468443802),(1477,1013430876196274349),(1478,1121529913046163639),(1479,15772115115),(1480,1958123),(1481,12617969311018801094687),(1482,2097387),(1483,7600896314770914394139),(1484,1071983716652400775),(1485,1071983720075223175),(1486,1504255607157899278),(1487,1089970077414260850),(1488,837768498281513018),(1489,102816283967647),(1490,788217906391597191),(1491,788217906391621767),(1492,8781677098768579002536),(1493,8818597630506343956655),(1494,1071960077957980330),(1495,1071960077957980333),(1496,810742502202261534),(1497,824256600088977543),(1498,8966189605742276296870),(1499,8966189605742343676070),(1500,833262149740863630),(1501,1071958427885191337),(1502,716156463458951303),(1503,8929066404873380405418),(1504,1153055660730450092),(1505,1099009716422934699),(1506,130307833036971),(1507,1076488968097726635),(1508,1071985919098462378),(1509,8781492448434943377550),(1510,11745353871),(1511,1099011915781652655),(1512,9150287705671201398812),(1513,614085967338302354055167672455),(1514,72241250767794971486634118),(1515,1053957775351300234),(1516,788217356300238983),(1517,968370137823658119),(1518,968376735967305887),(1519,824256600088952967),(1520,8744783635362990448843),(1521,1058473471284658342),(1522,846779544618786955),(1523,8781708649256550097071),(1524,1153058410113892540),(1525,7600878270131204579382),(1526,7969961829223346978968),(1527,1071952929924194439),(1528,788216805940387870),(1529,788223404419457159),(1530,788223404620783751),(1531,1026944424327389329),(1532,120959836332171),(1533,129207381500043),(1534,65289410570967669760229521),(1535,1153051262281384124),(1536,914332989542072475),(1537,1153058409643729077),(1538,120960373448861),(1539,1094503917571219657),(1540,9187550532427431878822),(1541,71939757254709656448753694),(1543,1071983716652621966),(1544,8670780456595935707166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2454419,get4 s2454419 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2454419 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ee2bd82b310b9 0x197a42ec32b0cbd 0x15ec5398abb0646 0x15ee25b873700be) (w 0x1d8c19183670cbd 0x1cdc29c857b0a26 0x14e46058513896e 0x294366457b896e)) (q (w 0xc0c1c483830ec7 0xcb45b980230ebe 0x144c5a483290e6e 0x2172194c4b70a72) (w 0x14ac194897900b6 0xca625b85390a26 0x197a289c4291181 0xca619483230af6))) (q (q (w 0x2ec4299887511e1 0x172c2b0823f151e 0x12dc29c857106f6 0x2ec411f8b4e8af7) (w 0x1c105820503d2 0x12dc29c84f103de 0x83a0f4c329104a 0x1584120865f03ca)) (q (w 0x12dc27881c50af2 0x304429c81e90652 0x12dc29c84f103de 0x1d8a0f4c329104a) (w 0x79432f894f00a6 0x141c1a3834d0e4e 0x209427881ef0af6 0x12dc0f4852b0652)))) (q (q (q (w 0xd841ce41e98a72 0x1eb421486f2840b 0x1e6421486f08653 0x1c9e1a385068af7) (w 0x1d7e21184290df5 0x1d7c38284250fcd 0x1f3c21986f88ec7 0xbe417e83c29183)) (q (w 0x2a3e09881ac91e3 0x2aee3b188c10fb5 0x302e208834114e1 0x30363f184250e01) (w 0xa02608c0570455 0x14f42e44c138492 0x30466088230982b 0x8c20f4c1e90e79))) (q (q (w 0x5d444f41ef83de 0x10441a0859e913f 0x30660448912982f 0x219260dc30b13ed) (w 0x307616382c9040e 0x119a60fc5410b91 0x1dc4564c2188de 0x22b60b6816b004a)) (q (w 0x21e2430c8610d99 0x26242554c2388fa 0x309e05e8112984b 0xfd61fa80bd08b5) (w 0x1d1a4c0c43b1301 0x14c3314c2981be 0x29a60438a688cc7 0x2dea474c53d11d1))))) (q (q (q (q (w 0x1d7c4604b7b81de 0x23062e58c028ebf 0x2fa203dc08500f5 0x38461440858b96) (w 0x94e29d825297d3 0x2ad256ac55315a9 0x37c5de4ab58a82 0x2d5e29f8b56977b)) (q (w 0x305a5efc0f117bd 0xc044c94c038882 0x288e2e58a229327 0x2bca55ec4251579) (w 0x246428243018602 0x2bce29e8baa8a0b 0x1a724e7c2f7139d 0x172c564469d897a))) (q (q (w 0x264003809a9593 0x26e2a18bd48133 0x2cd24c9c5cb1325 0x61c2aa4b358906) (w 0x19ce29c86728aab 0x2cb2480c5cd1201 0x7845534b2d804a 0x2f5600381369757)) (q (w 0x2a42483c541120d 0xe02548c825096e 0x740e84c1786c2 0x25c640f897083a3) (w 0x174a282c1e30a09 0x14141424c2980be 0x30ae02d8afe8a0b 0x30b627589750a0d)))) (q (q (q (w 0x2a8260dc3ad1835 0x12ea550cb89119a 0x3840b54c2f8aba 0x1a4634884f89863) (w 0x2e0c619c1e10359 0x30de0758b46986b 0x2192433c08310cd 0x24c49a4c39805a)) (q (w 0x13d44004c3b8a86 0x13d43ff4c3d8ff2 0x2c3b54c3f8fee 0x13c2620c7f50012) (w 0xd942e94945928a 0xfb420a4c43800e 0xe261c4806e988b 0x1324004800b0365))) (q (q (w 0x312611e8958988f 0x18aa625c00b0359 0x15ec3c541b7836e 0x313627a85888c57) (w 0x2eb233cc0930cf1 0x297a627c2090a7a 0x45c2ef4c5187aa 0x4b42344c538232)) (q (w 0x315e1b38ab898ab 0xe9629383a50a51 0x90c34a802b0505 0x316e07d82b098b3) (w 0x17024b6c96d0b7d 0x261262ec6ad08be 0x261620a8419067e 0x2f044b687250b05)))))) (q (q (q (q (q (w 0x12f419584ee8e4b 0x941424c5f8972 0x1544b14c61804e 0x14aa631c2c5059a) (w 0x14f44a74c658a7a 0x14f457f4c678d26 0x784630823098d3 0x30861e28c2098d7)) (q (w 0xa0c14281dd1891 0x31be0ee894498db 0x2d2638c30b0e5d 0x2eec62340b58616) (w 0xa846234bbb84ae 0x30e41404c73853a 0x13ac27881f318da 0xb641634c3983ba))) (q (q (w 0x2a6654c8a1498db 0x31d602d805f12f1 0x170263bc0ed0dd9 0x172c4f28c798b96) (w 0x2c00486a493cb 0x240d74c7b8fda 0x2c004875098fb 0x75c1154c7f8f8a)) (q (w 0x168424d87e49903 0x32162b8859a9907 0x321e2d185a10f51 0x322606d80cb0df1) (w 0x322e00580090eb1 0x322437880cd0f15 0x322e3ef8c8a9913 0x1fa400580090cdd)))) (q (q (q (w 0x276c4c284668fd3 0xd244014c8d87aa 0xd8c6054c8f8682 0x200c2b184df10ca) (w 0x2dac1fb89bd18a2 0x276c4bc8c8f0606 0x9ca1fbc3d508ce 0x2f4c20c44df81b6)) (q (w 0x31440788827142e 0x16c1618759161e 0x11925e9caf90fbe 0x12ca648c55f0b56) (w 0x289c41a83a71632 0x195c344881f071e 0x1f3c31386250616 0xd440fc8bd30576))) (q (q (w 0x324450885250f82 0x1ecc2d287e306b6 0x8d42a685c70fba 0x172c08a85670aca) (w 0x2c66501855f0b52 0xa1414080e510c9 0x1d7c14485fb039a 0x25ec41a858909b2)) (q (w 0x134440c8a03103e 0x1abc24b4c918b96 0x1a042598a271026 0x1ecc20f86c30c86) (w 0x206450187570fba 0xc0c19985cb09a2 0xe9c3ef857706ba 0xd9c6488655071e))))) (q (q (q (q (w 0x1f3c18585670fc6 0x16941ad83510f82 0x178224bc5a30fca 0x119c3418b1905a2) (w 0x20fc1e284ad0966 0x1d5c3ee84970d8a 0xc2c2d585671406 0x16941ad87c10f9e)) (q (w 0x207224bc5a30fca 0x8cc00246c58b8e 0x7343ac8b2d103b 0x161c357881309ae) (w 0x134440c8a030b8e 0xf541b385670b96 0x1b1429084ad092e 0x16943f185a90b56))) (q (q (w 0x1d6258cc5a30fca 0x2f4c2924c9394be 0x119c649841b1632 0xd9c1ae849707aa) (w 0x171c2d485ab0d8a 0x16943f185a30fca 0x2cac41e44978b96 0x1bec122829901e2)) (q (w 0xd742e2882704b2 0x12b43ef84610a2a 0x26140768bd48d8b 0x1b142328483090a) (w 0x1b163ef8c930eb2 0x1e342fd88410b19 0x3234062886501e2 0x280c15987df0d8a)))) (q (q (q (w 0x134440c85a50fc6 0x158c11a8b1b0b96 0x125c2d187e507aa 0x149c2d784648d8b) (w 0xf542e38c7506ce 0x106c52f8864907b 0xf542b1883d0d8a 0x16943f185a30fca)) (q (w 0x9d43c646c5892e 0x8cc06981cd03c2 0x1ccc03987770bbe 0xe5436e8071177a) (w 0xdbc31086590c86 0xc2c513868d0d16 0xd441b085210f82 0x171c3ab87dd0f66))) (q (q (w 0x134440c85a50fc6 0x8d42af84ad0b96 0x125c2d187e50ac6 0x1f3c213841f0ebe) (w 0x21060078a030d8a 0xaec0b982890c45 0xb4c06f810d021e 0x1c5c5ea890f03f2)) (q (w 0x121408a803b0a4e 0x11b44ab85af08fe 0x171c3ef884108ca 0x8d42d287e30566) (w 0x125c2d187e50ac6 0x1b14501875f0836 0x16bc02d85268c47 0x171c1b3846508da))))))) (q (q (q (q (q (q (w 0xa245c185fa9083 0x207c26b858d039a 0xaec31386250d12 0x1c5c5ea81f905a6) (w 0x16bc24281150a4e 0xacc2e3846508da 0x12b42e588191406 0x1f942b182350abe)) (q (w 0x1d6431184970b46 0x13442d287e31082 0xeac1ee84548c4b 0x19a4357838f0802) (w 0x1a2c409836f0cb2 0x1f041858a27107e 0x188c312835106c2 0x157c25688410eb2))) (q (q (w 0x1f9450187dd0f66 0x20642d287e30b46 0x1f3c24b85cb09a2 0x39437d43ab8d8a) (w 0xa242fd8299050a 0x1abc26c858d039a 0x100433388bf0d12 0x172c26888191406)) (q (w 0xeac1e286c50f9e 0x91451f8c8a88ab 0x171429282590432 0x1b0c1d388530a5a) (w 0x12b425985610d02 0x1f942e387dd0f66 0x1cc3b346238fc6 0x102436e8bbd0e66)))) (q (q (q (w 0x19643348643072a 0x188c513868b06de 0xc2c22a875f083e 0xd8418187c10666) (w 0x1f7c1a8835d08ba 0xacc3ab87dd0f66 0x20642d287e31406 0x1f3c24b85cb09a2)) (q (w 0xeac1e983c50d8a 0x188e00785a30fca 0x18962b782d10575 0x444144858915aa) (w 0x5841ca8173009a 0x1b0406985df00e6 0x1b745de80330e66 0xdbc36186430d52))) (q (q (w 0x168c3ab87dd0f66 0x109c20f841b001e 0x1a342f485fd1406 0x204c357868b0cb2) (w 0xed436e404d818a 0x171c3ef8a6306df 0xc2c02684088c4f 0x1a2c33486270f82)) (q (w 0x1f3c2e584d11032 0x1f941d583d3078a 0x280c3af86230b46 0x1894648404d8d8a) (w 0x152c351869b0bd2 0x1a9c23483a7022a 0x14b42d781f90d86 0x31943408645046a))))) (q (q (q (q (w 0x12cc2b085231492 0x1ecc18584d5095a 0x1f8c15985c70fba 0x172c26888190b4a) (w 0x1f3c20f8623092e 0x1d640268a030d8a 0x20421d3c5a30fca 0x284452483030126)) (q (w 0xc1442444978b8e 0x1f0424b84ad144e 0x171c3ef804d074e 0x16943f18a030566) (w 0xeac3ac862307a6 0x1f02026c5a30fca 0x13422a830b0c4e 0x1b143e787590c46))) (q (q (w 0x168c3f283ab07a6 0x149c2d78468809b 0xd9c2e3805700aa 0x149c1058004874f) (w 0x1f8c2e383670b5e 0x25a21d5c04d0b4a 0xe9c1d5846900b6 0x16943f1804d06ce)) (q (w 0x30bc166404d8b8e 0x4d42e3820d0a56 0x16cc47043ab9572 0x1343d0813508d2) (w 0x171c1174455800e 0x115402c805f0eee 0x1ddc5fa86dc88ab 0x322c22a82bd10ca)))) (q (q (q (w 0x1343d082d905b6 0x188e57f889a892f 0x12e43bb85c70412 0x16b426884970ac2) (w 0x149224bc04d0f42 0x12ec2d087e3129a 0x171c2d884970fca 0x125e02687a109a2)) (q (w 0x25ec2c4854f09ad 0x159c4d14625903e 0x162443584d70c4f 0x1a9e40f85e312f6) (w 0x21ac26b86270fc9 0x178c4bd86250b12 0x1e3450184f5103e 0x29fa312c5cb0bf6))) (q (q (w 0x1c5c39987cf02ee 0x1f94096813315f2 0x45410487e30b42 0x1f02313c2c7058a) (w 0x1b74185807f073e 0x152c40183a30f9e 0x280c27a85c70a16 0x8245d646c1860a)) (q (w 0x1b0443246c38b8e 0x135c22a854f0fca 0x1b0c34487e309b2 0x1abc2c685890836) (w 0x8d4137861d1156 0x13d402687a10c4e 0x172c2fd878d1406 0x1a6c2fb8777092e)))))) (q (q (q (q (q (w 0x8d443544d98c4a 0x82434682c50c42 0x136425684b909ae 0x13d402687a109a2) (w 0x1ddc24b878d1406 0x8c403f86dc809b 0x1340e684978b8e 0x13622a87590eee)) (q (w 0x125e3ac81e1092d 0x1dda101c2031791 0x13622a804d092e 0x5b422ac02502d5) (w 0xa3c0bd82e8892f 0x187607381ae89b3 0x166230bc6170d55 0x18ea312c4cf0996))) (q (q (w 0x148c2948b350a7a 0x189e12185628a53 0x147625e851d0425 0x263a31dc30b0725) (w 0x14ec10246c1838a 0x1b0e0eb8230840b 0x221a362c2991679 0x20c3afc16d0246)) (q (w 0x1cc436d8715174e 0x1be40b9817f030a 0x2bac0b54767830e 0xebc5b0849c907f) (w 0x10ac21786431083 0x238612a85e09093 0x12cc34088410c81 0x1624215842f0a9e)))) (q (q (q (w 0x207c2f2888f0b1a 0xba431886330c6a 0x16c45d6484189ea 0x25362e382090a4a) (w 0x178414b82d11081 0x1e7c2d184b30d06 0x17343e78767129a 0x1d4c3e887b10eea)) (q (w 0x21063eb87db095a 0xe7a4a6c94d0ee9 0x27ac534888712a6 0x95440249538b8e) (w 0xba42c685890856 0x16b446e868492d3 0x1a5450a824310a2 0x1efa428c2891192))) (q (q (w 0x152c51583a312a6 0x18dc40f896892a7 0x1a6e4a986a30d36 0x21443ba86db0ece) (w 0x1f3c2d2850b0f3e 0x1d4c3e884f50b9a 0x12bc3ec87db095a 0x49445644af9082)) (q (w 0x61439886a38e2a 0xba437c817302fe 0x172c25748418d8a 0x22b62178a34895f) (w 0x1be439886a30db5 0x5cc0c3817f030a 0x79c07282848d47 0x263e0f28a9492a7))))) (q (q (q (q (w 0x30b460881bf1871 0x221a4d1c5c703c6 0x2c7c0f18a6b1822 0x20c5304a358b8e) (w 0x2a562e3898e94c3 0x28d2575cb9b110d 0x21ec0f18c2d03e6 0x12bc3ea84ad0b8e)) (q (w 0x640e94a358b96 0x22ac43582710033 0xb4411b82e90c5e 0x12c4341860f0bc2) (w 0x1f6c25787530fa2 0x1e2c2e687cf0ece 0x16942e58a351192 0x1f5a258c7750f3e))) (q (q (w 0x1a0e25884ad129a 0x2cc44fd877b0f7d 0x1f4c27984f709d6 0x12bc3ea84ad0b8e) (w 0x172c3ed85cd0f9e 0x18c34086470d36 0x142c28787d90396 0x1d4c3e888f50b42)) (q (w 0x17343e786a30fb6 0x268c46486db0d06 0x12bc3ea84b10eea 0x72e2e587d3095a) (w 0x18c27989fb09d5 0x2eb42d087d912d2 0x18bc3578841059e 0x1b6c4d188c90396)))) (q (q (q (w 0x12c435186830eea 0x171c3a987d30fa2 0x1f3c25787d5095a 0x72e2e587db0b9a) (w 0x12be27581ef1859 0x2192258c20718c5 0x7bc60882810052 0x78c2788c2d03e6)) (q (w 0x2692285c5c710f6 0x21c1024681818a 0xe8c1d687bf0db6 0x1a6e038839e8d07) (w 0x5b2351c0811235 0x74426b477b8106 0x221a0e8c4f5144e 0x2536608823100fe))) (q (q (w 0xc240e68a970f7d 0x72c2e38a2709ae 0x253c589430989ea 0x2baa51ac5c71347) (w 0x1dd43eb8a350b8e 0x2bae2158374952f 0x7442c6860f1091 0x204c40f85e5111e)) (q (w 0x18bc31886330c6a 0x18240e8460f89ea 0xb4435785d91026 0x13d430782e912d2) (w 0x2c66424849e8c1f 0x1a2c409888f0d32 0x17842ec860903a2 0x12720e8c60f052e)))))))) (q (q (q (q (q (q (q (w 0xc242c6854b15d6 0x204c40f85e5111e 0x18bc31886330c6a 0x183e27a87d10f62) (w 0x17842f2888f1631 0x25a416886b50d6e 0x744148860f05d2 0x1f5427a85a30d06)) (q (w 0x1d4c3e887b1152e 0x1f6c3eb86db0396 0x17343e787670b96 0x168c3ec46998eea) (w 0x183a575c4b7152f 0x1d9c3ed86db0d06 0x1a6457587d50eea 0x1f5c2e585cd0f9e))) (q (q (w 0x741d683129633 0x289c26b8309093e 0x179444786491092 0x1ad435b85e11026) (w 0xba44b482d10d5e 0x1d4c3e887b11632 0x1dd43b386db0396 0x1f542d187db09ea)) (q (w 0x17343e7869915d6 0x742184c7d70b96 0x168c18482910d06 0x1ec434c8aeb0faa) (w 0x1f5c0e587530fa2 0x1f3c3b385cb0fb6 0x21020e8c7750b9a 0xeb43ea88c90c1e)))) (q (q (q (w 0x1d543df81d903aa 0xb3c16d82d9010e 0x8245d6822b045e 0x1f3c3b381d10f3e) (w 0x171c2e587db0b9a 0x7463eb86db0eea 0x13c45b980870659 0xc262e3823112ea)) (q (w 0x1f62189c5a503a1 0x207c2d0858915a6 0x1f62196c8410c62 0xc4c3cf88510b42) (w 0x221a307c1d10b96 0x1f64031875517de 0x2eb410381fb0b42 0x1f3c307832d059e))) (q (q (w 0x13d4189879f0b9a 0x1dd42e3850b0faa 0x172c3ed81d10db6 0x27ec16d8bac865b) (w 0x16843ec80630eaa 0x171c3e9830903b2 0x1e7c0e886db0eea 0x171c4a643098626)) (q (w 0x18dc35789688c1f 0x73426b868d1026 0x1f3c3b385a10c1e 0xc243ea84f50b9a) (w 0x1d4c3e8832d1192 0x74436d87750396 0x244a0e5c5cb0fb6 0xcb62e3830980f2))))) (q (q (q (q (w 0xcb430781e5110d 0x72c25c83130f3e 0x74428486db0eea 0x82c046822e8397) (w 0x2dcc4a241d18b8e 0xcb61b383aa8627 0x31aa1d5c0930461 0x48c4d0460f8b8e)) (q (w 0x1a66228859c8d07 0x2fda3b3c1d91811 0x210625584a70912 0x1c54424cad113f2) (w 0x5fc0bb87cf0db6 0x1be40e587d302e6 0x72c2e4485182f6 0x253603882309227))) (q (q (w 0x8a24b4c3b3139d 0x35c2e849fb839a 0x2bae1d989f895a7 0x1f5a497c567125d) (w 0x1e7c489853d0b4a 0x17dc15a899e9227 0xe0c4fc499f82be 0x2cae45484a29633)) (q (w 0x1e7a304c6090bb1 0x7941164b31952e 0x22245d3875e966b 0x2fda3afc189174e) (w 0x222625384a90892 0x20ba59ec5710b81 0x13ec2cf4b83875a 0x2b4e0688ad29737)))) (q (q (q (w 0x12a4255848d1319 0x244e4898774891b 0x17025e4c4b706f5 0x32243984bd38aee) (w 0x30be20d84a29813 0x12a42538b191675 0x12d42764b1988f6 0x16c1c04c3997c6)) (q (w 0x21924a7c52b129e 0x2c7c1408c1114d6 0x97c2df4c6383c6 0x16943cf4c6b84c6) (w 0x7cc5464c918fae 0x16341f0856e951b 0x97c14043e18b12 0x13d41724c9384b2))) (q (q (w 0x32564f68bf685cb 0x1c5264bc98d094d 0x66c4444c998332 0x326e14882e89113) (w 0x8ea64ec2910e19 0x81c0c146158c2a 0x2ca659482708307 0x28a42fb881f1475)) (q (w 0x17bc0904a3b82be 0x7ec00241218bae 0xbac17784088bdf 0x32861188004993f) (w 0x32960388ca3839a 0x18560d480b70c29 0x2e62653c22f0009 0x231453f4b998126)))))) (q (q (q (q (q (w 0x6dc16b48c581b6 0xb5e0468a0a836f 0x19da654caff0009 0x282c0024cab8a5a) (w 0x32be1d6861a995b 0xb22658c28b0bb1 0x2e3c1664cb3971e 0x10841d489f6996b)) (q (w 0x24c11943a9860e 0x32e627e84ee996f 0x32ee14780cf12b5 0x166c1f8834908ad) (w 0xf8c37843f18b3a 0x33c37543e39276 0x8c22cdc3fd1912 0x2c63e4cbd83aa))) (q (q (w 0x32fe127861498fb 0x1fc25b6c30516d9 0x16843e54cc19222 0x2b3c1624cc38f92) (w 0x331614886d2959f 0x14645aa4cc78dce 0x6b41404b5580be 0x19fc2d086a49993)) (q (w 0x33362d087ec9997 0x190a1fcc3f90185 0x304a238c47308e2 0x130c2c34c1383ba) (w 0x19c0aa44c7898e 0x2c6248c6c8b0f 0x334609a8750999f 0x5422c3c2e10b0d)))) (q (q (q (w 0x282240c481017e 0x2f40854cd380e2 0x2f416f815299ab 0x33264328cc899af) (w 0x1cf266cc24d0c29 0x6143654cdb8b42 0x12e40f381b299bb 0x23d445f80b499bf)) (q (w 0xa44211858c99c3 0x339618584da99c7 0x1e2264ecc9d0e41 0xa4462049439286) (w 0xb7c5d04ce7940a 0x48c0b34ce985c2 0xaae155811082cf 0x33ae5d085a518f5))) (q (q (w 0x321c3d585a50ff9 0x1f642d087d699db 0x1e742d287c899df 0x1fdc62687fe99e3) (w 0x1e9c62687ac99e7 0x1eb42d287fe99eb 0x1cec2d2872a99ef 0x1e142d2879499f3)) (q (w 0x33f62d1873c99f7 0x33fe0bf81870dd5 0x340637b84330f99 0x1eb266dccdb0e75) (w 0xa7404b4d038866 0x340e68186f2812f 0x126c24e83ad1a01 0x34164ac88ee9a03))))) (q (q (q (q (w 0x235c50b850108ad 0x944d24457990a 0x1e9c2d287f69a0f 0x301418083d69a13) (w 0x3402685c12d090a 0x454237815f106e 0x106241bc46d08ca 0x2043bf4d0d89ce)) (q (w 0x343e27284b88103 0x238a688c0f10365 0x304a689caa703ce 0xdf42344c138382) (w 0x345e26584e89a2b 0x6b268cc325082d 0x160a68dc00b0012 0x1702439c873188a))) (q (q (w 0x6bc2954c45930a 0x303660687d69a3b 0x2c1a5aec07716b9 0x24446464b0781d6) (w 0x5c2488c3d50262 0x8841c44d1f8116 0xfe613483f88713 0x31da642c5cb1909)) (q (w 0x132c1fb4c7781c6 0x2cf62e58b3c87ef 0x24f246bc5cb11ad 0x9ac2cd493d8a72) (w 0x33a616e8ce88b37 0x18fa43dc54110f5 0x173c34c463f8a76 0x32de2a18cb68d33)))) (q (q (q (w 0x2a42341c18b0d05 0x14ec6214a918a72 0x2a6611e8a989887 0x318a5ddc4bd1775) (w 0x121c4804c638a82 0x1a462618690890f 0x12321bac4c506e9 0x654424448d8b9e)) (q (w 0x212616e8d0a898b 0x2522480c4b70abd 0x15dc24349498a76 0x14a62988528890f) (w 0x2df258cc5cd1631 0x3ac0d74d0b80b2 0xfac17e88c29a43 0x31f21f5cbd707ae))) (q (q (w 0x117c4c248c38436 0x31c663887389a47 0x1b52692c3051291 0x34a63728d278b46) (w 0x1bca695c8450f95 0x34be3818d2d8b46 0x34c638085a50de5 0x1162699c0cd1401)) (q (w 0x1e7a52ac4ab14aa 0x5d45004d358652 0x11ec59d84a69a6f 0x34ee27487a69a73) (w 0x1c0269ecc9f0f61 0x12a269fc7d70852 0x14f44724d4188f6 0x3516072827e9a87))))))) (q (q (q (q (q (q (w 0x351e0f185411859 0x1e7e3cf84230f41 0x1492621c08d1885 0xc1457b4d498a7a) (w 0x7fe0ff822e95ef 0xf54551898914e1 0x31042118c8a9a97 0x33f43954c8b8eaa)) (q (w 0x2e842d18b9e99fb 0x35362d187a69743 0x353e3d085a30fc9 0x20046a8c5a30f59) (w 0x108c54b879e9aa7 0x1e7254bcd4f1aa6 0x1f8a6aac7a11836 0x35542d287c91836))) (q (q (w 0x1e7e3cf87ac9aab 0x34d467b85a51a7d 0x355e2d287e29a6b 0x29ac07a4d598f42) (w 0x35761b389789ab7 0x8a26afc0791625 0x81c6b0c2cd04fa 0x35960c386ec9ac7)) (q (w 0x5cc5e6816d025e 0x61c3794d6799fe 0xd9c1b185449ad3 0x3845e6816e9ad7) (w 0x3a44714d6d82e6 0x284e0418a129adf 0x11a26b8c12b15e1 0x12e402f8a150b72)))) (q (q (q (w 0x35ce51982c7059a 0x35d616482db199d 0xb326bbcd6d1acd 0x90c6bcc207026a) (w 0x35ce1218d729af7 0x8066ba8201199d 0x33ba666cccd0fe1 0x197a667cb7d06ce)) (q (w 0x11bc3094d7581c2 0x184e2368469078a 0x29226bec1950215 0x5aa6bfc3610a76) (w 0x35d6376865f1aea 0x106c21184151225 0x2dee5bd88e29b03 0x360e09180e10dd1))) (q (q (w 0x5ba6c2c12b0e0d 0x360e6c280551b06 0xd9c1b18d551a11 0x2aec6b189130c26) (w 0x5c443480c501c2 0x358e00284950112 0xec46c2c5e108e1 0x75426682008763)) (q (w 0x81c29e8c670a4a 0xa1407486c898cf 0xa2411480791a16 0xb2416786c505d2) (w 0x361e10382cd0486 0xf3c119853712c9 0x11a4233805906be 0x291c211846f199e))))) (q (q (q (q (w 0x361c31a888f093e 0x75416b8cc3075a 0x12ec6338ccd0402 0xb2416682db0486) (w 0x19341f04c67840e 0x19362c482e904aa 0x2a9c142854d0512 0x242c51381cd0982)) (q (w 0x1722260c4f51016 0x14f410585270b5e 0x3552293c36708d2 0x1254309836706c6) (w 0x333e2938cf88b5f 0x16342e882970bb1 0x207c404880b098e 0x13d433886751026))) (q (q (w 0xd9c1b18cf09013 0x126c1d6846f08d2 0x34c404480b893e 0x202c02385af01b2) (w 0x34c441e8c148b5f 0x26ec413483d9a5e 0xf542a78ced0fe2 0x73420b841909ae)) (q (w 0x3a42608285060a 0xa642d78913107a 0x13d441a858d0512 0x19c4409867d0c6e) (w 0x13064058675103e 0x333c26085271a11 0x149e29e89a28983 0x36041ea84bb19da)))) (q (q (q (w 0x10cc489883d01d2 0x358c63384c10846 0x150c1d044c1800a 0xf461e885628b5f) (w 0x202e2a1853d1aa9 0x20f624f83ad19e1 0x33e406c80d31012 0x12542a1853d1016)) (q (w 0x20da404c91315fe 0xf5404d80c501d2 0x150c29e8cf919da 0x4c402d805d15fe) (w 0x26e2608005026a 0x26c48984231011 0x4d402d80470262 0x342204dc0050982))) (q (q (w 0x16c09a809b18d2 0x1bb204dc0050982 0x6bc16644c19ade 0x3522404c8650ddb) (w 0x14f42e485610b52 0x1a9433f8865035e 0x6cc3a585a50b46 0x6e40de8c5a9017)) (q (w 0x202a260c4c11992 0x168438148099012 0x16ac2b148378e02 0x19dc0f88a1e9347) (w 0x1e720f8c3ad0616 0x16ac2334c5b8b46 0x26c404800498cf 0x6b434089d29aab)))))) (q (q (q (q (q (w 0x1a060d989e1078a 0x7c4632836119a1 0x1684352853d0412 0x4cc32f86810cfe) (w 0x6cc08a88870846 0x21942b0468189ea 0x7c460a875106b6 0x168c352867f0a7a)) (q (w 0x1a04211874b0b4a 0x19bc27a84c1110e 0x1404d8d550366 0x6140bf87068137) (w 0x60c0bf8d7483e3 0x35b407d81f105ba 0x119a1adc1731ace 0x61c37444c1890a))) (q (q (w 0x1a066b68123030a 0x202a6aac17f0cbd 0x35b46b2480b8c0e 0x5cc6bb880b0d02) (w 0xd6c0bf8cce8d03 0x5fc6c1435b9012 0xd6c6aa813902e6 0x1a0467f81f101f6)) (q (w 0x55a1adc0050136 0x224434468184b6 0x202e24287209013 0x2df42d083670ffd) (w 0x357a667cd731002 0x1b9c3c18d5f8a7a 0xd6c3b58ccf19ee 0x8a40ea8200999f)))) (q (q (q (w 0x1b9c3c18079040e 0x35746a94d638fea 0x333c3b58d6319ee 0x14f41174ccf86b6) (w 0x16c02a8a0a9abb 0x1e0e6ae87829ac7 0x333c1ad81350ed5 0x15402d87829acb)) (q (w 0x333c6b28cf70ed6 0x17c57d435b86b6 0x82443282cc8f07 0x333e03880a295f7) (w 0xa946b2c05f16f9 0xd9c5be45738ae6 0xa946b282c89acf 0x359619685c8854b))) (q (q (w 0x1fda12ec25d1489 0x33aa522c7f90b42 0x174a6b6c1bb0372 0x2dea6b7c05d00aa) (w 0x1d2a5bdc3fd0262 0x1b226bac6a50b4a 0x61434b4d77830e 0x360e0bf87369b03)) (q (w 0xc0a6c3c3b70945 0x24c59f4885910a 0x1aca6c4c1e1167f 0x5ec37b4d8b828a) (w 0x2a9c09988689b1b 0x21a607881e1011e 0x363e17b85310d8d 0x2d1a68fc1311a3d))))) (q (q (q (q (w 0xf426c8c543012a 0x23443743d18aee 0x2c4e0448b1290df 0x22a25bec13516f9) (w 0x119236fc3bb0dbe 0xfbc0864d9386be 0xbf41be8ae89b2b 0xa1c07082b09b2f)) (q (w 0x6e40d688651992 0x4d42344d99837a 0x28342344d9b86be 0x345c0bc4d9d86c6) (w 0x2b940d98b5682f3 0x364c4f34b57864a 0x2a365468c129a2f 0x2df2609c3571311))) (q (q (w 0xdf459d4d9386c6 0x30262cd8c089b3f 0xece1d984871151 0x2a8a41fc133107d) (w 0x22dc1cb898907aa 0x2f741664da1886a 0x369621486f69b47 0x30b26d3c1810d95)) (q (w 0x271a6d4c1ad0372 0x2d7c4014dab8c6e 0x104619e841096bf 0x26c21dbc3b71591) (w 0x133429149b1825e 0x9840614dad8992 0xe926d7c10d0222 0x1b226d8c5290432)))) (q (q (q (w 0x9420b4db39b4e 0x5dc3654db58052 0x36e60cc86d49b6f 0x1bea6ddc17f0fc5) (w 0x36ec39d4dbd82f6 0x37060bd86e89b7f 0x21926e1c1870e01 0x32c40b4dc581da)) (q (w 0x35dc36e4dc789b2 0x37262a084e89aef 0x2c526e0c1771b81 0x66c2554dcb8a7a) (w 0xc844214dcd877e 0x370e6e187e29b9f 0x7c438b81770e65 0x22d645a815e83e3))) (q (q (w 0x2a0a6e8c3ad0e5d 0x8ac0024a8381e2 0x9140d88c269ba7 0x1bac0c08706984f) (w 0x7ec4ac4dd59b82 0x29ac3294dd78482 0x376e07386529bb3 0x375e1648dd7058d)) (q (w 0x150450cc1e51431 0x377e19588629bbb 0x32e62a081d91971 0x150419581e509e1) (w 0x21940d782c49bc3 0x15043b341838306 0x378e10381ae8ecf 0x379617482cf1759))))))))) (q (q (q (q (q (q (q (q (w 0x12aa353c2910d4d 0x1c026f3c3bf0326 0x1cfa3fbc7f7105e 0x1ca26f4c7e702fe) (w 0x1fda6f5c78d02fe 0x36f439947f7875a 0x311c6824dbd99fe 0x2ebe16d8bae9a0b)) (q (w 0x21626f6c4bd0009 0x20526f7ca5900b6 0x36dc36648158532 0x9cc0388ad69be3) (w 0x2b5e2fe862102c6 0x1ca26f9cbdf035d 0x1022604cc891812 0xc2c20448bb9176))) (q (q (w 0x37de0ca86e49beb 0x1b926fcca130009 0x10c43214dfb8332 0x1504002442d885a) (w 0x37f6448849e8863 0xa246ffcc630009 0x26cc2764e0185d2 0xc0a1e5c4fd0796)) (q (w 0x67c05049b386fa 0x38162bf8bc09c07 0x358610381351ac1 0x1b92703c8fd1739) (w 0x15041154e0980fe 0x1c07a4e0b83c6 0x3f4056815e9c1b 0x2ef433f40ad818e)))) (q (q (q (w 0x19fa0b3c167018f 0x1b92707c07d00ee 0x1c0c0c2871f02ce 0x59e0bf873d030e) (w 0x59c06f86830cfd 0x1cf4381871f0dca 0x59e0bf8187030a 0x28a708c0df0cfd)) (q (w 0x2d7437240a3829e 0x31e37280c702e6 0x5dc0a7c47d0e3d 0x59c3f280c70e7a) (w 0x1f942e68888818f 0x1b943f880c702ce 0x384e535867e818f 0x171c341800510ce))) (q (q (w 0x1cf437281810e3e 0x1f94063870302f6 0x379c4a0468382ce 0x6040a74de7894e) (w 0x59c3f280c70e06 0xfa409384c0829f 0x379c0a784a917ee 0x1cf4372871f0d06)) (q (w 0x31c381817b0302 0x1fc40b981670fca 0xb3c40a89de818f 0x1acc38188010fb2) (w 0xfcc2248447086a 0x277c20c87d8829f 0x1fe20b3c0c5018e 0x1f640188ab303ca))))) (q (q (q (q (w 0x59c38188270066 0x31418285fd11ea 0x28a450f867d0ce2 0xeb40388005093e) (w 0x1b940a787e511ee 0x19fc39e83610f96 0xd4408a812719da 0x1fc44ab84c1180a)) (q (w 0xbf417c841b018e 0x30f433b414f87d2 0x111e0c5806c82cf 0x170c2e285cb0a8d) (w 0x62c707816c8a8f 0x160a092c6e5024a 0xa342e286838b96 0x1c0a40ac1c50a66))) (q (q (w 0xa64148817117d2 0xeb4400883100e2 0x1f942e5856711ee 0x31c3a185c30b8a) (w 0x55c22381529bcf 0x1f942748166888f 0x14441eb8989086e 0x31c6f3852d0a2a)) (q (w 0xd2419f83510836 0x147a6f3c7f10606 0xeb46fe451f8fe2 0x1f9440086c51c2b) (w 0x209c4c484370e06 0xf5c70bc41b0fe2 0x13043e58de7059e 0x2de4093836106ba)))) (q (q (q (w 0x53c063812519da 0x1e5c56c8b92824b 0x17f445f87f9120a 0x287c33e86710616) (w 0xd241d68005093e 0xd743e58303067e 0x31c3f88ced06c2 0x151a482c3510836)) (q (w 0x379e16382c90a32 0x241470cc3d71809 0x1f64092873d029e 0x17f40b149058fca) (w 0x18bc4aa89909c37 0xa642fb85f3103e 0x17346fd84a89c3b 0x53c3f8884d120a))) (q (q (w 0x10f42e68d9e920b 0x1e026cfc7f11312 0x59a6fdc39f0a86 0x1454002867f1bc2) (w 0x1c46fd87cb06d2 0x213420d80c702c6 0xcfc2968d9f0fca 0x59e3f8837d0606)) (q (w 0x17cc40f862f1601 0x18bc5814b018bee 0x21cc13182829607 0xba416785c10d5a) (w 0x37ee19f8419018e 0x126c1b883e508e9 0x207c447858b093e 0x1e5c6fd86310c6a)))))) (q (q (q (q (q (w 0x2c040b380c50196 0x31c3dd87ef0532 0x49439e841b0272 0xccc4008d9f0fca) (w 0x209c381814f0606 0x24143f88b3b06fa 0xb741ae8cec824b 0x49421b837d0b86)) (q (w 0x1f2a092c9050fe2 0x33b41ae83611c2e 0x5e20b3c2cf05ba 0x159c3fc85c50a2a) (w 0x1f2c1d68831105e 0x200420d8ced06c2 0xb1c5e2854682f3 0x5e40968a0f1bce))) (q (q (w 0x209c19f87030532 0x1f940a787f10606 0x172c40085c71b3e 0x31c482812502ce) (w 0xfd46fb815882f3 0xdfc22d85c50b06 0x59c0bc82f706fa 0x31c6cf81250b96)) (q (w 0x1062092c905029e 0x49462a41678c3a 0xfd6170881482f3 0x159c3fc8ddf0b81) (w 0xeb41678831105e 0x270414c87cb1c2e 0xd2438187e51002 0x209c4c48437068a)))) (q (q (q (w 0x151e20d87f10606 0x2bbc2c181c10a0d 0x187629882f70b8a 0x7d41cb810b1045) (w 0x2e7c1c58cb903e6 0xb7c0a28149029a 0x12ec0f284ef0c3a 0x151c17b85311422)) (q (w 0x19fc1fa87810a7a 0x2ba4234840d0816 0x4940bc8ced08ca 0x49606387f1029e) (w 0x55c165825b0a3d 0x31541f4805300be 0x4a416e8d9b180a 0x4960928bfb19da))) (q (q (w 0x14c42e38db10b85 0x11a41e783031422 0x4a63f888cd08ca 0xeb43f285cd0945) (w 0xeb447c414f8746 0x15bc30b823a82f3 0xd1419f89c08a3f 0x185e1d6849e8a8f)) (q (w 0xf1430ec8bf0809 0xf1431348158d5e 0x23e616183ea9047 0x13c2482cc330509) (w 0x159c41144f18a82 0xa841414823880a 0x32e6230839a9867 0x2aa0b2c8bb02c9))))) (q (q (q (q (w 0x23f453f4d9f843a 0x119c1a88115071e 0x245a348fd88ca 0x234614400b8016) (w 0x8461088215000e 0x1825cdcb9b0975 0xd8c5068783011a 0x236604815e80c3)) (q (w 0x27c23c1c53b0971 0x5141714c2988f6 0x64c5fb84a89b63 0x37266e480049bcf) (w 0x37de2478199094d 0x126fdc87b0009 0x164c1a74e178d26 0x2a1e54383908b27))) (q (q (w 0x25f623485fd12f9 0x31e270fc12f0401 0x271c38b4e21919a 0x16843f14e238f42) (w 0x172c04b4e258fca 0x389e237849c812f 0xb6c22f8dd70ee5 0x15d40f98c7f13ca)) (q (w 0x235c47d85710abe 0x172c25c8cc319e2 0x30543b945758f8a 0x16722bac5cb0aea) (w 0x38a62e5857f04ae 0x15d43b985cb183d 0x371e0bd8dc68aeb 0x13a2715c1d50009)))) (q (q (q (w 0x101219eca93067a 0x6a274c429019a 0x5ec4ef4e2d8c92 0x38c616d85b49c5f) (w 0x11b2719c6371c01 0x26c44434e3586c2 0x1be43e78731177a 0x244c0c0818502ee)) (q (w 0x244c5308774910f 0x1cc24d8c8870e2a 0x12428c9b110a2 0x1a405549b194d6) (w 0x1cc43af800494c3 0x1f3c0c3817f0df2 0x1b6c443871510a2 0xe4072888c8ebf))) (q (q (w 0x221e47687be90a3 0x127a446cbf70151 0x207c338858d0a92 0x307a71bc5f70be6) (w 0x1271cc7750396 0x32941394e3b983e 0x38f656688d6994b 0x1be2452c1331149)) (q (w 0x1e2c464828f1c7a 0x291c3e74e3f8fa6 0x39063af846f08f6 0x22846e6c44f1b99) (w 0x9342ed4e439112 0x162435c863705d2 0x23bc3ed84f50d7a 0x1d4c3e882350166))))))) (q (q (q (q (q (q (w 0x2f02722c7d90ebe 0x1f6c48e84f5132a 0xba416786af0396 0x24763af82890c5e) (w 0x172472085430f7d 0xba4167891d167a 0x187c455888f0c5e 0xa2471c87d50ebe)) (q (w 0x24760e58775182a 0x24741378e4504e5 0x1e2c1448c150972 0x38e43ea82b30396) (w 0x247648987750fb2 0x30543ea84b91c89 0xacc0e5826f04e6 0x82429e8de4932b))) (q (q (w 0x159c17287da9c8b 0x1efc72085c1167a 0xba416785c90a86 0x223c31786af1c8f) (w 0x1d7c4ca861f1156 0x26563ea87d90396 0x106c22886170f9d 0x32ac3e74e498ebe)) (q (w 0x106c22884f3153a 0x38fc46b8c850906 0x1be42e485430f7e 0x24744ca88c9051e) (w 0x1e2c3af87d91c72 0x247648987750396 0x23a6298835d11d1 0x26566a48b9b1445)))) (q (q (q (w 0x16762ce8e291689 0x26525a2c2091ab9 0x8244748acd0b3a 0x1dd43e981cb19de) (w 0x1be446482890a9a 0x1676489878b051e 0x24a463e81d9139d 0x2c340438231045e)) (q (w 0x150c23786db0746 0x1f3c3df849b093e 0x106c2288acd1c92 0x244c3ba87d30ebe) (w 0x16762ce891c932b 0x128c2e0857d1151 0x18bc7228cee9737 0x24742a6859d0ebe))) (q (q (w 0x188a655c9130eea 0x9bc104853d046a 0x1e2c65588ab19de 0x24742a689130eea) (w 0x79465b459d8b3a 0x24760e28e048c47 0x32ae3e981cb1c85 0x3dc0108bc71119)) (q (w 0x219c0c982310452 0x7343ba87d30106 0x2ca444f488d8b3a 0x1e2c44687311812) (w 0x223665586f91226 0xa3c46b89950df1 0x1be63c582891192 0x391a172c56705c9))))) (q (q (q (q (w 0x33bc71c87d50df2 0x1d7c31786710d5e 0x1be628487750396 0x72c4468c990951) (w 0x1be428488ab0be6 0x1d7c36d82e9059e 0x152c51583a30f9e 0x1efc72085c30a5a)) (q (w 0xb3c0e5877511da 0x1ad42f2875f05d2 0x39042e085670b12 0xba416788ed0f7e) (w 0x1f5427a81cb0ebe 0x1f3a2a5c7751c72 0x2b2c2968a811456 0x221c0e58e410b7a))) (q (q (w 0x16242c685670836 0x18c4319881f0bca 0x1f5427a81cb0a96 0x152e3ba85091c72) (w 0x19d431b881f0c99 0x1f4427a854b0cfa 0x1f542d0875f0ea6 0xafc68a454b9c72)) (q (w 0x2cf454e8acb0c9b 0x6fc6eb46b58ae2 0x18dc17482cf1782 0x1ad4720845f0cfa) (w 0x17242af85430f7e 0x152c3ed857111de 0x12e43e981cb0ebe 0x244c3ba8cef1c72)))) (q (q (q (w 0x120c35a454b8a12 0xa244648e3f11de 0x33bc71c84b90a96 0x152e48981cb0a12) (w 0x7342a58d430fad 0x152e48987750b3a 0x167616c89fd0b7d 0x58a37ccc6b12d9)) (q (w 0x4b41804753994a 0xcc018477585ba 0x58c06b8c528f17 0x117c2b247d182c2) (w 0xb6c5d447d3858e 0x129a3ebcbff05b2 0x108432148879142 0x260459d488d883a))) (q (q (w 0x25443c948c98b9a 0x15445a949958f32 0x27f6330840107ba 0x1e52594c3d5048d) (w 0x21925e3c7970b42 0x2ffe349889b0056 0xdda64cc5a30f09 0x338420082f30792)) (q (w 0x19c42d288f5117e 0x2daa1bbc30b093e 0xf261ce839f067e 0x119a5b5c43b1b41) (w 0xd6a600c4651802 0x2c7e58f828503c2 0x9f443280550451 0x1541664ca581ca)))))) (q (q (q (q (q (w 0xba2655c2071772 0x1a1434a4817902e 0xa443d64cb7840e 0x34560bb872099c3) (w 0x57a6aec5b908cd 0x4541e283051176 0x368623484650b5e 0x1e024a7c361129d)) (q (w 0x38646764dd7982a 0x1fc424983031376 0x27d64fa84049c0b 0x33b4578836113d9) (w 0x17341f685c105ba 0x1e045fa86e493db 0xa3428c82df1742 0x1dd62de85c10eea))) (q (q (w 0x1c4486c90d0ff1 0x23dc70cc3050616 0x20042118781118e 0x1f2c1d687750b96) (w 0xfb41e280c706c2 0x2f14507477586a2 0x1dd467682dd0b8a 0xfb417e8af10cfe)) (q (w 0x124c09289ed0fca 0xfbc0ab47758fe2 0xd9c0298ced05ba 0x1f647028af10eea) (w 0x119a029c7f10926 0x1e023bac7f10926 0x14c3ba4af19c32 0x1dd62428c5480a7)))) (q (q (q (w 0x2a5c55380c513a5 0x31c4cc81e70fb2 0x2a5c06d89d29333 0x8cc3c04e058fb2) (w 0x38146da832b15ca 0x14ac25d89990f2e 0x17043598c790b8e 0x19fc2348115018e)) (q (w 0x38666768465078a 0x1b3c25d8c650f01 0x33b41d285a91c53 0x38fe70287969c73) (w 0x38e470c85b11c51 0x1cf40928ced074a 0x38fa70cc48516f2 0x2bbc06385cd1332))) (q (q (w 0x49467686cf19da 0x83a4ccc115090a 0x3864676828d182a 0x3145d54e29890a) (w 0x2a5c70289d30f2e 0x171c2e685cb1492 0x1f644cc84bb1c52 0x2de439e80c719da)) (q (w 0xf1433f8469022a 0x8c24ccc48508ca 0x38161908db515ca 0x43a34fc69f0b5d) (w 0x38140944e298076 0x14f433f81250976 0x26641e783f5041e 0x33b470c848508ca))))) (q (q (q (q (w 0xfd4107853d1bb2 0x19fc70c8999079e 0x12140928ced08ca 0x4942318a5e9333) (w 0x375c6764dd9890a 0x20bc48687809baf 0x172c1f187e51002 0x1c0c0a78dd70b9a)) (q (w 0xc846da8a831086 0x1fc46ec84c1140e 0xd742428125018e 0x33b44cc83610f96) (w 0xbe41eb48438cfe 0x14e260884300a6 0x287a486c19517f9 0x1f9454b8a8715e2))) (q (q (w 0x375c2e685cb029e 0xd442428125018e 0x1f6467683610f96 0x454093873d0cfe) (w 0x14e4cc884300a6 0x5ec092ce1d1c5d 0x340c14c88309087 0x146465449999a5e)) (q (w 0xc1443187a6940f 0x287c27984f5000a 0x12ec2838dde95e3 0x160c1078a110382) (w 0x2ba41d285c70b96 0xd742e185c5112a 0xfd418185311376 0x1d025fec7a5090a)))) (q (q (q (w 0x33f454b817f15e2 0x49c1a883ad14be 0x119c4ab879d112a 0x159c1f68aaf07e6) (w 0x1d0c2e28d531a9e 0x12146768a230b86 0x8b2578c2fd0f4a 0x14116c07f03ae)) (q (w 0x225428c85111a52 0x160423389571742 0x14cc3d2848507da 0x12ec524458199da) (w 0x1e1455381e103ce 0x2a5c4e980c501b6 0x11941e283cf1662 0x49c67e817f140e))) (q (q (w 0x353c6768115112a 0x1b404f8ca69493 0xfbc28c815702a6 0x171c52484c108d2) (w 0x16042e08c790d66 0x2ff417e8af10a66 0x14c2d1848519da 0xc2c42387a6813f)) (q (w 0x1e741d688c7060a 0x272c5988a971a9e 0xd441b085150a22 0xf141f483cf13da) (w 0x1e9424284c108d2 0xd4055458199da 0xbf424a83c11a52 0x354c4218d2e9493)))))))) (q (q (q (q (q (q (q (w 0x26244c689f91662 0x118c1fd8a491a9e 0x1e942428ced06c2 0x33f444a811505fa) (w 0x4321fdc581024e 0x274c69780c50072 0x2a5c6a7817f15da 0x129c4e58b311087)) (q (w 0x11941e283e9079e 0x5140a68cfd07f6 0x45444a81270292 0x12142d885b70b02) (w 0x173442143fb99d2 0xf3c1f68b310b7a 0x23da2c0c3c507d2 0x34a401a83c1199e))) (q (q (w 0x33b4422879d05fa 0x2a5a1e0c17f092a 0x12541e0841b14be 0xf063d2895706a2) (w 0xf046a785cd1a71 0x5140a68cfd0b02 0x45444a81270292 0x12141fd8a2319d2)) (q (w 0x374a1e0c2fd0f4a 0x1e9c0ef88470a42 0xeb446383050616 0x1d2c6a7879d0b8e) (w 0xd845988a970b7a 0xf3c1f689ed06a2 0x130423483c507d2 0xbf41fd8a230782)))) (q (q (q (w 0x33a43d2848519da 0xf0602985a3013e 0x7d40f980e70215 0x371c1958be31a5e) (w 0x75c50887850976 0x924107853d17be 0x51457483a519fa 0x45444a81270292)) (q (w 0xc0c29889bb06ba 0xb7c1708ce90782 0x1214676809f059e 0x27e02985a30f4a) (w 0x106410784630749 0x371c3c280f117be 0x33b46e783211a5e 0xf0608a82f70f4a))) (q (q (w 0x33b21fdc5cd1355 0x334c6944581972a 0x5fc2e58a9711ee 0xd843ce85811a9e) (w 0x33b41e08ae906a2 0xfec67e803d05f2 0x49c0a2814d0492 0x27c17c83f5112a)) (q (w 0xb7c167848519da 0xf602985a319d2 0xbe4153887d07ad 0x2244419414d8a02) (w 0x354c6978d030d8a 0x1d2c6e783d68493 0xb7e17c82f70f4a 0xeb46b48dfd0d89))))) (q (q (q (q (w 0x172c6a78d531a06 0xb7c69785810b9a 0x130423483610f3a 0x121467682cf007a) (w 0xf604f80530b46 0x26621e0c127088d 0x1b43ce8195075a 0x11a40ab815306c2)) (q (w 0x33f40bf8d5319da 0xeb43ce406d8782 0xa6434f883102af 0xc846978d03041e) (w 0x118c1eb82df074a 0x22546a982f919da 0x111e4cc8d52841f 0x42c54b80c51451))) (q (q (w 0xdc22381951b9e 0x21143ce83ad1a52 0x1b408a8895041e 0x9a41e08cfd02fe) (w 0x353c2b3858304c6 0x170c3a185c50b96 0x14c2d187a5007a 0x27c17c83f505ee)) (q (w 0x35f201ec48519da 0x6565148d29018a 0x2a5c107c0e7021d 0xec0ca45818836) (w 0xd8429d8a62832b 0xe8c1d6879d0d3f 0x225401d8581032a 0x12540bf806d022a)))) (q (q (q (w 0xbdc1e08cfd19da 0x16060cb89aa832b 0xfd42c081951a9d 0x14c2d18ced090a) (w 0xf42db85a90ace 0xbe42c1826904c6 0x14ec4074195813e 0x1e74038884386c2)) (q (w 0x111c71b83ad02c2 0x33b403681150532 0x34bc0be8d031aa6 0x168c17b83c119fa) (w 0x160c134856700a6 0xbe41fa803d0b6e 0x654242809f19da 0x26ac0cc8d2880db))) (q (q (w 0x27c03681959a9e 0x1b601e85a9090a 0x9a62428db91355 0x6dc2f1823904e1) (w 0x168c0af8dc70bee 0x8b43a542398196 0x8e408a84690a32 0xa240d180050a7a)) (q (w 0x1e8c24281390b3e 0x1e140be815b0e92 0x34bc28085a3061e 0x15fc5d082691a9e) (w 0x1b424282f907ea 0x33b401e809f0b52 0x34ea0d1c0530b46 0x2af428a85110616)))))) (q (q (q (q (q (w 0x110419f8b3115d2 0x14041d681a3108f 0x15fc5d082691a9e 0x1b424282f907ea) (w 0x27c676803d0b52 0x68e69780530b46 0x203c44a84371b69 0xd8429d846915d2)) (q (w 0x54a4ccc2f905ee 0xa2411c81150182 0x1e8c24281390b3e 0xc3c3c2817d0e92) (w 0x12141fa8ba10b46 0x68c4238d2f19da 0x26643ce83ad0a02 0x2e841348d4f0f4a))) (q (q (w 0x121417c83f50afe 0x27c2d485b700da 0x14c2d18ced007a 0x3041e041539a5e) (w 0xfd417b815319fa 0x1214676809f05f2 0x1b42bf803d0b6e 0xc2c0bf88fc82a7)) (q (w 0x1e9c3c28b3119fa 0x206c1878c03024e 0x53456682a708ce 0x26643ce83ad02a6) (w 0x2e8428082691a9e 0x1e942d4806d0afe 0x27c17c83f505ee 0x168c676803d090a)))) (q (q (q (w 0xb7c260406d80a6 0x373c5038ae8829b 0x17042e3814d112a 0x27c17c82f70f4a) (w 0x168c676803d090a 0x373a0a6c06d00a6 0xa2c348415385ee 0x2acc51582e90522)) (q (w 0x1e742f286570c5e 0xd441b085f90be6 0x54c5988ae914fe 0x5240a288510f0a) (w 0x1e946768115112a 0xb3c19982f90e92 0x16046a7817f19d2 0x32043a5417d890a))) (q (q (w 0x11a428c8511000a 0x53467485b102fa 0xf4296809f090a 0x53602985a319da) (w 0x9242b4837108e9 0x1e6c3d18d030aaa 0xba4318881f0b46 0x34bc0bd8d530532)) (q (w 0x4e44e4819502fb 0x8b40dc41958666 0x14642888d29000a 0x33a42d8819515d2) (w 0x27c17c8485059e 0x14c2d18ced007a 0x6da0cac14d00da 0x1e8c1d684470ad6))))) (q (q (q (q (w 0x68e2d18d530e92 0x2254531802510d9 0xd84408846915d2 0x5fc0be81a30f3a) (w 0x31e435985c71a9e 0x4e40a681950b82 0x27c19982f9090a 0x1b402985a319da)) (q (w 0x1b60c689aa80a7 0x1411780831a51 0x33f45bc85190a22 0xf6676803d00a6) (w 0x390a029c1330ef5 0x5ec1cc409f8b9a 0x113c1cb4139851e 0x155c289414d8892))) (q (q (w 0x51c051417d8aa6 0x32c14782728147 0x108c2a9858a828f 0x14cc2e24195957e) (w 0x238c51f8c4905b6 0x68e0e580e916ea 0x373c20b831f0135 0x161424188cd104e)) (q (w 0x2eb4676409b81d2 0x258c2e285331186 0xa7c14d88730016 0x26c00280e9163e) (w 0x6de0e585850b8e 0x33342928b8f1741 0x13240e181c7099a 0x238a116c5c70392)))) (q (q (q (w 0x3a41d381a31256 0x2ebc00441a38396 0x2c7c285829f06b6 0x21cc0d184b5000a) (w 0x161404d80e90b8e 0x8f414141a38396 0x8b40db81a30536 0x2720d1c1cb01d2)) (q (w 0x12ea11ccc61163e 0x171410c85251a26 0x171c4398ba10a66 0xa6c67681cb01d2) (w 0x33b41d38239053e 0x8b404d81b70346 0x26e2c281cb01d2 0x17120d1cdb50379))) (q (q (w 0x6e20dbc4830a62 0xf45ea422d9b6a 0x6dc1d281b30582 0x14c44dd835d1422) (w 0x6ec5d441b78b8e 0x209c6da822d013a 0xe9c2e38873036e 0x102c0138c38813b)) (q (w 0x141c23284bb0366 0x110c241835d1422 0x2740e081a3104e 0x19f204ec5c7074e) (w 0x127c241835112fa 0xeb420d882711ee 0x68c02a8be4836f 0x2c4437641a385b2))))))) (q (q (q (w 0x17f40b08005022a 0xe4c0d1865b1652 0x6dc20b8db5060a 0x330c66d83ad1126) (w 0x276038809d19da 0x141188b110e11 0xbc65041a38b8e 0x68c09a8ccb036f)) (q (w 0x68e67685c7082e 0x13d42c68291178d 0x207c5a38de1148a 0x120c6cd8675000a) (w 0x68c20d8827093e 0x12d46768cc3075a 0x68e2c2809d0b8e 0x22fc31086af0329))) (q (q (w 0x11bc41641958cd6 0x2e4c1e2855108ce 0x38dc53f8115032a 0x171c3a941958846) (w 0x133c26685c4845b 0x36c45d89ac8473 0x9a629e8be68493 0x389216fc5c70461)) (q (w 0x20dc661830b0d7e 0x336c08a8a4519de 0x17242a1854107d6 0x1a4c07880e50486) (w 0x318413e80eb000a 0x14307827910ca 0x199c86504f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,174),(4,1026919682631073927),(5,71939498793112199188775054),(6,9664807046),(9,8296332496021207130562548075782162),(12,161635054706711),(13,846849518089030855946956030024),(30,133053390495882),(34,62871522074282909435568268),(38,141302277398624),(40,3579064710502537543712),(41,842269348324434065),(48,8781587041619438305419),(49,133605830910133),(54,9445746396615218028701),(61,113809185431582),(64,77681896593925265436057735),(66,136905507045564),(70,708166386717913395039578611738),(75,136903694672053),(76,927837191354318991),(77,42706358217801116492961684151669014560),(78,23478135671463464459492691882744853443272866799648),(79,125359426314385),(81,66800826086393288456257672),(86,708186330525489717430808944659),(90,465561775529117575319551556915063255744546),(99,16241279009),(100,932332544577454225),(144,163425615864559321056148537350),(146,633891795498697401952519798809),(148,73148683074331435402330226),(156,247725469376651278),(160,25942769225122153660684405521167855158816384720922),(161,1013428126947156118),(163,1396146123605008409),(166,74962330098709956113670297),(167,8929215042348351365199),(169,1026938926030594183),(171,927843784329928762),(178,26297162157915291007500302),(179,7933045816479983018122),(188,3579064710502268796942),(190,4464630027627306311705),(193,846779546028187782),(202,299616249703436141371611938847),(209,23478068758338833126153236444762048060370289696800),(214,11208310918),(215,11476746374),(216,102266998014131),(217,15234842758),(219,130855239532679),(220,11342528646),(221,11610964102),(222,12147835014),(229,17248731222),(232,1157554310743449739),(233,161635054706694),(244,1058472916629209118),(245,69520872336584250657857686),(247,1071984816164249742),(248,123155906789409),(255,1071985915675910286),(256,8412557571358463312011),(257,1071985919098577069),(258,129206576603278),(263,65289927187888124550250631),(264,589330189346754624697291604139),(265,1053937981860438154),(266,1053944578930204810),(267,1053944579064422538),(278,767609272034916902128008290326),(284,15369732284),(285,11289920815357093109778),(290,102266796671155),(291,133053122248883),(292,26297162157928485549760526),(296,1157542764192931894),(297,1058460275534569670),(299,102816753819818),(302,140752253788339),(307,9445849991503624765652),(308,1058470170803527855),(326,1153050711988478109),(338,8929188005362323898502),(341,5030572426815351926442546225660040),(342,136351858475160),(343,770203506942501000),(363,113811198918795),(367,141298989580430),(370,1693488158186725437),(378,14499591248083033849922),(384,140751784083610),(388,1071959527396614283),(390,8412683683694915084441),(391,9445854489604351516841),(392,1117015867454570701),(393,71939609680763667063554191),(394,12027736546106405347334),(395,12027736550504451858438),(396,1094493471136932041),(404,9150422813659485626426),(406,1157554312287051915),(407,8486470663288824971398),(409,8264983618769525072010),(414,71939646596776410226499790),(417,3579082729847909711904),(426,1486246156249423882),(428,103916332564659),(429,1117019163707097185),(439,8412724220490346520672),(441,141299459285046),(442,4021867640762111950914),(443,1271282688770091462077457424766480533688680471),(445,1121529913650462902),(448,8781677113613797769358),(452,130302598029450),(459,74962330098709956113629384),(466,1090000867967975594),(467,141303015923851),(468,3579060206902842753046),(469,1071970522513064071),(472,247617327739660935304478736413),(473,8966171587495073554639),(474,1026937277300465809),(475,616564870137295561194504577228),(476,1949921),(483,125359158403281),(484,71939498977782876071387278),(485,42540346757105227553645608033890648198),(486,1522279351851835410),(488,133605092925618),(495,9187505493132019638479),(496,113652751966364216383176756),(497,136351656902713),(501,8929278091649797537930),(504,633900564749405747211666915480),(507,133606300901530),(508,16442949781),(509,123709823721632),(520,972895731106586825),(534,123314123386405014953541657),(536,1958119),(539,1121521666105204940),(549,824246703410585742),(554,720663361889624199),(555,5192913426124974226741411798392984),(565,1121520016703463627),(568,123314123386407213708361757),(570,30226576963107594317611036),(576,7859033637662647066764),(579,1094503367412719820),(582,9187505493131415257245),(585,125359158263965),(587,87971601793159),(592,175934276075552),(599,74962182506741865060286606),(600,8781492450084345192587),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,16040878255),(608,14094147738),(610,9445759910159926370449),(611,206716307021912),(620,1441184869798633497),(623,11437373169657520111647),(628,12618117929806504124441),(632,1040455772025512102),(636,1621361843598311496),(641,136355080093896),(642,77380440032864450968412310),(643,136355079848104),(645,9482743473603058524335),(649,4464634531228745654297),(651,3579082724901047025696),(654,1076485117055426698),(655,35365286459710967164330002),(659,129207784300683),(660,77379923442977139955433627),(663,1121529913180627159),(667,130307833036972),(675,129207180583113),(677,14362787926),(682,544988887400284185),(695,1675403390463148084),(697,73147908139928157712236678),(698,136903694860366),(701,9150404799260976144438),(705,1117027414004367540),(707,8117346603139205382289),(713,616568194240501072015941640328),(717,711652309847171095),(718,1153051259529765034),(723,224308023345210),(727,932356186829086862),(730,1153042464644759725),(744,14351864145614343323654),(745,71939572733228475556675718),(746,14499438098204019736582),(747,14647012050793696149510),(748,213311967100962),(749,34458075469069042502090770),(750,14942159955973048975366),(751,15089733908562725388294),(752,224856839192610),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(757,3449113),(758,3547417),(759,12550774955),(760,3416349),(761,3383583),(765,1117015865104793657),(766,3547423),(767,216060746170402),(768,217710953578554),(769,219909976834106),(770,222108060123170),(771,788217906391629963),(772,162184676409378),(776,3186995),(777,61056435924611024069853206),(778,282270278373146871828672757766),(779,1585320401054588960),(780,2892087),(781,29319845686869884500394006),(782,1860035030454779926),(784,3547447),(785,1040445325121503367),(786,140754200338648),(787,1099011913835569335),(788,13872496542762075086873),(789,9150548930945954291766),(790,9262121027),(795,3547457),(796,3187015),(797,12322888959833724805134),(798,3219829),(799,1058459725644046478),(800,14942313105852063088706),(801,15052993570294320398402),(802,3285347),(803,3318087),(805,3187019),(806,8744747595568975929523),(808,3318099),(809,1040450275608019079),(811,3481935),(812,3514703),(814,3187027),(815,86870680715294),(817,111611974123661),(818,3449175),(820,3514711),(822,968389381894381703),(823,126453099315302),(825,74962366992199753001402566),(827,3984965147614729855008),(828,8781690624412680052871),(829,1040450275608510671),(831,133050169081970),(832,66497856869826268782346380),(833,1157559810650702004),(834,11208417418),(835,8781704146204866232455),(836,3481959),(841,1058448728514674830),(842,1094477526137757862),(843,85771169087516),(844,1121530462734844057),(845,1071971074416623631),(846,8375664078813198925959),(847,129206576603271),(848,6383294111765278867592),(849,1040445877024596103),(850,128652122570858),(851,127248408177052279909048358),(854,136355885244595),(856,2454456314850465775970684909076505),(857,16376406204),(858,77380440028388341614862515),(861,1058442130840871051),(862,64325322956818),(863,3579060201952221806617),(864,136351858401432),(865,1071952929924169863),(866,1441218407722090521),(867,1099008066753142984),(871,17181794535),(879,123709286916303),(892,9445849991503624503481),(914,77380403130396592420847788),(915,136355079921832),(928,36574286156395326617550880),(929,129757473374396),(931,100064820248630),(933,102263843504186),(934,102266997989527),(936,113258959781966),(938,963869287847886934),(940,123154564431968),(943,14362001441),(945,1117015863091470423),(947,1121523315976298665),(949,136348703965304),(951,819742553087795254),(954,13557522589),(956,9445854489604351402137),(957,788217906391629969),(959,77681896593925265436033159),(961,131407076417743),(965,59847953079089831810809991),(975,9150593984536695742522),(1000,8296213649545309759541139105619982),(1001,8966135554847280685234),(1003,633897239908271904653909024936),(1012,1035926881885814886),(1019,4746653345616207888986748865675296),(1025,133605160050886),(1026,4317051578586774274082),(1027,1504255607157899334),(1028,7932924206644854997131),(1029,136354273886236),(1030,63169953139549035506647062),(1031,1071970524325290126),(1032,1157538917245329550),(1033,3383655),(1034,1697973063901700118),(1035,2213861508018545573910),(1036,1117019166458323040),(1038,130853293572238),(1039,3449209),(1040,3088705),(1041,846824436014648203379881992214),(1042,1094503917638443206),(1043,1026940026482163865),(1044,3088671),(1045,13892706439),(1046,36574286124867380446691360),(1047,36573806509514864780902425),(1048,36574286124865180886564896),(1049,1585320401054597151),(1050,1693419988130259032),(1051,133056611680280),(1052,1067478470241165512),(1053,36573991003987097997140038),(1054,106394106130157647774285856),(1055,103366643679391),(1056,77379665184062552889598097),(1057,129206509445262),(1058,129207381934287),(1060,1153054559876636829),(1061,133605428486346),(1062,1026940026280878283),(1063,71939498959765728715653262),(1064,6752269527285920596103),(1065,3984965138268276998214),(1066,2028436574840568770642637335158790),(1067,140752589619408),(1068,1094478076094898346),(1069,8781713157803979694219),(1070,8523364145385708797982),(1071,9482666894264565645481),(1072,123155906691105),(1073,9482671416007141482631),(1074,12013617286),(1075,1013406134097330321),(1076,8929192506212366934151),(1077,1396182408629731366),(1079,13892706443),(1080,927841585306673206),(1081,9150688575523980214422),(1082,140753864335531),(1083,914316493377355804),(1084,9445759910164154286234),(1085,1044962122311065775),(1086,9445854489604284416153),(1087,136905506832562),(1088,6715331001493094449206),(1089,968361891486449817),(1090,589328375293915394503429177479),(1091,9445759910163886178464),(1092,9445759910164154228881),(1093,71939757259213806973010062),(1094,123314123386405015691821122),(1095,3514721),(1096,2892097),(1098,86322065752122),(1099,6862904954082770862138),(1100,1026944424595808416),(1101,1058448728716075162),(1102,1026944423991443609),(1103,10551785325185745502233),(1104,125359426871496),(1105,13893214362),(1106,9445759910161939693727),(1107,140752857809052),(1108,1026944424327389391),(1109,3383607),(1110,12987052816778052313120),(1111,4464634531777025081376),(1112,2629943),(1113,2810167),(1114,16926990787607296603275286),(1115,17181745372),(1116,1013429227398774944),(1117,1292580927314640918),(1118,26599578080260235488083990),(1119,3383639),(1120,136905036882101),(1121,1067478468093370536),(1122,26296202859679909463449626),(1123,26599578134329822517215302),(1124,74962330103213555741040855),(1125,1040432131183337622),(1126,15302631624),(1127,9150593984536427307062),(1128,2892119),(1129,14315123807345938333762),(1130,17181745340),(1131,136905506881720),(1132,133606032556210),(1133,16309330098),(1134,103366643826827),(1135,102815008735374),(1136,1842036575736143906),(1137,100615381401734),(1138,1071985916481233062),(1139,842269348257251467),(1140,129206375112879),(1141,932341340804694166),(1142,17181565103),(1143,136905506963634),(1144,117112015798416),(1145,1071983717189542030),(1146,3383631),(1147,3579064710502537232398),(1148,599233709070705816745173934218),(1149,1153058410113859800),(1150,4462650073916955764476688153706527),(1151,2941271),(1152,1099011915513651410),(1153,120960373612683),(1154,828762948495392906),(1155,1040432130981970062),(1156,1089973374874959933),(1157,1612355193964904486),(1158,65289410557456870878118033),(1159,116560246309013),(1160,1094492917622554763),(1161,14362820694),(1162,1071970523318444171),(1163,8486340030308973068315),(1164,140754200338616),(1165,1040445877024571527),(1166,1153058409509519541),(1167,68916704763853643288092822),(1168,65289669010057027776749704),(1169,1544801199621603384),(1170,1508759207657734176),(1171,102816753819802),(1172,1071959527396843662),(1174,30225580694789332557447174),(1175,1693488165703065656),(1176,13872496542762679066649),(1177,102816283836477),(1178,8781587041617827709063),(1179,175934544478240),(1180,15200959387733858910240),(1181,136349642858551),(1182,1094503917571096746),(1183,120960373448863),(1184,1026944424931295389),(1185,1117005969499996217),(1186,71939609680763667063554182),(1187,1071985919098314891),(1188,129206509420686),(1189,1008893737303072864),(1190,130853629116431),(1191,8781708650357672501387),(1192,1693419987257720888),(1193,1040432681274515591),(1194,11807069249632851132448),(1195,125358420082888),(1196,1026919683100868776),(1197,2213861520664204410902),(1198,113259362132049),(1199,1441184319908610073),(1200,140753327849653),(1202,74962330116728752871014612),(1203,134706416500947),(1204,8781686130709462900941),(1205,67707557569797678966210712),(1206,9445849991503624503476),(1207,13892837519),(1208,1896143544348508216),(1209,11806758478171301412896),(1210,1071983720075436198),(1211,972895730905194646),(1212,133605092835482),(1213,3449191),(1215,1040449725315760270),(1216,1026944424931434711),(1217,118211594215559),(1218,8412710711340798935190),(1219,8412710711340798976150),(1220,1026944424662982860),(1221,968389382498336903),(1222,1121521666642092236),(1223,8781690634858376061063),(1224,13872496542762007986201),(1225,136904634466517),(1226,113648177664763678119362614),(1227,129207180632271),(1229,932356186829086879),(1230,1035929630799093894),(1231,151046518514938761147261861910),(1232,720663361889640587),(1233,1157558709729771698),(1234,1094477526070509718),(1235,72241730450702581410390176),(1236,1094477526070542490),(1238,10551929453568162258958),(1239,9187577558422571786409),(1240,15973146759),(1241,1067478470241116360),(1242,115462278439071),(1243,133605160050838),(1244,55497419007051623021921723318199173186),(1245,15772262554),(1246,133605831188693),(1247,133605831123098),(1248,129206576603334),(1249,123709152272538),(1250,12986944727638752886809),(1251,1441184320109936669),(1253,1153058410180837545),(1254,118211594494102),(1255,8781686124661746294989),(1256,1292581477406097430),(1257,26599578134303431016529942),(1258,141298653855886),(1259,103366643826845),(1260,102816485294234),(1261,14094540954),(1262,6973675491067398676618),(1263,10551929440923711389721),(1264,1094498968359362743),(1265,1071983718934585510),(1266,136905574023341),(1267,1053963273178300620),(1268,26296202859679909463449614),(1269,113812004266123),(1271,103366643826847),(1272,73148646153821141134328012),(1273,3579082729849184927758),(1274,29319698144469983294652438),(1275,29319698144468883111936022),(1276,1026944424662892697),(1277,96218677100583),(1278,15054083459546891345990),(1279,1292586425275514912),(1280,10551803340134145040406),(1281,141302277537888),(1282,819754099772031030),(1284,1040449725517127830),(1285,113811198918798),(1286,1071971074416271499),(1287,12550750365),(1288,130857656139981),(1289,788217356233130129),(1290,1099011914909311159),(1291,133605831155925),(1292,1071983716652425351),(1293,87971601817742),(1294,1058449279075868826),(1295,29319698112943136233275424),(1296,1544765462205054998),(1298,16926990841650492131721238),(1299,1612355193965133894),(1300,29319698112917294823981078),(1301,1657384043480358991),(1302,26599578080272879938953242),(1303,1089992070465708237),(1304,61057026490673648194666635),(1305,8966176068551893532811),(1306,1157554312018518155),(1307,133053592027315),(1308,86446313615642172389064735),(1309,299610809205066857429355151382),(1310,824251651682672790),(1311,100616656593031),(1312,1094503917571219669),(1313,8781582535272575656075),(1314,133056612319334),(1315,1585320401323024416),(1317,4464575989931013570585),(1318,4464580488581496635424),(1319,13872496536165005320217),(1320,1544788004408262687),(1321,3579060207452397428761),(1322,633900261816929525609371271320),(1323,8781695141208057569449),(1324,1094478076094898330),(1325,87421510336545),(1326,202324166148200),(1327,118761685926023),(1328,7674768860558251925640),(1329,1071971074416656519),(1330,8781618568468245332103),(1331,8633918497494601515146),(1332,13892722831),(1333,130853628993671),(1334,7674606722724322705543),(1335,77380218563864019139518618),(1336,8486475169637500305608),(1337,133605831123122),(1338,113811198918815),(1339,1121520017039089872),(1340,16712057057),(1341,15906521293),(1342,1089973926376063130),(1343,10551929453568162258970),(1344,1153051811836002509),(1345,972895730502393991),(1346,1040449725516931207),(1347,24181431311140196295327758),(1348,289712427268365160154757873716),(1349,9445746396615620690065),(1350,73148793777319922036564137),(1351,91819892498566),(1352,73450914556265487358607560),(1353,71939646596776410226475208),(1354,9482666909659339022471),(1355,9150675054829426393177),(1356,8966135536155247419546),(1357,71939646596776408078729384),(1358,136905507045596),(1359,17181794511),(1360,1094500067199631499),(1361,129207717478605),(1362,1121529913717588168),(1363,1089973376687325334),(1364,23879015370781403396653070),(1365,932345188155777078),(1366,130307833028780),(1367,134705946730703),(1368,1153055660730712267),(1369,12322888965331752706122),(1370,127005338452137),(1371,71938761044950287895281718),(1372,115462278439051),(1373,1117015867252736089),(1375,11437373169657520209951),(1376,87971601760395),(1377,12618009843415447429145),(1378,17181761743),(1379,8523422699330979029146),(1380,9187532516379252588744),(1381,1153055660730712268),(1382,1121521666105114777),(1383,8633923006042299809964),(1384,1153045213423575185),(1385,117570471175457090184601610),(1386,222109201236019),(1387,8782872670736649887936917281169430),(1388,86446313061697219199238175),(1389,125358420066458),(1390,1071983711954198567),(1391,1288108110657085466),(1392,8597223194669492920498),(1393,134706416238771),(1394,972895730300936330),(1395,14764630043),(1396,1089992070465749194),(1397,8412728726838752960665),(1398,26599578134303431016529945),(1399,16712032487),(1401,1076481271315136687),(1402,1094498968359354550),(1403,118761684787223),(1404,133605831139506),(1405,8670811983991410868358),(1406,136904768413877),(1407,130853629149339),(1408,86749873281173826956623904),(1409,124528805144130988666191904),(1410,103674834755778635402510368),(1411,824246703410520199),(1412,120959836577951),(1413,1153050711988592813),(1414,136903963140277),(1415,1094498968694898870),(1416,8929066404873044705419),(1417,1071985915675795595),(1418,1071957328373334151),(1419,5192841588725366258009208676155414),(1420,9150675057029187633305),(1421,134156727894231),(1422,9150648031032437604531),(1424,515044717905901143068024848520),(1425,14764630091),(1426,10552235715936553009183),(1427,13208337187768711700559),(1428,968389930576674995),(1429,77379665184064755671400655),(1430,118211594018951),(1431,827042477460455760500823244872),(1433,1071984270166999079),(1434,8781690606818346254471),(1435,1819520776622514210),(1436,2744641),(1437,9445849991503624765657),(1438,136905506914492),(1439,113811198886023),(1440,74054676273597726984421512),(1441,8929070911221921120426),(1442,129205167054990),(1443,1071952928112197766),(1444,1094504467595583690),(1445,1008893738108371040),(1446,133605831139541),(1447,133605830860978),(1448,8781690629910171271334),(1449,103375628089503363965288518),(1450,130305953980587),(1451,8523368657784717525126),(1452,113812004135062),(1453,1040449725516685447),(1454,87971601719435),(1455,73450766964290252902662348),(1456,61146942240142593863819813062277922882),(1457,1071985919098740906),(1458,42013861877689270721986566),(1459,1040456873080971463),(1460,1094492920508293259),(1461,77380403098866449374716119),(1462,1071983716048117831),(1463,8781695141207319634086),(1464,128107534688406),(1465,1071983720074961031),(1467,130857655820427),(1468,13557293213),(1469,968374535870177414),(1470,1089988771125354635),(1471,963870386017198219),(1472,1693488158186725464),(1473,36573806509514315025088537),(1474,133055739773139),(1475,1099011915446534322),(1476,1094500067468443802),(1477,1013430876196274349),(1478,1121529913046163639),(1479,15772115115),(1480,1958123),(1481,12617969311018801094687),(1482,2097387),(1483,7600896314770914394139),(1484,1071983718800154759),(1485,633900564159114439902967226556),(1486,1504255607157899278),(1487,1089970077414260850),(1488,1089973376486047912),(1489,102816283967647),(1490,788217906391597191),(1491,788217906391621767),(1493,8929061901823173116039),(1494,1071960077957980330),(1496,810742502202261534),(1497,824256600088977543),(1498,8966189605742276296870),(1499,8966189605742343676070),(1500,833262149740863630),(1501,8375664084311025746090),(1502,87421443252359),(1503,8929066404873380405418),(1504,1153055660730450092),(1505,1099009716422934699),(1506,130307833036971),(1508,1121529913650503862),(1509,8781492448434943377550),(1510,11745353871),(1511,1099011915781652655),(1512,9150287705671201398812),(1513,1153055110035316924),(1514,837756402579759239),(1515,1053957775351300234),(1516,788217356300238983),(1517,968370137823658119),(1518,968376735967305887),(1519,968374537145409671),(1520,8744783635362990448843),(1524,716156463526002742),(1525,7600878270131204579382),(1526,7969961829223346978968),(1527,1071952929924194439),(1528,788216805940387870),(1529,788223404419457159),(1530,788223404620783751),(1531,1026944424327389329),(1532,120959836332171),(1533,129207381500043),(1535,71031291772857638706069642),(1536,990907379225968796),(1538,120960373448861),(1539,1094503917571219657),(1540,963870386419859479),(1541,8597218685024632193230),(1542,8634085150470546735193),(1543,1071983716652621966),(1544,130853629116555),(1545,8412728726839155613899),(1546,17181794479),(1547,8781708650356396998798),(1548,1071959527396728971),(1549,31133418919791602167971862),(1550,846779546028163206),(1551,17181761711),(1552,10335526995),(1553,9445759910160127729818),(1554,77379665184062006355394720),(1555,534846318737317434148089176200),(1556,73148646176339139271180492),(1557,130853629026443),(1558,9150657044280012767398),(1559,1153045214430625881),(1560,824246703410593945),(1561,1121496924475957398),(1562,828762948495466634),(1563,71937838563618769689755786),(1564,1089998668676251814),(1565,936862533691826311),(1566,1117025763930816617),(1567,1117021365884239977),(1568,1116991675178483832),(1569,8671005660219421614219),(1570,633899053001794880121861537942),(1571,124806650757288),(1572,8412557571359201657000),(1573,8412526040113757872262),(1574,1693419988130259000),(1575,129205234262191),(1576,133605160050823),(1577,123615100178952994481725446),(1578,120959836577949),(1579,129206710657163),(1580,1094477526137757831),(1581,113262180851790),(1582,9445849974457972973723),(1583,70730720759141332610760839),(1584,101167351849095),(1585,127005942538415),(1586,1058470170803429546),(1587,141303687561370),(1588,129204361707675),(1589,140753327562933),(1590,102816485359770),(1591,589329282504815960585776996486),(1592,8486430102296889712670),(1593,1121521114201645228),(1594,133605092581515),(1595,968361341193633816),(1597,1053941280395296874),(1598,1026919682631098536),(1599,927840490828922958),(1601,106394401359084189374939168),(1602,136905507012792),(1603,15704998003),(1604,963870386016215063),(1605,74961665921321318558793817),(1606,1094500068206264470),(1607,133606300901577),(1608,128657223270486),(1609,103916131229862),(1610,633894217187840460212910923921),(1611,77380439960829399402119328),(1612,102266796138550),(1613,1441218405239021600),(1614,1116992773615460380),(1615,188022327369750),(1616,15973269646),(1617,15973072935),(1618,55314960969971076443611287),(1619,15973302414),(1620,15973302427),(1621,6899915547366716153995),(1622,13892927630),(1623,29319845682366284873023510),(1624,1747451634826797090),(1625,129205234262170),(1626,129205167079578),(1627,73449143452635238231269527),(1628,8154397743114857177230),(1629,3210003715043029680153),(1630,1071957328373555342),(1631,289712426013869455805281026054),(1632,15369650290),(1633,133056612122702),(1634,100065222795321),(1635,136351656837177),(1636,101167351808134),(1638,16242262245),(1640,927844337978490958),(1642,55617266144289887205113992),(1643,8117382631936224346265),(1644,282270278483854357868694290438),(1645,133056611729438),(1646,85771571437601),(1647,1053967119656738954),(1648,1116994966062047287),(1649,13872496536165609562167),(1650,13208332681419566997542),(1651,9150404814659709632569),(1652,103915124400186),(1653,1053944579467083944),(1654,16242262202),(1655,133056612188246),(1656,128656686399566),(1657,113648177682804466787369016),(1658,113648177664765879021682744),(1659,136355146842232),(1660,128655343992862),(1661,128655344189494),(1662,133053390503966),(1663,86871619936289),(1664,106394622638973019944091680),(1665,9150422813660022513722),(1666,9187573048773214306472),(1667,8965959893569615552647),(1668,128658297012326),(1669,8929188004810353401995),(1670,8523418197380820164758),(1671,131407344853159),(1672,1022435325195247754),(1674,1116978477548183583),(1675,1053963273178300555),(1676,1040450275608486038),(1677,1026919682631073959),(1678,8781708649256549695622),(1679,113810125013131),(1680,824252750724522122),(1681,8412710711340395880598),(1682,129206508961863),(1683,12483428467),(1685,8929282598548227899470),(1686,102264782872600),(1688,128655343943704),(1689,86441406101644783734988825),(1690,9150639020532969963609),(1691,10551803339584254976022),(1694,188030850195478),(1695,8634040080387332194393),(1696,140752589553824),(1697,129205167055014),(1698,6789226075724599992455),(1699,9150625516330956480680),(1700,1062978719843737770),(1701,601709891971126391395910795464),(1702,126456320385126),(1703,133055940870240),(1704,136351925076083),(1706,711644616420237345),(1707,128657893621819),(1708,128657894359136),(1709,8781614045623875731607),(1710,134704268812442),(1711,129204361502859),(1712,6899906538516583137419),(1713,113811198795915),(1714,1071985919367012491),(1715,8929282595248149840011),(1716,837753100084658209),(1717,1076486768403267723),(1718,1053944579466805382),(1719,71939572733228472402534534),(1720,1026931779137937547),(1721,8966153550553756680331),(1722,128655343829126),(1723,123155504037921),(1724,102816284008587),(1725,1094477526070583435),(1727,8670987641971212140682),(1728,702637417165496353),(1729,125904685375521),(1730,247617327739620402907832401949),(1731,9445746396616225054921),(1732,113811735830663),(1733,1099002014942339227),(1734,927825091356794911),(1735,1099007516997329101),(1736,932341340804563078),(1737,1089988771460898955),(1738,65289853522512868277403784),(1739,1090001416717254861),(1740,1116993323573264518),(1741,120960037904523),(1742,1071977671553573003),(1743,7674696810111240904840),(1744,4462642681036842531225753176236054),(1745,7932942222693705703578),(1746,7600743172038122463310),(1747,85771570913305),(1748,9150657044280012521606),(1749,1950091078002802717),(1750,130857656164554),(1751,65289816399338940839149704),(1752,6973707028360491966619),(1753,85772108693537),(1754,118761685377159),(1755,85771570913311),(1756,1013412181545558074),(1757,1053965465220816927),(1758,123155906756641),(1759,1053965468711075873),(1760,85772107784223),(1761,1053965468308422689),(1762,968372336846889098),(1763,270246216292581401),(1764,127558852821190),(1765,1058446529491222663),(1766,1153045213155106961),(1767,8412683683695116361863),(1768,927828391167139870),(1769,15973302438),(1770,86871888822305),(1773,1040450275608043655),(1774,127005338247303),(1775,9482671416008282333319),(1776,1040455773166362759),(1777,102816082649222),(1778,96722847061618768717742112),(1779,77379665184064755402530961),(1780,1117015863494377505),(1781,1008906382692761633),(1782,1958115),(1783,1094478076094898315),(1784,86871888756769),(1785,7932924208295196319882),(1786,12618036865013211848726),(1787,1153045214161772689),(1788,87421443293329),(1789,127558852821175),(1791,15503655095),(1792,1441278886632980512),(1793,554644895925793918872072585352),(1795,1292586424671485966),(1796,1089967326688764018),(1797,127005875364010),(1798,963857191877664907),(1799,1089958530730025074),(1800,8928940288138948984946),(1801,8929296084604139159666),(1802,1445708812606103584),(1803,129205166981262),(1805,1950076232918024206),(1806,86749873281173826889318425),(1807,8412557571358463352971),(1808,1121530462936301756),(1809,96722330548270654896406560),(1811,1585388571379499040),(1812,65289410679054060817121415),(1813,12282306727),(1814,1010262438977979510750339252296),(1815,1288077324264357913),(1816,1153042464644751533),(1817,1950185644525846560),(1818,129206710821018),(1819,10588976087196414443552),(1821,2097383),(1822,9187573048774825017497),(1824,1585388579231285327),(1825,1153046864033161361),(1826,11806974655902626807840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2454419 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25045688199192d 0xf7c4c943998b9e 0x7dc4ac43c19152 0x1d0c2de82db0b22) (w 0x11ec251898d06fa 0x24642a283c10736 0xb6c5c543c18b9e 0x244508ac907bf)) (q (w 0xfd661c84fd09f6 0x7da1efc48b07bd 0x2f043a18a810b22 0x111e1ef848b0b9e) (w 0x256422382bd0451 0x264c614444787be 0xf044768447131a 0x8f412185c907ea))) (q (q (w 0x840788c6104fa 0xccc2e78919005a 0x385a199c86504f2 0x2194630833304fa) (w 0xf2c70f433384f2 0x9e448c85c91ad6 0x359c25a800704fa 0x3bc6c98b7d025e)) (q (w 0x306a1e0c3330486 0x1bbc3b9877d084a 0x72c11989450eee 0xf021e5c5c70b9e) (w 0x364c0b983cb1ac2 0x12d415e8d0b02da 0x3840978d670ae6 0x9f4062824301de)))) (q (q (q (w 0x26ba1e0c333000e 0x80446685b9081a 0x307402c84691572 0x35841998135000e) (w 0x9e448c83330b92 0xf04199800701ea 0x329460e40f5800a 0xccc10380f5000e)) (q (w 0x342c1144279800a 0x9f41218279057e 0xccc10380f501d2 0x360c3ef40f5800a) (w 0xcce4ae86dc84f3 0x1207ac5cb01e9 0x8246a443c18a86 0xfd62a08c0e8797))) (q (q (w 0x31f2206c1e30009 0x12223c1ed124e 0x232c002448b996e 0x146606784068a23) (w 0x30dc621820b120d 0x14962a1809501de 0x150c02d89071add 0x15a607a82848a67)) (q (w 0x15ce017802d1349 0x13bc4f185970a0d 0x29622bfc5c710be 0x27842b084630b5a) (w 0x15fc4a482430972 0xac012839f0742 0x15cc62c85c70486 0x16060f080048aff))))) (q (q (q (q (w 0x15fe2bf8243050e 0x2b3a2c8c0271a0d 0x163c2d686c10462 0x167e2e382430ac2) (w 0x189c08a83c513a5 0xac42148263124e 0x217c27785970f9a 0x171c121859f0972)) (q (w 0x5ec3df89a5018a 0x3ac3978e170dee 0x15cc4d280e501e2 0x15fc2c0859118b2) (w 0xd6c2e687c08ae7 0x12c40dd457f8ae6 0x26742bf829d1896 0x1f142b985c70486))) (q (q (w 0x90c13d851103da 0x90c65482cc8aff 0x16a66c6872e8b2f 0xa0c2e3848b0b2d) (w 0x1d42245c2430afe 0x10a4457457f91ba 0x1d4465580048c1f 0x97c2cb821918fe)) (q (w 0x90c24586950afe 0x19aa245c5730b8e 0x189c1e284031c66 0x100e16787630b5a) (w 0x15fe2c78c731429 0x25fc0e585cd0805 0x37bc062859f0972 0xcc2201c6950afe)))) (q (q (q (w 0x3a4623850709d6 0x296c706458f853e 0x167c25c897f0806 0x2044182857f0b1e) (w 0x83402b805f0742 0x1a542e382c10432 0x2072106cdef1926 0x171c10682cd00aa)) (q (w 0x30ac002420d8486 0x103c4f044038b8e 0x15fe1d085d30972 0x158454c84cf1895) (w 0xe842bf81dd09ce 0x28cc10c805700be 0x90c10684031352 0x23620eecdef0b8e))) (q (q (w 0x26a410c8447188e 0x83612f81ed0486 0x100e12185ad0ac1 0x139c62384b11339) (w 0x17402a83a10806 0xa0c0f6825f041a 0x90c6f781dd050e 0x6bc42c41dd8b8e)) (q (w 0x111c0d98402888f 0x7762b9848b03ba 0xa0c143820d14b1 0x150c668420d8486) (w 0xa1c106800503c2 0x122e0ee85c90486 0x38ea258c2070009 0x35cc0d744e783ba)))))) (q (q (q (q (q (w 0x3ac27381331352 0xf043a844e78916 0x15cc6bd80048ae7 0x1f322b9c1dd0b92) (w 0x159c150817b0c1e 0x31fc39786f70f7e 0x97c0028543179e 0x316407280f10512)) (q (w 0xb3c16d84e70ae6 0x122c0ee85c90486 0xa8470e87cc89cf 0x98c63e817b1c5e) (w 0x1cbc37b87bf0fa6 0x150c25e8bcf0f8a 0x7742e4824303f6 0x316452c811510b2))) (q (q (w 0x111c07580f101ca 0x1424584e71bde 0x1cec618870083bb 0x111e0b981770302) (w 0x2a0c187820111c5 0x171c181843716e2 0x122e1be85c2861f 0x139e2e3848308d2)) (q (w 0x2f0a187c0f5061d 0xb1c11e82c90b06 0x15ce52c85c70602 0xa9400383c111f1) (w 0xc042738573061e 0xb2452c82c7199a 0xa8c38142a58b8e 0xc2c2a286bf120a)))) (q (q (q (w 0xf04661430f871a 0x4cc66d8115061e 0xa9409a80f519de 0x2e6c614430f948a) (w 0x139e2e3847b131a 0x139c3f28431061d 0x2b34714430f999a 0x361c61444e78546)) (q (w 0xc0c2e5847b131a 0x14146858bb88ae7 0xb6c2dc83eb1892 0x150c57982bf057a) (w 0x172c66685c9061e 0x1467683d701ea 0x12d427d8dfa861f 0x222bfcccd0606))) (q (q (w 0x8a415081af03f6 0x2df426d81cd0502 0x2acc03883510a1e 0x19c447a88130c76) (w 0x33342a283ad148e 0x33b42e585c90ffa 0x2914661830b018e 0x11bc57e854599de)) (q (w 0xd2404b85448b1f 0xc0c4f8846f0b1e 0xc3c66685730fca 0x172c2e483c10afe) (w 0xc3e580889e812f 0x29fa2a2c1331b45 0x7145df457f9602 0xa44211857e8b1f))))) (q (q (q (q (w 0x320c21187e48aff 0x19fa2cbc46f08f6 0x7ec590459f826a 0x2e7c29b859c8c1f) (w 0x380a2cecbf50b1e 0xbdc307806f077e 0x16743ba860f83f6 0x150c1b486e5006e)) (q (w 0x56c17b80070b92 0x1c4676800504d6 0xeb41cf8cc28b3b 0x24ec026882f0746) (w 0x171c2e585cd1002 0x20dc06380710b3a 0xdc096860e8b3b 0x1b9416382c500fe))) (q (q (w 0x4e426c8235059e 0x18bc676815b000e 0x20dc06581630be6 0x31c6668dcf0b3a) (w 0x4e6190800505ee 0x16765e2858f0a6d 0x1be44b68b410b7d 0x9ac09c854a8c1f)) (q (w 0x4e46f08a448273 0x1413584b50a96 0x15040f289748273 0x1ae4310822c8c4f) (w 0x108c1488ce31c6e 0x17344008c3d009a 0x36c06385c90b96 0x32bc3f2422d948a)))) (q (q (q (w 0xfac614846f022a 0x31c2a18af31986 0x36c00282f7000e 0xbe409c83fd07ae) (w 0x12d4313822c8d23 0x4e63488139000a 0xeb41f581150c35 0x289a348c007071a)) (q (w 0xc8c50f8a450a1e 0x1c401d8031060a 0x140b0870303c2 0x1a4408a80c5019a) (w 0x1c66183eb075a 0x11ec3f2842308de 0x19c4409867d0bfa 0x25c4008cef0b2e))) (q (q (w 0x4e43cb82f905ee 0x1204bc7fd018e 0x1e5c04b83239b12 0xc8c4f840978272) (w 0x1e5c17c82f7012e 0x382401840978272 0xd2c00280f103c2 0x1e5c04b83211506)) (q (w 0xc340d240978272 0xfac5bc8b0908f6 0x244707802906d2 0x1c075816b02e2) (w 0x71412340918266 0x4e60038a670426 0x30ec26088a912d5 0x5b41eb83eb1c22))))))) (q (q (q (q (q (q (w 0x4e40478bdd02e2 0x1cf4099809114fa 0x333417b82f9012e 0x338a048c00719da) (w 0x1f9461e8631103e 0xb3c2e68a9505d2 0xfac4b385c50b7a 0x1c06384b515b6)) (q (w 0x244466829119de 0xb7a04bc801199a 0xb3c37285c300fe 0x17cc0e6862f05d2) (w 0x336c06d8a7f116a 0xa4404b81150266 0x31c564859d1002 0x1e5c6668091119a))) (q (q (w 0x8b204bcced19de 0x24446689651432 0x2fd45cf4139999a 0x170c116c2db0582) (w 0x1b9409c85cb1182 0xf5c1f5893f19b6 0x25c17e8a2f1b2e 0x244466800719da)) (q (w 0x146778797199a 0x4e653686e4812f 0x2e7c2d685c9044e 0xde45718c6d058e) (w 0xc3653e81fb06fe 0x1c0c1188a6b0139 0x291414883ad105e 0x378440087e503ae)))) (q (q (q (w 0x171c2e585cd173e 0xc342e285bd05b2 0xdf40fd8bdd1986 0x12d42348a7d1146) (w 0x333404888cd018e 0x33b400280970f2e 0x171434185c2813b 0x39c0d1430d845a)) (q (w 0x29141d6882f0e06 0x33342e68ddf0fca 0x165e3cb82911986 0x57c0b080d110a9) (w 0x159c2c486b90bfa 0x165c60f85c1187a 0x2c3428388010522 0x1d940e0824b05b2))) (q (q (w 0x3c06387ef0f76 0x1e5c6668091119a 0x336c08a8005012e 0x7066618ced0266) (w 0x1704116c22d0dc9 0x165c6f085028497 0x12d440085830496 0x333404888cd018e)) (q (w 0x4cc17e8005012e 0x92e04e81c119da 0xe241c181391185 0x1c5a185c3044e) (w 0x172c2e4822d0b96 0x24446681c10496 0x2740968005199a 0xd5c2d7409d99da))))) (q (q (q (q (w 0x27409cc093064e 0x1b9204ec005012e 0x1b0c53587d70102 0xf3c4f38af30126) (w 0x1404e83030b3a 0x2444668ced012e 0x25e6c48081999a 0x8c404d845b1b69)) (q (w 0x7842e385cd009a 0x19342e0409b87fa 0x20042c1809b04ce 0x21a417e88cd018e) (w 0x2e7a04dcbdf047a 0x26c2e582a11c62 0x3784482823d148a 0x1c25a80f117be))) (q (q (w 0x2046668091119a 0xa0204dc09719da 0xb6411e85c504c6 0xfac6cb86e5061a) (w 0x233400382fd0136 0x7846768ccd0122 0x287a04dc0970102 0x108c18586770a1a)) (q (w 0x142c3f28a45187a 0x33bc565814f0b9a 0x20041e7896707d2 0x12d41818ac913ce) (w 0x24446680c70ffa 0x25c6618081199a 0xb32040c0050136 0x366c02f8acb0d5a)))) (q (q (q (w 0x4d423d846708d2 0x23346cd8ac88123 0xd6c07a8504812f 0x18dc1748e010512) (w 0x16e43f28a470cfa 0x31c237847b0b66 0x26e2cf8c1d059e 0x3d404ec6ad1595)) (q (w 0x8cc5dc82850b8e 0x345c6cd846900b2 0x75416b8cc30136 0x2c441038201059a) (w 0x14040859f199a 0xc2c522409b99da 0x20404d867e829f 0x1d0c6cb85728103))) (q (q (w 0x26e359857d08f6 0x70617c857d1c41 0x126a100c46f148d 0x1f8c23782278846) (w 0x2042d086b30b82 0x92e2118616845b 0xa02133c423093d 0xa84715830d8ad2)) (q (w 0x2042d082db18f6 0x242282cced05b2 0x385470045698b9a 0x15a43f1842306b6) (w 0x14143ff82cf19de 0x1c742238cc3000e 0x4d404085a105ba 0x4cc66d456999da)))))) (q (q (q (q (q (w 0xb7438e844702ee 0x15ce67680810b42 0x15a66768d930ad1 0x15f617c83cf15b5) (w 0x11bc23d85550fc5 0xaf45fa86e28aab 0xb6c63d800517be 0x33b416c80810b42)) (q (w 0x1644b282328b2f 0x366c234857d0a6e 0x165c3528207026a 0x1ffc1678ccd0aaa) (w 0xb6c63d81d50a0a 0x16840028ced05b2 0x3a451e42338102 0x140ea82330e02))) (q (q (w 0x2042d082db18f6 0x6e20eacced05b2 0x31ec0ea8569147e 0xb6404085a105b6) (w 0x53c661423399da 0x13cc09988eb10f6 0x13a42c680c519b6 0x22fc40f8401080a)) (q (w 0xba42a8862f0c62 0x20dc69f8299115e 0x15cc0ea8cef0466 0x1ffc67682cf096a) (w 0x1404085a10a0a 0x1f2451783b6829f 0x75623d85cb0946 0x75418587671489)))) (q (q (q (w 0x10243ff841b181a 0x33c2ab817d080a 0x333425a8cef1976 0x3ec16c82db18f6) (w 0xa3c174862f117e 0x1c740c0814f0f2a 0xb3c04085a105ba 0x10b43f141d599da)) (q (w 0x11a41b4836b08d6 0x73c08a8c531622 0x151466d81471b8e 0x106c4e585b915c6) (w 0x31ec3dc87610fd6 0x18bc45582d905b6 0x53c3ca828f05d2 0x168416e871d0302))) (q (q (w 0x307c52282cf0102 0x75467685c90a86 0x15140ce41cf8b96 0x272c4c98ae317ee) (w 0x11ec53b843d094e 0x330c0e786170fc6 0x172c60f85c90a86 0xb6416d8c7b199a)) (q (w 0xba431a888f01f6 0x6040a78795051e 0x2042d082dd0e3a 0x73e0ea8ced059e) (w 0x182c2c484f503a5 0x256c00a85d50aa6 0x32c0b18119022e 0x151466d81471b8e))))) (q (q (q (q (w 0x7540e787ff048e 0x17cc16c87b90ec2 0x18c440f862f1156 0x53c3ca828f05d2) (w 0x168416e871d0302 0x1467682cf0102 0x1f8c0c28342828f 0x1c74167846f08f6)) (q (w 0x2042d08ced05ba 0x31450986e2839f 0xb3c457855312b6 0xa4400281470e02) (w 0x2042d0814f0f2a 0x61458c87e283ab 0x2a0429b423382e6 0xb6c2e6843f0b7a))) (q (q (w 0x126c19d8d84876f 0x152c1db87e31066 0x207c44780db0b1a 0x18c431a8cdb12b6) (w 0x7542b385530ad6 0x73c11988af05d2 0x1fac66687ff0522 0x1c7416787b90ec2)) (q (w 0x53c3ca8ced05ba 0x2042d081470e02 0x1a94061820e839f 0x264c28081f5012e) (w 0xb74222887d183e 0xb6c63d82a70b96 0xf144da409785b2 0x36c1a8840119b6)))) (q (q (q (w 0x19c44fb8a1f117e 0x330c1858617075a 0x1d9c2e48a450a86 0xb6416d8c7b096a) (w 0x6142e5814f0f2a 0x25c67782dd0e3a 0x16840a38701039e 0x146668ced0102)) (q (w 0x75672186e28187 0x73c2e580c30fc6 0x16840a38701199a 0xebc44640c38102) (w 0x1ee43b087eb0bc2 0x73c6c2849c839f 0x18bc33882e90516 0x33bc21089ad0be6))) (q (q (w 0x1d843f58ccd012e 0xb7438e82cf0f72 0x1c040a7879519da 0x16843f180c3028e) (w 0xebc24e41cf8102 0x223c3e884710c86 0xba431786350be6 0x1ffc148842f0856)) (q (w 0x1d843f587e3039e 0xb7438e82cf0f72 0x1684061814f0f2a 0x333404f8ced0102) (w 0x2042d081470e02 0x73e04085a10dc6 0x2042d088ed0f91 0x23f417e83d6841f)))))))) (q (q (q (q (q (q (q (w 0x14044668ac9075a 0x25c677830b0ef2 0xb6416d8c7b199a 0x51c380814f0f2a) (w 0x83c67680c30836 0x291a04bc0810b42 0x179444783ad16c2 0x10ac17486330c6a)) (q (w 0x25c3ff8291085e 0xb3c3dc87eb148a 0x83c061814f0f2a 0x31ec1fa80810b42) (w 0xb6404085a105b6 0x25e0e7807119da 0x154c26a8af712b5 0x291467984f50a9e))) (q (q (w 0x18c4409881f14ae 0x108c174854b0c5e 0x172c0f787ff0522 0xb3c25a80970b8e) (w 0x1e5416c82db18f6 0x106c04085a1029e 0x73c0388ced0186 0x1f8c2e681d4812f)) (q (w 0x51c3808ccd012e 0x6e204bc0810b42 0x1b8a061c17101be 0x4cc58880c30106) (w 0xb6c63d809719b6 0x51c380814f05b2 0x25e67680810b42 0x1f8c37185cb1c85)))) (q (q (q (w 0x30e38e81850466 0x1c0406180970009 0x33b466682dd028e 0x5c204bc0810b42) (w 0x30e099808f01d6 0x7ec3568aad0b89 0xb24163846708d2 0x356c14341478b96)) (q (w 0x171c1618bdf1766 0xd6c0618bad03c2 0x172c2e384b50a16 0x2042d085cd0fc6) (w 0x33b404b8005028e 0x330c0d187f6829f 0x21cc2e2859d0272 0x6542a58de1199a))) (q (q (w 0x7c43ca8cdb0522 0x17343f18133025a 0x12d40a785cb0ffe 0x140a381350d4a) (w 0x2042d08ced012e 0x51c09a86a514d6 0x171c04b8ced000a 0x28ea09cc0810b42)) (q (w 0xb1c21980cb022a 0x33b46e78247106e 0x33344668483012e 0x1e5414881950a96) (w 0x4e4242871d030a 0x172c3ff85cd0fc6 0x4e60dc80810b42 0x336c0998247058d))))) (q (q (q (q (w 0x81c0fd8c7b0272 0x2042d08ced1686 0x1fc3714139812e 0x78411880810b42) (w 0x12d409c850b06b6 0x17343f185cb0b8e 0x4e600280810b42 0x5cc0bf883f19b5)) (q (w 0x17343f1809719da 0x20da0a7c0810b42 0x1dfc45a81a30196 0x654118854b039a) (w 0x6f466d8a6b00fe 0x1f8c66681150266 0x1ffc3ca82910b9a 0x25c5d682070dc6))) (q (q (w 0x33b404085a10b8e 0x172c09c814f000a 0xf1c087819e832b 0xdc0b880a50142) (w 0x1214535807f00de 0x96c4328483119a 0x6541638147124e 0x145d686e3040e)) (q (w 0x171c04b8ced199a 0x71404085a10b9a 0x38dc4ef40378272 0x33bc41b8abb0512) (w 0x7845ef8bb30502 0x45409981bd19b6 0x8f41638acf11ba 0x4e40e2814f006e)))) (q (q (q (w 0x172c2e687ff0fc6 0x25c04085a119da 0xa6440f8990806f 0x3940af88370bee) (w 0x159c131827f018a 0x45448e8bc10ffe 0x33bc0f0813319b6 0x1a940e28acf17be)) (q (w 0x33b404b82c7026a 0x1ac2037c0810b42 0x168441b8d3f0532 0x4cc66d81150102) (w 0x1ba09cccef19da 0xa7c13f406f806e 0x23320a3c0e503b6 0x25b41fc848309ce))) (q (q (w 0x31ec46188750b86 0x4b416280e5028e 0x51e16381350d4a 0x25c16285ef18f5) (w 0x53e67680810b42 0x2b3c6f981390ffd 0xb140a781bf1866 0x1bc0a382c7026a)) (q (w 0x2042d08097006e 0xba20a7cccd19da 0x271409fc0fd027e 0xc343f18c0d0512) (w 0x17ac31786710136 0x4e42fb85f30ffe 0x3c4015815f19de 0x51c41b814f018a)))))) (q (q (q (q (q (w 0x1a9466d871d00de 0x454099812d026a 0x2042d08ccd058e 0x1be6768037012e) (w 0x1ffc2e481390549 0x168467680f101ea 0x1bc01b80970102 0xb2410d8724828f)) (q (w 0x33b411e803712da 0x29ec622414f812e 0x53c09c8c5d10e6 0x168466687ff12da) (w 0x8f401b80970102 0x53e0a38ced00de 0x2a0a0cac4831a45 0xc320d1c303086e))) (q (q (w 0x68a0dec1db0542 0x68e0e081950b6a 0x4fc23882950bc1 0x18bc3388335138a) (w 0x17cc35f8a290bd6 0x277c3f18c0d0bee 0x68c677809b019a 0x336c38e81bd18f6)) (q (w 0xa9408a8133025a 0x20dc0a3814f0b92 0x1ee43b087eb199a 0xdc04b80810b42) (w 0x51e676806f047a 0x33b40a7c2a50b91 0x120e0c037012e 0x73e0728007120a)))) (q (q (q (w 0x2920edc1470512 0x1c41d186e30066 0x17dc33a8161093e 0x1c42c0803083df) (w 0xc1401d85fd02c2 0x8b420088cd0cfa 0x162c2b385510b82 0xe240f7881f0cca)) (q (w 0x168466687ff12da 0x39400380970102 0x73e15181ce83df 0x16843f181db03de) (w 0x4540a3823d0102 0x2124677806f0382 0x33340ea803719da 0x51c01b80810b42))) (q (q (w 0x168466681d483b7 0x7be0a380370102 0x1f8c21181cf0ffd 0x2042d081db03de) (w 0x21ca0e7ccef028e 0x28fc2e08c7b0346 0x4cc66d81cf032a 0x33340a380e50382)) (q (w 0xdc04b80810b42 0x1be676806f047a 0x1bc3528135029d 0x25c04085a119da) (w 0x4b438e406f806e 0x36ec0bb847b10f2 0x1bc0b9883f19b6 0x2042d08ced199a))))) (q (q (q (q (w 0x1ffa037c037012e 0x10f441b83e3061e 0x1e5401b841b087e 0x1c740bb811500de) (w 0x336c04085a1025a 0x16720a3cced0266 0x170c03781471502 0x51e01b809719da)) (q (w 0x26c3ff81d50271 0x1c740bb8ccd028e 0x336c04085a1025a 0x25c01b8ced0266) (w 0x4e6037859c8137 0x33b401b80970b86 0x294019819e828f 0x1b8c03f80a5814e))) (q (q (w 0x51c29a8383159e 0x17041c48ae30136 0x1bc01b80970b86 0x168409681350d4a) (w 0x26e67681330102 0x26c241813919d9 0x152c190891e814f 0x31406580db0e02)) (q (w 0x164c08741398f2a 0x104c606803b0c1e 0x330a01dc41b0b7e 0xec0128cb9075a) (w 0x25c05385bf07f2 0x126c30d83a3006e 0x4e40af85f30ce2 0x1a9424188cd08be)))) (q (q (q (w 0x454666806f026a 0x336c096871d02ee 0x1f8c2378ced0266 0x2042d0809b08f6) (w 0xc741008cc28077 0x57c2f986710076 0x11ec22f87e30272 0x5dc04d8483119a)) (q (w 0x4d466d871d0d4a 0x333408a8133025a 0x1bc04085a119da 0x7ec5718bc08077) (w 0xec01b82c9058e 0x14676809700de 0xee4768004806f 0x1a12037c40d0971))) (q (q (w 0xdc34a82830962 0x20409a89a88103 0xdc34a82830d0a 0x1a5c0bb88168103) (w 0x4cc44a81350cbe 0x25e08a82cf0566 0x162a04dc289102d 0x10a445f881f1046)) (q (w 0xba439f862f0c62 0x1bac5d887310542 0xa2416d8dd50136 0x4b40408037059e) (w 0x25c07880e501d6 0x21644d48257022a 0x3140408289006e 0x2d3c34e8212812f))))))) (q (q (q (q (q (q (w 0xdc2c88007038a 0x1b6c57686c88137 0x128c0528abb0d9a 0x14dc17b838308b2) (w 0x4b42e18dd50712 0x29cc2e383c508be 0x84c34e823113c2 0x1644003808104f6)) (q (w 0x45407580e5006e 0x1b0404b80f10582 0x230a053c0e50102 0x29c0de8085099a) (w 0x25c01b82c10136 0xeb441886e68137 0x29c45787e6814f 0x116425180a51576))) (q (q (w 0xda417b837f06f2 0x37542b385b908d2 0x100c477854303ba 0x8c416e856114e6) (w 0x296453382cf0d3a 0x3c407280eb0136 0xa2401b80070b22 0x378c04b808104f6)) (q (w 0x18ba040c005012e 0x101472040978c3a 0x18bc31a88bf111e 0x4d42c081ac8137) (w 0xdc04089a5041a 0x23bc68785c88103 0x2642052c0370b96 0x29e2b38565102a)))) (q (q (q (w 0x158209cc40d0501 0x4e425c80a7814e 0x29467b8d350532 0x3bc07089131a62) (w 0xdc1408283018a 0x1bc5a741478102 0x51c01b81ed0562 0x1b20a7c0fb0b0a)) (q (w 0x370c38e85cd091e 0xf9c402406d888e 0x1b407e895f032b 0xdc2a687a90ec2) (w 0x9540ca406d81f6 0x1b520cac2e901fa 0x1d240ca81731342 0x162c263806d0b4a))) (q (q (w 0x22fc31b85ed0d5e 0x4c401b854d0cd6 0x6562d58e3a80db 0x10141e2856308ce) (w 0x6cc0988aa100da 0x3ac0a382890992 0x53c14380ef1226 0x29c25c8081006e)) (q (w 0x53c14380ef1226 0x51c14480370102 0x1dc5bc81a480db 0x2a3c0b8816b00b2) (w 0x12e435981e719be 0xac42bc8b4f04be 0x51c01b828703da 0x3bc69a806c814f))))) (q (q (q (q (w 0x20407d80a7018a 0x355c3cf406d8b0a 0x64423d84a6814f 0x108c05340fb8b9a) (w 0x238a053c5851226 0x29c48883d514be 0x38401b841b01f6 0xf5468684b8829f)) (q (w 0x2a3c633419f95f2 0x12e427281e70b92 0x68e01b85630aca 0x162c2b3806f0ac1) (w 0x51c14488bf0d5e 0x34c40708287029e 0x1be01b808100da 0x1b420dec0e10a21))) (q (q (w 0x7ac0d6818f03c2 0x34241858cf11a3e 0xf140378401037a 0x53c0cf89130346) (w 0x34c414f80e1050e 0x51c040803700da 0x1be4e28e2280db 0x1bc0b989a11b4d)) (q (w 0x26c20288bf0ce2 0x23ec0d989130836 0x121406280eb19e2 0xf54237845f08f6) (w 0xa1c29f84dd078a 0x172425c856313ca 0x15c40528ceb1a62 0xa7415185cb11de)))) (q (q (q (w 0xa240368cf70542 0x1b60408037028e 0x4ec3a4879b0241 0xadc024806f8022) (w 0x58c05680ff01fa 0x18dc2fe85ed05d2 0x5ec4e984050cd6 0x1d24090409b819a)) (q (w 0xadc02480110276 0x58c05680ff01fa 0x1ae42fe85ed02be 0x15c467b858b115e) (w 0xf1417785630ace 0x5ec01b80cd0136 0x46040806d19f2 0x3f402382b700dd))) (q (q (w 0x34440af816301fe 0x17b40568287018a 0x162c45786b90bfa 0x15c41588cf703da) (w 0xf542b1856704c6 0x5ec008891315f2 0x34c40368cf9006e 0x345a037c2890102)) (q (w 0x6cc192831f119a 0x314440184c90972 0xdc052caf907aa 0x279427d88cc815b) (w 0x31cc47d86250972 0x34d42e588ef0ae2 0xdc037841b015a 0x2b8425c406f8102)))))) (q (q (q (q (q (w 0xdc07fcc8511de 0xa64008412180de 0x33dc6988c911a6a 0x12e2008c0810242) (w 0xdc0088af91bfe 0xa8c07f401180de 0x158a037c011006e 0x128a07fc57707a6)) (q (w 0x1e82090c347089e 0x51e6dd817f0b4a 0x53e36a85a50dc5 0x12e20cfc46f0935) (w 0x15644f341398272 0x113c25188a91596 0x1734264803705ee 0xde461741a388f6))) (q (q (w 0x15646db8957115e 0x1b1c16782e10ace 0x132418185350e86 0x390c0d1847b0b9a) (w 0x68e26480370b9a 0x170c2ac82e11801 0x233418185350b7a 0x2b405341bd8992)) (q (w 0xa6c67581a30836 0x3fc09c8289053e 0x440378cf7006e 0x2b6040806d19f2) (w 0x70630980c50a21 0xf5422f845d1922 0x2b42b385631596 0x35640de82f70972)))) (q (q (q (w 0x33ac67c81a3028e 0xa24008829f0536 0x1bc67b80ff0272 0x73e01b808100da) (w 0x75618d8adf073d 0x119c4f381150a7e 0xe8c5658b010ab2 0x73c416883108de)) (q (w 0x35640a381bd05ee 0x1bc67b82890346 0x33ac056806d19f2 0x4e4008829f0536) (w 0xdc04080ff0972 0x279c08a81d4837b 0x4241a741cf88ce 0x1b4427080410156))) (q (q (w 0x31418288cb050e 0x171420284010442 0xf141ea85591922 0x12e42648303039e) (w 0x20b423781bd0b8e 0x20c41d188af059e 0x1abc45f85fd1ab2 0x51c056858b0d72)) (q (w 0xa7c14d8ceb0346 0x33dc01b80ff0512 0x33e4008813900de 0x85a0eac08100da) (w 0x57c11180c51196 0x255c08a835f06fe 0x14d42e2855915b6 0xb3c2fe81d505ee))))) (q (q (q (q (w 0x162c457846f0d72 0x51c25c84c9105a 0xa6c67581a31ab2 0x3fc09c8289053e) (w 0x440378cf7006e 0x2b4040806d19f2 0xe2c1af8cde83ab 0x127c06283a3050e)) (q (w 0x18d445f888f080a 0xb3c10e82e90c5e 0x35640a385350b8a 0xa7c14d8ceb0346) (w 0x33dc07f81390512 0x1b467c801100de 0xf5464883c5015a 0xdc0ea85670ac6))) (q (q (w 0x144425c41db8102 0x3674338883c83d7 0x10144f181bb117e 0x7ac062827b01ca) (w 0x51c26481db0606 0x33dc14481a31ab2 0x2b40368cf900de 0x32441e281bd0b8e)) (q (w 0x7542b3856307aa 0x4414f829b19d6 0xdc07f84b90272 0x11740e041bb8102) (w 0xf5464881bb08be 0x12e40ea85670ac6 0x33ac0d18d59028e 0x4e4144829f0536)))) (q (q (q (w 0x1bc67b803701fe 0x2040368cf90022 0x19c430b40ad815a 0xc2c4854139917e) (w 0x23b43578cf11026 0x13d46ac85890b9a 0x34241ad8289039a 0x2ecc4658283050e)) (q (w 0x159c0378cf70022 0x2b457c8c910ac2 0x68e0028081006e 0x1a6c0b141bb818a) (w 0x19ac08a85fd158e 0xd6c20289d30a7e 0x324467b8d59014e 0x227408184a2837b))) (q (q (w 0x3940de85cd08f6 0x128c0818d40837b 0x10120e0c5cd08f6 0x7046ac80a70272) (w 0x324467b81bd19e2 0x356405389f48273 0x2fdc0a741bd9922 0x4e41d181bd03ab)) (q (w 0x1b467c81bb0346 0x3fc0378cf70022 0x1584267808115f2 0xdc0568565078a) (w 0x17340ea8d408023 0x133c0088173028e 0x33e407f80ad0ac2 0x4601b808100da))))))))) (q (q (q (q (q (q (q (w 0x754036c0ff006d 0x1be2e6847b116e 0x35d2040c14719f1 0x34c40a78bbd16ba) (w 0x35640a3818719f2 0x1c72056c17300de 0xda209cc70f0b4a 0x2ac03480650192)) (q (w 0x161c66b8ceb007e 0x51c67c812716f2 0x4e4242849502e6 0x34c2064c14f030a) (w 0x35020a3c0c9030e 0x51c6ac81a38b9a 0x275a056c173015a 0x15c0d7414785ba))) (q (q (w 0x4cc166849702da 0x5cc0a381bb83e2 0x6ee0b981ba83ab 0x22946ea88891be1) (w 0x5cc0dd847b116e 0x7520ddc0ad028e 0x2b605681bb0b9a 0x157a0ddcb5d0d49)) (q (w 0x172c47d41d58ae2 0x7ae29c8bb683b7 0x34ca0f6c2fd090d 0x150c521417582ea) (w 0x8062e68df683df 0x363a106c53f1731 0xe1c6cb420f85fe 0x85e4818d168427)))) (q (q (q (w 0x14a030c54300c1 0x172c48e4053831e 0x8761ae85288437 0x532110c53b129d) (w 0x154299414d88a2 0x88e2e68b6a80ab 0x15fa09fc181027d 0x16141ad422d82fe)) (q (w 0x54e17d81528467 0x342a02ac00700a9 0x10f4111423d826a 0x95e2e584568447) (w 0x12e212dc5cb0d69 0xf5457c84190656 0x29fc0af854b018a 0x98e0568011006e))) (q (q (w 0x32fa13dc0931b41 0x137c55f858b002a 0x171c650427f8092 0x150c04986c28503) (w 0x25e04b82e8850f 0x8c214ac0df17b1 0x140a14fc037179e 0x150c1b481f705ee)) (q (w 0x31f460f8b090b92 0xb6c26785ad0b72 0x44156829f040e 0xac16382cd18da) (w 0x172214fc1710042 0xa7c47785cb0a3a 0x81c16382db006e 0x441fe80f7059a))))) (q (q (q (q (w 0x23c0d7429f82e2 0xa7e1668207053e 0x93c1f380af0a3d 0xa4c31480fd04e2) (w 0x18842f68429019e 0xa9645f86af0cd6 0xa7e0028133053d 0x141038295035d)) (q (w 0xa7e14f8133059a 0x1acc2e0819f1ab1 0xab65d38004833f 0xa7c156818f029d) (w 0x6460c881a28563 0x12e4160c5cb1c75 0xc3e01b88ef05ff 0x11ec45b8de7029d))) (q (q (w 0xd3e14f806d0b9a 0x119c09f81270271 0xf1423786370bda 0x2644289882d0d72) (w 0x9c209fc28f019e 0x18dc31082e9056a 0xf14202866b054a 0x356409f85670ac6)) (q (w 0xc3c67b8d35069e 0xac469880cf051e 0xff405680370a9a 0x4fe008829f19f6) (w 0xcec302879b0c81 0xad4126837107ca 0x131c2c5858d034e 0x1abc13982710936)))) (q (q (q (w 0x19ac45f86210ce2 0x12541fe81bd080a 0x2d943a541bd8846 0x2d9435242a58e92) (w 0xa9615285a50ec2 0x6245bc805902d1 0xb543a581390256 0x16943d142b185a2)) (q (w 0x6f4174430f8fd6 0xa44202866b0c6e 0x16943cd41bd8846 0xf94544434f8f72) (w 0x126c24f833506e2 0x207c44784010b16 0x18bc3188635117e 0xc3c152437f8846))) (q (q (w 0x11c0d942a5869e 0x342432184ed0bbe 0xc1419a84f306e2 0x126c24f81cd09a6) (w 0x223c13784010b1a 0x93c45588bf103e 0x18bc31886350ada 0x6d415882e9115e)) (q (w 0x35406e8d31054a 0xf140de80c5019e 0x108c148834f061e 0x4e4169874a808f) (w 0x11bc10b8467024e 0x158c2b388af105a 0x2b401b8423008e 0x33ec67b8291027e)))))) (q (q (q (q (q (w 0x35b2023c011053e 0xdc2b182170af2 0x1bc0c840dd88f6 0x34d40678b168323) (w 0x3741e281911a62 0x11c6ac85cd08f6 0xff40568cf70522 0x4fc14f801119f6)) (q (w 0x18dc49b8b3c808f 0x2b0c309866b08ba 0xa246ac8d31019e 0x321420d844d159a) (w 0x2a8417b84fb03b6 0x12e41e281b30262 0x23bc2b888db0ac6 0x2b401b813f008e))) (q (q (w 0x11e14f801119f6 0x20b2037c06f0345 0x10a404d40dd8846 0x34c40cd814e8137) (w 0x6f46ac806f0136 0x33e406d80ad078a 0x4467d8291008e 0xde445489e680df)) (q (w 0x173423d84650946 0x15dc267841b014e 0xdc1fe806f0ac6 0x69c126892c827f) (w 0x101c05c8049002e 0x26b413982711726 0x17f431088bf14fe 0x22bc2c586b90d5e)))) (q (q (q (w 0x1bc2b18567027e 0xc3c05680370522 0x11c67c80db069e 0x20f2037c01119f6) (w 0x1a6471e8d591146 0xba426c82891a62 0x18dc338819f059e 0x101408a866b117e)) (q (w 0xdc2b880db13a6 0x87c67540b98b96 0x13ec7108aa504be 0x106c46b81db1396) (w 0x158c25c83c50172 0x23bc2b885cb11b6 0x33ec67c806f19ee 0x11c0568011006e))) (q (q (w 0xb6c16c8c4680df 0xe1c5e282ca8173 0x1704042813f88be 0x172c4e580b90323) (w 0x1bc01b88ef0ae2 0x170409f85be8337 0x8c403f81ae827f 0x12f40ec8ab5040e)) (q (w 0x2e425c80050dce 0x1bc01b8561027e 0x92209fc41b0336 0x36ba0cfc30b129a) (w 0x9400f807f0342 0x146bc876b0d0e 0x17342b081471576 0x1bc1fe813f0b8e))))) (q (q (q (q (w 0x106c0cd83d3008e 0xc14278401f806e 0x19940cf84090ff6 0x9ec0eb85f70f9a) (w 0x4542318c4114fe 0x16ac16282c703f6 0x36c1e285c70b5a 0x35e43b585590af2)) (q (w 0xb3c65882e8827f 0x45408b82c70ba2 0x1cc31b85fd14fe 0xc2c20482490cd6) (w 0xf142e485410ff6 0x36c3f987690f7a 0x1dac00781470e42 0x23b43e6419f9af2))) (q (q (w 0xb2a09fc13f033e 0x11a41c085b900ae 0x298a02bc13506c6 0x4fc002419f88c6) (w 0x66c39f8799003e 0x2b400880370836 0x310200fc06f008e 0x2f2c636876b0d86)) (q (w 0x2f3a0d0c0051af2 0x1c40d08005027e 0x19ac08a85fd135a 0x1e6406d8b9313a6) (w 0x2b400880370e7e 0x7c1e2806f008e 0x18dc08a8972827f 0x2e4c06d866b13a6)))) (q (q (q (w 0x17041c380848343 0x13f427d80b90606 0x6420dac5cb0ae2 0xdc03785cb0ae2) (w 0xa9c60480968323 0xa240c882cf0172 0x12e41f481b5190a 0x4fc477819b11b6)) (q (w 0x4401b83c5003e 0x1bc02383fd015a 0x25e29f89e6803f 0x279c0d68027109d) (w 0x13bc19f82f7042e 0xdc2b284b9012e 0x25e19f834905ee 0x15dc43f87f5032a))) (q (q (w 0x4fe01b85650972 0x2e7400280710d39 0x170c3a18a03058a 0x137401c81f68323) (w 0x17240ef87050512 0x16b405c8dc705d2 0x195c3178191059e 0x1f3453f85f90be6)) (q (w 0xd441ab81150366 0x1194233821714f6 0x11c39f806f015a 0x159425c80110f32) (w 0x23342b185770606 0xdc00f887f0fea 0x64670381628173 0x12e42b1819513cd))))))) (q (q (q (q (q (q (w 0xbdc01b801f0aca 0x1205cc38d0172 0x85c0d9819b841a 0x65401b85650972) (w 0x159425c80b90f9a 0xdc00f887f0ac6 0xe404c8030803f 0x128c22c88890382)) (q (w 0x17241bc81df09c6 0xbdc2328c470366 0x279c1ef8c1f026a 0xe625c85cd08ce) (w 0x443698ddd0e8d 0x35e401b85650972 0x7c148800500de 0x2e614887288133))) (q (q (w 0x108c36e8ddd0365 0xb1c2fe8b24836b 0x22bc2c582cf0d72 0x6d60028d79036a) (w 0x233c3c683ad1061 0x6d62c283fd036a 0x1ccc2118dd11061 0x2b40088099036a)) (q (w 0x159401c84b90ace 0x158c26785790aee 0x1bc00f8585071a 0x65401b83fd008e) (w 0xdc2b185650972 0x307c2d982c68073 0x22441134099800a 0x6d639982e9032b)))) (q (q (q (w 0x1e343f080db1be9 0x18d445f888f044e 0x11bc0da82e90c5e 0x2b400880991266) (w 0xf1400f806f008e 0x26601c847b08be 0x13fc02184e503ed 0x16cc50285610b92)) (q (w 0x31b416382db0b72 0x22fc200830b0f26 0x89c309867101b6 0xf8c2fd80b90846) (w 0x4401b80990512 0x16140378047015a 0x117c23783c5003e 0x10e01c845d08f6))) (q (q (w 0x1e446738c8b0341 0x7240e181c70e6e 0x120c23d80430606 0x11c1fe80ad0022) (w 0xf1400f858500de 0x10e01b803907a6 0x74a04cc27f1359 0x137c204860d0616)) (q (w 0x2dc45588bf0bba 0xba44ad862f0352 0x1d408a82c7059e 0x36c4d68a7f0092) (w 0xbd426183e0816f 0xdac0e9860b0c7a 0xb3c12682390606 0x1024174801d0616))))) (q (q (q (q (w 0x199431784df157e 0x17dc2f9881f0bc6 0x109c20f80db016e 0x222436b401d8342) (w 0x1ed437a87b30b9a 0x6842148423003a 0x7c03780ad0a9a 0xdc01c83d3078a)) (q (w 0x2224369401d8086 0xff4467857b04a2 0x185c3c641b58f22 0x22fc58286710b9a) (w 0x6d62c281b50802 0x1433a897110c5 0x6f66cd87470c2e 0x19f4418863712a9))) (q (q (w 0x6f40ecc617075a 0x7de2e68e3a837b 0x1b4a0dec1bd0f1a 0x233c2bd81fb813e) (w 0x16141fe81bd0473 0xc2c3c983050f22 0x743c88303036a 0x7c03780ad0022)) (q (w 0xdc01c83d3078a 0x38ec3c9401d8086 0x2b458284010616 0x10c01c83c5003e) (w 0x7945b641b58022 0x1d1c200858d132a 0x19d46bc88bf103e 0x1e3430b80050ce2)))) (q (q (q (w 0x440da85c70b9a 0x7c2c2806f015a 0x4411c8039078a 0xbec00f858507fa) (w 0x45423441b5803a 0x17f46bc8a7f06d2 0x2b4204866b000a 0xe41e2838d00de)) (q (w 0x36c00e82f70086 0x372440c41bd836a 0x8e627984230b0a 0x128c1df8e3b0dc1) (w 0xc2c182841b0472 0x1ae42fe80b68473 0x6f417582390b12 0xdc56585670ab2))) (q (q (w 0xf1400f806f015a 0x7417b80430072 0x37743ac401d836a 0x1f840028d790dba) (w 0x108c00e85cd009a 0x6d40d0801f00de 0xe41e2806f015a 0x2de30b8732803b)) (q (w 0x2c5c45f85cd0ce2 0x173405b41b5880a 0x6ca05bc6711606 0x142798d7910c6) (w 0x159c40f85610b1a 0xeb430b88310cea 0x1b320dec5cd0e66 0x76411cc733013e)))))) (q (q (q (q (q (w 0xc1463881bd0e6e 0x166c05b88bf0802 0x2de1e2838d036a 0x10a421182390dd5) (w 0x743948737016e 0x1bc02380ad0022 0x10c01b8039003e 0x79403f878a803b)) (q (w 0x1e4c0028d790e8e 0x1014182830b018a 0x185c33888bf0802 0xf14662809f0f1a) (w 0xf8c3c880ad00de 0x7414880390b0a 0x27c4678011003e 0xff41488791198a))) (q (q (w 0x7c00e858507c6 0xecc251401d8022 0x150c53340398b9a 0x1c41b7831d073e) (w 0x108c03780ad135a 0x7c2c28011119e 0x17cc49c404387fa 0xf4c1b187590086)) (q (w 0x228c23384691712 0xe42fd806f015a 0x4421180370836 0xc52021c01f0b0a) (w 0x2ec20440b789a6 0xf8411d80b7816e 0x176432386ab0c22 0xba412686050bc2)))) (q (q (q (w 0x3c40f86650c5e 0x22d43ac85f70be6 0x45409a8a7f118a 0x233c2fd80db0086) (w 0x4401c87dd0eae 0xacc1fe80ad0a9a 0x108c20d801d0b0a 0xdc037801f084e)) (q (w 0x1f7c2e688b68087 0x1bdc04f86d88177 0x108c05d80430f82 0x10e00e801f0852) (w 0x173458b8b0115b1 0x93445741b581b6 0x158c02485670c2a 0xf144d68abf002e))) (q (q (w 0x2c5c58088ab080e 0x15341168b03160a 0x1bc15980ad006e 0x28e20dec0db003e) (w 0x1f040d083c51c6e 0x443c48943036a 0x7c2c2806f015a 0x29fa0dac043003a)) (q (w 0x159c08a858b1052 0x6841e2856308ce 0x7c03780ad006e 0xe8c0e741a18086) (w 0xd5c25c88310606 0x158c23285650ace 0x3fc46d85c7036a 0x7c0218e37006e))))) (q (q (q (q (w 0xe8c0cf41cf815a 0x15c41882c70e8e 0x15e2e385670b5a 0x20c406e82d50761) (w 0x1a8c3a340dd915e 0x67e1d18d9d0da6 0xb542f084f71c59 0x22fc40f82e90b1a)) (q (w 0x19f433886750c6e 0x12e4268819f1066 0x73c1e280570ac2 0x6843a2878f0e1a) (w 0x7400f80ad0022 0x236c2e381b50086 0x15e0378147006e 0x146bc820d0e8d))) (q (q (w 0x7665c08560839f 0x73c11cc4b90f26 0x1bc01b8675103e 0x73e008801f0522) (w 0x273c55588850e8d 0xe8c0cf86d31b3a 0x15c14881cf093e 0x442e388db01fe)) (q (w 0x10c00f83fd015a 0x127a02bc037036a 0x76207fc2270762 0x1e4c07f8675103e) (w 0xa5c05680370972 0x16140378147193a 0x443c787450f0e 0x10c71d801f0522)))) (q (q (q (w 0x14fc5c3419f80ae 0xdc2de838314c6 0x2b40cf80dc839f 0x1e3c3a287870086) (w 0x73c2b381470e1a 0x228c08a822d0e8e 0x440378d9b003e 0x7660da805706ae)) (q (w 0x67c565856701b9 0x1e1c3a2878f0e1a 0x10c00f80ad0022 0x15c0ec806f028e) (w 0x2c5c17781bc81bb 0x15c06e80db0522 0x15e021801f015a 0x37600f82910341))) (q (w 0xd5c08a89f90119 0x2b7a046c46508ce 0xd5c451839b022a 0x10141828c8913f2) (w 0x2c0404683c50802 0x2362e683fd160a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,174),(4,1026919682631073927),(5,71939498793112199188775054),(6,9664807046),(8,15704973490),(9,8296332496021207130562548075782162),(12,161635054706711),(13,846849518089030855946956030024),(14,128654806540367),(15,128654806810711),(27,1982698),(28,73450877644759643297874127),(29,2097359),(30,133053390495882),(33,8634067116276599939103),(34,62871522074282909435568268),(35,128654807130199),(38,141302277398624),(40,3579064710502537543712),(41,842269348257276049),(42,7896138809287613046923),(43,8634067116277136810015),(48,936862533691736203),(49,133605830910133),(54,15705219250),(55,128655344156759),(61,113809185431582),(64,1053965470590550049),(66,136905507045564),(70,170630409955612620378695311958843232001458394775158815),(72,9445849987104839786635),(75,579424855274820792629417550002),(76,281384922989241347832020821767123728593132939672543259),(77,56219515116004345651650585),(78,77380403094360100364189875),(79,125359426314385),(81,66800826086393288456257672),(82,1094503366808756402),(83,8634085150472828559449),(86,15704932385),(90,465561775529117575319551556915063255744546),(91,465560446118540486866688387123565201350662),(92,819742001720664094),(93,15369732192),(97,842273747377578119),(99,16241279009),(100,8634013077483413053473),(110,8634067116276465459231),(122,1121499123834839191),(125,123709554942105),(127,479137679226598750741375585770604236898333),(144,9445782428162291474585),(146,633891795498697401952519798809),(148,73148683074331435402330226),(156,128655343976476),(159,74055340505019114371563640),(160,25942769225122153660684405521167855158816384720922),(161,1013428126947156118),(163,12550815901),(166,8929282602947281887385),(167,15704998032),(169,118210990121095),(171,927843784329928762),(178,26297162157915291007500302),(179,7933045816479983018122),(186,10551929455767118389273),(188,3579064710502268796942),(190,4464630027627306311705),(193,846779546028187782),(200,29319366044502370287796238),(202,11843354684208932642848),(205,15503843463),(209,15101198496),(214,11208310918),(215,11476746374),(216,102266998014131),(217,15234842758),(218,8634067131675735416863),(219,130855239532679),(220,11342528646),(221,8633796889857355726954),(224,123709018022039),(229,17248731222),(231,5192901044004276841310722389852295),(232,1157554310743449739),(233,161635054706694),(234,136905506963666),(237,136905507012824),(238,133603213631566),(244,1058472916629209118),(245,1094503917638443174),(246,133606368092373),(247,932356186829086859),(248,123155906789409),(251,1892577),(253,1026944422313664566),(255,1071985915675910286),(256,123709554925713),(257,1071985919098577069),(258,129206576603278),(262,127007485976711),(263,134156191015117),(264,589330189346754624697291604139),(265,133056813514957),(266,1053944578930204810),(267,128657626120331),(269,136904902672565),(270,9445791435910295158939),(272,1058471271925932171),(273,1058469622255919319),(275,12987052816778924843040),(281,1035928528602734689),(284,7626787720562767543700477409165366),(285,11289920815357093109778),(286,1089988770118361227),(290,102266796671155),(291,133053122248883),(293,12987052816778589233184),(297,1058460275534569670),(299,616567590146598210915469172888),(301,9187573052074433667251),(302,140752253788339),(305,86446829980387436459712538),(307,12987052816778589241376),(308,1058470170803527855),(316,125909115060257),(320,17248338062),(323,113811198910599),(326,1153050711988478109),(330,788217356300263559),(341,5030572426815351926442546225660040),(342,87971601784967),(343,770203506942501000),(352,2040039),(363,113811198918795),(367,141298989580430),(370,1693488158186725437),(383,16712024291),(384,140751784083610),(388,1071959527396614283),(390,1121499123901980838),(391,15704997989),(392,1117015867454570701),(393,71939609680763667063554191),(395,12027736550504451858438),(396,1094493471136932041),(401,13893034119),(404,9150422813659485626426),(406,1157554312287051915),(407,8486470663288824971398),(409,123159127916625),(414,71939646596776410226499790),(417,3579082729847909711904),(423,15704997955),(426,1486246156249423882),(428,103916332564659),(429,1117019163707097185),(441,141299459285046),(442,4021867640762111950914),(443,1271282688770091462077457424766480533688680471),(445,1121529913650462902),(447,436942666012363546083359398864183630397472),(448,8781677113613797769358),(459,74962330098709956113629384),(460,9187505493130878361745),(466,1090000867967975594),(467,141303015923851),(468,3579060206902842753046),(469,1071970522513064071),(474,1026937277300465809),(476,1949921),(480,1958095),(483,125359158403281),(484,71939498977782876071387278),(485,1062978719843836079),(486,1522279351851835410),(488,133605092925618),(495,123708816973997),(496,113652751966364216383176756),(497,136351656902713),(501,8929278091649797537930),(504,633900564749405747211666915480),(507,133606300901530),(509,123709823721632),(518,15503646887),(520,972895731106586825),(536,1958119),(539,1121521666105204940),(549,824246703410585742),(554,720663361889624199),(568,123314123386407213708361757),(570,30226576963107594317611036),(576,7859033637662647066764),(581,1153042464644882620),(582,9187505493131415257245),(585,125359158263965),(592,175934276075552),(599,74962182506741865060286606),(600,12550758539),(601,194621209395299),(602,16242262243),(604,15705358563),(605,16242229475),(606,16040878255),(608,14094147738),(610,9445759910159926370449),(611,206716307021912),(623,11437373169657520111647),(636,1621361843598311496),(643,136355079848104),(645,9482743473603058524335),(648,127005875388566),(651,3579082724901047025696),(652,12617969311017995788313),(658,8670902060383414247575),(659,129207784300683),(663,1121529913180627159),(675,129207180583113),(677,14362787926),(695,1675403390463148084),(698,136903694860366),(704,12282290311),(705,1117027414004367540),(707,8117346603139205382289),(711,1089973926376087722),(712,1094477526070321287),(723,224308023345210),(724,927828394858102817),(744,14351864145614343323654),(745,71939572733228475556675718),(747,14647012050793696149510),(748,213311967100962),(749,34458075469069042502090770),(750,14942159955973048975366),(752,224856839192610),(753,3449143),(754,3481969),(755,3514655),(756,3547451),(758,3547417),(759,12550774955),(760,3416349),(761,3383583),(765,1117015865104793657),(766,3547423),(767,216060746170402),(768,217710953578554),(769,219909976834106),(770,222108060123170),(771,788217906391629963),(772,162184676409378),(776,3186995),(777,61056435924611024069853206),(778,282270278373146871828672757766),(779,1585320401054588960),(780,2892087),(781,29319845686869884500394006),(784,3547447),(785,1040445325121503367),(786,140754200338648),(787,1040455772226838663),(789,9150548930945954291766),(790,9262121027),(795,3547457),(796,3187015),(797,12322888959833724805134),(799,1058459725644046478),(800,14942313105852063088706),(801,15052993570294320398402),(802,3285347),(803,3318087),(805,3187019),(808,3318099),(809,1040450275608019079),(811,3481935),(812,3514703),(814,3187027),(815,86870680715294),(817,111611974123661),(818,3449175),(820,3514711),(822,968389381894381703),(823,126453099315302),(825,74962366992199753001402566),(827,3984965147614729855008),(828,8781690624412680052871),(829,1040450275608510671),(831,133050169081970),(832,66497856869826268782346380),(834,11208417418),(836,3481959),(841,1058448728514674830),(843,85771169087516),(847,129206576603271),(848,6383294111765278867592),(849,1040445877024596103),(850,128652122570858),(851,127248408177052279909048358),(854,136355885244595),(857,16376406204),(861,1058442130840871051),(862,64325322956818),(866,1441218407722090521),(871,17181794535),(879,123709286916303),(915,136355079921832),(928,36574286156395326617550880),(929,129757473374396),(931,100064820248630),(933,102263843504186),(934,102266997989527),(938,963869287847886934),(940,123154564431968),(943,14362001441),(945,1117015863091470423),(949,136348703965304),(951,819742553087795254),(954,13557522589),(957,788217906391629969),(961,131407076417743),(975,9150593984536695742522),(1012,1035926881885814886),(1025,133605160050886),(1027,1504255607157899334),(1028,7932924206644854997131),(1029,136354273886236),(1030,63169953139549035506647062),(1031,1071970524325290126),(1033,3383655),(1035,2213861508018545573910),(1036,1117019166458323040),(1038,130853293572238),(1039,3449209),(1040,3088705),(1042,1094503917638443206),(1043,1026940026482163865),(1045,13892706439),(1046,36574286124867380446691360),(1048,36574286124865180886564896),(1050,1693419988130259032),(1052,1067478470241165512),(1053,36573991003987097997140038),(1056,77379665184062552889598097),(1057,129206509445262),(1058,129207381934287),(1061,133605428486346),(1062,1026940026280878283),(1063,71939498959765728715653262),(1064,6752269527285920596103),(1065,3984965138268276998214),(1067,140752589619408),(1069,8781713157803979694219),(1070,8523364145385708797982),(1072,123155906691105),(1074,12013617286),(1075,1013406134097330321),(1077,1396182408629731366),(1079,13892706443),(1080,927841585306673206),(1083,914316493377355804),(1087,136905506832562),(1088,6715331001493094449206),(1089,968361891486449817),(1091,9445759910163886178464),(1092,9445759910164154228881),(1093,71939757259213806973010062),(1095,3514721),(1099,6862904954082770862138),(1100,1026944424595808416),(1101,1058448728716075162),(1102,1026944423991443609),(1104,125359426871496),(1105,13893214362),(1107,140752857809052),(1108,1026944424327389391),(1109,3383607),(1110,12987052816778052313120),(1111,4464634531777025081376),(1112,2629943),(1113,2810167),(1114,16926990787607296603275286),(1115,17181745372),(1116,1013429227398774944),(1117,1292580927314640918),(1118,26599578080260235488083990),(1119,3383639),(1122,26296202859679909463449626),(1123,26599578134329822517215302),(1124,74962330103213555741040855),(1126,15302631624),(1127,9150593984536427307062),(1128,2892119),(1129,14315123807345938333762),(1130,17181745340),(1131,136905506881720),(1133,16309330098),(1135,102815008735374),(1136,1842036575736143906),(1138,1071985916481233062),(1139,842269348257251467),(1140,129206375112879),(1141,932341340804694166),(1142,17181565103),(1143,136905506963634),(1144,117112015798416),(1145,1071983717189542030),(1146,3383631),(1147,3579064710502537232398),(1151,2941271),(1152,1099011915513651410),(1154,828762948495392906),(1156,1089973374874959933),(1158,65289410557456870878118033),(1159,116560246309013),(1160,1094492917622554763),(1161,14362820694),(1162,1071970523318444171),(1163,8486340030308973068315),(1165,1040445877024571527),(1168,65289669010057027776749704),(1169,1544801199621603384),(1170,1508759207657734176),(1172,1071959527396843662),(1175,1693488165703065656),(1176,13872496542762679066649),(1178,8781587041617827709063),(1179,175934544478240),(1181,136349642858551),(1182,1094503917571096746),(1183,120960373448863),(1184,1026944424931295389),(1185,1117005969499996217),(1186,71939609680763667063554182),(1187,1071985919098314891),(1188,129206509420686),(1189,1008893737303072864),(1190,130853629116431),(1192,1693419987257720888),(1193,1040432681274515591),(1195,125358420082888),(1196,1026919683100868776),(1197,2213861520664204410902),(1200,140753327849653),(1204,8781686130709462900941),(1207,13892837519),(1210,1071983720075436198),(1211,972895730905194646),(1212,133605092835482),(1213,3449191),(1215,1040449725315760270),(1216,1026944424931434711),(1217,118211594215559),(1218,8412710711340798935190),(1219,8412710711340798976150),(1220,1026944424662982860),(1221,968389382498336903),(1222,1121521666642092236),(1223,8781690634858376061063),(1226,113648177664763678119362614),(1227,129207180632271),(1229,932356186829086879),(1231,151046518514938761147261861910),(1233,1157558709729771698),(1235,72241730450702581410390176),(1236,1094477526070542490),(1238,10551929453568162258958),(1240,15973146759),(1241,1067478470241116360),(1243,133605160050838),(1244,55497419007051623021921723318199173186),(1245,15772262554),(1246,133605831188693),(1247,133605831123098),(1248,129206576603334),(1249,123709152272538),(1250,12986944727638752886809),(1251,1441184320109936669),(1253,1153058410180837545),(1254,118211594494102),(1256,1292581477406097430),(1257,26599578134303431016529942),(1258,141298653855886),(1260,102816485294234),(1261,14094540954),(1262,6973675491067398676618),(1267,1053963273178300620),(1268,26296202859679909463449614),(1269,113812004266123),(1271,103366643826847),(1273,3579082729849184927758),(1275,29319698144468883111936022),(1276,1026944424662892697),(1277,96218677100583),(1278,15054083459546891345990),(1279,1292586425275514912),(1280,10551803340134145040406),(1282,819754099772031030),(1284,1040449725517127830),(1285,113811198918798),(1286,1071971074416271499),(1287,12550750365),(1288,130857656139981),(1290,1099011914909311159),(1291,133605831155925),(1293,87971601817742),(1294,1058449279075868826),(1296,1544765462205054998),(1298,16926990841650492131721238),(1299,1612355193965133894),(1300,29319698112917294823981078),(1301,1657384043480358991),(1302,26599578080272879938953242),(1303,1089992070465708237),(1304,61057026490673648194666635),(1306,1157554312018518155),(1307,133053592027315),(1309,299610809205066857429355151382),(1312,1094503917571219669),(1315,1585320401323024416),(1317,4464575989931013570585),(1318,4464580488581496635424),(1319,13872496536165005320217),(1320,1544788004408262687),(1321,3579060207452397428761),(1322,633900261816929525609371271320),(1326,202324166148200),(1327,118761685926023),(1328,7674768860558251925640),(1329,1071971074416656519),(1330,8781618568468245332103),(1332,13892722831),(1335,77380218563864019139518618),(1336,8486475169637500305608),(1338,113811198918815),(1340,16712057057),(1341,15906521293),(1342,1089973926376063130),(1343,10551929453568162258970),(1346,1040449725516931207),(1347,24181431311140196295327758),(1349,9445746396615620690065),(1350,73148793777319922036564137),(1352,73450914556265487358607560),(1353,71939646596776410226475208),(1354,9482666909659339022471),(1355,9150675054829426393177),(1357,71939646596776408078729384),(1358,136905507045596),(1359,17181794511),(1360,1094500067199631499),(1361,129207717478605),(1363,1089973376687325334),(1364,23879015370781403396653070),(1365,932345188155777078),(1367,134705946730703),(1368,1153055660730712267),(1369,12322888965331752706122),(1370,127005338452137),(1371,71938761044950287895281718),(1373,1117015867252736089),(1375,11437373169657520209951),(1376,87971601760395),(1377,12618009843415447429145),(1378,17181761743),(1380,9187532516379252588744),(1381,1153055660730712268),(1382,1121521666105114777),(1383,8633923006042299809964),(1384,1153045213423575185),(1385,117570471175457090184601610),(1386,222109201236019),(1387,8782872670736649887936917281169430),(1389,125358420066458),(1390,1071983711954198567),(1394,972895730300936330),(1395,14764630043),(1396,1089992070465749194),(1397,8412728726838752960665),(1399,16712032487),(1402,1094498968359354550),(1404,133605831139506),(1405,8670811983991410868358),(1407,130853629149339),(1411,824246703410520199),(1413,1153050711988592813),(1414,136903963140277),(1415,1094498968694898870),(1416,8929066404873044705419),(1417,1071985915675795595),(1418,1071957328373334151),(1419,5192841588725366258009208676155414),(1421,134156727894231),(1422,9150648031032437604531),(1425,14764630091),(1427,13208337187768711700559),(1428,968389930576674995),(1429,77379665184064755671400655),(1430,118211594018951),(1431,827042477460455760500823244872),(1433,1071984270166999079),(1434,8781690606818346254471),(1435,1819520776622514210),(1436,2744641),(1437,9445849991503624765657),(1438,136905506914492),(1439,113811198886023),(1442,129205167054990),(1443,1071952928112197766),(1444,1094504467595583690),(1445,1008893738108371040),(1446,133605831139541),(1447,133605830860978),(1448,8781690629910171271334),(1449,103375628089503363965288518),(1450,130305953980587),(1451,8523368657784717525126),(1452,113812004135062),(1453,1040449725516685447),(1454,87971601719435),(1455,73450766964290252902662348),(1456,61146942240142593863819813062277922882),(1457,1071985919098740906),(1459,1040456873080971463),(1460,1094492920508293259),(1463,8781695141207319634086),(1465,1071983720074961031),(1467,130857655820427),(1468,13557293213),(1469,968374535870177414),(1470,1089988771125354635),(1471,963870386017198219),(1473,36573806509514315025088537),(1474,133055739773139),(1476,1094500067468443802),(1478,1121529913046163639),(1479,15772115115),(1480,1958123),(1481,12617969311018801094687),(1482,2097387),(1483,7600896314770914394139),(1488,1089973376486047912),(1489,102816283967647),(1490,788217906391597191),(1493,8929061901823173116039),(1496,810742502202261534),(1498,8966189605742276296870),(1500,833262149740863630),(1501,8375664084311025746090),(1502,87421443252359),(1504,1153055660730450092),(1505,1099009716422934699),(1506,130307833036971),(1508,1121529913650503862),(1510,11745353871),(1512,9150287705671201398812),(1513,1153055110035316924),(1514,837756402579759239),(1515,1053957775351300234),(1517,968370137823658119),(1520,8744783635362990448843),(1524,716156463526002742),(1525,7600878270131204579382),(1526,7969961829223346978968),(1527,1071952929924194439),(1528,788216805940387870),(1529,788223404419457159),(1531,1026944424327389329),(1532,120959836332171),(1533,129207381500043),(1535,71031291772857638706069642),(1536,990907379225968796),(1538,120960373448861),(1539,1094503917571219657),(1540,963870386419859479),(1541,8597218685024632193230),(1544,130853629116555),(1545,8412728726839155613899),(1546,17181794479),(1547,8781708650356396998798),(1548,1071959527396728971),(1550,846779546028163206),(1551,17181761711),(1552,10335526995),(1553,9445759910160127729818),(1554,77379665184062006355394720),(1555,534846318737317434148089176200),(1557,130853629026443),(1558,9150657044280012767398),(1562,828762948495466634),(1567,1117021365884239977),(1568,1116991675178483832),(1574,1693419988130259000),(1575,129205234262191),(1576,133605160050823),(1578,120959836577949),(1579,129206710657163),(1581,113262180851790),(1583,70730720759141332610760839),(1584,101167351849095),(1585,127005942538415),(1586,1058470170803429546),(1588,129204361707675),(1589,140753327562933),(1591,589329282504815960585776996486),(1592,8486430102296889712670),(1594,133605092581515),(1595,968361341193633816),(1598,1026919682631098536),(1602,136905507012792),(1603,15704998003),(1605,74961665921321318558793817),(1606,1094500068206264470),(1607,133606300901577),(1610,633894217187840460212910923921),(1612,102266796138550),(1613,1441218405239021600),(1614,1116992773615460380),(1615,188022327369750),(1616,15973269646),(1617,15973072935),(1619,15973302414),(1620,15973302427),(1622,13892927630),(1625,129205234262170),(1626,129205167079578),(1629,3210003715043029680153),(1630,1071957328373555342),(1632,15369650290),(1635,136351656837177),(1636,101167351808134),(1642,55617266144289887205113992),(1643,8117382631936224346265),(1644,282270278483854357868694290438),(1646,85771571437601),(1648,1116994966062047287),(1649,13872496536165609562167),(1650,13208332681419566997542),(1651,9150404814659709632569),(1652,103915124400186),(1653,1053944579467083944),(1656,128656686399566),(1658,113648177664765879021682744),(1659,136355146842232),(1660,128655343992862),(1661,128655344189494),(1662,133053390503966),(1663,86871619936289),(1664,106394622638973019944091680),(1665,9150422813660022513722),(1666,9187573048773214306472),(1668,128658297012326),(1672,1022435325195247754),(1674,1116978477548183583),(1676,1040450275608486038),(1677,1026919682631073959),(1678,8781708649256549695622),(1680,824252750724522122),(1682,129206508961863),(1683,12483428467),(1685,8929282598548227899470),(1686,102264782872600),(1688,128655343943704),(1691,10551803339584254976022),(1694,188030850195478),(1695,8634040080387332194393),(1697,129205167055014),(1698,6789226075724599992455),(1699,9150625516330956480680),(1701,601709891971126391395910795464),(1702,126456320385126),(1703,133055940870240),(1704,136351925076083),(1706,711644616420237345),(1708,128657894359136),(1710,134704268812442),(1711,129204361502859),(1713,113811198795915),(1714,1071985919367012491),(1716,837753100084658209),(1720,1026931779137937547),(1722,128655343829126),(1723,123155504037921),(1727,8670987641971212140682),(1728,702637417165496353),(1733,1099002014942339227),(1736,932341340804563078),(1737,1089988771460898955),(1738,65289853522512868277403784),(1740,1116993323573264518),(1741,120960037904523),(1742,1071977671553573003),(1743,7674696810111240904840),(1746,7600743172038122463310),(1748,9150657044280012521606),(1749,1950091078002802717),(1750,130857656164554),(1751,65289816399338940839149704),(1752,6973707028360491966619),(1753,85772108693537),(1754,118761685377159),(1756,1013412181545558074),(1758,123155906756641),(1759,1053965468711075873),(1760,85772107784223),(1762,968372336846889098),(1765,1058446529491222663),(1766,1153045213155106961),(1768,927828391167139870),(1769,15973302438),(1770,86871888822305),(1773,1040450275608043655),(1774,127005338247303),(1777,102816082649222),(1778,96722847061618768717742112),(1779,77379665184064755402530961),(1780,1117015863494377505),(1781,1008906382692761633),(1782,1958115),(1784,86871888756769),(1788,87421443293329),(1791,15503655095),(1792,1441278886632980512),(1797,127005875364010),(1801,8929296084604139159666),(1805,1950076232918024206),(1806,86749873281173826889318425),(1811,1585388571379499040),(1813,12282306727),(1818,129206710821018),(1819,10588976087196414443552),(1821,2097383),(1822,9187573048774825017497),(1825,1153046864033161361),(1826,11806974655902626807840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2454419 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c2a185b7159d 0x1d1c0358a63039e 0x27e41ab8d9b07be 0x51c04683e3013e) (w 0x1e342e680391152 0x6d402b80bb01ba 0x2b400880370086 0x7c2c2806f008e)) (q (w 0x14fc11c404380da 0x12e202bc011006e 0x11742b2806b9c76 0x1b4a046c043006e) (w 0x23206ec80f1556 0x15c06e845d1346 0x23341138675103e 0x1e443c488cf0f1a))) (q (q (w 0xff40568011006e 0x11bc00e801f0b0a 0x26202bc04308f6 0x19ac3d985fd0c42) (w 0x11745c989d30c26 0x159c2b183c508be 0x2b401b854d0b16 0x10c23d806f0566)) (q (w 0x7c02b829101b6 0x12400b8cd8811b 0x29fc55f8d3d080e 0x188445f82e9135a) (w 0x1ae435786370bfa 0x2b401b854d011a 0x36c03782b307fa 0x5e00f80570522)))) (q (q (q (w 0xb5402480150c29 0x26b453f84df157e 0x18dc2fe862105d2 0x15942d5806a802b) (w 0x1c4407845d0ac6 0x15c0568037135a 0x5c21187df119a 0x126021847b003e)) (q (w 0xf8411d8003016d 0x176432386ab0c22 0xba412686050bc2 0x178c31784df157e) (w 0xa4406d85f70be6 0x12e42dc856080d7 0x12408a853f058e 0x19ac35c806b14fe))) (q (q (w 0x1ecc3ab8717002a 0x5c21184270fba 0xacc05680370a9a 0x121423d801d00de) (w 0x7c02b82910086 0x89c00a867c802f 0x5c3d787c10e26 0x11ec24280570522)) (q (w 0xdc2a6804308de 0x7c03782b3015a 0x22c44354017803a 0xb5412784d305d2) (w 0xf145a9856f0036 0x158c31c865d0d52 0x159c469864108ea 0x162c1b883e50676))))) (q (q (q (q (w 0x1ae4113849f0b1a 0xdc2a6866b0cfa 0x1cb4394801d015a 0x11c00b80b90e6a) (w 0x10e00f84230022 0x1cd4396872301fd 0x1af443540498846 0x101400d80d509a6)) (q (w 0x19244fe83c5066e 0x162c2b385e10ac6 0x19d445f881f0b1a 0xdc16a80490ce2) (w 0x1c8c394806f0566 0x1884211801d0e6a 0x2e4021863705d2 0x44023801f002e))) (q (q (w 0x1ec427401b815a 0x27e4181819d067e 0x2b141e0873712d2 0x11ec01c88a90346) (w 0x1c1c00d87330b9a 0x5c39b872f028e 0xff401b801d00da 0x158a00bc06f008e)) (q (w 0x162c00dc56707aa 0x5c2a586af003b 0x2be200fc0370022 0x9bc0e984d10972) (w 0x15342ff85db0c16 0xdc00880170a96 0x22ac0af80d101ae 0xba416a801f0be6)))) (q (q (q (w 0x207c00e401f815a 0x5c2a5801f0c62 0x6ca00ec0370022 0x57c0628c8d026a) (w 0x17f457c801f84c6 0x743d184c70d72 0x5c2a588db015a 0x22ba00ec0370022)) (q (w 0x152c05682d30036 0x6e01b8011002e 0x4d401cc32b0365 0x57c0628c8d0832) (w 0x159c2c586b90bfa 0xf5457c85630972 0x2b400d801d0f0a 0x4400b854b11b6))) (q (q (w 0x2942a5401d806e 0x10e01b8011002e 0x176c305800303a5 0x106c02140038bfe) (w 0x98c0d9401d803a 0x32342f38af9026a 0x1694062861f0e92 0x1d143b088b510d6)) (q (w 0x2b400e81a9034e 0x4400b854b11b6 0x2d6c0d9401d806e 0x110c41388cd1b36) (w 0xf5457c80430972 0x236c1f1829119f6 0xdc00880170a96 0x4d442e40478b0a)))))) (q (q (q (q (q (w 0x1261ea8c8d0832 0x1884139800304e1 0x122001c7350e46 0x27bc3948003018a) (w 0x1062001c4d10a9a 0xe61ea89110072 0x34c407e80af0bb5 0xe406280e304e2)) (q (w 0x33ec1878cf90e92 0xb542f686210006 0x162c45786b9059e 0x12e420d85670036) (w 0xf5457c80430ac6 0x152c46d80ad0a9a 0x7401b8011002e 0x130409c4003808e))) (q (q (w 0x6cc4f781310037 0xe445780ed059e 0x158c25c841b0ace 0x2b41ea8af90086) (w 0xdc00880170a96 0x85c0d9401d808e 0x33e409c8263090a 0x152c57c83d519f6)) (q (w 0x12601b8011002e 0x51c383801f0e19 0x162c35c85fd0092 0x10c2b1841b0ace) (w 0x236c05683d515f2 0xdc00880170a96 0xe001801d008e 0x212c04b89b30b85)))) (q (q (q (w 0xf5402188db07a2 0xdc00880170a96 0xb140b3845a803b 0x743b585cd0656) (w 0xf4409f88cd042e 0x12e42b1804311b6 0xf5443f8cf715f2 0xdc00880170a96)) (q (w 0x742d68e3a803b 0xf5457c85630972 0xdc00880170a96 0xe72001c003003b) (w 0xba200fc80f1072 0x18dc2f680fd0276 0x20b435c87170df6 0x130400e80ad0b16))) (q (q (w 0x11bc64680c50836 0x236c413846708f6 0x10c001811513b6 0x152c1ea85630ace) (w 0xf8c01b8011002e 0x10c4ed887f104e 0x236c001811507aa 0xdc00880170a96)) (q (w 0x23245f084688007 0x35a43d0401188f6 0x7616e8182802f 0x30b2021cab50009) (w 0x2e439f404783e6 0x15e67087848093 0x250c3e38c4d0f99 0x2cf410f8a9c80d7))))) (q (q (q (q (w 0x1be479800480db 0x12046c9ff02c1 0xa4c5c140979822 0x29672280048133) (w 0x256a056c30b0801 0x2ee408740af8522 0x11a45c2846c816f 0x3461b18d708173)) (q (w 0x35613a88b30811 0x35e3c980db0e71 0x7240e181c71741 0x172c5ca803681bb) (w 0x86401e82e281ff 0xe942e1896100b6 0xd7429884831376 0x2fec01e405b806e))) (q (q (w 0x233201ec037090a 0x43e2e58485114e 0x1bfa09dc5cb1729 0x2b42028793019e) (w 0x145e68228827f 0x33467d8cf904ee 0x19c445f84051586 0x59e0018425138a)) (q (w 0x59c48983d51309 0xc17d846f0e9a 0x61408782f7178a 0x4ec23d8d590272) (w 0xfc20b3c0ff010a 0x15c42e58c85191e 0xbfc0ea418388f6 0x34c40c18167078a)))) (q (q (q (w 0x59e07f813b021e 0x59c71e82a30489 0xbdc09d80030436 0x121407f810f05f6) (w 0x31ac24282e282cf 0xc20c1c5cb0b76 0x9dc2368b4b1296 0x3140ea887f0a36)) (q (w 0xc2c0568407078a 0x1ccc3f087c10b92 0x1c5c0ba8aef0a8e 0x223c24d87a11ab2) (w 0x18bc31a85f3117e 0xcfc20d85cb01fe 0x1104489834b089a 0x35da018c28905d2))) (q (q (w 0x1bea0bac1731b3e 0xaa40ba80310686 0xd2c0c181bf05c2 0x106c2298345089a) (w 0xa24167810f08de 0x172c0b385bb18d6 0x172c5ca8d308063 0x27145ca8d588307)) (q (w 0x172c1748635111e 0xb3c23781750306 0x34141a683470512 0x16ec63585711396) (w 0x11ec0b382fb0b96 0x76c0878c8f1226 0x15d20bac0ff0062 0xa0c1c9c1075a))))))) (q (q (q (q (q (q (w 0x60c24e419d848a 0x60c59387e08307 0x18bc31a8813111e 0x76c279846f05d2) (w 0xdec256891308f6 0x60e4e0857501fe 0x367c0cfccdd0db9 0xa8c0ce818302e6)) (q (w 0xb3c23d8c8f02ea 0xd041a384fb0512 0x341417081db069a 0x31ac2b880311396) (w 0x43c17d85cb0b76 0x235a018c16701fe 0x43c0188c850692 0xd9c5b4403181fe))) (q (q (w 0x59e3bd8004821f 0x2e520bac0870da9 0x6cc2b241838b2a 0xf5452f836710ca) (w 0xbb44dc419d9096 0x120d0c38f06da 0x319400241a998d2 0x5244288cc8836b)) (q (w 0x33c417180d1028a 0x32427982450cee 0xdf41c18c8508d2 0x114456682a71ab2) (w 0x2a742968b3d08a6 0x9744ac89cb0836 0xc445b806d0006 0x32607f85710b96)))) (q (q (q (w 0x95c2348db10345 0x2b2425c837d0706 0x2a74642834909fa 0x25644e5852f167a) (w 0x22dc036800304ba 0x3fc2b885cb0062 0xa840d840c98192 0xc12e89590192)) (q (w 0xc445b80ff00da 0xba2018c13b0b96 0x2fac06b40c986fe 0x34620284011726) (w 0x31c206bc04d0fc1 0x2b2068c40101a2 0x286a07fc61711a2 0xce40a041458312))) (q (q (w 0x108c62889128283 0x173460a41498836 0x12341df83988313 0x373445084a88363) (w 0x1fc01986a0837b 0x26241dd8c94837f 0x120e7cad1184a 0x5dc38c41d38796)) (q (w 0x98408641d98e6e 0x15c44e542198222 0x2972116cd05043f 0x50424d42398a5a) (w 0x18bc33882e9093a 0xb4c2fa85f30be2 0x1b9c04f87e68283 0x1fd40c081850e0a))))) (q (q (q (q (w 0x92614c86e88477 0x94601b82410005 0x341212bc53b182d 0x235c10f862504be) (w 0x25d210fc5cb167a 0x12dc18f8c0715ca 0x12445e942618a72 0x1ba40c286fa84c7)) (q (w 0x61c0c0871684eb 0x2314399427784ea 0x151c181427b8f1a 0x14e45da427f932e) (w 0xa961ea8b2c853f 0x7ba036c06d043d 0x2d5c192821f86ca 0x29046038302854f))) (q (q (w 0x346c5f788648563 0x24a4118800304a2 0x5a2159c309168a 0x552162c07d01be) (w 0x30603280c104ca 0x55609384551435 0xf4c5ea84931089 0x1f82132c2f904ae)) (q (w 0xb1e3ea87fb04ce 0xb2e382817b0e7d 0x24d2171c3ab0009 0xa6c66a42f5804a) (w 0x70c0e38cea8537 0xbfe078898a85f3 0x2dda187c38d03b9 0x6cc29543158a76)))) (q (q (q (w 0xd8418a8b8f063b 0xc8c18780370a76 0xc5619181ae861f 0x1694352853b16c5) (w 0xc54192c1b30e96 0x100218ac30f0646 0x1540024335917e 0xd8c425846900ab)) (q (w 0xc6c0f78004866f 0x233423d8d590466 0xc3c018832319ee 0x216a0f7c33706c6) (w 0xc9218dc53b06ca 0x21bc4214325835e 0xd8429d8dad119a 0x2a7a19bc315066e))) (q (q (w 0xce61b0897f074e 0x12ec19c80550171 0x36b418a8221066e 0xda02ac53b06c2) (w 0xbe46ba805503de 0x15401b8003047e 0x329a02ac323061e 0x373444341ef8b8e)) (q (w 0xc3e0418004847f 0x1c4a18ac02f0501 0xe8c1d686cb0d46 0x61c5de82748647) (w 0xa0219bc19f03e2 0x20c3654339839a 0xcee6ed86968107 0x7ba1a0c5c71855)))))) (q (q (q (q (q (w 0x16cc103846900b2 0x7be10383410592 0x171c09c83a7045d 0x82c09c434183de) (w 0x7be00281ef0682 0x72a105c9eb0009 0x142c002434194be 0xd160f082de8687)) (q (w 0xd141a4c07f0d95 0x1c4a1a2c1ef0d2e 0x4e40a489490c2e 0xbc35386750566) (w 0x13d43658281039a 0x1c3439085c70e32 0xd141a48717066e 0xace0f786970b96))) (q (q (w 0x1c6c1a2c1e5095d 0x1a5c2e383490566 0xd12159c5cb03de 0x1734159434596e6) (w 0x11e02384ea8567 0x141a159c2b30009 0x32720fac34d03ea 0xd262e58289050a)) (q (w 0x1a5a16fc2df0e15 0xa241248c9d12a6 0xd2e0f785cb0e42 0x1a5a1a6c0e50d2d) (w 0x106c21181cb1b6a 0x1c5c0f785cb0e42 0x7bc34b43578b9a 0x1b2c534871286cb)))) (q (q (q (w 0x223c1b283370c2e 0x13d41ab858d0d6e 0x173438b85cb0e42 0x1c1c03e86ca86af) (w 0x1c3419b871513d2 0x15741218697165a 0x12dc0018139046a 0xacc0f783570e36)) (q (w 0xd5e03885cd0e2e 0x1a5c0738315082d 0x106c2118bd10396 0x1c5c0f785cb0e42) (w 0x204c19c84d6862b 0x13d418a858d0d5e 0xacc25685cb0e42 0x21aa18ac3570b9a))) (q (q (w 0x90c310870d0672 0xc09c867d046a 0x1c5c2e58721093e 0x1a5a19cc3570b9a) (w 0x173438b81ef066e 0xce41918696866f 0xcdc2e6871703de 0x72a159c2b3096e)) (q (w 0x106c2118bd10676 0x7bc2e587210566 0x1c6a159c5cd0e2e 0x1c2a159c2b3062a) (w 0x8cc072834903c2 0xacc1248c9d0696 0x172c39085cd0e2e 0x106c21183408567))))) (q (q (q (q (w 0xc8e0738696862b 0xd946da802f05bd 0x2f440e58323082e 0x172c39081ef0846) (w 0x173438b41cb8836 0x168c38741cb8396 0x5c216fc2b30e3e 0x168c387813317fe)) (q (w 0xacc38f81ef006e 0x1c4a041c70b0106 0x127c30b83a3040a 0x173431a8717111e) (w 0xacc16f80371c8a 0xd3448241718396 0xa241248c9d03de 0x1c2c2e5872102e2))) (q (q (w 0x185c43b846882e3 0x18d450e888f0b66 0x16840b08e45022a 0x1c5c16f8e37006e) (w 0xacc38f870b0b9a 0x1c1c0e585cb0e42 0x72e0b880710106 0xa2464e8c610d2d)) (q (w 0x7bc2e581710396 0x72e2e681f082e3 0x129a041c08302e2 0x2c3a0b8c4a915d6) (w 0x7be64680390266 0x2bd458d85b90591 0x29c2124c3d508ce 0x4c40d942b38822)))) (q (q (q (w 0xf540f789db01da 0xd6434041ef8992 0x172c2e442df848a 0x6cc04782308647) (w 0x64e0c9877a866f 0x1b9a0e7c199039d 0x19441e6433980fe 0x38d401b433b95aa)) (q (w 0x8861108d7e8683 0x1f2c34f8d9d0cfd 0x127c30b846f0746 0x5360a680368693) (w 0xd4423789250721 0x11921a5c46d08ce 0x17cc1a886711c4e 0xd2c08a8161150e))) (q (q (w 0xd3601e89088697 0x181a1abcb550b85 0x9434941238246 0xa4c13943658056) (w 0xdae214851886d3 0x3052141c2a30505 0x78411942a38b96 0x8ca1b7cc63050a)) (q (w 0xd521b8c1e103c6 0x192c18b8b2f0002 0x2d8446989b90c72 0x1274456842b08e6) (w 0x23d42f2888f093e 0xeb431786330c6a 0x1e5c074836e8003 0x1b1414482910e06)))))))) (q (q (q (q (q (q (q (w 0xc5e0638781138e 0xde63c0820d0cfd 0x2844094827f12ed 0xd843f883790976) (w 0xdc29e85c903a2 0x17240e88e130f02 0x1f2c3c080370a7a 0x1c7c40083170002)) (q (w 0x1eac1a6803d0062 0x142406387ef0f76 0x3592094c3fd006e 0x964123867f03c6) (w 0x2bfc115889b004e 0x4a46278b450412 0x4a63c080370a7a 0x318c3e580ff0ff1))) (q (q (w 0x324148879700aa 0x31c3c087ef0f76 0xdc46a2867e83a3 0x1b1414887030f2e) (w 0xc5e0638781138e 0x89c30b846f1a55 0x2bfa1bcc037018e 0xc5c11a82bb03f2)) (q (w 0xde433e86370bd2 0x45461581d1078a 0xd343c080370a7a 0x200401e871f0f56) (w 0xdc43cb41f98062 0x1c44e382310522 0xd4433e89f30c6e 0x11b41bc87cb08de)))) (q (q (q (w 0x7441e2834108ce 0x1e0401b853d018e 0x1c7c1a687ab03f2 0x7460188801007a) (w 0x18d41e2888f06f1 0x74414482e90192 0xd3406387ef0f76 0x89a064c0311002)) (q (w 0xba431a888f0692 0x200454b80c9052e 0x1254063834d0062 0x1f643c080370a7a) (w 0x9c33f40c78252 0x2d14104823d0456 0xdc29e8129018e 0x24c1d040c78f02))) (q (q (w 0x32629e8361064e 0x1e02094c5cd183d 0x31e06387e50312 0xda0e8c5cd0d9d) (w 0x11f425340c7818e 0x8f629f8b6e83f3 0x2624129840b1545 0x212a129c6f70dfa)) (q (w 0x10ec37e88a11826 0x22a412980370dee 0x94e21a86fd0dee 0x10ec6a586fd072d) (w 0x94c1c684350dfa 0x2b6a0e8c1d1087a 0x10ec21e801107aa 0x94e15f87428023))))) (q (q (q (q (w 0x90c594801114f6 0x26240018d3104a2 0x10ec37e88a103a2 0x1622008c1d1006e) (w 0xfb456541d185ce 0x1460f8c150566 0x1bf41dd8bf7077a 0x4423d85cd0946)) (q (w 0x12f458d40118d92 0xa7e14f80c68577 0x31a173c77b0ddd 0x49c173431786f6) (w 0x5cc6bb8cff04ea 0x2be406342758df6 0xd0612e824485cf 0x119a1a4c00308f6))) (q (q (w 0x1594063434d88f6 0xdee098860686f3 0x21e50580870dcd 0x1b9a1bfc4c50dcd) (w 0x2ca46ae43098612 0x2da1c3c4bd1636 0x1c1403c80410836 0xeb452986e713ee)) (q (w 0x2444878c410fce 0x26fc5078aa105b6 0x1f6c07c80db0616 0x1f343fa815b070e) (w 0x276416680870ff6 0x1c16489a90f32 0xc2429e84bd0b8e 0x2dfc0c786e6810f)))) (q (q (q (w 0x181c25e89a90492 0xc24043873f11ce 0x34541bf8de8810f 0x181c165873f0fea) (w 0xc242e3808702e6 0x24619c8228810f 0x2440eb82db1881 0x21c43282c913b2)) (q (w 0x7840484087859a 0x1dac1648087146e 0x24429380368123 0x21e16680870976) (w 0x7642e78451047d 0x5cc0f88df11baa 0x141c0f981128123 0x8fc0f840b783ea))) (q (q (w 0x5cc0ec8df11baa 0x5cc5fb81bc8227 0x44c2248df103b2 0x44e0e58dd503e2) (w 0x6f6366817b0d91 0x28c20e5ca270f4d 0xf5406341d780f2 0x7ce12080c683b3)) (q (w 0x31a0fac561018d 0x15342c1423f896e 0xc262a684b48483 0x31a19cc55d018d) (w 0x1534123437f8ab2 0xe1e2b880c6848f 0xf5a1c4c3d3018d 0x156c063438b8a9a)))))) (q (q (q (q (q (w 0x90e12180c68723 0x12ea1cbc979018d 0x26fc06343998a9a 0xe7654e80c68737) (w 0x31a0f6c1ed018d 0x2094063439f969a 0xe964de80c68743 0x31a1d3cb49018d)) (q (w 0x14bc06343ab9006 0xec62a68ae8875f 0x2cea1d9ca6f018d 0x19cc06343b78a9a) (w 0xefe50b80c6877b 0x31a18cc319018d 0x2c3c06343d19482 0xf562a68aa687a7))) (q (q (w 0x31a1ebcb8d018d 0x153458843df9712 0xf9647780c687c3 0x31a1f3ca91018d) (w 0x2c6c06343ed98a2 0xfd650a80c687e3 0x31a042c085018d 0x321406343f9969e)) (q (w 0x101e57a80c68807 0x31a205cc75018d 0x323406343f787ee 0x18e03180c68823) (w 0x31a209cc8f018d 0x235c063441f967a 0x109e5e480c68843 0x31a214c93d018d)))) (q (q (q (w 0x352c063442d9202 0x111e2a68d4e8867 0x33f2109c54d0425 0x153454644498a9a) (w 0x11462a68a96889b 0x364a229c54d16f9 0x212c06344558a9a 0x11665af80c688af)) (q (w 0x31a1f5c54d07d5 0x76c06341d583aa 0x96e12d80c683b7 0x28ba0f5c1eb018d) (w 0x77406344638a9a 0x11ae2a68a7c83bb 0x31a01bc54d006d 0x164406340398072))) (q (q (w 0x11ce46d80c688db 0x2e223ac54d0b1d 0x153402d40b98a9a 0x8b611680c680b7) (w 0xf20cec19d018d 0x524063403d8a9a 0x43e08780c68293 0x31a06ec54d01b9)) (q (w 0x984063426384c6 0xac615880c684c3 0x532243c54d1755 0x1b4063414d8a9a) (w 0x12364db80c680db 0x31a0f7c1ef018d 0x924063426584ca 0xa9615280c68493))))) (q (q (q (q (w 0x7fa063c2bb018d 0x4cc5ed41ff8a7a 0x125e0ec8bd68577 0xaec6c88afb006e) (w 0x16e406342bb8266 0xf840ec893f1832 0xaec10382c91012 0x14f458940c78266)) (q (w 0x1e4424184368577 0x110c1f180a4893b 0x19f401b8637119a 0x1e3420d846f0936) (w 0x1e340c287911302 0x1c3424e87911302 0x12764748036814b 0x1e22257c791104e))) (q (q (w 0x39143c6827f0002 0xdc2d0822311d2 0xff43c887870f1e 0x1ca40bb8799014a) (w 0x12bc1f1870d018e 0x29424e8436814b 0x29664c80050f22 0x118c1fec27f006d)) (q (w 0x106c3c886170f12 0x11c224ec46f014a 0x1c42f08179060e 0x3914104822f052e) (w 0x9fc3c480050a7a 0x1d143c787990622 0x152c20d87910f0e 0x18ec3c94297892a)))) (q (q (q (w 0x8241178ab500e2 0xeb4117c0050a7a 0xc46231827e860f 0x281418883070f11) (w 0xa5c2e58b0d1616 0x23d42d18785006e 0x127433e86710c6e 0x11bc052854b0f22)) (q (w 0xa5e38681850e1a 0x8bc62782d91409 0xeb4002820908ea 0x326424d867111ea) (w 0x2942a58185006e 0x8be38682970836 0xbf41ae84830761 0x9fc1178788852f))) (q (q (w 0x1e440528037052e 0x24fc1f4838a845f 0x1e4464c814d1812 0x294117878d08f6) (w 0x4540af8728829b 0x2c5c1e28467127e 0x32641f181811c3a 0x1e6423d85cd0a96)) (q (w 0xedc10989f90de2 0x1734386841b0f22 0x294117878d08f6 0xa5c01b414d829a) (w 0x8bc3c6814d131a 0xe2a052c0a50f22 0x4b41118c050602 0x123c01e803705ba))))))) (q (q (q (q (q (q (w 0x308a052c0a50b9a 0x1c320a6c18d024e 0x1e3424782138302 0x1e32117c6f1030e) (w 0x7ee3c8818503f6 0x1dec3b64297845e 0x52c48642d99102 0x124c16c82c501be)) (q (w 0x1f4051414b8f22 0x52c1e382d9058a 0x37ac3c884930082 0xa5c386848f0da6) (w 0x37aa03ec173045e 0x282051c791013e 0x2fa40b7414b8ede 0x52e3b7814b00ca))) (q (q (w 0x22042c38cd71409 0x28c0a58033007e 0x1c3201fc07d02e6 0x1bc201fc03f03f6) (w 0x1e3203ec03f0426 0x1e441b98187029a 0x1f603e803f0de2 0x1bc403e817b0e51)) (q (w 0x210201fc6d3007e 0xf8c4ca407d8332 0xba441089948147 0x7b416783d107c6) (w 0x18ac01f8bf704c6 0x73c0cc81b1098a 0x1f63c8807d014a 0x66403e847d0951)))) (q (q (q (w 0xf8c49b407d8da6 0x1f62e6807c814b 0x1e820a5c23b0e41 0xb5a0a6c70f030a) (w 0x93c2ed41ed83fa 0x2ce13782730166 0x66138801904dd 0x120fdc33f16a1)) (q (w 0x27440b141238246 0x12b42b383f083fb 0xc143c98a27106a 0x84e3c883ab08b2) (w 0x84c15888270145 0x204c3c8847f0906 0x126c33a881f0ce2 0x28e3cc803f08de))) (q (q (w 0x1e643c683e31059 0x106c41384371312 0x1e441f88567007e 0x119c23789db0972) (w 0xfc28b421383b2 0x8ee23d878c845f 0xc641828789045e 0x11bc1a882130756)) (q (w 0x119c1cb89db0606 0x1e4425c81d90736 0x29ec12989da8427 0xb9c0ec898908f2) (w 0xfc1f18a3a849f 0x3140ea87990e52 0xeac127878d0836 0x1d1c073893f022a))))) (q (q (q (q (w 0x1e441e98467026a 0x84a129c1d90832 0xfb422c874718ae 0xf4c0ec89db086e) (w 0x20d43c942638f22 0xc843cc881f09da 0x23340ea86750826 0x106c127878d0936)) (q (w 0x4d43a383ed1306 0x1e441e981d9007e 0x9be23783f10ace 0x106c27680a30425) (w 0xfdc1f68983005a 0x11ec3c687910822 0x84e0ec83a504c6 0x84c3a3840b0491))) (q (q (w 0x1443c6421384de 0x106c12787890493 0xc143a383ed064e 0x119c1298351026a) (w 0xfc1e9821308ae 0x116a109c1d90f22 0x1d0a129c495073a 0x57c2f9862f014a)) (q (w 0x94c3c6843d007e 0xcac20c80c501ce 0xbf453d835d0972 0x45422b821305ee) (w 0x24fc39483ed08ce 0x203448d40a583b2 0x119c08a823f13ce 0x12e41b2876c84a7)))) (q (q (q (w 0x84c01f80c504a6 0x24fc394841b054a 0x2944c4878d03b2 0x1db2129c3ed0f22) (w 0x94c4c589e70d26 0x7644c182a5014a 0x12e42198248814b 0xc14190832b0f12)) (q (w 0x1e4401f84191316 0x115c1a8821303b2 0x1e22124c3ed0836 0x115c1b082538c2e) (w 0x1f43c683ed0836 0x57c2f986711802 0xfc05280ed0e52 0x119c08a8249018a))) (q (q (w 0x246c129426383b2 0x28a41d182630972 0x1f42f9878d0ce2 0x3b43948c0102be) (w 0x106c0528249018a 0x84c01f82a507da 0x1d1c0ec8467022a 0x76422b846700ba)) (q (w 0x9263c888cd014b 0x6cc4c18c5f0ed9 0x307c3b64253826a 0x1c079826386e6) (w 0x28c25c8253092e 0x106c4c0878d0426 0x261422084430826 0x764052824905ee)))))) (q (q (q (q (q (w 0x98c39440f38f22 0x28c38684b91a6e 0x19f42fe8213090a 0x1e244c0878d0c2e) (w 0x1bc4220803f0836 0xbdc4c280c50886 0x1e440ec80a50492 0x6ca051c0f30f0a)) (q (w 0xa94051821306c6 0xe5c50681b281e7 0x84c1e482a501e6 0x28c0528791078e) (w 0x3cc29f878281e7 0x1ca2051c2130146 0x2adc09883a30c36 0x38d429d81150e8e))) (q (q (w 0x19ec45084b90f1a 0x7643c8803f0632 0xfb4052846f0426 0x3ce051848d018a) (w 0x19c423d8a470f19 0x1ca43868a010be6 0x315c098810f0f0a 0x294237803f0e8e)) (q (w 0x1e2424680c507da 0x43e0ec80a301e6 0xc14052846f045d 0xd4407983ab0f12) (w 0x8ec051810f072e 0x2d9c25c40f3814a 0x1e4405183ab0426 0x1b4a051c0f3014a)))) (q (q (q (w 0x233a052c7911c86 0x1d141bb80f38062 0x28c2a5803f0f0e 0x43e1d684950f0a) (w 0xc5c33888cf0669 0xbcc1b683cd148e 0x12c327866106aa 0x1d1440383930026)) (q (w 0x28c2a5803f0f0e 0x8fc1d684950a12 0x19c407986168027 0x43c3c9801311ea) (w 0x34c24a80a3007e 0x292009c0a30a96 0x3024009878d0b9a 0x482009c0a302b6))) (q (q (w 0x1712025c5cd08f6 0x10b40fa845d06b2 0x1d042968567074e 0x12c3c683ad0cee) (w 0xfc2138799077a 0xffc0ad8c090f22 0x1e4c1d084f3047e 0xc14051854b0616)) (q (w 0x132c54940138026 0x4bc1f0404b85f6 0x3ce0d98944814b 0x2cd2025c4c90095) (w 0x2eec61a410f811e 0x142c18482090d76 0x15040f185c90b96 0x43c4b780f28243))))) (q (q (q (q (w 0x3ce2a082090d26 0xc2461683450371 0x484052854101e6 0x142a085c90b96) (w 0x3cc0f281ac81e7 0x2960028121014a 0x8c2079c541131d 0x4c43a5410f8a82)) (q (w 0x125423d80ba8243 0x4be06380048177 0x30120cac1951935 0x13240e941b988fa) (w 0x2de438c4213899a 0x231c0c2827906a2 0xeb43f4830b01fe 0x91402a87c507ce))) (q (q (w 0x33043aa8c8b078a 0xc406e83f108e6 0x133c17d84c90426 0x71c0e481c30996) (w 0x1f1206ec0bb0fbe 0x2b4062873716b2 0x188445f8271157e 0x13d42c686b90d5e)) (q (w 0x2ec3fa8ce71916 0x70c0e481c70eaa 0x36c30942138f22 0x1c640b581851762) (w 0xafc20d845d0212 0xe74154810519d2 0x84c201808503b6 0x1f7c26684cb0fd2)))) (q (q (q (w 0xc11a85a50176 0x71c1f887550fda 0x1e4466083c50386 0x1324267803707ea) (w 0x2160e480dd05f2 0x171c59941058582 0x18bc45b88ab0166 0x65464d88af08de)) (q (w 0xb3c6748719030a 0x1f7c3ad84cb097e 0x1e443aa87ed0b4a 0xfd467387f5010a) (w 0x7240828c8b05f2 0x374267803707e2 0x2ec0e181c70992 0x2a6c54a8c1c8167))) (q (q (w 0x17142e3845f0096 0xfd404280b311aa 0xdc17c83f11982 0x70c26481c901ba) (w 0x12e26684cb099e 0x27a042c0c510cd 0x35543ac409f8096 0xe3422a81dc8167)) (q (w 0x37649184048177 0xb8a082cb470009 0x15407c81098056 0x294420240f98782) (w 0x70e10f8004832b 0x940e181af0639 0x103c29d894906c2 0xdc0ec402581f2))))))))) (q (q (q (q (q (q (q (q (w 0x12012c0f9004a 0x78c10840f99b22 0x150c53a823103da 0x2d1c29280bb012a) (w 0x3bc0758543012a 0x3e205dc005004a 0x32b2077c02501da 0x17c01280ef0116)) (q (w 0x42407b408b81de 0x22e1e080bb0116 0x3e205dc2cf015d 0x9404580df06c6) (w 0x22c1e083808117 0x37e012896f0096 0x12077c3410005 0x9404580f79336))) (q (q (w 0x22c01683248117 0x9406f81330262 0xb60258302804b 0x2272045c04b1099) (w 0x12c44c40df8096 0x426025882681f3 0x23320e1c04b130d 0x12c4c441c78096)) (q (w 0x76e025884e8393 0x220f6c04b134d 0x12c1d740098096 0x84e02583c68423) (w 0xef210fc04b0925 0x12c1c0422f8096 0x8ee02589588463 0x255a124c04b07bd)))) (q (q (q (w 0x12c5fb42538096 0x9be025841084c7 0x31f213cc04b1111 0x12c22c42978096) (w 0xb1602588a08553 0x2a16bc04b1281 0x12c6f3400b8096 0xb8e02583b485b3)) (q (w 0x308a179c04b1a35 0x12c00f42f78096 0x8b6025822c803f 0x95a0d8c04b0361) (w 0x12c0e742578096 0xac602582b0839f 0x5c217cc04b1655 0x12c11041718096))) (q (q (w 0x99602582648443 0x390a13fc04b04fd 0x12c12742fb8096 0xbf60258980849f) (w 0xda2025c04b07f9 0x36c69e4301819e 0x9468c43038f62 0x31430d43078cf6)) (q (w 0xc43de41c38386 0xc5e51387bc8623 0x1b5c3d9809f0de9 0xc960bf817b063b) (w 0x5fc36b81b10f65 0x2460b9872d0122 0x1cb437a80fb0f65 0xc0c1b5841b0846))))) (q (q (q (q (w 0x1ec417782eb0802 0x94c2a3831881f7 0x94a0d8c1d906c2 0xc660ec83610632) (w 0x1dc44f583ed0c59 0x76a18cc319069e 0xefc3168093064e 0x150c25c834f13d6)) (q (w 0x18b20edc3190ee2 0x76453d831b0192 0x1dc418c81db04fe 0x1a240ea83168193) (w 0x9425c8c9f0cce 0xbac4758257018a 0x3243d887b705e2 0x3ea04ac771012a))) (q (q (w 0x76e3de8a2711fe 0x95e17882eb0062 0x3243db80950266 0x1dc42a18322812b) (w 0x199c3448a270f7a 0x32404a872d0606 0x2563db82f105d6 0x1dc401b836104d1)) (q (w 0x3242d1879a8193 0x1cb204ac0950732 0x1dc41818d3d010a 0x11ec0e4819c810b) (w 0x196440387b31546 0x289c12b868b03b2 0x168c1a780310f7a 0xbc417682eb0f36)))) (q (q (q (w 0x32604a87af0f6e 0x6e431b81131c89 0xa44513868d03b2 0xbac29e8a790f7a) (w 0x6e63b880c705e2 0x2fb424682b30381 0x6e425c824f03b2 0x1dc406387b704d6)) (q (w 0x7060c480368373 0xda0dcc7710372 0x9b4722424f8546 0x1a4c03880910322) (w 0x196c31b872d0ee2 0x73417582ed100e 0x12e41c383f08123 0x136c3de824f0122))) (q (q (w 0x201c32a897b144e 0xbac06381b90f66 0x1edc3b882f105da 0x24606480950f5e) (w 0x201c1d681851249 0x11ec24287b30e22 0x6e617682eb08de 0x6e40ed825b0005)) (q (w 0x1b5a0edc2f105d6 0x19a440387b3010a 0x1ebc17682eb0cb2 0x18b2042c091012a) (w 0xc0c39682bb011e 0x1c41ca86550cca 0x1ebc3b882ed0d26 0x73404880c9012a)))))) (q (q (q (q (q (w 0xbc4042868b09b6 0x1edc0ed87b705d6 0x32404880950f5e 0x2446a180368123) (w 0x21434584db039a 0xbc417587b70192 0x201c18e40858ee2 0x199c56b8657051e)) (q (w 0xc0c06d83250cd6 0xbac3d880a50e5a 0x11d4042854105da 0x3912048c77104d6) (w 0x1ecc14888071672 0x2bbc2e683250f7a 0x24406386cf0e5a 0x82404282ed05d6))) (q (q (w 0x1dc42d1879b006e 0xa9c229862c8123 0x1ebc31183610096 0x1e6c10488e90122) (w 0x2143b885a3006e 0x2ad41798c2c8097 0x82421380630406 0x215a031c23f0a82)) (q (w 0xe3c3d983a30b9a 0x24617682eb100e 0x2443d780f30c59 0x3ec15886670cae) (w 0x1ef41e985271422 0x9ac11f80630062 0x219204ac7710a82 0x2962a0820d122a)))) (q (q (q (w 0xa446f28b39100d 0x30641dc81130f66 0xbac432801d1bc6 0x8aa00ec77105da) (w 0xd1419c8bd70586 0x1ef400e800703ca 0x1dc405287af0a82 0x2541a780030646)) (q (w 0x1dc404285410096 0x8fc03183d2803b 0x18e09487708097 0x163404f82990de9) (w 0x1ebc048841b0dae 0x196435785cd11da 0x289c27a868b1026 0xd3a042c2f105d6))) (q (q (w 0x12e400e878707ae 0x1edc04287bd00c6 0x18e3b8818900c6 0x1bd43de80c50505) (w 0x199421284231a7a 0x201c1d68655118e 0x1e1c17782ed05d6 0x90c0ee87b1003a)) (q (w 0x18c3d9801d0f0e 0x231c2118310810b 0xbbc17682eb075a 0x24402a87ae8123) (w 0x1ecc00e8787010a 0x1b2042c7b100c6 0x1b604282110372 0x2a140dc82170c59))))) (q (q (q (q (w 0x1b43de8a270f6e 0x1ecc403865512f6 0xbc417582ed00c6 0x2140ec801d0f0e) (w 0x102c1b384288123 0x1edc54280910c5a 0x25ec03687bd144e 0xbb417588070caa)) (q (w 0x1ecc00e878705e2 0x1b604281d900c6 0x24623783a30385 0x5fc0488a0d0c59) (w 0x299408a8b7b0e5a 0x14ec1b088451c6a 0x18c3d9801d0f0e 0x1b43d7808503b2))) (q (q (w 0x2440308770812b 0x13c095872d03e2 0x85c1cb811516f6 0x25417f862d06c6) (w 0x2140ec806d0f5e 0x18c3d9801d0f0e 0x20ec19187bc809f 0xbac29e83cb0a5a)) (q (w 0x1543d7803705e2 0x168c3cd801d0f0e 0xe643d98771009e 0x58a030c04f0f6e) (w 0x2532031c5fd129a 0x2392036c1e30a82 0xdc042c53903c6 0x13c2d1879b00c2)))) (q (q (q (w 0x763b8801d0f0e 0x43a030c44d1a8d 0x7043b8409183c6 0x6b200ec04f003a) (w 0x142027c1e10a4e 0xf405c814d06a2 0xc422884470b46 0x1204ac9130616)) (q (w 0x12442e240a5844a 0x2d1400240b987e6 0x14f402788e4818f 0x2f5404a404f806e) (w 0x111c1ad848701e2 0xdc60a85cd007a 0x353402a8c5b0062 0x56c1cc804f012b))) (q (q (w 0x13c3678036809f 0x23403882808193 0xf52079c3ad03c6 0x3cc2288d0301d2) (w 0x316c06485cd088e 0x13c0f180850062 0x1402a85a3006e 0x21609b8468809f)) (q (w 0x91a064c3cf04c5 0x32460040e984ba 0x11ec11185cd0946 0x3ee1b083968193) (w 0x7640ce8aa30391 0x7ac49781f4821f 0x8d40e68003047e 0x178c40f827104e6))))))) (q (q (q (q (q (q (w 0x219402e82528253 0x9bc4e684190656 0xac202ec00303b2 0x14e411f848d1422) (w 0x8ba02ec05d026f 0xcac13083a10306 0x1d720b1c0070ca6 0x60e0d381ab19ca)) (q (w 0x58c015832b053d 0x58e290822a8057 0x1dea0d3c44f05ad 0x69c0b8418b8316) (w 0x129c24486de82e3 0x5c60cb81710956 0x17720d3c01d0bad 0x745b041ab803a))) (q (q (w 0x6e600e8642835b 0x2d20e0c01d0ba1 0x7456940b5803a 0x76e00e83748387) (w 0xdda0eec01d08e1 0x7400a41e5803a 0x50600e8140802b 0x88a000c01d0001)) (q (w 0x15041a2401d85fa 0xd8c1e0823083eb 0x358c002420390de 0x331c17442038406) (w 0x36c45d8a7e8413 0x6cc1018d1c841b 0x76423342238406 0x8ae0c48004844b)))) (q (q (q (w 0x8be053809f1a7d 0x223c2028c210935 0x8c63178635117e 0x91e3e682930ded) (w 0x93e34f83610445 0x1caa12bc23f080d 0xb840ac425b82fe 0xeb41a5425d80ce)) (q (w 0xa4c0658a2484c3 0x13e40ed8a2a84db 0x39c019821883b7 0xa0e05f802c8433) (w 0xa3e6d78d950829 0xeac18f81c71801 0xe14050429f83b2 0x5cc0b740a98152))) (q (q (w 0x23e047800482df 0x87a076c0ed02de 0x3b46de81f102a6 0xc84073814282df) (w 0x5bc23e82c51baa 0x29840e4416f81da 0x129421f8dd5037a 0xa8e076817302de)) (q (w 0x1a415180350089 0x10ec0e48dd5037a 0x3b40b984a5087e 0x2984084403582de) (w 0x218401981f102e6 0x11607680351b7a 0xb400483211241 0x2fc055806900ce))))) (q (q (q (q (w 0x11410c810d0222 0x7c443080e70066 0x3b40b980351b7a 0x11612d87a0806b) (w 0x3b40de814310c1 0x105a033c0210046 0xcc6de8263086a 0x3b4011802100ce)) (q (w 0xf3c52f4021806a 0x3b40de8263086a 0x36d40db4023806a 0x10fc07385c70286) (w 0x8c21f81f90046 0x39c21f828f02e6 0x8e01081730046 0xb2033cbef0009))) (q (q (w 0x2fc6da81530152 0x36f401080e7021a 0x8c0b9886103e2 0x19c004406981da) (w 0x41c12e815904be 0xe1410981f102e6 0xd443085c70212 0x8c0768dbd00d2)) (q (w 0x171c03388608157 0x42c05e82e10012 0x266de81f102e6 0x242e2824103b1) (w 0x5cc055810b017a 0x84c07381f10042 0xd421c81090706 0x3b46de8069088a)))) (q (q (q (w 0x2cb405440098046 0x218401081730012 0x8c6de80690212 0xa4054400981da) (w 0x1a4084802102e6 0x3b401188611b7a 0x8c3368dbc8043 0x16c0ec402981da)) (q (w 0x36f403480090212 0x8401480ed0046 0x22c10981f118aa 0x8c6de80690872) (w 0x2ca004c0ed006a 0x860f8800917f2 0x5cc00282af03ad 0x1040f880090166))) (q (q (w 0x8410f88611b7a 0x7c400480b30256 0xb402080a08043 0x19402c835f0902) (w 0x21840f88dbd02e6 0x2ca011c0090166 0x7c401080230256 0x27c00840218012)) (q (w 0x2432f817b001a 0x16413189d48047 0x85c23483cf00be 0x4ac21f84a5094e) (w 0x8c23e8bfb02e6 0xfbc10b40298042 0x6f403281510182 0x8c0958bfb0052)))))) (q (q (q (q (q (w 0x44c010817308fa 0x11dc1318db28043 0x8e0b984a70956 0x10d417e82d91b65) (w 0x5ac07189c30046 0x604041402382e6 0x38c00889c30046 0x37e2011c17302d6)) (q (w 0x34008802998ee 0x4c409386970302 0x482008c0090046 0x440ec80090b46) (w 0x60463b816a8023 0x8e0b980090d2e 0x8c4418b5d1b65 0x173417b402382e6))) (q (q (w 0x460b980110046 0x61c006802904e9 0x8400880090eb2 0x340b98122801b) (w 0x36043ac400d8042 0x67c071816900ee 0x5cc004800d04ee 0x2d2a006c0210022)) (q (w 0x3409881271b02 0x2600480210022 0xb2006cbcd0009 0x219c0024011939a) (w 0x1c3c0bb872a8047 0xd611480048053 0x7e2020ca350009 0x168c01440598b9a)))) (q (q (q (w 0x4bc0104029807a 0x5540dd40098012 0x36fc37181850e3a 0x291a010c173092a) (w 0x7944fb405b835a 0x1960fa800480bf 0x19d2034c4850e2d 0xeb40f240778252)) (q (w 0x1e403f81b28117 0x286134800480ff 0x21a054c0d90381 0x2ae3b58207026a) (w 0x4e06d80130f11 0x1f32059c8bf01a1 0x6205eca47044e 0x10ac0dc40198c12))) (q (q (w 0x36c09b8912817f 0x34441ea40c1818a 0x305428588f300f2 0x142c367407983c6) (w 0x1b6036800481b3 0x362076c0910009 0x41e00280d9847e 0x57c31882b71935)) (q (w 0x2da085ce370252 0x8fc0f589750506 0x2a403140b78562 0x78c03c89130bb2) (w 0x4f4523867d000a 0x45c08c853905aa 0x13c01e870f0daa 0x99a031c7a30e92))))) (q (q (q (q (w 0x631a8001111e 0xf438780631c02 0xeb43d687a30a12 0x2031c79d0f42) (w 0x1d470d4001875a 0x291c0e181c10cfa 0x1e609e8119022e 0x186c514842f03b9)) (q (w 0xd4c21780be8153 0x70c0398a87011a 0x17842ec80790152 0x403ccc9b05aa) (w 0x18c3c2803d0e1e 0x1eb43a487a30a12 0x168c3ce87a1075a 0x1de03b826680c7))) (q (q (w 0x1e1402b89130182 0xeb400280d90096 0x12e03187ad0f42 0x17dc64d82b714fd) (w 0x18c083408d8c62 0x924313876a8153 0xa2c4ad40bf822a 0x1a3c2ff82d1046e)) (q (w 0x17e420e85e503b6 0x2fc53f8a290c36 0xeb450880050a4e 0x13443f987690f32) (w 0xea411f85390a12 0x130464d870c817f 0x45408d82b70c6e 0x654514867d078a)))) (q (q (q (w 0x2fc21183ad0c2e 0x4c11f83d31226 0x8fc05483d31226 0x244a05fc04b00c6) (w 0xf4c0608129011a 0x1f9c083878d0bf6 0x18c11f804b017e 0x7ac4a383f68097)) (q (w 0xac173827d10ca 0xae11f8539026e 0x30448984230215 0x2a43c4894307a6) (w 0x12c3ce87cd0f82 0x12025c063047e 0xd8429c82230cf2 0x454027404b8096))) (q (q (w 0x13e025847b08d2 0x14e403081e302c5 0x1b52027c04f000a 0x129c6dc815b0192) (w 0x12c23d85cd003a 0x2b9c136401d8b46 0xca43798b1702fa 0x1b5406d85cd013e)) (q (w 0x168c3c2805708f6 0x13c6a8801d1226 0x8045ea401d8096 0x1c9c12483c318de) (w 0xac4251833d068e 0x14e423d85cd1422 0x12c015c02b047e 0x95a027c01d02b6)))))))) (q (q (q (q (q (q (w 0xd1c19e40618712 0x2844158802d0946 0x8fc29c847b0b9a 0x326c094863080c7) (w 0xadc2fb8a7e811b 0x2a6148808d0252 0xf4c030c06100c5 0x12c00e804f047e)) (q (w 0x2145578d8a803b 0x173407c82f908d2 0x13e101836108f6 0x88c1dd86790da1) (w 0x14e400e8361049e 0xf40f8401d8096 0x7c2025c01d02b6 0x284405b4063890a))) (q (q (w 0x2fe11f853903ce 0x1a140ef83f90555 0x284415880b7184e 0xcc05f823f0a72) (w 0x5cc0318bfb0eb2 0x56c43081f11b7a 0x12e025801d02fe 0x37c46ea808305f5)) (q (w 0x740ad802880c7 0x240158060816f 0x2dc0ad801d0096 0x93c1c486de8057) (w 0x11f405b802b108a 0x56c0bb804b00c6 0xdc00ec01d0a72 0x12e00e8cf68057)))) (q (q (q (w 0x1e740ec806d0695 0xc4c19c834a80c3 0x15040f1809100e2 0xeb40308003000a) (w 0xac00e879d0f42 0x11fc0fd82a880c3 0x6cc10b8483038e 0x6a036c1d9150a)) (q (w 0xce407981150236 0x244c2118cf10006 0x78c60f850b00da 0x6cc173401b8a82) (w 0x764242821710ca 0x7400d800480db 0x3564030804b0056 0x1fc285401b803a))) (q (q (w 0x21840028c1f0122 0x2a200dc15b0036 0x9bc489406181b6 0x524036829e80ff) (w 0x314094406d8836 0x1b430b805d0cea 0x1da036c0570f0a 0xeb4036891301b6)) (q (w 0x56c3ce878500ae 0x6c025802b003a 0x289415b808c80db 0xc02e8235018a) (w 0x33ea03bc0a30522 0x1b403b891300c2 0x7400d804b0056 0x56c040801d1ab2))))) (q (q (q (q (w 0x18602a801b803a 0x28a40d983a305e9 0xc1c20d853f022a 0x1864139406d818a) (w 0x8f423781cd0936 0x31403683f7044a 0x76420d82911412 0x80c1e983070146)) (q (w 0x18400e8cfa80db 0x15243578ce280ef 0x19d455f82671156 0xa440018129046a) (w 0x1b4489807701b6 0x12c030801b003a 0x20400e8d590056 0x6e0fb815b003a))) (q (q (w 0x6f2015c5cd0691 0x12e0b981711516 0x45408d880b08d1 0x1b64fd800480c3) (w 0x1de0ad80950009 0x403b80790f09 0x1e741d6803d0e1e 0x1d243d18d510a12)) (q (w 0x5d400f40018036 0x148c01e808508fe 0x14ec110820306c2 0x6c0ad83990002) (w 0x601b84470b46 0x1b8200fc2e50b81 0x9fc0274077813e 0x17345ca8036809f)))) (q (q (q (w 0x16f411c84a280f3 0x31342c685670836 0x18c4319881f0bca 0x20627a85cd05d2) (w 0x2952000c0790001 0x73c0cc826307f6 0x1e624785cd013e 0x2161a684c10e2d)) (q (w 0x8ca034c47b00d1 0x1d40c8409181e2 0x3ec300879d034e 0x2441e984b90a12) (w 0x1e843878119022e 0xd3426080c506a2 0x4540ec826f072e 0x5744fb40958e92))) (q (q (w 0x2a621183ad02f2 0x2ac205bc37d1595 0x11a45ca80030722 0x1e842e6834d08f6) (w 0x1543ce830b0152 0x25448987a7022a 0x2fe00d80010f5a 0xf1400a84c10e1d)) (q (w 0x108c67180dd0d72 0x373436a401581b6 0x26ec04d82490de6 0x17341a68349078a) (w 0x15c27a80150f42 0x25448980bf0f0a 0x400d87ad0f4e 0x2441374015822a)))))) (q (q (q (q (w 0x18dc2508284812b 0x2acc3b1865b01ca 0x7840c487e701fe 0xf1400289130ed6) (w 0xd9c24284c1044a 0x18439087cd06a2 0x46c08a87fb19ee 0x2a2030c055056e)) (q (w 0x56c48b8b970616 0xeb40ae81948137 0x39437b40a991ee 0x2fe144829906de) (w 0x13d40d58b371499 0x2a43e387c30e9e 0x130423483c506a2 0x3c489809b090a))) (q (q (w 0x45411980950292 0x4e2007c11d023e 0x1f8204ac083172a 0x35a04dcd090456) (w 0xa6469840a98b9a 0x35640f68081032e 0x26c0028c150b92 0x11a40548069012a)) (q (w 0x3c04280690712 0xadc08d811500c2 0x54000801b00aa 0x31406d807e801f) (w 0x18664e870d12b6 0x199c3f386571565 0xc2c3738409013e 0x32ec06d87cd0e0a)))) (q (q (q (w 0x1fec67b879906c2 0x21c4133406986a2 0x22fc31b86711936 0x1fe21180d10cd6) (w 0x1e5461f82911499 0x1fe211807f06c2 0x4c057807d0f19 0x1fc05480ef06c2)) (q (w 0x8941e2891300d2 0x18424284c108d2 0x46c15c82b7001e 0x56c08a80150b4a) (w 0x7a007c0010036 0x2e5200ac2cf0b9a 0x223c02d401f8152 0x18d4215842f0bca))) (q (q (w 0x13d464d8a4d0c66 0x1dc37f405b875a 0x267c40b40618fc2 0x1de23d810e80d3) (w 0x1f61bc821710c9 0xd7428a80b90021 0x71c12982cf1802 0x12344e68c9b0972)) (w 0x1fe0ec80a307a6 0x24403e847b0f41 0x1f625c81d901e2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1116994969887047711),(1,1917106),(2,174),(4,1761313),(5,8781460923237484789902),(6,1302671),(7,1116994964317003803),(8,968390482211733654),(9,581894085006847395835221893143),(10,13872964974300141248573),(11,1008908581313396769),(12,767553655654936990042514931746),(13,136354945515551),(14,1117021915707818015),(15,15772467296),(16,128649974784033),(17,123705729663121),(18,14161666199),(20,102265185525793),(21,128657961468086),(22,14228750536),(24,2039994),(26,11409866894),(27,1917043),(28,8523418197377397473394),(29,2097359),(30,12483534963),(31,12214255649),(32,141303016603787),(33,15503540393),(34,1008908581716049953),(35,9150657044280012906662),(36,1116992773749678110),(37,77379554481075164558893089),(38,141302277398624),(39,8670983138372792828062),(40,3579064710502537543712),(41,842269348257276049),(42,1695927),(43,1116994974383554617),(44,123709554950301),(45,20106723626710714472037890213286436896),(46,127008022642802),(47,155185875094005305429377127048888541528096),(48,126450683084824),(49,1013396788046209052),(50,136354945843335),(51,130853226291335),(52,17833722122367609568706582),(53,113648177664776878567620686),(54,11409670183),(55,130857387352206),(59,129207717519474),(60,1117016416874373265),(61,113809185431582),(62,4746653364659187971453601549533242),(63,53173785317975913459001882785151336480),(65,17248256028),(67,74961887160650264221007992),(69,18943588268311194510417497982050238487),(70,571964872362016925109367078934),(71,10671480967),(75,15973269643),(76,36573806509514314957979673),(78,77380403094360100364189875),(79,15100747921),(80,129207784521915),(81,118209714733110),(82,11476983951),(83,8634085150472828559449),(84,17248862304),(85,9150620991290315161720),(86,12618036865563303231567),(87,4464382312055279190038),(89,1022607993285230248612063797330),(90,56831271426894235268499945912483307554),(91,9445831974356201996491),(93,6973414225657047810070),(94,106394622638942783038742560),(95,510086610998792520818183749689),(97,842273747377578119),(99,15772115086),(104,846820507706706249576388157522),(106,26297162157928486757777430),(107,141302681043040),(111,123708950970521),(116,1153042463101182067),(118,15503646862),(122,1121499123834839191),(123,113813011087519),(130,130851414294662),(132,119311441690777),(137,10604478497),(144,837756952268292154),(145,87971601817739),(146,633891795498697401952519798809),(148,127247965455200005283831830),(151,14429937823),(156,128655343976476),(157,2040043),(159,846820506821127387566534443087),(160,5821299173575732080023232848306202),(162,87421711753358),(163,12550815901),(164,6862796847897752903769),(165,136349911810081),(166,1008908581581832225),(167,15704998032),(171,927843784329928762),(178,26297162157915291007500302),(179,87971601793169),(193,1612415116274950179),(197,788217356501598353),(201,1013406134097363089),(205,15503843463),(206,1058466873208397938),(208,6774587281134563385326454354542662),(209,15101198496),(211,1787947744971800582),(212,15771975835),(215,11476746374),(216,129207046365298),(217,15234842758),(218,129207784521898),(223,52896887902251792209158279),(227,1810632),(229,108207347195519275251580986),(231,1153045214094663825),(232,1693419988130267169),(233,129758144512187),(234,136904365981810),(236,14430134386),(244,1058472916629209118),(247,69823841872940931017334898),(248,123155906789409),(249,102816485367922),(254,26599578134303431016497166),(255,129204361732238),(257,1695883),(258,129206576603278),(260,11807033199946923212832),(261,13893066891),(262,26297162157928485549760538),(263,134156191015117),(264,136903762042994),(266,1053944578930204810),(267,128657626120331),(269,136904902672565),(270,9445791435910295158939),(273,1071985917823631494),(275,12987052816778924843040),(277,1925345),(278,9445854480805842485362),(279,70730056491668607813369945),(280,97021979058146242017361942),(281,1035928528602734689),(285,98968060395688),(287,129208120270962),(289,102816619585650),(290,102266796671155),(291,9150512885651294593079),(293,12987052816778589233184),(295,130857655992527),(296,15705006261),(297,14094516424),(304,7748069403554723651598),(306,581896201401813011123535929458),(307,12987052816778589241376),(311,118207835979890),(314,123155503128600),(316,1153045214430175377),(317,4543710409148386094868209466605594),(320,17248338062),(323,113811198910599),(326,1153050711988478109),(330,788217356300263559),(331,98967590625448),(333,55315034689386229911437448),(338,118207097659506),(342,87971601784967),(349,129204361617547),(352,2040039),(355,871584749544235018415329902624),(357,1116979579208007713),(367,66497783087353573571510412),(369,116562259992721),(371,124259243802738),(379,1153045210403676314),(384,11437526309087280939033),(388,15705333875),(390,1121499123901980838),(391,10671497359),(394,9482572284033613176921),(404,9150422813659485626426),(406,1157554312287051915),(407,8486470663288824971398),(409,123159127916625),(411,8781672592419568476298),(412,124808731189362),(413,4317051569790614134802),(417,1157561459180060855),(420,1153050162568315062),(422,15101214874),(427,9445723870920634237099),(429,1117019163707097185),(437,12618117929805699014681),(440,824254950284402785),(441,141299459285046),(444,124258908258418),(445,96218006151307),(447,134705409843314),(451,16712114290),(452,14295916658),(456,134704335839346),(460,15436898419),(462,136905037152370),(463,124259244089458),(468,3579060206902842753046),(473,77379369973091587402711154),(476,1949921),(480,1958095),(489,1017931725769457778),(497,136351656902713),(498,136904365719666),(501,8634040110076360999027),(502,118761685311602),(504,134155586953330),(509,123709823721632),(518,15503646887),(527,136903963148402),(528,136903694680178),(536,1958119),(548,102265185525790),(549,824246703410585742),(565,842273197286178931),(566,842273745229897842),(581,1153042464644882620),(582,118761685434482),(587,8634044613675988369522),(600,12550758539),(601,194621209395299),(604,15705358563),(608,14094147738),(648,127005875388566),(677,14362787926),(704,12282290311),(723,224308023345210),(724,927828394858102817),(745,71939572733228475556675718),(752,224856839192610),(758,3547417),(759,12550774955),(761,3383583),(765,1117015865104793657),(766,3547423),(768,217710953578554),(769,219909976834106),(779,1585320401054588960),(784,3547447),(797,12322888959833724805134),(799,1058459725644046478),(802,3285347),(811,3481935),(817,111611974123661),(818,3449175),(823,126453099315302),(827,3984965147614729855008),(834,11208417418),(854,136355885244595),(857,16376406204),(928,36574286156395326617550880),(929,129757473374396),(940,123154564431968),(943,14362001441),(949,136348703965304),(954,13557522589),(975,9150593984536695742522),(1033,3383655),(1036,1117019166458323040),(1038,130853293572238),(1039,3449209),(1045,13892706439),(1048,36574286124865180886564896),(1057,129206509445262),(1058,129207381934287),(1065,3984965138268276998214),(1072,123155906691105),(1074,12013617286),(1077,1396182408629731366),(1093,71939757259213806973010062),(1095,3514721),(1099,6862904954082770862138),(1105,13893214362),(1109,3383607),(1116,1013429227398774944),(1118,26599578080260235488083990),(1119,3383639),(1122,26296202859679909463449626),(1127,9150593984536427307062),(1135,102815008735374),(1136,1842036575736143906),(1139,842269348257251467),(1141,932341340804694166),(1144,117112015798416),(1146,3383631),(1161,14362820694),(1169,1544801199621603384),(1176,13872496542762679066649),(1181,136349642858551),(1185,1117005969499996217),(1188,129206509420686),(1192,1693419987257720888),(1204,8781686130709462900941),(1213,3449191),(1217,118211594215559),(1240,15973146759),(1254,118211594494102),(1262,6973675491067398676618),(1267,1053963273178300620),(1287,12550750365),(1296,1544765462205054998),(1298,16926990841650492131721238),(1302,26599578080272879938953242),(1315,1585320401323024416),(1317,4464575989931013570585),(1318,4464580488581496635424),(1319,13872496536165005320217),(1340,16712057057),(1341,15906521293),(1343,10551929453568162258970),(1359,17181794511),(1364,23879015370781403396653070),(1369,12322888965331752706122),(1373,1117015867252736089),(1376,87971601760395),(1377,12618009843415447429145),(1390,1071983711954198567),(1405,8670811983991410868358),(1411,824246703410520199),(1418,1071957328373334151),(1422,9150648031032437604531),(1425,14764630091),(1439,113811198886023),(1445,1008893738108371040),(1450,130305953980587),(1468,13557293213),(1471,963870386017198219),(1479,15772115115),(1480,1958123),(1482,2097387),(1489,102816283967647),(1490,788217906391597191),(1502,87421443252359),(1504,1153055660730450092),(1505,1099009716422934699),(1506,130307833036971),(1514,837756402579759239),(1515,1053957775351300234),(1517,968370137823658119),(1528,788216805940387870),(1529,788223404419457159),(1536,990907379225968796),(1541,8597218685024632193230),(1546,17181794479),(1550,846779546028163206),(1567,1117021365884239977),(1603,15704998003),(1613,1441218405239021600),(1616,15973269646),(1617,15973072935),(1620,15973302427),(1622,13892927630),(1625,129205234262170),(1626,129205167079578),(1629,3210003715043029680153),(1630,1071957328373555342),(1635,136351656837177),(1649,13872496536165609562167),(1656,128656686399566),(1658,113648177664765879021682744),(1659,136355146842232),(1660,128655343992862),(1661,128655344189494),(1664,106394622638973019944091680),(1668,128658297012326),(1680,824252750724522122),(1682,129206508961863),(1683,12483428467),(1686,102264782872600),(1688,128655343943704),(1704,136351925076083),(1708,128657894359136),(1711,129204361502859),(1723,123155504037921),(1740,1116993323573264518),(1741,120960037904523),(1746,7600743172038122463310),(1748,9150657044280012521606),(1749,1950091078002802717),(1753,85772108693537),(1758,123155906756641),(1760,85772107784223),(1762,968372336846889098),(1765,1058446529491222663),(1768,927828391167139870),(1769,15973302438),(1774,127005338247303),(1777,102816082649222),(1782,1958115),(1788,87421443293329),(1791,15503655095),(1797,127005875364010),(1806,86749873281173826889318425),(1813,12282306727),(1819,10588976087196414443552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2454419 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20623d81cf1801 0x1b5413087a10152 0xd6c3d0408582b6 0x1e82048c0771b96) (w 0xc141a8807900a2 0x106420d825317aa 0x9bc24689cd065e 0x24425c807d073e)) (q (w 0x21403880050daa 0x1e743d6815b03b2 0x1914301407d80aa 0x25ec0e5850f0966) (w 0x2160b08aa90bee 0x69c3cf80d31179 0x142460a86010b9a 0x142048c9130e92))) (q (q (w 0x524028c6770a1a 0x49469840958466 0x1e84054847b013e 0x1404887a9012a) (w 0x1b54042807300ea 0x1f4489830b09ea 0x1543d687a70f3a 0xd6c1528dca80e7)) (q (w 0x94a03acc150152 0x1d4002407d86ba 0x18ec1d6801e80eb 0x5842fc86570ff6) (w 0xd6c0a48616803f 0x17cc3388c150152 0x1d4489801f000a 0x2fc71b401f82c2)))) (q (q (q (w 0x3054054835b0292 0x58400f87cd000a 0x2c541ad401f80aa 0x1460a853d0152) (w 0x1d0200fc01f00e2 0x2161ad8149075a 0x21405480811ab1 0x12e40ec83f10ace)) (q (w 0x20602a8cf119ee 0x34c404f808b1ab1 0x8bc18588bd019a 0x1d8437180811226) (w 0x33dc6848cf1187e 0x6c03985a5003e 0x56c0008055001e 0x1ce0a08720803f))) (q (q (w 0x1e82040c2610fcd 0x1fc062806904c2 0x17cc31780810522 0x28c0ec815b02c2) (w 0x106c237819c8103 0x422042c617148e 0x2734382807d80fa 0x57c06280cb091a)) (q (w 0x1f9c042867d0bfa 0x1e82045c07703b2 0x1fc0628069010a 0x56c03b862f0ce2) (w 0x222a03fc0a30522 0x10641978253005e 0x17cc0af80c5139a 0x1429e808b00fe))))) (q (q (q (q (w 0xf4c03b808100e2 0x1de1c681d90146 0x2f41d483ad0341 0x331c1ec809f0fce) (w 0x1a41068a2d1276 0x1fec3d687990616 0xe3400f801b0fe6 0x17cc33885f90cae)) (q (w 0x1a203fc00f02be 0x2063d0878d0bf6 0x1bc400a82790411 0x9342f040158f26) (w 0x1a446287a30b4e 0x387400a82911936 0x92c054808108f6 0x18bc338818300fe))) (q (q (w 0x17dc2f9881f12f6 0x1dc489801302be 0x7c007801b071a 0x1ca00ac5090002) (w 0x1da43f9846f090a 0x24c692816480e7 0xd8429d8223000a 0x349203bc845078a)) (q (w 0xf1403b840900e2 0x1cc3f34077908a 0x17dc332807708f6 0x6c448980db14fe) (w 0x1ce3d687990f9a 0x12344e6807d0ded 0x1e7403480c50196 0x76405181b10522)))) (q (q (q (w 0x250c009806880fb 0x4e00087890f3a 0x169c67a88e11935 0x1e8c3a4878500ae) (w 0x17cc31785f7103e 0x11ec113878c80ff 0x17dc332807708de 0x1de0af85f30ce2)) (q (w 0x1fc03b829100d1 0x1424000801b02be 0x99c1d1824e80d3 0x25a402740778a76) (w 0x994171404f8a76 0x1c410285d30da6 0x1dc33e85fd02c2 0x1a406d804f0f1a))) (q (q (w 0x244c00983610a76 0x6c00a807300fa 0x56c000801f001e 0xa4446289128027) (w 0xc67d83d3046a 0x7c00984b919ee 0x6000801b001e 0x173406f804b1b81)) (q (w 0x18a007c17302b6 0x4e0b985cd05ee 0x207c2de856703a1 0xe3c42986550a5a) (w 0x7e06b8b94802b 0x40bf804b9ab2 0xdfc10e404f8036 0x23c401688b9041e)))))) (q (q (q (q (q (w 0xfec0098059051a 0x5cc0a785cd0346 0x4e014811308fa 0xc2c23283510029) (w 0xb2c2d4838909ea 0x68c04f80790746 0x243af81730b9a 0x5dc009811308fa)) (q (w 0x56c02780610052 0x6c000817b02fe 0x44c027847d001e 0xc4000c00102b6) (w 0x7fc65e800a801f 0x302c2cc400b8a7a 0x7641c385cb0422 0x566d287cc8027))) (q (q (w 0xcc200dc0210fc5 0x210c4a4802d04ca 0xb6491836a8043 0x1f34123801512a1) (w 0x2c419d40158f8e 0x13e1ee80fd04e2 0x38c4f3846f1a01 0x76425c803903de)) (q (w 0xc2c02f403987a6 0x33c027893080b3 0x4fc37f87fb0526 0x207c00a818300b2) (w 0x17b431088bf1026 0x127c33e86710cea 0xf9200ac9131576 0x293c3d6404f848a)))) (q (q (q (w 0x4fc37b405f8de6 0x6cc6d440619586 0x1a6044800480c7 0x12039cc1d0009) (w 0x357c002407991d6 0x1fe473800480fb 0x12040cddd0009 0x30c002405380a6)) (q (w 0x22614a8004810b 0x12045c2870009 0x6fc002409197e2 0x25619b80048127) (w 0x1204dcafb0009 0x64c002409f967e 0x2e65ed80048163 0x1205fce0b0009))) (q (q (w 0xdc40024087810e 0x30e6f180048183 0x12064c2bb0009 0x62c00240cb97e6) (w 0x33e5d28004819b 0x12055c0ab0009 0xdec002400b8016 0x34e004875e800b)) (q (w 0x17c1b58add0601 0x17e3d686f30652 0x218403d863f0041 0x338c35b888f00ee) (w 0x1ccc13581b10a96 0x1cfc224873909ea 0xf6c05640218002 0x185c24c80d3016a))))) (q (q (q (q (w 0x1adc47a88bf111e 0x1de27a858d0d5e 0x67416984850e0d 0x108c069873100b6) (w 0x1cbc6e880770836 0x1cac28484490042 0x1cfc39987350e46 0x9ac00080490e72)) (q (w 0x88c017809e8043 0x8429d836101ee 0x63c0908166805f 0x2646968d27177a) (w 0x1e9c3ce803d029a 0xbc01085a30f42 0x2ef4082403d9aa2 0x292c37986d5061e))) (q (q (w 0x20a02dc7a702ae 0x2e4526812705a6 0x17240ec8105062a 0x1884651886a80f7) (w 0x338c52686b9056a 0x9ac03d854b0846 0x1ee27a800d0522 0x76408289830501)) (q (w 0x1c6a041cb910b92 0xb1c0a2867d1b56 0x32401e8083002a 0x1f1c1d6802104d6) (w 0x23c3374099805e 0xa4402d807b0132 0xbc5c880c9007a 0x2aec016405b8042)))) (q (q (q (w 0x1722016c7cf0df6 0x2e4402d87e1009a 0xab40068104809b 0x16e0b9818704ea) (w 0xc2c01682ad0eb1 0x16c3f087c11032 0x5cc00480d30522 0x84064802f009a)) (q (w 0x3243b540099722 0x1b9a026c0090042 0x23c0418015177a 0x1f9c3e683ad009a) (w 0x8401e802f0192 0x5600487ad04d6 0x61c187814504e9 0x1f9c00a86e70296))) (q (q (w 0xc411580210012 0x1b5444b80cc8013 0x5cc00b814d055a 0x5e6fc86d4802b) (w 0xc3c03e80810209 0x7429c872b1a4e 0x18a00ec0090b46 0x14e45ca804100ca)) (q (w 0xc400e8009047e 0x5600a80448013 0x86a00ec009190d 0x9ac1f2804f04b2) (w 0x1722010c01d0012 0xea010c0211bda 0x99c0e681570502 0x1adc310888f10d6))))))) (q (q (q (q (q (q (w 0x1b54671830f0d72 0x12e427a83d30a96 0x8d467b801d1a12 0x1cac13580090006) (w 0x17a017c0310002 0x22fc40f854b002e 0x18bc318805d1156 0x33dc04682e9018a)) (q (w 0x1cac13580570012 0x5e21880310002 0x4a410186750071 0x9ac02e80c51b8a) (w 0x2467b8003003a 0x66c43240398062 0x188400c403b8406 0x185c418867d04aa))) (q (q (w 0x1e7c01d879d02ae 0xbc26880170072 0x8d400080570e56 0x1e84001803119ee) (w 0x243d1874904d6 0x9ac0154017803a 0x5e00b80198012 0x5600b80190029)) (q (w 0xb4c09c81270199 0xf4c05386e3149a 0x33e41488c3f0036 0x9ac25c8cf70b4a) (w 0x400e80150012 0x9140e28662802f 0x49c5bc80cd05be 0x37e40a7402b890a)))) (q (q (q (w 0x23465d80c51a62 0x1694015871d05a6 0x152c0018235002a 0x7400482910072) (w 0x169467c801b04d6 0x400b8cf71ab2 0x82004c0150012 0x2600c80090b96)) (q (w 0x112200ac3731729 0xdcc54f40178002 0x154004800f0e52 0x6602a800919f6) (w 0x244a00bc13b002d 0x1ce403a814900b2 0x1ccc0f483ad06b6 0x1ca439587230e5e))) (q (q (w 0x6400480010e7e 0x33e200bc13b002e 0x37e2007c017001e 0x5467d401781c2) (w 0x53a00dc00f0012 0xeb45258d31002e 0x646788d0919ee 0x16040478ca11722)) (q (w 0x5e00d800f06b6 0xd0c04a806900dd 0x6c007840d0b92 0x5e01880170862) (w 0x1444047806910c9 0x5c025401981da 0x3ac04b87588037 0x3c218840d0032))))) (q (q (q (q (w 0x6c00480170f1a 0x41158cf8801f 0xd2200bc00f0062 0x3c0048373002a) (w 0x3ac0988d98802b 0x53c00dc0230162 0x3c00b80150456 0x3ac067400f8062)) (q (w 0x6340918d99002b 0x10c41878ca0802f 0x85401a401d881a 0x24406080930016) (w 0x394019829b000e 0xd6c0b98009007e 0x1ccc6de81f110c2 0x1cfc0078009007e))) (q (q (w 0x467c822b0002 0x3c01481e88017 0x840008cf88043 0x59a000c00b0002) (w 0x2e583835b1696 0x5cc6bb800d0895 0x2c004800f007e 0x4004803f02e6)) (q (w 0x400d800b801e 0x6e004800f007e 0x36cc0708ac11b31 0xfc0b98015002e) (w 0x2c00780010012 0x74000400b8036 0x24007803f0016 0x660708018802b)))) (q (q (q (w 0x24007803f1aee 0x6e00a800b0002 0x6c00b80191b65 0xfc000800b002a) (w 0x60188009001e 0x6ca004c46101d1 0xd8465680a11056 0x2e0008b8f0416)) (q (w 0x26000800908d5 0x26c007c0271ba5 0xcb45c78b91018e 0x2e545c78ca90002) (w 0x2c7200ac0011722 0x51c24284c116aa 0x409682dd0eea 0x662358000802f))) (q (q (w 0x200dc1f30001 0x4d4000401d971e 0x8e09680008043 0x2013c1330001) (w 0xafc00040298586 0xbe16480008057 0x2018c2dd0001 0x90c0004033859a)) (q (w 0xe62f78000806b 0x201dc4b10001 0xb6c000403d857a 0x1061d98000807f) (w 0x2022ca0f0001 0xcb4000404b80e6 0x13e6cd8000809b 0x202ac07f0001)))))) (q (q (q (q (q (w 0x32d400040579966 0x14e029800080b3 0x202dc1d30001 0x51c000405d818e) (w 0x18e042800080bf 0x2034c30d0001 0x11b4000406f81ea 0x1d6128800080e7)) (q (w 0x203dc09b0001 0x2e8c000407d810e 0x206061800080ff 0x2041c12f0001) (w 0x1dd4000408591be 0x60558000810f 0xc4043848506ad 0x23600a8036810f))) (q (q (w 0x13045e283910b89 0xc402f84851146 0x22c14b40318046 0xe400a8075035e) (w 0xa424b405f8076 0x2cc338408b85ce 0xccc37382670846 0x2f045e180a900ce)) (q (w 0xf45eb83c50722 0xc0d782970052 0x22c2a5803900ea 0x12e4046803b00be) (w 0xf45e0405f802a 0x19e2e5838707ca 0x5425c803900be 0x20ac656405f811a)))) (q (q (q (w 0x17c00a800310ca 0x185c035408b8406 0x94a035c6710d5e 0x273400881c70916) (w 0x39c1f182708023 0x1ac4558011018a 0x260c20d881d0b8e 0x219401582a507da)) (q (w 0x7640518235092e 0xfc42b38013073e 0x16e4025406b8972 0x2460038021042e) (w 0x17ec00880c51449 0x454015873301ae 0x4c048849700d6 0x28c0ec83f1073e))) (q (q (w 0x22c02f808d0972 0x4600a8003046a 0xc2c5598b230419 0x2f4125846f0ff6) (w 0x17cc4a186570ce2 0x4e53f88c50bf2 0x233c27a830b00a1 0x1e643c987890f2a)) (q (w 0x108c03b40518a96 0x1ce439f8dd10092 0xba024c7230e5e 0x36c08a807d0176) (w 0x8d402880490026 0xba009c54b0006 0x2bc13d82cf022a 0x1ccc3f385fb01b6))))) (q (q (q (q (w 0xc11a80130f1a 0x2dc23440138a96 0x126c237839d0093 0x106c06888bf0ce2) (w 0x172c017803f045a 0x12e40ea83c5070e 0xac22f841e80d7 0x354038806c8057)) (q (w 0x36c185841b03fa 0x1ccc3f087c1045a 0xbc035803f0f1a 0x172c0ea83c50056) (w 0x8d4008854b0026 0x5425c80750006 0x46045805f011a 0x5408980310089))) (q (q (w 0x44a009c011011a 0x4e0098011002e 0x4c00bc0450225 0xe403340138022) (w 0x4400980170063 0x4600a84b9011a 0x4e01b80350005 0x1a2008c0150022)) (q (w 0xa00bc2a11c56 0xa7403440298052 0x5c01c80a5052e 0x16c2d88056802f) (w 0xe6401b8027172a 0x17201cc011006b 0x15e064807b011e 0x941bc89b110c9)))) (q (q (q (w 0x12e41e0820300f2 0x4401c802700ae 0x2aec0448000804b 0xe601380830846) (w 0xf8c03080c51441 0xf140478089010a 0x20c2a58bd710ca 0x16e11a802700ae)) (q (w 0x31416782311935 0x1c02a80010096 0xc012805100b6 0x152c01380570072) (w 0xb2000c0110106 0xc2c40c86dd00a6 0x1f843f385fb0f82 0x152c01280010f1a))) (q (q (w 0x5b2000c0110106 0x9c0008173001a 0x7c00940018022 0x4008806306b6) (w 0x4401380568003 0x40c0808420801b 0x219402a800516fe 0x40418003006e)) (q (w 0x112002c00d0022 0xc4065401f810e 0x2242e5801f034a 0x23c042868502da) (w 0x9c003808307d6 0x9400684b9000a 0x212002c0110002 0x3601d80171a42)))))))) (q (q (q (q (w 0x1fc037805510c9 0x40028063001a 0x7401b40018022 0xee2006c019000b) (w 0x2e52008c0010782 0x3c03d4017809a 0x2e4400e805d002e 0xd34027809c801f)) (q (w 0xcc43285cd08f6 0x5e00780010102 0x11ec020803d0005 0x1c0008bd70b9a) (w 0x34008800f002e 0x11ec02485bc801b 0xcc356801f8b9a 0x5c0038bd7001a))) (q (q (w 0x1e0008011001e 0x3600281a9006d 0xa40034011800e 0x32a4003400b8016) (w 0x2e00583c1002f 0x5e00e8b91002d 0x1d0c1c88a7b13cd 0x8401189dd0d66)) (q (w 0x2c00b800308f6 0x1e00080070022 0x2e1f2802b03a9 0x7402c80090369) (w 0x400385cf006e 0x7a004c00d0732 0x37b45c883870016 0x1c000800914f2)))) (q (q (q (w 0x7a004c035000f 0x4001834d0722 0x1c0138009001e 0xe02c80028003) (w 0x600a80130001 0x66c032833917ad 0x7401d800510ca 0x64002c0030002)) (q (w 0x1401f802e800f 0x24021823a8013 0x1400380030036 0x7401480038002) (w 0x42188ca8800b 0x37fa001c0050006 0x162068431008e 0x10c4184801d1ba5))) (q (w 0x40018005081a 0x328403981ae800b 0x2fc01d840d0862 0xe0008003000a) (w 0x182c10001 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h24 h32 h56 h59 h61 h73 h95 h97 h109 h111 h123 h125 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2454419 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4165,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1057,(R (R Z2191 u47 47) u59 59),Z3489⟩,⟨Z333,(R (R Z1389 u95 95) u123 123),(R u109 Z2362 109),Z3773⟩,⟨Z597,(R u98 Z1742 98),Z2693,Z3935⟩,⟨(R u32 Z789 32),(R u98 Z1942 98),(R u126 Z3010 126),(R Z4031 u23 23)⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1121 82),Z2228,Z3579⟩,⟨(R Z400 u88 88),Z1429,(R Z2461 u64 64),Z3831⟩,⟨(R Z643 u45 45),Z1781,Z2745,Z3959⟩,⟨(R Z827 u96 96),(R Z2010 u111 111),(R u63 (R u61 Z3135 61) 63),Z4056⟩⟩,⟨⟨Z185,Z1268,Z2257,Z3639⟩,⟨(R (R Z509 u66 66) u73 73),Z1481,(R u34 (R u18 Z2551 18) 34),Z3870⟩,⟨Z694,(R u98 Z1828 98),(R u127 Z2850 127),(R Z3981 u23 23)⟩,⟨(R u82 Z907 82),(R Z2058 u120 120),(R u126 (R Z3226 u125 125) 126),Z4105⟩⟩,⟨⟨Z244,(R u82 Z1328 82),(R u109 Z2311 109),Z3706⟩,⟨Z544,(R u126 Z1546 126),Z2624,(R Z3912 u8 8)⟩,⟨(R (R Z748 u31 31) u47 47),(R u109 Z1892 109),(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨Z960,(R u34 Z2131 34),Z3328,Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1064,(R (R Z2196 u47 47) u59 59),Z3498⟩,⟨Z340,Z1394,Z2368,Z3789⟩,⟨Z610,Z1752,Z2700,Z3942⟩,⟨Z804,(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64),Z4038⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1176 u88 88) u95 95),Z2233,Z3596⟩,⟨(R Z404 u88 88),(R Z1441 u96 96),(R Z2485 u111 111),Z3848⟩,⟨Z652,Z1791,(R Z2751 u125 125),Z3964⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,(R u126 Z3214 126),Z4060⟩⟩,⟨⟨(R u1 Z205 1),(R Z1286 u73 73),Z2262,Z3651⟩,⟨Z516,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),(R Z3895 u8 8)⟩,⟨Z703,(R u98 Z1839 98),(R u56 (R u24 Z2878 24) 56),Z3985⟩,⟨(R u82 Z914 82),Z2068,(R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127),Z4109⟩⟩,⟨⟨Z288,(R u82 Z1334 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3722⟩,⟨Z548,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2641 u123 123),Z3918⟩,⟨(R Z772 u111 111),(R Z1901 u97 97),Z2968,Z4013⟩,⟨Z964,(R u98 Z2145 98),Z3339,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1071,(R (R Z2217 u111 111) u123 123),Z3553⟩,⟨Z344,(R u32 Z1401 32),(R u126 Z2374 126),Z3800⟩,⟨Z616,Z1766,Z2729,Z3947⟩,⟨Z810,(R (R Z1982 u47 47) u55 55),Z3111,Z4043⟩⟩,⟨⟨Z139,(R (R Z1180 u88 88) u95 95),Z2241,Z3616⟩,⟨(R u1 Z415 1),(R Z1446 u96 96),Z2511,Z3860⟩,⟨(R u109 Z659 109),(R Z1796 u97 97),(R u126 Z2787 126),Z3970⟩,⟨(R u82 (R u65 Z864 65) 82),(R u56 Z2028 56),(R u126 Z3218 126),Z4081⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1302 18),Z2268,Z3672⟩,⟨Z524,(R u32 Z1501 32),Z2594,(R (R Z3900 u8 8) u23 23)⟩,⟨Z719,Z1852,(R u61 Z2918 61),Z3994⟩,⟨(R (R Z938 u20 20) u23 23),Z2093,Z3317,Z4116⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),Z2342,Z3758⟩,⟨Z558,(R u34 (R u1 Z1669 1) 34),(R Z2646 u123 123),Z3923⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1916 34),(R u126 Z2992 126),(R Z4020 u23 23)⟩,⟨(R u82 Z1010 82),(R u98 Z2154 98),Z3452,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3572⟩,⟨Z350,(R u32 Z1413 32),(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨Z620,Z1777,Z2736,Z3954⟩,⟨Z818,(R Z2005 u111 111),(R Z3118 u123 123),Z4048⟩⟩,⟨⟨Z175,Z1239,Z2253,Z3620⟩,⟨(R u1 Z424 1),(R u61 Z1466 61),(R Z2537 u97 97),Z3864⟩,⟨Z671,(R u34 Z1810 34),(R u127 Z2843 127),Z3975⟩,⟨(R u82 Z901 82),Z2044,(R u126 Z3222 126),Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1319 82),Z2273,Z3686⟩,⟨Z530,(R u126 Z1533 126),(R (R Z2619 u55 55) u59 59),(R Z3906 u8 8)⟩,⟨Z723,Z1881,Z2946,Z4000⟩,⟨Z950,(R u34 Z2119 34),Z3323,Z4121⟩⟩,⟨⟨Z329,Z1370,(R u109 Z2357 109),Z3762⟩,⟨(R Z564 u73 73),(R u98 Z1736 98),(R Z2671 u20 20),Z3929⟩,⟨Z781,(R u98 Z1932 98),(R u126 Z2998 126),(R Z4026 u23 23)⟩,⟨Z1023,(R u98 Z2163 98),Z3464,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1058,(R Z2192 u47 47),Z3493⟩,⟨Z334,(R (R Z1390 u95 95) u123 123),(R u126 (R u109 Z2363 109) 126),Z3774⟩,⟨Z598,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2694 u120 120),Z3937⟩,⟨Z790,(R u98 Z1943 98),Z3015,(R Z4032 u23 23)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1126 u88 88),Z2229,Z3589⟩,⟨Z401,Z1430,(R Z2482 u111 111),Z3832⟩,⟨Z646,Z1782,(R Z2747 u125 125),Z3961⟩,⟨(R Z828 u96 96),Z2011,(R u63 (R u61 Z3137 61) 63),Z4057⟩⟩,⟨⟨Z187,Z1274,Z2258,Z3641⟩,⟨(R (R Z510 u66 66) u73 73),Z1490,(R u34 (R u18 Z2557 18) 34),Z3872⟩,⟨Z695,(R u98 Z1829 98),(R u127 Z2852 127),(R Z3982 u23 23)⟩,⟨(R u82 Z909 82),(R Z2060 u120 120),(R u126 (R Z3227 u125 125) 126),Z4106⟩⟩,⟨⟨Z256,(R u82 Z1329 82),(R u109 Z2320 109),Z3716⟩,⟨Z545,(R Z1547 u96 96),Z2632,(R Z3913 u8 8)⟩,⟨(R (R Z749 u31 31) u47 47),(R u109 Z1893 109),(R (R Z2961 u123 123) u125 125),Z4008⟩,⟨Z961,(R u34 Z2132 34),Z3333,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1065,Z2198,Z3500⟩,⟨Z341,(R u32 Z1395 32),(R u126 Z2369 126),Z3791⟩,⟨Z612,Z1763,(R u61 Z2705 61),(R Z3943 u23 23)⟩,⟨Z805,Z1955,(R (R Z3094 u59 59) u64 64),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1177 u88 88) u95 95),Z2235,Z3602⟩,⟨(R Z405 u88 88),(R Z1442 u96 96),(R Z2486 u111 111),Z3849⟩,⟨(R u109 Z653 109),Z1792,(R Z2752 u125 125),Z3965⟩,⟨(R u18 (R u1 Z840 1) 18),(R u56 Z2017 56),(R u126 Z3215 126),Z4062⟩⟩,⟨⟨(R u1 Z207 1),Z1288,Z2265,Z3661⟩,⟨Z518,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),(R Z3896 u8 8)⟩,⟨Z704,(R u98 Z1840 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3986⟩,⟨(R u82 (R Z916 u66 66) 82),Z2080,(R u127 (R u126 Z3291 126) 127),Z4111⟩⟩,⟨⟨(R Z294 u66 66),Z1341,(R (R u109 Z2327 109) u125 125),Z3724⟩,⟨Z555,(R u34 (R u1 Z1663 1) 34),(R Z2642 u123 123),Z3919⟩,⟨(R (R Z773 u95 95) u111 111),Z1905,Z2969,Z4014⟩,⟨Z966,(R u98 Z2148 98),Z3434,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1072,(R Z2218 u111 111),Z3559⟩,⟨Z345,Z1404,(R u126 Z2375 126),Z3813⟩,⟨Z617,Z1768,Z2730,Z3949⟩,⟨Z812,(R (R Z1983 u47 47) u55 55),Z3112,Z4044⟩⟩,⟨⟨Z172,(R Z1181 u95 95),Z2242,Z3617⟩,⟨(R u1 Z420 1),Z1447,Z2512,Z3861⟩,⟨(R u109 Z660 109),Z1799,(R u126 Z2788 126),Z3972⟩,⟨(R u82 (R u65 Z866 65) 82),Z2039,(R u126 Z3219 126),Z4085⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),Z2269,Z3680⟩,⟨Z525,(R u32 Z1503 32),Z2604,(R Z3901 u8 8)⟩,⟨Z720,Z1856,(R u61 Z2919 61),Z3995⟩,⟨(R (R Z940 u20 20) u23 23),(R u109 Z2096 109),Z3318,Z4117⟩⟩,⟨⟨Z315,(R (R Z1366 u31 31) u59 59),Z2344,Z3759⟩,⟨(R Z559 u73 73),(R u34 Z1723 34),Z2647,Z3924⟩,⟨Z777,(R u34 Z1918 34),Z2994,(R Z4022 u23 23)⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3460,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1109 82),Z2223,Z3575⟩,⟨Z351,Z1423,(R (R Z2458 u47 47) u64 64),Z3828⟩,⟨Z621,Z1778,Z2738,Z3955⟩,⟨Z821,(R Z2006 u111 111),(R Z3119 u123 123),Z4051⟩⟩,⟨⟨Z176,Z1260,Z2254,Z3632⟩,⟨(R u1 Z426 1),(R Z1468 u31 31),(R Z2538 u97 97),Z3866⟩,⟨Z677,(R u34 Z1811 34),(R u127 Z2846 127),Z3976⟩,⟨(R u82 Z902 82),Z2046,(R u126 Z3223 126),Z4097⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1322 82),Z2275,Z3688⟩,⟨Z531,(R u126 Z1535 126),(R (R Z2620 u55 55) u59 59),(R Z3907 u8 8)⟩,⟨Z724,Z1882,Z2948,Z4002⟩,⟨Z951,(R u34 Z2122 34),Z3324,Z4122⟩⟩,⟨⟨Z330,Z1375,(R u126 (R u109 Z2358 109) 126),Z3763⟩,⟨Z565,(R u98 Z1737 98),Z2681,Z3931⟩,⟨(R u32 Z783 32),(R u98 Z1936 98),Z3001,(R Z4027 u23 23)⟩,⟨Z1051,Z2166,Z3465,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1059,(R (R Z2193 u47 47) u59 59),Z3495⟩,⟨Z335,(R (R Z1392 u95 95) u123 123),(R u126 (R u109 Z2365 109) 126),Z3784⟩,⟨Z601,Z1746,(R Z2696 u120 120),Z3938⟩,⟨(R u32 Z793 32),(R u98 Z1944 98),Z3071,Z4034⟩⟩,⟨⟨(R u65 Z125 65),Z1167,Z2230,Z3593⟩,⟨(R Z402 u88 88),Z1436,(R Z2483 u111 111),Z3843⟩,⟨Z647,Z1789,(R Z2748 u125 125),Z3962⟩,⟨(R Z829 u96 96),Z2013,(R u63 (R u61 Z3139 61) 63),Z4058⟩⟩,⟨⟨(R Z191 u66 66),(R Z1282 u73 73),Z2259,Z3642⟩,⟨Z512,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z700,(R u98 Z1836 98),(R Z2855 u120 120),Z3983⟩,⟨(R u82 Z910 82),Z2064,(R u126 (R Z3228 u125 125) 126),Z4107⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3719⟩,⟨Z546,(R u32 (R u24 Z1617 24) 32),Z2633,(R Z3915 u8 8)⟩,⟨(R (R Z750 u31 31) u47 47),Z1894,(R (R Z2964 u123 123) u125 125),Z4011⟩,⟨Z962,(R u34 Z2134 34),Z3335,Z4138⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z1069,Z2200,Z3505⟩,⟨Z342,Z1398,Z2370,Z3792⟩,⟨Z613,Z1764,(R u61 Z2708 61),Z3944⟩,⟨Z807,Z1958,(R (R Z3096 u59 59) u64 64),Z4041⟩⟩,⟨⟨(R u65 Z129 65),(R Z1178 u88 88),Z2236,Z3613⟩,⟨(R u1 Z411 1),(R Z1443 u96 96),Z2488,Z3854⟩,⟨(R u109 Z654 109),(R Z1794 u97 97),Z2753,Z3967⟩,⟨(R u82 (R u65 Z859 65) 82),(R u56 Z2019 56),(R u126 Z3216 126),Z4063⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1293 18),Z2266,Z3668⟩,⟨Z519,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),(R Z3897 u8 8)⟩,⟨Z705,(R u98 Z1841 98),Z2912,Z3991⟩,⟨Z917,(R Z2089 u45 45),(R u127 (R u126 Z3293 126) 127),Z4112⟩⟩,⟨⟨(R Z296 u66 66),Z1349,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3745⟩,⟨Z556,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3921⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1910 34),Z2981,(R Z4017 u23 23)⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3439,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1074,(R (R Z2219 u111 111) u123 123),Z3560⟩,⟨Z346,(R u32 Z1406 32),Z2435,Z3817⟩,⟨Z618,Z1769,Z2732,Z3950⟩,⟨Z814,(R (R Z1984 u47 47) u55 55),Z3114,Z4045⟩⟩,⟨⟨Z173,Z1235,Z2250,Z3618⟩,⟨(R u1 Z421 1),(R u61 Z1454 61),Z2513,Z3862⟩,⟨(R u109 Z664 109),(R u34 Z1800 34),(R u126 Z2799 126),Z3973⟩,⟨(R u18 Z887 18),Z2041,(R u126 Z3220 126),Z4088⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1306 18),Z2270,Z3683⟩,⟨Z528,(R u32 Z1512 32),(R (R Z2615 u55 55) u59 59),(R Z3902 u8 8)⟩,⟨Z721,(R Z1877 u45 45),Z2920,Z3996⟩,⟨Z948,(R u109 Z2102 109),Z3319,Z4118⟩⟩,⟨⟨Z318,(R (R Z1367 u31 31) u59 59),(R (R Z2354 u45 45) u62 62),Z3760⟩,⟨(R Z560 u73 73),(R u34 (R Z1729 u2 2) 34),(R u56 Z2652 56),Z3926⟩,⟨Z778,(R u34 Z1922 34),Z2995,(R Z4023 u23 23)⟩,⟨(R u82 Z1012 82),(R u98 Z2158 98),Z3462,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1119 82),Z2224,Z3577⟩,⟨Z352,Z1424,(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z630,Z1779,Z2739,Z3956⟩,⟨(R Z824 u96 96),(R Z2008 u111 111),(R Z3120 u123 123),Z4053⟩⟩,⟨⟨Z177,Z1262,Z2255,Z3633⟩,⟨Z497,Z1478,(R Z2539 u97 97),Z3868⟩,⟨Z681,(R u98 Z1826 98),(R u127 Z2847 127),Z3978⟩,⟨(R u82 Z903 82),Z2052,(R u126 (R Z3224 u125 125) 126),Z4099⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),(R u109 Z2307 109),Z3697⟩,⟨Z532,(R u126 Z1536 126),Z2621,(R Z3909 u8 8)⟩,⟨Z735,(R u109 Z1886 109),Z2958,Z4005⟩,⟨Z952,(R u34 Z2125 34),Z3325,Z4133⟩⟩,⟨⟨Z331,Z1381,(R u109 Z2359 109),Z3764⟩,⟨Z588,(R u98 Z1739 98),Z2682,Z3933⟩,⟨Z784,(R u98 Z1937 98),(R u126 Z3003 126),(R Z4028 u23 23)⟩,⟨Z1052,Z2170,Z3467,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1063,(R (R Z2195 u47 47) u59 59),Z3496⟩,⟨Z336,(R (R Z1393 u95 95) u123 123),(R u126 Z2367 126),Z3787⟩,⟨Z607,Z1751,(R Z2699 u120 120),Z3940⟩,⟨(R u32 Z796 32),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩,⟨⟨(R u65 Z126 65),Z1171,Z2231,Z3594⟩,⟨(R Z403 u88 88),Z1440,(R Z2484 u111 111),Z3847⟩,⟨(R u109 Z648 109),Z1790,(R Z2750 u125 125),(R Z3963 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u56 Z2014 56),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4059⟩⟩,⟨⟨Z194,(R Z1285 u73 73),Z2261,Z3649⟩,⟨Z513,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z701,(R u98 Z1837 98),(R u56 (R u24 Z2872 24) 56),Z3984⟩,⟨(R u82 Z912 82),Z2067,(R u127 Z3250 127),Z4108⟩⟩,⟨⟨Z287,(R u82 Z1332 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3721⟩,⟨Z547,(R u32 (R u24 Z1623 24) 32),Z2636,(R Z3916 u8 8)⟩,⟨(R Z771 u95 95),(R u109 Z1898 109),Z2965,Z4012⟩,⟨Z963,(R u34 Z2137 34),Z3337,Z4139⟩⟩⟩,⟨⟨⟨Z88,Z1070,Z2211,Z3506⟩,⟨Z343,(R u32 Z1400 32),(R u126 Z2371 126),Z3794⟩,⟨Z615,Z1765,(R u61 Z2717 61),Z3945⟩,⟨Z808,(R (R Z1979 u47 47) u55 55),Z3110,Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1179 u88 88) u95 95),Z2240,Z3614⟩,⟨(R u1 Z414 1),(R Z1445 u96 96),Z2499,Z3858⟩,⟨Z658,(R Z1795 u97 97),(R (R Z2778 u22 22) u62 62),Z3969⟩,⟨(R u82 (R u65 Z862 65) 82),(R u56 Z2025 56),(R u126 Z3217 126),Z4079⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2267,Z3670⟩,⟨Z522,Z1500,(R u98 (R u82 Z2587 82) 98),(R Z3899 u8 8)⟩,⟨Z706,Z1850,(R u61 Z2917 61),Z3993⟩,⟨Z937,(R u109 Z2091 109),(R u127 Z3296 127),Z4115⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u31 31) u59 59),Z2329,Z3756⟩,⟨Z557,(R u34 (R u1 Z1668 1) 34),(R Z2645 u123 123),(R Z3922 u23 23)⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1911 34),(R Z2990 u62 62),(R Z4018 u23 23)⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3445,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1075,(R (R Z2221 u111 111) u123 123),Z3561⟩,⟨Z347,(R u32 Z1407 32),Z2446,Z3823⟩,⟨Z619,Z1770,Z2733,Z3952⟩,⟨Z816,Z1985,Z3115,Z4047⟩⟩,⟨⟨Z174,Z1236,Z2252,Z3619⟩,⟨(R u1 Z423 1),(R u61 Z1457 61),Z2525,Z3863⟩,⟨(R Z665 u73 73),(R u34 Z1802 34),(R Z2802 u120 120),Z3974⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2042,(R u126 Z3221 126),Z4091⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1316 82),Z2271,Z3684⟩,⟨Z529,(R (R Z1525 u22 22) u62 62),(R (R Z2616 u55 55) u59 59),(R Z3904 u8 8)⟩,⟨Z722,(R u109 Z1880 109),(R u61 Z2931 61),Z3999⟩,⟨Z949,(R (R Z2114 u73 73) u97 97),Z3321,Z4119⟩⟩,⟨⟨Z328,Z1369,(R u109 Z2356 109),Z3761⟩,⟨(R Z562 u73 73),(R u98 Z1735 98),(R u56 Z2664 56),Z3928⟩,⟨(R u32 Z780 32),Z1929,(R u126 Z2997 126),(R Z4025 u23 23)⟩,⟨(R Z1021 u88 88),(R u98 Z2160 98),Z3463,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1120 82),Z2226,Z3578⟩,⟨Z381,Z1428,(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨Z632,Z1780,Z2742,Z3958⟩,⟨(R Z826 u96 96),(R Z2009 u111 111),(R Z3122 u123 123),Z4054⟩⟩,⟨⟨Z184,Z1265,Z2256,Z3635⟩,⟨Z498,Z1479,Z2541,Z3869⟩,⟨Z690,(R u98 Z1827 98),(R u127 Z2849 127),Z3979⟩,⟨(R u82 Z906 82),Z2055,(R u126 (R Z3225 u125 125) 126),Z4103⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),(R u109 Z2309 109),Z3704⟩,⟨Z543,(R u126 Z1545 126),Z2623,(R Z3911 u8 8)⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z1887 109),(R (R Z2959 u123 123) u125 125),Z4006⟩,⟨Z953,(R u34 Z2128 34),Z3327,Z4134⟩⟩,⟨⟨Z332,(R Z1388 u95 95),(R u126 (R u109 Z2361 109) 126),Z3771⟩,⟨Z590,(R u98 Z1740 98),Z2683,Z3934⟩,⟨(R u32 Z787 32),(R u98 Z1938 98),(R u126 Z3004 126),(R Z4029 u23 23)⟩,⟨Z1053,Z2179,Z3488,Z4160⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
