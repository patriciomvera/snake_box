import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1875654 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1630279) (lf 1056893) (lf 141838208024582)) (node (lf 46731190542357) (lf 942163) (lf 3473751) (lf 46731190542357)) (node (lf 88521223381137) (lf 13208364209916567371846) (lf 3539327) (lf 88521223381137)) (node (lf 101167352037526) (lf 111225898279995991730552880) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1122313) (lf 13490512009) (lf 3514795) (lf 1122313)) (node (lf 31338296188951) (lf 188022394601494) (lf 3162467) (lf 31338296188951)) (node (lf 1400875) (lf 13282196222757367775272) (lf 1917034) (lf 1400875)) (node (lf 34638710399027) (lf 134156727894194) (lf 34638710399027) (lf 34638710399027))) (node (node (lf 7453250302387237781643) (lf 7315628109) (lf 3309867) (lf 7453250302387237781643)) (node (lf 3959660571) (lf 190221686292554) (lf 3244397) (lf 3959660571)) (node (lf 1450033) (lf 129758144512170) (lf 1450033) (lf 1450033)) (node (lf 68723839311901) (lf 138555110105300) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 6493974569610265067656) (lf 1504262753647902734) (lf 3178821) (lf 6493974569610265067656)) (node (lf 1319055) (lf 1585337443753328720) (lf 3424633) (lf 1319055)) (node (lf 4094074931) (lf 16980484331) (lf 4094074931) (lf 4094074931)) (node (lf 35738221944865) (lf 2072701) (lf 35738221944865) (lf 35738221944865)))) (node (node (node (lf 9799024774) (lf 843847) (lf 1056881) (lf 9799024774)) (node (lf 30238247673863) (lf 7852499029) (lf 3440987) (lf 30238247673863)) (node (lf 19596214312) (lf 127558852821158) (lf 131951059927056) (lf 19596214312)) (node (lf 66524279136281) (lf 132506990739664) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 109961364447366) (lf 1663051) (lf 3522833) (lf 109961364447366)) (node (lf 101715094462601) (lf 729173) (lf 3408231) (lf 101715094462601)) (node (lf 15772115115) (lf 136905372803273) (lf 2064508) (lf 15772115115)) (node (lf 11584834534455804051482) (lf 68727597867123) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 9731940491) (lf 14832738507) (lf 3506487) (lf 9731940491)) (node (lf 10537361547) (lf 1810525) (lf 3441009) (lf 10537361547)) (node (lf 16174817457) (lf 1941613) (lf 16174817457) (lf 16174817457)) (node (lf 12685107357) (lf 13872528070710125199448) (lf 12685107357) (lf 12685107357))) (node (node (lf 1204243) (lf 663625) (lf 3293509) (lf 1204243)) (node (lf 35736342732825) (lf 1585337443484827680) (lf 3219847) (lf 35736342732825)) (node (lf 93091568025198314593337364) (lf 16175177933) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 106115557171377) (lf 14020102025498824769596) (lf 106115557171377) (lf 106115557171377)))) (node (node (node (lf 4764852231) (lf 7047028807) (lf 3187075) (lf 4764852231)) (node (lf 3691175943) (lf 14295916693) (lf 3318163) (lf 3691175943)) (node (lf 127005875298439) (lf 66528037642343) (lf 136349643374616) (lf 127005875298439)) (node (lf 66524279021593) (lf 1990771) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 5033287691) (lf 876619) (lf 3522845) (lf 5033287691)) (node (lf 6789122479188201341064) (lf 8120901657) (lf 3211625) (lf 6789122479188201341064)) (node (lf 1548459) (lf 1925227) (lf 1548459) (lf 1548459)) (node (lf 103366643826842) (lf 13724936101522781667380) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1215980696489771014) (lf 15906480269) (lf 3162431) (lf 1215980696489771014)) (node (lf 1286173) (lf 761885) (lf 3359091) (lf 1286173)) (node (lf 63225878454323) (lf 68727060930637) (lf 63225878454323) (lf 63225878454323)) (node (lf 16980123837) (lf 136905641238745) (lf 16980123837) (lf 16980123837))) (node (node (lf 5570256915) (lf 7583965257) (lf 3457357) (lf 5570256915)) (node (lf 2214797329) (lf 194620672491619) (lf 3441021) (lf 2214797329)) (node (lf 34638307581975) (lf 7449960551) (lf 34638307581975) (lf 34638307581975)) (node (lf 106115489988768) (lf 139104597278908) (lf 106115489988768) (lf 106115489988768)))) (node (node (node (lf 11208351879) (lf 99135754527527676485877768) (lf 3326211) (lf 11208351879)) (node (lf 12282159251) (lf 16443482325) (lf 3473761) (lf 12282159251)) (node (lf 3825606697) (lf 66527500754985) (lf 1490998) (lf 3825606697)) (node (lf 136902151184537) (lf 1666395090623021106) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624270987) (lf 15705145547) (lf 3309861) (lf 13624270987)) (node (lf 1269787) (lf 136903762026649) (lf 3391851) (lf 1269787)) (node (lf 1941681) (lf 13355938164155175485482) (lf 1941681) (lf 1941681)) (node (lf 68723839311931) (lf 139104933028053) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 18143082831881) (lf 7449698375) (lf 3408193) (lf 18143082831881)) (node (lf 8117414155484147122316) (lf 139103053717661) (lf 3277173) (lf 8117414155484147122316)) (node (lf 133602945163411) (lf 139104396091627) (lf 133602945163411) (lf 133602945163411)) (node (lf 4362592311) (lf 136905574121688) (lf 4362592311) (lf 4362592311))) (node (node (lf 14161240211) (lf 114912656949392) (lf 3490127) (lf 14161240211)) (node (lf 12953329821) (lf 15705358563) (lf 3408255) (lf 12953329821)) (node (lf 101717107957911) (lf 62129722695729) (lf 101717107957911) (lf 101717107957911)) (node (lf 1679561) (lf 909375) (lf 1679561) (lf 1679561))))) (node (node (node (node (lf 1138823) (lf 598087) (lf 8658034801) (lf 1138823)) (node (lf 116558702747794) (lf 679955) (lf 3490135) (lf 116558702747794)) (node (lf 106113677893785) (lf 13208364209916567142438) (lf 83572547584016) (lf 106113677893785)) (node (lf 100617260679318) (lf 132507057856721) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 13745036271623) (lf 15638077641) (lf 3547567) (lf 13745036271623)) (node (lf 84628054144109948558278664) (lf 188022394503190) (lf 3309923) (lf 84628054144109948558278664)) (node (lf 58827831861259) (lf 13282196226605859799080) (lf 1966192) (lf 58827831861259)) (node (lf 34638710399003) (lf 134156727763122) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 15944059559947) (lf 7315496973) (lf 3211569) (lf 15944059559947)) (node (lf 3959644179) (lf 190221686292506) (lf 3309933) (lf 3959644179)) (node (lf 62126769446929) (lf 129758144315562) (lf 62126769446929) (lf 62126769446929)) (node (lf 68723570810909) (lf 2039929) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 7674566190327676371080) (lf 1712209) (lf 3195205) (lf 7674566190327676371080)) (node (lf 1237135) (lf 1585317652275527712) (lf 3449251) (lf 1237135)) (node (lf 4094107701) (lf 15906726093) (lf 4094107701) (lf 4094107701)) (node (lf 96718788228421268288241696) (lf 68727329366109) (lf 96718788228421268288241696) (lf 96718788228421268288241696)))) (node (node (node (lf 1105927) (lf 581639) (lf 8657969217) (lf 1105927)) (node (lf 1677910023) (lf 14564368595) (lf 3473755) (lf 1677910023)) (node (lf 1368103) (lf 127558852591782) (lf 1245208) (lf 1368103)) (node (lf 66524816023605) (lf 132506990739632) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 1138699) (lf 630859) (lf 3375385) (lf 1138699)) (node (lf 119309428007061) (lf 729161) (lf 3424615) (lf 119309428007061)) (node (lf 15771984011) (lf 131957033582792) (lf 131953610063926) (lf 15771984011)) (node (lf 11584834534455803985946) (lf 66528306159669) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 10537246859) (lf 15906480331) (lf 3522871) (lf 10537246859)) (node (lf 12550643867) (lf 761941) (lf 3457393) (lf 12550643867)) (node (lf 16174686353) (lf 68727060930667) (lf 16174686353) (lf 16174686353)) (node (lf 16980091067) (lf 13872528070710125199416) (lf 16980091067) (lf 16980091067))) (node (node (lf 1812127763) (lf 925777) (lf 3342661) (lf 1812127763)) (node (lf 2214830105) (lf 12987084339227268874272) (lf 3375485) (lf 2214830105)) (node (lf 1499191) (lf 7584211051) (lf 1499191) (lf 1499191)) (node (lf 106115288670369) (lf 14020102025498287898684) (lf 106115288670369) (lf 106115288670369)))) (node (node (node (lf 2617434119) (lf 4899528713) (lf 3195139) (lf 2617434119)) (node (lf 100615582834835) (lf 14832836821) (lf 3375457) (lf 100615582834835)) (node (lf 12215181446) (lf 62129454243913) (lf 138548666662936) (lf 12215181446)) (node (lf 106115288719513) (lf 1666395641519816786) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 2885902347) (lf 614411) (lf 3178789) (lf 2885902347)) (node (lf 7969822190145161576596) (lf 8120901717) (lf 3309929) (lf 7969822190145161576596)) (node (lf 1941675) (lf 13355938164705535475786) (lf 1941675) (lf 1941675)) (node (lf 103366643761306) (lf 139104933028083) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 9731956875) (lf 5436432455) (lf 3211583) (lf 9731956875)) (node (lf 33537319477275) (lf 8389369885) (lf 3391859) (lf 33537319477275)) (node (lf 11289668611578937106450) (lf 1639371844329750604) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 139101174472861) (lf 136905641238713) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 12013707411) (lf 7583965201) (lf 3359055) (lf 12013707411)) (node (lf 4362346521) (lf 194621209362531) (lf 3506557) (lf 4362346521)) (node (lf 11437260579666835947542) (lf 909419) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 106115221553312) (lf 139104060407996) (lf 106115221553312) (lf 106115221553312)))) (node (node (node (lf 11208417415) (lf 14027399367) (lf 3350935) (lf 11208417415)) (node (lf 12282159239) (lf 16443416725) (lf 3490145) (lf 12282159239)) (node (lf 7046832169) (lf 66528037642313) (lf 1523770) (lf 7046832169)) (node (lf 136352328261814) (lf 134706483716307) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 11476885643) (lf 13691871370) (lf 3326245) (lf 11476885643)) (node (lf 1946378259) (lf 119311240331416) (lf 3457387) (lf 1946378259)) (node (lf 1548429) (lf 130307900334283) (lf 1548429) (lf 1548429)) (node (lf 33539064504349) (lf 138555110105330) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 82209907429036952849072136) (lf 1504262754050588742) (lf 3440961) (lf 82209907429036952849072136)) (node (lf 8117414157133615890572) (lf 139103053652125) (lf 3252619) (lf 8117414157133615890572)) (node (lf 133603213598867) (lf 132507057873101) (lf 133603213598867) (lf 133603213598867)) (node (lf 4228341815) (lf 136905574121656) (lf 4228341815) (lf 4228341815))) (node (node (lf 14161436819) (lf 1728595) (lf 3359063) (lf 14161436819)) (node (lf 10805780625) (lf 16242229475) (lf 3441023) (lf 10805780625)) (node (lf 100617327796375) (lf 62129454063665) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745097) (lf 210015311740990) (lf 1745097) (lf 1745097))))) (node (node (node (node (lf 1204359) (lf 6912811079) (lf 1056889) (lf 1204359)) (node (lf 1237015) (lf 14228807826) (lf 3359067) (lf 1237015)) (node (lf 106113677861009) (lf 13208364209366475784230) (lf 1179664) (lf 106113677861009)) (node (lf 1515577) (lf 132507057856689) (lf 1515577) (lf 1515577))) (node (node (lf 900803498022609030) (lf 15638143177) (lf 3383707) (lf 900803498022609030)) (node (lf 84628054252200188107210760) (lf 188021991850006) (lf 3342691) (lf 84628054252200188107210760)) (node (lf 163831125205002) (lf 136905372803303) (lf 1982578) (lf 163831125205002)) (node (lf 32439015923739) (lf 133605831098546) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 42333143965709) (lf 100344827939109294114947084) (lf 3162419) (lf 42333143965709)) (node (lf 3959644171) (lf 190221686226970) (lf 3285391) (lf 3959644171)) (node (lf 1369129474381381648) (lf 1062978719843958954) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12953559227) (lf 66528306077753) (lf 12953559227) (lf 12953559227))) (node (node (lf 7674638256168252850316) (lf 663629) (lf 3227973) (lf 7674638256168252850316)) (node (lf 87971266216078) (lf 1585337443753328672) (lf 3506553) (lf 87971266216078)) (node (lf 3825639445) (lf 139104396091597) (lf 3825639445) (lf 3825639445)) (node (lf 96718788228421268288176160) (lf 14020102025498824900700) (lf 96718788228421268288176160) (lf 96718788228421268288176160)))) (node (node (node (lf 1543626759) (lf 13423403142) (lf 1056833) (lf 1543626759)) (node (lf 3691192343) (lf 14832804051) (lf 3490139) (lf 3691192343)) (node (lf 56628540137479) (lf 127008761233574) (lf 105563317338136) (lf 56628540137479)) (node (lf 66524279119897) (lf 132506990543024) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 1812062219) (lf 7181279307) (lf 3522841) (lf 1812062219)) (node (lf 101715631349897) (lf 991321) (lf 3457383) (lf 101715631349897)) (node (lf 129205167022219) (lf 136355080093896) (lf 138551351017536) (lf 129205167022219)) (node (lf 103916399648923) (lf 68727597867093) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1171471) (lf 14832771277) (lf 3359035) (lf 1171471)) (node (lf 12550627475) (lf 761933) (lf 3482023) (lf 12550627475)) (node (lf 132504104607889) (lf 62129722712141) (lf 132504104607889) (lf 132504104607889)) (node (lf 139100906021021) (lf 13872528070710125068344) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 3422740499) (lf 663569) (lf 3375433) (lf 3422740499)) (node (lf 2214830097) (lf 1859683) (lf 3391869) (lf 2214830097)) (node (lf 34638441930803) (lf 7584211047) (lf 34638441930803) (lf 34638441930803)) (node (lf 106115490054320) (lf 139104597410012) (lf 106115490054320) (lf 106115490054320)))) (node (node (node (lf 11208302727) (lf 7047094345) (lf 3227907) (lf 11208302727)) (node (lf 12282175639) (lf 16443449557) (lf 3408225) (lf 12282175639)) (node (lf 15436406918) (lf 62129454243881) (lf 1277980) (lf 15436406918)) (node (lf 136902151184567) (lf 1666395641519816754) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 11476770955) (lf 7181262859) (lf 3195173) (lf 11476770955)) (node (lf 7969822186296669536392) (lf 8120901705) (lf 3342697) (lf 7969822186296669536392)) (node (lf 1548465) (lf 13355938164705535475754) (lf 1548465) (lf 1548465)) (node (lf 102816283967642) (lf 136905641320661) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956871) (lf 7449747531) (lf 3350935) (lf 9731956871)) (node (lf 85837127663781805736280084) (lf 8389369941) (lf 3424627) (lf 85837127663781805736280084)) (node (lf 102816619585683) (lf 1639378441399517260) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980091037) (lf 136905641107641) (lf 16980091037) (lf 16980091037))) (node (node (lf 12013723795) (lf 132505178579089) (lf 3440975) (lf 12013723795)) (node (lf 4362346513) (lf 194621209395299) (lf 3359103) (lf 4362346513)) (node (lf 11437233557518980268054) (lf 909415) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 869298094524989600) (lf 1139544861982818492) (lf 869298094524989600) (lf 869298094524989600)))) (node (node (node (lf 13355901063) (lf 14564270279) (lf 3449251) (lf 13355901063)) (node (lf 819738705199775878) (lf 5973368903) (lf 3514795) (lf 819738705199775878)) (node (lf 7046897705) (lf 66528037642281) (lf 1572928) (lf 7046897705)) (node (lf 136351858475160) (lf 134706483716275) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 13624369291) (lf 1679437) (lf 3326247) (lf 13624369291)) (node (lf 32437539397643) (lf 6241804363) (lf 3506539) (lf 32437539397643)) (node (lf 1941693) (lf 130307900334251) (lf 1941693) (lf 1941693)) (node (lf 68723570860061) (lf 136355885498580) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 82209907429036952849055752) (lf 1504262754050588686) (lf 3522881) (lf 82209907429036952849055752)) (node (lf 1319067) (lf 121510263619740) (lf 3375481) (lf 1319067)) (node (lf 102266796662930) (lf 16175177963) (lf 102266796662930) (lf 102266796662930)) (node (lf 1432179870104240182) (lf 136905573990584) (lf 1432179870104240182) (lf 1432179870104240182))) (node (node (lf 15944596496403) (lf 696403) (lf 3408215) (lf 15944596496403)) (node (lf 12953329817) (lf 16242262243) (lf 3473791) (lf 12953329817)) (node (lf 101167352135846) (lf 111225898279995991999184976) (lf 101167352135846) (lf 101167352135846)) (node (lf 1745101) (lf 8658067577) (lf 1745101) (lf 1745101))))) (node (node (node (node (lf 1204363) (lf 6912811079) (lf 8658034753) (lf 1204363)) (node (lf 1677910035) (lf 1744981) (lf 3391835) (lf 1677910035)) (node (lf 864779649611399312) (lf 127558852821190) (lf 105562780467216) (lf 864779649611399312)) (node (lf 66524816023607) (lf 132507057660081) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 109960827576454) (lf 15638012041) (lf 3211535) (lf 109960827576454)) (node (lf 84628054252200188107194376) (lf 1777753) (lf 3359079) (lf 84628054252200188107194376)) (node (lf 12550758539) (lf 136904835915977) (lf 2031736) (lf 12550758539)) (node (lf 11584834534455804051498) (lf 2007157) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 86321394720907) (lf 14027432139) (lf 3506485) (lf 86321394720907)) (node (lf 10404224881745549475850) (lf 190221015138330) (lf 3375473) (lf 10404224881745549475850)) (node (lf 12953460881) (lf 129207784521898) (lf 12953460881) (lf 12953460881)) (node (lf 139101174472891) (lf 66527500640313) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 7674638256168252850312) (lf 7583965261) (lf 3260741) (lf 7674638256168252850312)) (node (lf 1318945) (lf 1585337443753263136) (lf 3187075) (lf 1318945)) (node (lf 7852204085) (lf 16980517101) (lf 7852204085) (lf 7852204085)) (node (lf 96718788228421268019740704) (lf 14020102025498824900668) (lf 96718788228421268019740704) (lf 96718788228421268019740704)))) (node (node (node (lf 2617368583) (lf 1646665) (lf 3162371) (lf 2617368583)) (node (lf 3691175955) (lf 16443416787) (lf 3539291) (lf 3691175955)) (node (lf 1324087979945549830) (lf 1908841) (lf 131951596797976) (lf 1324087979945549830)) (node (lf 66524816023577) (lf 132506722107568) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 2885804043) (lf 58829040082955) (lf 3244315) (lf 2885804043)) (node (lf 119309428072601) (lf 729113) (lf 3506535) (lf 119309428072601)) (node (lf 1450155) (lf 136355549880520) (lf 138555109113976) (lf 1450155)) (node (lf 103366643826858) (lf 68727597867061) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 1140973575) (lf 15906513101) (lf 3522875) (lf 1140973575)) (node (lf 12550627467) (lf 1024093) (lf 3506545) (lf 12550627467)) (node (lf 1466419) (lf 68726792478797) (lf 1466419) (lf 1466419)) (node (lf 12953559197) (lf 13872528070709319761976) (lf 12953559197) (lf 12953559197))) (node (node (lf 3422773267) (lf 7583965201) (lf 3391821) (lf 3422773267)) (node (lf 4362346525) (lf 63229100089443) (lf 3416479) (lf 4362346525)) (node (lf 34638441930775) (lf 925807) (lf 34638441930775) (lf 34638441930775)) (node (lf 106115490054304) (lf 139104597409980) (lf 106115490054304) (lf 106115490054304)))) (node (node (node (lf 10134610055) (lf 7047028745) (lf 3293443) (lf 10134610055)) (node (lf 100615582834823) (lf 14564368533) (lf 3440993) (lf 100615582834823)) (node (lf 7046766631) (lf 66527500755017) (lf 138548935098396) (lf 7046766631)) (node (lf 136901614297241) (lf 1666395641519685682) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 11476787339) (lf 129206375243915) (lf 3227941) (lf 11476787339)) (node (lf 7969822190145161576584) (lf 8120901657) (lf 3359083) (lf 7969822190145161576584)) (node (lf 1450125) (lf 13355938164705535279146) (lf 1450125) (lf 1450125)) (node (lf 1548349) (lf 139104664576213) (lf 1548349) (lf 1548349))) (node (node (lf 1187857) (lf 7449747527) (lf 3375425) (lf 1187857)) (node (lf 8117414157133615939732) (lf 8389369885) (lf 3506547) (lf 8117414157133615939732)) (node (lf 133603213631667) (lf 1639378441600868428) (lf 133603213631667) (lf 133603213631667)) (node (lf 4362592315) (lf 136904835801273) (lf 4362592315) (lf 4362592315))) (node (node (lf 12013756563) (lf 131955422757064) (lf 3457359) (lf 12013756563)) (node (lf 10805813401) (lf 133606435250403) (lf 3383707) (lf 10805813401)) (node (lf 101717107957927) (lf 1974385) (lf 101717107957927) (lf 101717107957927)) (node (lf 178126521466952) (lf 1056831) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 13356032135) (lf 15638012103) (lf 3482023) (lf 13356032135)) (node (lf 48929945346069) (lf 188022394601542) (lf 3539297) (lf 48929945346069)) (node (lf 7046766601) (lf 13282160193960348811304) (lf 1884262) (lf 7046766601)) (node (lf 1531963) (lf 134156727894226) (lf 1531963) (lf 1531963))) (node (node (lf 13624500363) (lf 7315497035) (lf 3162411) (lf 13624500363)) (node (lf 1946378251) (lf 6241804315) (lf 3178861) (lf 1946378251)) (node (lf 1941645) (lf 129758144512202) (lf 1941645) (lf 1941645)) (node (lf 68723839311925) (lf 138554908754132) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 97317584773261) (lf 1504262754050555918) (lf 3547567) (lf 97317584773261)) (node (lf 1319063) (lf 6241787937) (lf 3408249) (lf 1319063)) (node (lf 133053122240658) (lf 139104127639757) (lf 133053122240658) (lf 133053122240658)) (node (lf 1581121) (lf 136904768684216) (lf 1581121) (lf 1581121))) (node (node (lf 29139004497941) (lf 63227623530515) (lf 3424599) (lf 29139004497941)) (node (lf 12953329809) (lf 1892455) (lf 3506559) (lf 12953329809)) (node (lf 101167352135830) (lf 111225898279995991998988336) (lf 101167352135830) (lf 101167352135830)) (node (lf 14228750536) (lf 8658067569) (lf 14228750536) (lf 14228750536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e28281430a39 0x14c6135836f04b5 0x14ce28f836d0a45 0x115a29ac4f7094d) (w 0x108c22e453789ee 0x14e627184e088bb 0x138c264445b88b6 0xbdc183453b89c2)) (q (w 0x14fe0ec85188a7b 0x13842a0c4e3092d 0xf222a2c2e90a87 0x13d41fd45478622) (w 0x13dc2494549884a 0x153627b84f48a97 0x13722a7c3fb0926 0xc442a383010a6a))) (q (q (w 0x13dc226436d86da 0x11a42488438889b 0x12b229ac1f70212 0x153426e4551883e) (w 0x131a2a9c3fb0a9b 0x55c0bf455589ee 0x156627f83fa8aaf 0xba22adc08502fd)) (q (w 0x146a2aec27301e2 0xf1c1c0455f83ae 0x124c26381e705d2 0x56c00443c788ae) (w 0x1116273844482b7 0x115e1be8555094d 0x1556098813307dd 0xe2a2b0c3590711)))) (q (q (q (w 0x13bc24a4563864a 0x75c0f2456589da 0x159e24e849a83cb 0x11e22b4c4cd08ed) (w 0x13bc22c4479893a 0x13dc242445989da 0xfea2b6c4930ad7 0x4e40f8456f89f6)) (q (w 0x116e22d83cc8ae3 0x11fa210c4210891 0x13dc23d457389c6 0x13b22bbc4930aeb) (w 0x11840fb457989de 0x15f6067815a8af7 0x106e084841b0875 0x2221dc1c70361))) (q (q (w 0xbaa2bfc0cf019a 0xbdc1a042eb8aca 0x160e27b84728b03 0x161e12f85858926) (w 0x11f4243c4ef090d 0x148a2c5c2c30b13 0x7c22c6c51f064a 0x704294458f8292)) (q (w 0x127427f45918a2a 0x24c0aa817e89ff 0x107e20f84ca8127 0xd0a265c2ad0a4d) (w 0x12da2c9c131027a 0x138c26a44b789ee 0x134627b84d089ab 0x11661f4845903c5))))) (q (q (q (q (w 0x13c22cac4dd079d 0x107627083e9083a 0xf32270c4e7081d 0x13bc26944f1856e) (w 0x134c27784a88b2f 0x2269c399060a 0x22207c411081e 0x1472208c09b0132)) (q (w 0x7ba0c3c519030e 0x108c227459981f2 0x113e1d483e88847 0x13aa2cdc18909e1) (w 0xd641a0444d889a 0x167e1ac83ec8b3b 0x12e225dc4cd0975 0xd241c444b989de))) (q (q (w 0x168e14c83f28b43 0x148a2d2c3a70799 0xd2c1f545a78286 0x16ae2ba84c68b53) (w 0x12aa2d6c34b06fd 0xcb41c445af89c6 0x16c61df83d8865b 0xf622d9c4ef08f9)) (q (w 0xf622dac30f074e 0x13ac1f545b78656 0x13842304425884a 0x7ba230c1f70002) (w 0x55c0c144e1833a 0x16ee0ab81b48b73 0x7ba2dec1c50365 0x103429645bf826a)))) (q (q (q (w 0x874106452d8802 0x170e13982e88b83 0x14a22e2c49d099d 0x55c1d245c787e2) (w 0xfec2a683cc8b93 0x172e2a782e48a9b 0xfec160848709f1 0x173e20082cf0b9b)) (q (w 0x1746115823308c1 0x78a2e9c13d07d9 0xfea22dc40708b6 0xe62205c53f0816) (w 0x12120d2c339034a 0xb82212c2c1084a 0xc941c745d58b0a 0xa8c2bb82e88baf))) (q (q (w 0xa0c13e84608bb3 0x504187838e8bb7 0x79e0c781e7079e 0xc4415b8545079d) (w 0x177616782c48a8b 0x177e161856d05c9 0x12341c9849d09ad 0x17162e2849a8bc3)) (q (w 0xf7c2f1c3610781 0xe7c1d2811302ee 0x7ec10f82850612 0xbdc1a0820d0b82) (w 0x17961ae832e8b83 0xf742f245e7876a 0xe7c1d0828b02ee 0xe7a2f2c1ff0bce)))))) (q (q (q (q (q (w 0x7ec19382850bc6 0xc1c18681130bca 0xd0411b85c105ee 0x8de00382f7068e) (w 0x8dc1d2812d02b9 0xe8a2e0c00705ee 0xd7429145e3829e 0x7ba2f4c26b0bcb)) (q (w 0x12402045eb8b26 0x2922f6c3a5067a 0x11ec07384f70856 0x23402982a301ca) (w 0x142c04e80250312 0x860108519000e 0x9602980fb01c9 0xba4215c58504b5))) (q (q (w 0x132c1ba85e90bdf 0x17c628f82090786 0x14fc0b984210905 0x14740c3814f0546) (w 0x942f585ed010a 0x9c210c51900a6 0x82401085f101ce 0xf0c2e0851f0996)) (q (w 0x17b627e83fa8043 0x66c2f8c5930ae1 0xf0c0108029015a 0xcf402f80408043) (w 0xe7c0728505071e 0x134131826d0a46 0x96c29883a7061e 0x11d42cd83cf04c2)))) (q (q (q (w 0x11fc27b84e309ba 0xac404682a308f6 0x142c0c4809d0412 0x170428f8375000e) (w 0xe1c13b405f8a32 0x1472031c06100c6 0x39c07a809d8be2 0x141413685ef015b)) (q (w 0x3bc172419b804a 0x53416785150a3a 0x18c0338529008e 0x9b4291850506b2) (w 0x11d412d853104c6 0x11fc27b84e30926 0x37c07182a308f6 0x824265819b010a))) (q (q (w 0xdd40fe802100be 0x861e185c10a3e 0xfac28d81b70365 0x5cc29481db059e) (w 0x148c19e814f06b2 0xe9c188839f0746 0x13ac224859b079e 0x120c27b849d09ba)) (q (w 0xac404682a308f6 0xd2428581890412 0x17e28c85c10a3e 0x10820cdc3590a51) (w 0x9c07d80250152 0x170428f820900be 0x1472013c3c30996 0x148c03380a9829a))))) (q (q (q (q (w 0xb94188826301de 0x124c257830105c2 0x13dc24e82ed05a2 0x11ec24183470a2a) (w 0x18c1518035008e 0x3ec0128053010a 0x97a01ac20906ea 0x11d410c82e900b2)) (q (w 0x13dc271846d0926 0xbd418084a70956 0x105c18b84910946 0x23c04880010ba2) (w 0x166136820906ea 0x17620a6c2cf0a51 0x14141368059015a 0x8242658027006a))) (q (q (w 0xe441e1802100be 0xac14381fd0662 0x862e0851f0a32 0x6ca013c35d0b6d) (w 0xe8c19e815d0b26 0x148a01ac3b5073e 0x100c1fe80598336 0x11fc2a082e480bf)) (q (w 0x149c02f8020815b 0x162010c007006a 0x5720cdc4090802 0x8661da83a30afa) (w 0x14540ed82d10b95 0x9de2bf80c90a36 0x32428a80ef0139 0x32428a409d81ce)))) (q (q (q (w 0x27413b438781d6 0x146400382190996 0x170428f83750042 0x17c10c8526813b) (w 0x860038021013a 0x8da04ec12d0b75 0x9ac291412b8256 0x14a4249835905d2)) (q (w 0x172c27a82cf09ee 0x22c2ed421987f6 0xa8c14f82cd04d2 0x124c24082e505d2) (w 0x129c25684f7099a 0x6541ed830f0602 0xdd410c855f0a3a 0x11c03142778412))) (q (q (w 0x3ac282851500a6 0xa413b80e701e2 0x9c15382b90a16 0x7f41da839f05da) (w 0x4ac04e851f0056 0x3fc07244218042 0xc5c180446d80a6 0x124425182f50ba2)) (q (w 0x22c0438001082e 0x3922a0c20906ea 0x97c285804d01fa 0x13dc25784730a82) (w 0x17bc24d8493093a 0x11b4282826d05d2 0x8241ba802b010a 0xd640a682e48a83))))))) (q (q (q (q (q (q (w 0x9ac27b85230926 0x150415185d908f6 0xcc410c855f0a3a 0x132c0a6c20906ea) (w 0x15061c88527050e 0x97c2bec26d0a09 0x214072804d00a6 0x133423f84770546)) (q (w 0x166e27d84fd09c6 0x142c0c981150301 0x11b6236850501e2 0x1454023802900c5) (w 0x142c07880eb0a0a 0x1474236809501c6 0xdd42cd83fb0abe 0x11e073851f0412))) (q (q (w 0xc02031c1fd0996 0x1502071c4a305ea 0x147c04e842100c6 0x9da031c0210256) (w 0xa9c15c850b070e 0xed41d1802702ae 0xae095851f0056 0xb1400983170ba1)) (q (w 0x121418283010546 0x127427b84af08f6 0x177c24d84930506 0x32428a82d105ca) (w 0x8241ba80b90996 0xd1c17682870a4e 0x4ae095851f0076 0x1474210c1930bd5)))) (q (q (q (w 0x142c064851501de 0xac09580e7070e 0x18c01d834705da 0xa8a010c19b0042) (w 0x82426583cd02de 0x137c27c847d07f6 0x6dc1f384ed09de 0xdd428c815d0366)) (q (w 0x11c0a6402b8a4e 0x147c14381fd0996 0xac04e852700be 0xedc293852900be) (w 0xe9428f83a7076a 0xf419d8237073e 0xe440038021007e 0x13fc24140078692))) (q (q (w 0x8241ba82a307f6 0xae40ed850b011a 0x9c28f851b054e 0xe7c1d182f702b6) (w 0x6d2010c007076a 0xae0ad83a5067a 0x97c13082690ba1 0x21404880e5009a)) (q (w 0x133423f84770546 0xfec27d84fd09c6 0x132c10c80e703b6 0x8241ba81db050e) (w 0x24034802b0a36 0x13e41fd402b8a3e 0x146c27781db0077 0xb3c1f2857f09da))))) (q (q (q (q (w 0xe9c1db852906ea 0x147c01580770746 0x8400380090692 0xae09983468043) (w 0xf340c2811502f9 0xf9427684ef09be 0x14a429384cb059e 0xe8c1d383b5076e)) (q (w 0x66c010851902b2 0x241a4802b05ee 0x1c0fe823b000e 0x14a40e68514800f) (w 0x171c010c2cf05a2 0x3fc033403d859e 0x141400c8015070a 0x9b40c083db0a46))) (q (q (w 0x17bc0ca826304d6 0x9dc2af82330a3a 0x104410483750432 0x6542f540478006) (w 0x11c07380f30a3a 0xe7c17683a302ae 0x147406e8570808f 0x5740b981ad03b2)) (q (w 0xc0418783db030a 0x120c24e8449095e 0x146401a808d0546 0x142c1ba8209008e) (w 0x53c01382a70572 0xed41cf83a305da 0xd628f8007000a 0x13e201ec2c90079)))) (q (q (q (w 0xf941fd84ed09de 0xe9c1db8529059e 0xcf42c981ae808f 0x7da031c5c902ae) (w 0x1154132806788d6 0x43c2e8843d04b6 0xc141418319062e 0x12ac23b829f0602)) (q (w 0xbb427184cd08fe 0xfec1cf84fb09fa 0x8241ba8287008e 0x39c059850a808f) (w 0xb9415181850142 0x137c24a847d079a 0xb3c1f284ed09de 0xa541db829b0a52))) (q (q (w 0xc442f24069874e 0x9ac02c40778602 0x16617282e9059e 0x2e412d82df0589) (w 0x15418b80e50ba2 0x3c40508505079e 0x24607383750016 0x39c04884210a15)) (q (w 0xa7c151828300b2 0x1374240848b08ea 0x13dc26684e30926 0x1dc25384ad0956) (w 0x1474034839f05da 0x104403180470abe 0x2c00182870692 0x11e28c820906ea)))))) (q (q (q (q (q (w 0x21427685b30545 0x14a4167806907ca 0xb82031c3a7076e 0x127424d80698bd2) (w 0xa8a03bc3750ab2 0x12bc23d830502e2 0x126c249849d09ee 0x18c01e807700d2)) (q (w 0x5741a483750412 0x18c1cf83a305da 0x5ac10480050692 0xd429384cb008e) (w 0x8ea01ac51f000e 0x1c001803503fa 0xc1c00f8308806b 0x11e17b839f0bce))) (q (q (w 0x1c023819b0069 0xd622b8300800f 0x11e27a854b05c1 0xdd4188826b0069) (w 0x1a624e8482806b 0xdf203bc26304b5 0x14cc18885470a76 0x112a048c51f0a46)) (q (w 0x9ac048409d88be 0x171417040918a46 0x14fc28e40a186fa 0x3260d7851a8167) (w 0x126c24e84f307d5 0x4ae2008528821f 0x7600f801d0301 0x1c0a6c36303fd)))) (q (q (q (w 0x5ae2a98546800f 0xb9a0b7c2a705c1 0x6e4064419b8ada 0x16ac14f40c9836e) (w 0x1024135820906fa 0x34c06b8514835b 0xb0c07381b70172 0x13ac244805907d6)) (q (w 0x11fc27b84e30926 0x166104829f08f6 0x149c26583110359 0x7fc145828f0b6e) (w 0x1c13d834906c6 0x34e29985230a3e 0x7fc147828b004d 0x35e00380d306b6))) (q (q (w 0xb3c06b84cb00b1 0xa34148827b0692 0xd6c0ff83590a52 0x16628f800701a6) (w 0x16402f80270a4d 0xd6c0ff828b051e 0x532013c00701a6 0x34e1ee8059851e)) (q (w 0x7fc14685d307e1 0x7da06bc35f0766 0x164003414d88ca 0x6b613582e080b3) (w 0xb0424284f70926 0x9ec09983470452 0xb3c291802705ee 0x86600380d70a52))))) (q (q (q (q (w 0x14740d980cb0b21 0x142c0cb819902ba 0xd1c1148425055e 0xe8403d8133027a) (w 0x864153805901a6 0xbdc13d8349059e 0x1c06b8529004e 0xc2400f820c80b3)) (q (w 0xcbc18340d3860e 0x9ac187837c82bb 0x13dc26380d306de 0xd24265829f08f6) (w 0x804291800704f6 0x9c17b805902ba 0x16619283d8804f 0x4aa013c35d004d))) (q (q (w 0x9c02f852701ae 0xecc1f64007800e 0x17e2af851c804f 0xa9206bc0f50a09) (w 0x4342ed85d1011e 0x124425182f5060a 0xaa411981f708d2 0x11dc17085310556)) (q (w 0x1334249847f0956 0x13ec27e84f709c6 0x23e135820909ea 0x664086c32b07bd) (w 0x5762c8851c8257 0xc4c071c49101c5 0x3400085db082e 0xa7c15182330506)))) (q (q (q (w 0x11cc23d853104be 0x124c24e84f7095e 0x9ac10482e10936 0x4360cb810c8433) (w 0x43428c808f0815 0xabc285812b0a3a 0x147c1678219054e 0xe44047c5330a46)) (q (w 0x10240ff823d0662 0x15dc170410d8a46 0xa9c10c412b8546 0xecc01385b70592) (w 0xe44204810d0a52 0x8f428f80070662 0x436299852303fe 0x81411bc46903ed))) (q (q (w 0xbb421c83010922 0xebc08c839f0212 0xf3c1c083a7075a 0x139425784cf0a8e) (w 0x100c170849b093a 0xe7a102c26b0622 0x12fc1aa42778782 0x12841d384e70122)) (q (w 0xe4417682f5073e 0x24629184030662 0x124c17082c907d9 0xdb425383a709ee) (w 0xc4420185330602 0xa36291826b0a3e 0xf22048c2090122 0xb3c10242918a86)))))))) (q (q (q (q (q (q (q (w 0xae6293823d0a3e 0x132c15c80910a51 0x14cc291823d0a3e 0x1c0ff810d0a4e) (w 0xc1408b83228123 0x11c1fd410d8602 0xfbc1248592808f 0xb9a08bc3b3004e)) (q (w 0x11a215cc25d0b0a 0xe240fb830f01c6 0xa7c131826904fa 0x124c23f84ab05c2) (w 0x13d427d84f709c6 0x602071c20906ea 0x5c41cf851907a6 0xa8c176810b010a))) (q (q (w 0x12bc23d83010606 0x126c249849d09ee 0x52c2824171861e 0x5c4170826d05bf) (w 0x8241ba8389071a 0x5c4097838a8627 0x91c170834302e3 0x38c1fd831304c6)) (q (w 0x100411e83310722 0x7fc08b8529059e 0x38e1048375000e 0xc660cc80fd0b7d) (w 0x157c04a81970aad 0xc640f943238a7e 0xc8c28e819901fa 0x12b426684fd07f6)))) (q (q (q (w 0x128c25982f5021a 0x142c0fb84690922 0x38c15582af0552 0xe4420083750412) (w 0xddc11e851f0662 0x24408b85290786 0x1742071c00703fe 0x4c086c28304fa)) (q (w 0xc1412d829f062e 0x12bc239847b0602 0x126c249849d09ee 0x10141ba82e10256) (w 0x156c0c341178412 0x3d422d85d9030a 0xe740db851d0abe 0xfcc0e681d3074e))) (q (q (w 0xb44294851507da 0x132c1048117059e 0xcfc28282ed080a 0x98c123824d04ea) (w 0x1c0718527065a 0x24604881ff0a3e 0x1232071c58705d1 0x17542984317893a)) (q (w 0x23c104826b0456 0xe4429185b7054e 0x23e16783b50a3e 0xe241ec826302dd) (w 0x124c2558301061e 0x13d427d84f709c6 0x98c0b882e082df 0x14720b8c2090626))))) (q (q (q (q (w 0xf7428581990646 0x5c418cc2a7055e 0xbb4104816f07f6 0x5c6167851f073e) (w 0xc4c131842b05c1 0x5bc1fd83190412 0x5c41a182290412 0xbb40038331011e)) (q (w 0x147c04883b5073e 0x23e28f8375059e 0xb140f185370909 0x1474060855f01de) (w 0x164c0e8851b0452 0xf7428a81850396 0xb2414982d9036e 0x23c294802707de))) (q (q (w 0x23e04883b5000e 0xfbc20681d10a39 0x23c1da84010a52 0x5aa047c091000e) (w 0x8620b5c5230a66 0x5be1ba82cf06a2 0x2820b5c16b0a3d 0x76c28d40a186a2)) (q (w 0x55c29f41718a32 0xfc11d41e38abe 0xa4e1a0833f007f 0x11a424884c306a5) (w 0x45c134826503ee 0xcc4149816f05da 0x9ac050416f859e 0xdb2050c311040a)))) (q (q (q (w 0x824050803507c6 0xd41468528806b 0xe7c17684050a46 0xd628f820906ea) (w 0xb3c050c3ed0a51 0x98c08b82058592 0x132c01a8117865a 0xe7c17685270a3e)) (q (w 0x18a01ac007011e 0xa1c0fe839102de 0x8241db8529080a 0x149c01a84cb0a3e) (w 0xd604780070122 0x96a031c30f0715 0xc3c1e4408f8412 0x24629380d30996))) (q (q (w 0xcfc2c081fd007d 0xfe01a800705ee 0x78c0d3844d07d1 0x7b428d851d0372) (w 0x4841e9812f0252 0xb3c069814f074e 0xe7c1f9852904ee 0x9242c083a50262)) (q (w 0xbdc19f803f03fe 0xe2201fc035000e 0xecc294416f864a 0xfc20284010a4e) (w 0xd601a82f7073e 0xfe0bf801b02f9 0x20a0d3c1ab0a35 0x77c2d3407380e6)))))) (q (q (q (q (q (w 0xa3620185468357 0x170a189c4090ab9 0x10142a243198812 0xcb620383c68647) (w 0x219dc4170001 0x104c000433d8832 0x620a800086a7 0x4221b1c4330211)) (q (w 0x10dc084436d886a 0x42621c8108870b 0x7720b4c44702d1 0x11440ee438788a6) (w 0xed623181f683bb 0x9120fbc46703ed 0x11bc12243c188e2 0xf1e28083fa848b))) (q (q (w 0xf02122c4ef0489 0x117c21443c1899a 0xf9e22f842c87c7 0x12821fdc45f0861) (w 0x139c21f440389ce 0x77627381dc880f 0xdb21a9c4e906a5 0x13a41da436d89d2)) (q (w 0x626d8000876b 0x5321c2c4db0709 0x13140fb414d89b6 0xcee248833a83ef) (w 0xcf211bc491046d 0x8c4047433d88aa 0x65428c408f86e2 0x17321b8c1db0a3a)))) (q (q (q (w 0x4c40d8440b8462 0xb42ed4131836a 0xe8414783a48827 0x103c0618124851f) (w 0x90411b857b0882 0xb1c017820b0406 0x96c19983390582 0x15a425d831704ba)) (q (w 0x8c41b985ed0ab2 0x105609e83f08483 0x105e105820308c1 0xe8a20cc1cf03e1) (w 0x2640bf442184f6 0x71c1f9415982b2 0x10ae100825a8853 0x10b616185890541))) (q (q (w 0x6cc0d780cd02bd 0xd2c11884248863 0x146c2af8370884b 0x10ce04682a086e3) (w 0x10d612e802d058d 0x70420ec41d0799 0x12ca0e0c3a905a6 0xd641494437846e)) (q (w 0x10f61d485288873 0x7c221fc3510a69 0x111e0a48441838a 0x282225c34b06f9) (w 0xb02050c3a70752 0xc3c1c4444d8bc2 0xb0424485390792 0xfb61de83ec88a3))))) (q (q (q (q (w 0x114e16484150409 0x149402381ff076e 0x1156291826b06de 0x974105802f0bb5) (w 0x8c412083390a62 0x11e401d84b904d6 0x242120c36f0ab2 0xbcc120852105ee)) (q (w 0xc6c16582370946 0x14e42b383c905c2 0x1494293856f0ab2 0x5ac17f826b06de) (w 0x115411e85230a4e 0x194026825c82d7 0x14740a081ab0462 0x93c0e9837f0a42))) (q (q (w 0x14541a4825106be 0xb24168820507e2 0x11e42b384c705c2 0x9ac1b785590a92) (w 0x92419f40658a46 0x5ac1d380648357 0x35c0f2406588aa 0xe2c1c4814104ea)) (q (w 0x840e9851b0a3a 0xb441f98515036e 0xe2206bc3650592 0xd9406b82e104c6) (w 0x15642b383c708ba 0xa7a06bc52106e6 0x9ec11b82f3040e 0xd8c1cf81090806)))) (q (q (q (w 0xccc28e82ed0316 0xfc428a834903a6 0xb2416682d1040a 0xbfc18f416b8a4a) (w 0xed41cf84b105f2 0xb0410a826504f6 0xa1c1db816b05c2 0xc3c08e80d703fe)) (q (w 0x121c25c85670792 0x15642a685730a72 0xdcc118856f0076 0x35e1bb85250a42) (w 0xb441f981d50a29 0x91c228416b8592 0x45c28f418b8452 0x149c17682f70736))) (q (q (w 0x62a08bc035000e 0x45c149833f02d6 0x35c003803504f6 0x105a06bc5250a4e) (w 0x9ec0d4829f0186 0xbb4147839f029e 0xcdc19981ff0246 0xd241b2851b036e)) (q (w 0xa24102803d07e2 0xdcc1d382c9059a 0xd5c19941238462 0xe7c0a682ed0982) (w 0x9ec13e826904ca 0x159c09182c105c2 0x108c2b984870972 0xf1c2b7803b0ab2))))))) (q (q (q (q (q (q (w 0xddc29483730462 0x6ac1494123874e 0x148400381170b3e 0x14a406b83a70246) (w 0x7541f940d78a4a 0x14541648365022f 0x35c032414d85a2 0x841f940658a52)) (q (w 0x5fc0c340d78592 0xe5c0e98185029e 0x135405083f30a9a 0x15bc2b982a1010a) (w 0xcf2050c52306de 0xb1c019818780d6 0xcf20c5c231066e 0xe6403685d1086a))) (q (q (w 0x2841a4818b05e2 0x8dc03385150946 0xb2416682cb05a2 0xb8410482030416) (w 0x11e42b3829f0542 0x15cc26a84870972 0x9ac2b7803b0ab2 0x1b6140852306de)) (q (w 0x82c166818b00cd 0xa7c15082c10406 0xec2b984870972 0xa1c1b982310ade) (w 0xd941ac81ff0a42 0x286140816b0692 0xb820d4c3730815 0x159c14f82c104a6)))) (q (q (q (w 0xec2ac8573090e 0x95c17041ab8ade 0x121c2b98495053e 0x15dc14f41e58912) (w 0xb0412a825905c2 0x2840d5c1ab03ca 0x1b6293828100da 0x11e1b7826b008d)) (q (w 0x6aa036c06d0a51 0x1b403240a18502 0xb6416d81fe80cb 0x79613d82c080db) (w 0xcfc102c2290581 0xd417b827b040f 0x1962658064842b 0xe7a127c2810351))) (q (q (w 0xec25c833305da 0x69416342518462 0xe0408c83ca834b 0xc441784119863a) (w 0x5840b183950796 0x8dc25181190212 0xacc1f283e906a2 0x14e42bc841f056a)) (q (w 0xec2f6804709aa 0x9ac1b783a90ade 0x5861a583e48233 0x15e416783a90232) (w 0xe4a08cc36f0076 0x42417883ab0502 0xc7418d82370946 0x1354135837d0622))))) (q (q (q (q (w 0xdbc2f6841f0ade 0x192129c2cb059a 0xcb212ac5270232 0x40c080851d0286) (w 0xb4415b85150a16 0x40e07382e705d2 0x94a0a1c4cb008d 0x7ec1c883ed0692)) (q (w 0x15642b3810304aa 0xb241b7826b0a92 0x149c08c85290286 0xb1c01681868233) (w 0x97400882810542 0x132c08c82310a62 0x50c16682cb00ce 0x159c0818255041e))) (q (q (w 0x152423c8069062e 0x149c1b7826b0ab2 0x3dc07e815c8207 0x57626580a08233) (w 0x2a61c681e70151 0xd241ac818b0a41 0x62e0fd83ec830f 0x141408080a90a15)) (q (w 0x39c174826304da 0x19c0c3818b00ca 0xa8414f820b0406 0x117429c84b90502) (w 0xec03483170ace 0xe442ac83c70ade 0xb2c16682c90a4e 0xb3c29482d10a2a)))) (q (q (q (w 0x132c081852302ba 0x14841ac811680cb 0x14a428a806506e6 0x57416482cf05a2) (w 0xa4a032c1030a46 0x7e414940a985ee 0x40e11885208203 0x5761c682230715)) (q (w 0x40617b81010429 0x9820c3c2f704ed 0x174420782c5005a 0xbd415183050026) (w 0x99411b857b0946 0x121c23c856705c2 0xec2ac85730b5e 0x6ac13e82830ade))) (q (q (w 0x147c0c5c3750412 0x7ec107818703cf 0x14941988359000e 0x9ec0a1852300ca) (w 0x9820a1c4cb0356 0x85610582a3001a 0xcc13482650bb6 0x159c162833705c2)) (q (w 0x15cc24384b908f2 0x8c42b7803b0ab2 0xd240a1852106e6 0x147a0a1c4cb0356) (w 0x83c149818b05ee 0x1494198803503f2 0xbca0c5c1ab04f6 0x94e13083390412)))))) (q (q (q (q (q (w 0x854207802d0066 0x99411b857b0946 0x159c16282e104d2 0x15cc24384b908f2) (w 0x8c42b7803b0ab2 0x50c0c5852106e6 0x1940d5828304fa 0x14f429041438996)) (q (w 0x95617b833e8317 0xf241e781670761 0xa7c15e853082cf 0xbcc120818a84af) (w 0x8dc25185250a3e 0x13640b3830f0412 0x95c100820303ee 0x15642b9853908f2))) (q (q (w 0xb3c166836f0ade 0x48c04841678596 0xbcc2518237041e 0x1484118833305da) (w 0xb2c166834906b2 0x147c29282cf0a52 0x50c26581670a46 0x15bc29c852700ca)) (q (w 0xb2408b803b0972 0xb3c29482d10a2a 0xbdc21c40918286 0x53404883730a42) (w 0x59c29185250a3e 0x14a429380650996 0x1482048c143059e 0x48e1a48359066e)))) (q (q (q (w 0xfcc06b81b7034d 0x9a42ed802f0246 0xafc10a825b04c2 0x12e423c829f057a) (w 0xec2ac84230ae6 0xdd410483c70ade 0x149c0b385230122 0xb3c29482cd0592)) (q (w 0xbe26580650286 0x96c018800d0679 0x9ec1cf403184be 0x2460e9859880cb) (w 0xb92091c41b0969 0x5361f481438aca 0x59e0c381fb0069 0x9520b0c3a902c1))) (q (q (w 0xc22015c2f70056 0x6ca0c3c30d043e 0x924149418b838e 0x7920d3c2f704aa) (w 0x59e01581670452 0xa7a0e9c209053d 0x15400441e584f6 0x7de09481b280ab)) (q (w 0xd441be421f838a 0x55c0be424184ce 0x96621b83208493 0xb5c0de810f05cd) (w 0xc1c00f8112821f 0x52c13c401f8612 0x7fa089c38b0712 0xaa4170414b8652))))) (q (q (q (q (w 0x874069426785aa 0xca42d84275860e 0x4d41c5427783f6 0xa1e1ac832507e6) (w 0xd0a12cc11b04b1 0xd7408942898252 0x147c291832504ee 0x16c2089c37506de)) (q (w 0x147c29181fd064a 0x44e1ba836f0226 0xa92159c1550305 0x148c105826b0062) (w 0xe9c03780590ba2 0xbfc17883930732 0x8dc25180670502 0xc3c181406f8456))) (q (q (w 0x17441d3801307b2 0xa941a4806b07ca 0x147c17d8209067e 0x135411482c300de) (w 0x11e403483170b5e 0x15642b785cf09d6 0xaac15481130a92 0x149401782810142)) (q (w 0x44e29482cf0662 0x107c1f285b506f9 0xad624a85790932 0x113208bc361022d) (w 0x4bc17683430452 0x15841d3824d0526 0xc9402c838b0592 0xa1e1408359050e)))) (q (q (q (w 0xb2416881170a29 0xaac154806e822f 0x45c05082c30582 0x11e4034831709aa) (w 0x148c1b785590ade 0x14940178281050e 0x44a037c1130662 0xc3c2b04287822e)) (q (w 0x98c13583030a46 0x19c2e880310026 0xaac154806b0456 0x28416182c1054a) (w 0x1a423c82810412 0x15bc2d78559062e 0x147c14383750a4a 0x1632009c11300de))) (q (q (w 0x1492018c37506de 0xb3c035c521049e 0xcf2037c0130a52 0xb1c033802d0186) (w 0x146c00882810406 0x30e29282cb01ae 0x9741a4834d049e 0x148c135853106fa)) (q (w 0x1bc118802f064a 0x11e42a484c7061e 0x14841b98559062e 0xc02089c5250026) (w 0x44c28f82ef0412 0xdcc292856f0b5e 0x44e18780130a42 0xdfc1be821104b1))))))))) (q (q (q (q (q (q (q (q (w 0xd9c291826b0a62 0x93e17f83c30692 0xe2418382630855 0x14c4061825c84b3) (w 0x93c12c852304d6 0x692061c2cb059a 0xd2406b851b0502 0x30c28f82ef0666)) (q (w 0x11e418b84d50972 0x15642b7803b098e 0xdcc17e85250a92 0x1bc00985210462) (w 0x1aa037c113005e 0x1492009c06f0026 0xb3c00982a70142 0x1be0aa800880d7))) (q (q (w 0xd2428a81d507e9 0x11c1be82c905a2 0x152429184c704d6 0xc3c1e88031064a) (w 0x1ac2948013054e 0x45c05040c3805e 0x14a400982a70a4a 0xbf413a406b80d6)) (q (w 0x1ae061801300d6 0x1a4050c28103a5 0x1ac28f83750ab2 0x4e0098525054e) (w 0xe32035c2f704e9 0x30e131826d05be 0x44e0ab8129035d 0x11640db81b90a36)))) (q (q (q (w 0x65c28e850b01e6 0x9a08bc185032a 0x1e1938007034e 0x14720d2c34907dd) (w 0x75428a81d101de 0x9a41328412834f 0xb8410a85dd04c2 0x1a418b82090462)) (q (w 0x147c290849308f2 0xc9401a85490ab2 0x4c01782250062 0x6ac13d80470a46) (w 0x79a0dcc2a7059e 0xcc401a806b041e 0x6ac13d80130722 0x128c12941d5854e))) (q (q (w 0x176c11b8033005a 0x8542ee826904ca 0x1a418b84b905c2 0x156401d849308f2) (w 0x14841b982310a92 0x6ac13e81b903aa 0xa9c0098391059e 0xee135844a8067)) (q (w 0xbe410481e5073d 0xcc29441ab8a3e 0xbb42a883008067 0x1ec14f83a10902) (w 0x9ec14582850412 0x89400380350a3e 0x1e1d982a7061e 0x75423c806904ad))))) (q (q (q (q (w 0x147c10482a70ab2 0xbc019800700d6 0x167c291407b8026 0x1c0ea807b0592) (w 0x4c019802f0766 0xc4035851e800f 0x4c017800706ea 0x148c2298046800f)) (q (w 0xbc1d982a7064a 0x94203dc0130066 0x9ec13185230b42 0xa9c0d482e1008e) (w 0x4c019802f0766 0x14841b985490926 0xecc229807b000e 0x6ac0098033005e))) (q (q (w 0xecc153855900d2 0xdcc0098033005e 0x1682003c0070a42 0x13ac17083e504c6) (w 0x402019c2cf0926 0xec1be85210692 0x148c263831704d6 0xc419285490ab2)) (q (w 0xb3c009802f061e 0x39c0fa851c80f7 0xe04173814103c2 0x81a0d5c1b704d6) (w 0x6e601a827b0736 0x5241ce80c90a39 0x7e40ae8293025e 0x32600982cf0372)))) (q (q (q (w 0xaac154822b046d 0x128c13d829f0582 0xe4419882f5073e 0x3c23041d585da) (w 0xa0c1348265005a 0x23c2ee826104fa 0x11e416782310352 0x3e1048559062e)) (q (w 0x148a016c3290371 0xfa41a4802d0356 0x7541d383d307ca 0xc04181800f0a42) (w 0x1a418b85af0412 0x147c24984c709d6 0x1ec2a485590ade 0xbc009830f0062))) (q (q (w 0xf64017400f859e 0xc5421f402d800e 0xbd428e8301037e 0x8dc28584a30332) (w 0xd4413382ab055e 0x324291826b008e 0x1c017839107be 0xfa42b785af0926)) (q (w 0x40428f82090662 0xe9c1f283490026 0x1524275800f005a 0x11e2ac8317059e) (w 0xcc1c4829d00ed 0xb3c27583e50692 0x8c40d4834b0a46 0xe9c1f280470a42)))))) (q (q (q (q (q (w 0x15642758479005a 0xb600782cf0a92 0xf7c00f83a7022d 0x148c29082f700b2) (w 0xdd41b783730a3e 0x4c167800f005a 0x3e2948007005e 0xb9c1be81a70349)) (q (w 0x9ac2a48493098e 0xecc1ec8031061e 0xbc0078013000e 0xb61b383ee803f) (w 0xc42a74033834e 0x4c00383b307b2 0x6a2018c02f001e 0xc9429082f900ca))) (q (q (w 0xecc1ec801f0a46 0xbc0078013000e 0x1c1ac80c2800f 0x148c019803105ce) (w 0x4c00783b3003e 0x10540134007805e 0x3c1d980070592 0x7b2003c02f0026)) (q (w 0x3e428a400f838a 0x7e1dc81fe8027 0xdfa013c2af0865 0x3b4282402f8b8a) (w 0xce2a182e48063 0x7ba023c44f0a51 0x4f40f84059832a 0x2540bf4065871a)))) (q (q (q (w 0xc6c14882e880ef 0x1a426b407b84e2 0x30e14082a080d3 0x149a064c281053d) (w 0x7440f741178562 0xfc41b2801e834b 0x7e19481d107e6 0x14741b381490719)) (q (w 0x14a42048523081a 0xa640ff41a78802 0x7c0e8824d07de 0xe2a00fc2230706) (w 0x69c00f83670292 0x1014293840d0a3a 0x100429484090a46 0x69e23c84bc803f))) (q (q (w 0x7ca003c01f000d 0xa042ef41a98b7e 0xfdc28d81ab8182 0x3e428a82d7001e) (w 0x126420f83810282 0x9ac0d480e705d2 0x1c18783f907ee 0x6fe10c851e8373)) (q (w 0x15ac0dc85250202 0xec29082410926 0x145416b837d0692 0xba424c841f01f2) (w 0xfe41fb826b01ce 0xa9c1eb81a9061e 0xee2948523000e 0xee01d8225065d))))) (q (q (q (q (w 0xc62080c295077d 0x532017c273005e 0x39c07c851505ae 0x5360db800707ee) (w 0x1f404482350675 0x84405380a50bde 0x2261fc83f7042e 0x19c11680450489)) (q (w 0x1ac0df40898112 0xcc415383f90373 0xe9c1fb83e506a2 0x12542bc83bf0722) (w 0x166428a82d705ca 0x1c1fb81ef01ce 0xa5415385290a46 0x4d40f941bf87b6))) (q (q (w 0x14a40df81d5829a 0x6fe1ed83a7054e 0x145416b814307c9 0xfdc0f7859901ce) (w 0xe9c1538529000e 0x14841a581d507b6 0x148c1ed83a7037e 0x14920a1c2a70a52)) (q (w 0x9ec14081750bc6 0x15d418580270216 0x127c249851f013a 0x4ac17082010412) (w 0x142c167808d04d6 0xf540ca81990a32 0x1c1fb8143030a 0xec15385290a46)))) (q (q (q (w 0x4ae0a38504813b 0x1c1fc83f7005e 0x54a0a1c0e70282 0xe4c1ca827f02da) (w 0xd8c252844505e2 0xc740a9c43f0836 0xa341e681c3037a 0x15e429c83e90792)) (q (w 0x124c24a849709a2 0x3e428a82d705ca 0x1c1fb83a900f6 0x142a03dc34b01ce) (w 0x10fc2828191020a 0xebc1d6827104e6 0xc4414683cf0702 0x107c29c806b0a3e))) (q (q (w 0xb5c1728499092e 0x1ec29280f90a2a 0x39c0a1834b0a42 0xfdc0f681ef0282) (w 0xa9c291800707f2 0x416135837e80d7 0xd2c1a881b90a41 0xb9424a857907d6)) (q (w 0x14541d482d70a4a 0x7cc07380f9029a 0xfdc03581b7026a 0xa9c291800707f2) (w 0x2ac06d406b8a4e 0xc4c170850b0592 0x51c09b850504e6 0x1c0f882a707ee))))))) (q (q (q (q (q (q (w 0xfdc1d4841c8157 0xcd4117812481b7 0xeb421f8104824b 0xf3418e831b075e) (w 0x125c20f8539079e 0x1c1fc83f70932 0x61415380ab020b 0x2ae0f881410a46)) (q (w 0x50e00383f70359 0x2ac28a82d7020a 0x61415381f10282 0xde41e740ab8a46) (w 0x15e429c810507d6 0x50c0b6c495092e 0x73c28a82d702eb 0x61400383f7036e))) (q (q (w 0xe1c04485208373 0x1141e082290056 0x4242218067028a 0xdec0de836d0836) (w 0x149421f810507d6 0xea41d783ad0a3e 0xf34188831d0636 0xf9c2bc8539079e)) (q (w 0x127c24c8495092e 0x3e428a82d70286 0x2ac07380af0a16 0x149c03581850372) (w 0x1c1fb803b013a 0xa9c0ef85290a46 0xebc1d6843e8077 0xc7418d815280d7)))) (q (q (q (w 0xf2414681c3037a 0xfa40b083e5079a 0x124c26883f70752 0x125c29c84950af2) (w 0xea403d83e48113 0xf3a03dc00707ee 0x2761fb831d0322 0x8a401581250a41)) (q (w 0xae0a280450782 0x9cc1c0830f07bd 0x126420f80ff0a0a 0xfe41fb80e705ca) (w 0x2ae00381ed0282 0xc4429281670a3d 0x1484055852700f6 0x9cc01783810696))) (q (q (w 0x7b40a080ff0a0a 0x124c2b5852307f2 0x12542bc8499083e 0x39c00383f705ca) (w 0x2ae294803b0352 0x774057c0c10585 0xd41e7827b0312 0x1ac1b1820f0636)) (q (w 0x149407e850b013a 0xf74293807b075e 0x14541d3834b0a42 0x6dc07c814d07d6) (w 0x15ac2bc85390156 0xb942498495092e 0x77c291800707ee 0x14a401d81a901ce))))) (q (q (q (q (w 0x276157850a80f7 0x1ee0d4807b01fa 0x1ec009c2d70025 0xd1203dc5290352) (w 0xb1411483d9073a 0x6bc05c80cd02be 0x14841c0821f061e 0x12641a5856b083e)) (q (w 0x9cc189802f0926 0x4bc285850501e2 0x6540cc8139028e 0x1c1fc83f706e2) (w 0x4140d6402f8282 0x7c40a0802f0a4e 0xbe0c2800707ee 0x5b2055c1c506e1))) (q (q (w 0x149a084c00707ee 0xbc0db80ab02ea 0xb3c0c2800707ee 0x66404e402f8a46) (w 0x87a017c02f0996 0xdc41a5852101ba 0x9cc17383f9056a 0x1c1fb80ff0a0a)) (q (w 0xbcc01540ab81ce 0x12940338443080e 0x106c1b683630a3e 0xc4418d837b075a) (w 0xf34292811b06f2 0x6f404481c3079e 0x41428a84b70a72 0x3e42498499092e)))) (q (q (q (w 0xfe41fb82e50212 0x77c2948523000e 0x2ac29380e7030a 0xec03d802f0a46) (w 0x1ec01780130a52 0x2aa015c5290076 0xac15b85270026 0x1ec01780fd0a16)) (q (w 0x4e01d85290a46 0x6d2015c36b0b59 0xb442ef402f825a 0x324140858a8077) (w 0x1ee06581b280cf 0xb02044c5750b29 0x8ea055c2e50ada 0x3261a383410496))) (q (q (w 0x41613982eb0b51 0x22084c17b0369 0x524007407580ea 0x5f404d80748237) (w 0x92c1a340758302 0xd741a041258682 0xb440cd82c48287 0x64c0b8414587ee)) (q (w 0x54e2b384d6829b 0x5360a680fd0881 0x64c0afc1db0a31 0x14e426583cc82c3) (w 0xfbc17383a7092e 0x4c06b827301da 0xfdc0d980cb0a2a 0x14142c785230a4e)))))) (q (q (q (q (q (w 0x146c0978139028e 0x5340f581e902c2 0x6ca06bc199030a 0x35c28e40ed819e) (w 0x8c41368144829b 0x35e06b80b282c3 0xae2019c0330799 0xfe41fb826d0462)) (q (w 0x5b60c3820c82cf 0x10c20b8c5390b49 0x168c1de41758396 0x5340aa855e830f) (w 0x4c42af41558306 0x5560aa8177029a 0x38a0c4c3610681 0xfe41fb84cb0412))) (q (q (w 0x72c023852481c7 0x6d40d98157036e 0x65c293804787ee 0x5342af8009024e) (w 0xe9c185803d0222 0xf3c1e68201061e 0x160c2bc853904be 0x147c2498495092e)) (q (w 0xfe41fb80e305d2 0xab4026855f030a 0xf60a681970a4e 0xf2012c02500a9) (w 0x94282826d01ea 0x148a012c155029a 0xe2c2948119020a 0x4bc09985550a42)))) (q (q (q (w 0xc3c1d380470252 0x15e429c83cf079a 0x9b41738495092e 0x145428282ad05a2) (w 0x39407380f701f6 0x65c2af8527004a 0x14fc0a6818507ee 0x25429f4025829a)) (q (w 0xeea012c14d004a 0xb4428b403d830e 0x132c2ef4047859e 0x55c0b883a280ab) (w 0xa041728525092e 0x6141fb827b0996 0x3bc16881970a4e 0x157c065851501ae))) (q (q (w 0x3bc02a814d004a 0x157c065851505a2 0x9405c814d07ee 0xba2012c0d7032e) (w 0x35e1fb805584d6 0x38e28a80eb0a15 0x148201dc3f70075 0x30401d40eb82c2)) (q (w 0x149c28a850b056e 0x3c4139832281df 0x142c282851f0a46 0x8c412d41058a4e) (w 0x5360a983968233 0x3ae28280eb0a29 0x149c29282d301b5 0x7c206dc5150a52))))) (q (q (q (q (w 0xecc1f74153825e 0x2b605680c282ab 0x5860f8812f0365 0xa8c16282130ba1) (w 0xf9c2ba856b014a 0xa0c13e849f0926 0xabc071842d05ca 0x142c046818507ee)) (q (w 0x2c06580b9004a 0x33428c80cf0012 0x2e065851505a2 0x62a0b8c4470025) (w 0x2cc0b881c702a6 0x714059400b8016 0x2e00580b303de 0xb720b8c3a70841))) (q (q (w 0x1b614c806d049a 0xfca0c3c1fd04f1 0xfca036c3ef00da 0x65400741918592) (w 0x1004202852e832f 0x6b60ca83de8337 0x6d615682af0a21 0x17c0d4c0fd0351)) (q (w 0x6e604e819f004a 0xa0406180690731 0xae1ff802a80d3 0x7020dec3fd089d) (w 0xfdc20e41bf87fa 0x43e200810e8383 0x97a01dc2810075 0x13e1fc804f0416)))) (q (q (q (w 0x6ae0dc83f70355 0x1920cec19d03d9 0x3fc2be406584c6 0x1960cf805f00ca) (w 0x8ea0e1c19f00bd 0x83c01a41d5848e 0x8cc13d85db0a4a 0x177c0d5804f0456)) (q (w 0x160c2b580eb058a 0x145424980c105a2 0x3fc07c82e90a0a 0x6e41fb80e501ce) (w 0x36c0b881c0806b 0x14a402380e301de 0x6dc0e88527039e 0x7c40c2819502f2))) (q (q (w 0x70c0dc80df03e6 0x19401a815f012a 0xf3c29340db8386 0x14a2077c185032a) (w 0x43e1a48367021e 0x125c29c8063079d 0x38c29382e900c7 0x6140128195027a)) (q (w 0x6e41fb81f303e2 0x3740e1806502be 0x76e07c84188383 0x36e0e180db0382) (w 0x149c174810f00c5 0x614012819501c6 0x1940af81b907ee 0x7ca031c5150386)))))))) (q (q (q (q (q (q (w 0x76c06d806301c2 0x9bc01a40638386 0x149416881aa806b 0x9b428440658a2a) (w 0x35e1fb82e901ae 0x82418880890545 0x4c0e1408987ee 0x7c206dc3e100c6)) (q (w 0x38401a410f83a2 0x18c29180dd01be 0x43c0e180ff0a0a 0xd60e180db0a52) (w 0xe54292812f0b01 0x58c1b1840305e2 0xac1f485210342 0xfe41bf834905fe))) (q (q (w 0xae1fb80350282 0x18e1aa823f0589 0x1304031833101d5 0xe1407380f901fe) (w 0x6dc0d1816303de 0x18e0eb851d030a 0x3540c680810a69 0x3e407e85150a16)) (q (w 0x36e0c281a501ce 0x8c410a85db0581 0x14741a680db018a 0x15d424f83fb03ae) (w 0x15e401580630a52 0xc7418d83c509a2 0xfe424c841f06fe 0x160c2b580350282)))) (q (q (q (w 0xfdc17084950926 0x95429240c58372 0x2bc16282810452 0x148404885150182) (w 0xf140158529018a 0x15ac0eb851d030a 0x12542bc849309a2 0x126420f837f0692)) (q (w 0x5041fc81b905c2 0xae18e83f7006a 0x75c28e81d107dd 0x1ac29483a70692) (w 0xdfc24b8539079a 0x6e41708499083e 0xfdc01a814107f2 0xae18e831b0056))) (q (q (w 0x5440dd807f02d1 0x1fe091832080d7 0x90c021800d08c1 0x17402d808100fa) (w 0x1fc08f80a7014a 0x34051404380d6 0x2f41a9802300b6 0x5941cb80d500e2)) (q (w 0xc8403f84b102a2 0x6e4021811d00c6 0xf841d382ff0282 0x39c04885150a4a) (w 0x142c01a81470a0a 0xecc0e881ef01fa 0xddc009830f07b6 0x14740cf852706e2))))) (q (q (q (q (w 0x83c15d400d83ae 0x7440f780fd001a 0x6b41ed8013052a 0xdfc015852706e2) (w 0xfec2b584d1083e 0x12642b383e307ce 0xfdc170849f0926 0xd40a081b907f2)) (q (w 0x57c0eb851d033e 0x4aa006c377061e 0x644009402384e6 0x8c00681350272) (w 0xddc0eb851d006a 0x340a48522801b 0x360eb851d006a 0xfe41fb80230701))) (q (q (w 0x75c28e80350282 0xfdc077402b801a 0x75c28e815f0372 0xba40a380308087) (w 0x8c01584cf0ace 0xd40dc83f70a46 0xd40a481d70a3a 0x8e28a81d70a3a)) (q (w 0x10a018c32507b5 0xac04884c90a72 0x340eb851d0026 0xd40a485230046) (w 0xd2006c1d70a3a 0x8e0eb851d0292 0xc44293815500c9 0xc6424c841f0702)))) (q (q (q (w 0x1414073801304e6 0x4d40a3813903de 0x5040dc83f907ee 0x3401185230a3e) (w 0xae01a81d70a3a 0x8c01580910025 0x412015c1d70a3a 0x6140128195028e)) (q (w 0x147401a815f0056 0x36011800d03ae 0xce2011c16d0619 0x89c014402b8462) (w 0xd60a481968053 0x10e1b3803d0059 0x6ba02dc06f02fd 0x6c0bf405d82ae))) (q (q (w 0xfba00dc1570492 0x5c0c0403d807a 0x55c1df40178032 0x18e09c803c8033) (w 0x196161817107d1 0x1ae1ed810107bd 0x1c038c00d0a35 0x7440a481ec80fb)) (q (w 0x30c2bb82e280ff 0xb2040c08d055e 0x52403f838b07a6 0x46203fc36703a2) (w 0x3fc0f8409186e6 0x29609481888147 0xa1203bc02500ed 0x192053c3a5051e)))))) (q (q (q (w 0x52a032c579090e 0x2be1c6838f06d2 0x1b205ec2ef0731 0x2cc003406d82ba) (w 0x30e09981b28183 0x76400340c5827a 0x4d42b140db8a32 0x55c09840e1827a)) (q (w 0xd2419f852081d7 0xfac114823105da 0x13442bc82c10732 0xb9c24984950ad6) (w 0x1494282828104da 0x53c07d80470b22 0x39c06e80eb0262 0x3dc06d85290a5a))) (q (q (w 0x9ac28440db8a3a 0x4bc2de40ef84da 0x3f406d400f801e 0x41614c801881b7) (w 0x30a087c1cb03ed 0x1b405740c38396 0x6cc016812f0772 0xf2016c1cb0186)) (w 0x72c0d881570186 0xdb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(3,62),(5,102816552321087),(6,516155),(7,106115422945434),(9,16913400001),(11,101167351849095),(12,9298262511619103187123),(13,1094477526137757831),(14,109413756493959),(15,129),(16,12685107293),(17,127008760971398),(18,12416393279),(19,188021991727129),(20,128103306305670),(21,1630363545429098538),(22,1139547611097161882),(23,1058448728715903115),(24,1121530463808970936),(25,38690090862202111517982752),(26,1121528811319943351),(29,4243147488357169471514),(30,1139547061408858300),(31,101167352135815),(33,1139547061408899260),(35,16912711773),(39,1504246260234854407),(42,1585337445162614816),(44,1121502422705299616),(45,6899911046514189877382),(46,1094478076094898346),(47,12886425663),(49,1139547061408465073),(50,1032515441575166157706788044826),(51,517964540588638234),(52,517967839123357718),(53,1135044011537268920),(54,1139547057717436570),(55,842273747645841542),(56,1523775),(57,116560246309013),(58,101167352037514),(59,100617260572735),(61,103366643761309),(62,186),(63,139104932995265),(64,4243165512103071318041),(68,36574175471422335252627478),(71,183625623330896),(72,183625623142470),(73,842274297670213779),(78,1245273),(80,188024206712920),(81,106115489988753),(82,139103993348283),(83,133605830836370),(84,1094504467595583692),(85,4722780862419378454560),(86,4722884447410233540630),(89,12886392895),(94,13651108587333000773682),(96,1573046),(97,139104127246490),(98,15906332826),(100,129207784259722),(105,127558852821192),(107,12987588770972836552736),(109,138551015776409),(112,136905372786877),(113,10470228001),(117,133603213631642),(118,103366643761291),(119,16107307089),(128,138554908754137),(129,1917003),(130,9298262516566905512115),(132,6899906535768877908119),(134,45634766307334),(135,139103993028762),(137,1094503914685292727),(139,16643727385),(141,132504104689848),(146,129207784546474),(152,12550815898),(161,132506923581610),(162,2951812352802717671450),(166,1589834447854387250),(169,106115489947808),(170,1139547611231781052),(172,133603012305043),(173,1094477525801844870),(176,869298094726185114),(179,3948017597576326029326),(181,16980475997),(183,1121528814205984976),(186,1139543759182545066),(195,117112015749264),(197,1139516821147566234),(205,16913465473),(206,9150454358654328373400),(211,2974031),(212,12953518233),(218,16644243545),(222,14020088512500852293692),(223,37783396492985339442823197),(233,188023401283666),(234,14027415690),(241,133602675793983),(258,190229135458386),(292,1094477526137757862),(314,127558852821209),(315,9298280542513911234761),(324,129758144315579),(329,129758144512204),(345,842273746773524627),(395,3514715),(425,216055242899462),(480,128452353245149422426865676),(509,3547421),(520,12282159242),(530,38690238422652148918140988),(532,1139540462862344379),(536,1089974476467519658),(540,1139543212648317132),(541,1139516821147631770),(542,138546586230899),(605,3481963),(616,3383667),(617,284759458296147542561427701798),(624,9150454358654328242328),(632,13872528070710124806169),(682,16980541611),(687,12482781247),(691,3514721),(693,3383643),(697,3449175),(698,3383639),(699,2892119),(705,3383631),(712,138548934615101),(713,15772238013),(715,3416435),(718,1139543212648317098),(732,1094477526070509718),(733,1094477526070542490),(734,106115422830746),(740,1094498968359362743),(747,1121528813870252208),(749,373840555345526790),(751,4722780862419378110490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1875654,get4 s1875654 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1875654 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x160c290808f0a3d 0xa9c07780d70926 0x2400a8111016a 0x49c14c8083005a) (w 0x43c0d983f307de 0x60404981cb0186 0x147a016c0b3004a 0xb403640838142)) (q (w 0x3dc06e80df01f6 0x39c06d80070166 0xc941ef402d80fa 0x2c414b8072811f) (w 0xfc0c08015016e 0x641ee4015812e 0x33c00a8008807f 0x148200ac0930196))) (q (q (w 0x3d401081670b26 0xdc01c85050366 0x13400b800900a6 0x254049801501ca) (w 0x1c03e80250166 0x5e1a98426802b 0x6000842f018d 0x5201bc2090609)) (q (w 0xbbc2694015805a 0x4f41a0402d8412 0x5600a851c8073 0x6c2021c1d10085) (w 0x2c03e4093838a 0x1c04bc0fd0017 0x64c0d440af802a 0x28a00ac015015e)))) (q (q (q (w 0x32c0b040a3828e 0x25c05940af81f2 0x2be0e780ae812f 0xb2021c07f0085) (w 0x7ec0c3402d86ea 0x28e0e280a28163 0x18c0e3815300b9 0x141a02ec1c703e2)) (q (w 0x454159406381e2 0x49c0e581b2816f 0x18e031850c8187 0x2f2063c29b01b1) (w 0x88405a40bd8502 0x3cc28140b5843a 0x63c0df40d781ea 0x36e21e852481b3))) (q (q (w 0x4c2031c0d700c5 0x72c08940d782b6 0x186029806081e3 0x3d60b781390bad) (w 0x13c2017c0cf005d 0x33c06140f78752 0x3ee14082c28187 0x3f619f82470525)) (q (w 0x44e069821b060d 0xb9a032c2d300c9 0x554218411984e6 0x23a08ec12f0272) (w 0x1ea018c0310202 0x4b4076407b839a 0x7ec112803e811f 0xfe0ab806b0656))))) (q (q (q (q (w 0x62037c09b00dd 0xe3204dc105018e 0x37c030c0610162 0xa4076813d026a) (w 0x1bc0938003012a 0x31e0ab817900d6 0xaec063813b0365 0x49c19480cf012a)) (q (w 0x55c0bc806b00de 0x4dc09f838c818f 0x49c09a80ec81bf 0x4f403040ed80de) (w 0x2c406f80ed0366 0x25401480cf020e 0x1bc09380350006 0xf7400c815700d6))) (q (q (w 0x26a014c179018e 0x10201ac1c90096 0x33c02980490472 0x7f401a8029024e) (w 0x50c06383dd0032 0x55c01882fb024e 0x30c03780cf02f2 0x8c01f401980de)) (q (w 0xc0bd81790186 0x55c17e806f0032 0x3cc01080ac8053 0x1494285801f013a) (w 0x4a010c51d011e 0xa409680210316 0x25400c808502ae 0x3a00cc06f019e)))) (q (q (q (w 0x46c009400f81ba 0x149c06d80328027 0x2bc0da804701c6 0x4c0c281950336) (w 0x172009c01502ae 0x162010c06d01ba 0x4c0108195001e 0x3740a9400f838a)) (q (w 0x3c04981c5035e 0x234151400f80fa 0xec28a4013855e 0x3428d80b90196) (w 0x6408b80688043 0x640c04029829e 0x102408c401982fa 0xce20480548063))) (q (q (w 0x3da002c005016d 0xffc212403587fa 0x10609a811c807f 0x322015c3730055) (w 0x4bc1c640498252 0x10e4092835b01fa 0xac0d382608097 0xcc2bb81d280a7)) (q (w 0x4400b80508067 0x124c2c1825d0122 0x51417380bf0176 0x3aa008c23106e6) (w 0x55c2e480a700f2 0x1461ae8342802f 0x145428580d90a4d 0x13ac0de852680ab)))))) (q (q (q (q (q (w 0xb04291856b064a 0x164411882d3007e 0x1661f085210a2a 0x104402ec0cf0261) (w 0x18602f81570b72 0x35a02ec15700b9 0x44402e8009019a 0x2cc02f852500c2)) (q (w 0x5e00b852480bb 0xc024406180be 0x1474184802300b2 0x12602e828100be) (w 0x148c13b81b500a9 0x16401f827501a6 0xb4c14083910a42 0xfe1f085910a2a))) (q (q (w 0xbc00480cd0261 0x4440bb803f00ab 0x147402f80250092 0x104402d404980ba) (w 0x23c096803880b7 0x8a01cc11100b6 0x2d200ec30d003a 0x25403b81fb00e6)) (q (w 0x16401f80d3060e 0xa04024801d0072 0x7602e805f0a3a 0x135c2c983170409) (w 0x53c02d8399011e 0x8e0c0817f0222 0x17c088817700a9 0x8a41a482888073)))) (q (q (q (w 0xc5c27582c107d6 0x53c1cc84d709a2 0xfdc01180390306 0xb4c28e859105da) (w 0x17c14082fd0a2a 0x1741f08391003a 0x142c014802e8047 0x8c04280950822)) (q (w 0x7417e82ed00be 0x76059805d0722 0x21c04582330001 0xa0405680ab0bbe) (w 0x149417b80608003 0x3404e80f30002 0x8e285851d07ee 0x2742b380f305c9))) (q (q (w 0x484176802b097a 0xfdc1c885bb00c2 0x32c00a850b0a3a 0x2aa014c52100be) (w 0xa0407983f7013a 0x1494118850b0a3a 0x34401185210052 0x2740004023802a)) (q (w 0x628583f7001a 0xb3c05980230039 0x7615780aa801b 0x15cc06a809f0549) (w 0xb0c247848907f6 0x1492011c28100ce 0x17c060802981d6 0xb942bb80a0805f))))) (q (q (q (q (w 0x147c1fb802f013a 0x142c07482d3001a 0xe628a851d002a 0x19408584a9006d) (w 0x1840f185b905da 0x147c1fc83f70a4a 0x14742c88515001a 0xe406784110172)) (q (w 0xde06083e100be 0x2e401b82090045 0x5428580e90072 0xf8428a859105a6) (w 0x36006851f0a3a 0x142c16780f30001 0x3440658015005e 0x3628e805f001a))) (q (q (w 0xd241a780a90a41 0x176c11e80450782 0x147c0868145017e 0x20410482030a4a) (w 0x14540278013004e 0x160c2ba85190a16 0x9b417384930932 0x3e407f80470a0a)) (q (w 0xfdc04b800b01ce 0x2e006800f07c2 0x360c782b10111 0x4e07a83250225) (w 0x143a011c00f0a39 0x1014204851100fe 0xde2008513004f 0xc4249856b01f5)))) (q (q (q (w 0x2e407385030a4a 0xe6204852a8063 0x159c01382af05c5 0x3c01c81730892) (w 0x9c0468036804f 0x9e00783f70072 0x9c17382810299 0x10ec0a780a301de)) (q (w 0x39c1d380430a4a 0xf40cc82c902a6 0x71c09781ed030a 0x5d42aa81330852) (w 0x2040184027801e 0x146407385250a46 0xb2402180a301de 0x4bc0f6803d0332))) (q (q (w 0x10a40e38153004e 0x9e00781750266 0x155409783b30339 0x1382018c1c7001e) (w 0x71c00781f10082 0x5401885bd01ba 0xe4417e400f804e 0xc60ab8524804f)) (q (w 0x149201bc39105f5 0x56429240398b72 0x6e00d8524807b 0x149201fc2490a49) (w 0x7c008404181e2 0x7600f801c8023 0x2e294800b000d 0x3e005800f00f9))))))) (q (q (q (q (q (w 0x23c09481d500a1 0x3d400980e1004e 0x7408781028027 0x2c16882810042) (w 0x5403e850b0a2a 0x3c00a809d00c6 0x4cc0b5401d800e 0x2c03e800100f6)) (q (w 0x3c00a8063000e 0x30200ec01d01a2 0x44000401f801e 0x148c0b5852104d6) (w 0x15c00980c5021e 0x84005855f003a 0x1c28580f3013a 0x1b400f8023002a))) (q (q (w 0x142c079800b0042 0x8c003809d0abe 0x422000c015003e 0x5fc00480cf024e) (w 0xc401f803d0036 0x452008c0710002 0x1482001c0110006 0x2c140802d014a)) (q (w 0xc208817f029e 0xdc28f80710216 0x4b42ce40038022 0x4c05e85208027) (w 0x165c26e80350a52 0x148c151847d0aea 0x142c006818f0562 0x149c0428095029e)))) (q (q (q (w 0x640c0807502fa 0x1c428e80370006 0x44007851f0412 0x24067802e8007) (w 0x36038800f0036 0x4e24084bb0055 0x12001c0030019 0x4403880030132)) (q (w 0x16074803a8007 0xbfc00b804105f1 0x142a006c0710016 0x14740018025000a) (w 0x9404e4005801e 0x145400680050006 0x1603880cb0172 0x3600280010a3d))) (q (q (w 0x104401c81110a3d 0x33c002800d0012 0x14a002c071019a 0x1c2004c3f90462) (w 0xbbc009400d824e 0x1403880290106 0x12c29040118a3e 0xdc01980110a46)) (q (w 0x39c140809d0a3e 0xa4072800b0002 0x94038800d0822 0xe09080050006) (w 0x22006c12900e1 0x134090852105de 0x1403880030052 0xe28f800d0412))))) (q (w 0x1403880010051 0x72c00540018006 0x400280710366 0x3800f0166) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h48 h59 h61 h79 h84 h87 h90 h95 h97 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u86 := (R (R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u90 90) u114 114)
  have u22 := (R u86 Z1076 86)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u39 := (R (R (R Z4022 u23 23) u87 87) u103 103)
  have u43 := (R (R (R Z4023 u23 23) u87 87) u107 107)
  have u45 := (R (R (R Z4024 u23 23) u87 87) u109 109)
  have good : Claims4 f s1875654 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1746,(R u63 (R u48 Z3267 48) 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z472,(R u45 (R u43 Z2076 43) 45),Z3721,Z472⟩,⟨Z814,(R Z2615 u59 59),Z3886,Z814⟩,⟨(R (R Z1392 u95 95) u123 123),Z2884,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z141,(R u98 Z1829 98),Z3337,Z141⟩,⟨Z571,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3765,Z571⟩,⟨Z1023,(R Z2671 u50 50),(R (R Z4029 u23 23) u87 87),Z1023⟩,⟨Z1448,(R (R Z2960 u123 123) u125 125),Z1448,Z1448⟩⟩,⟨⟨Z244,(R u34 Z1922 34),Z3524,Z244⟩,⟨(R u45 Z628 45),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3813,(R u45 Z628 45)⟩,⟨Z1182,(R (R Z2748 u119 119) u125 125),Z1182,Z1182⟩,⟨Z1516,(R (R Z3017 u90 90) u114 114),Z1516,Z1516⟩⟩,⟨⟨Z400,(R (R u39 Z1984 39) u47 47),Z3632,Z400⟩,⟨(R u111 (R u79 Z759 79) 111),(R u48 (R Z2456 u47 47) 48),Z3860,(R u111 (R u79 Z759 79) 111)⟩,⟨(R u18 Z1293 18),(R u86 Z2788 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z1620,Z3177,Z1620,Z1620⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u43 (R u39 Z1763 39) 43),(R u63 (R u48 Z3272 48) 63),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z520,(R u34 Z2134 34),Z3737,Z520⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),(R (R Z2642 u119 119) u123 123),Z3914,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1404,(R (R Z2906 u119 119) u128 128),Z1404,Z1404⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1852,Z3399,(R (R Z191 u66 66) u84 84)⟩,⟨Z599,(R u48 (R u43 Z2224 43) 48),Z3786,Z599⟩,⟨(R u86 Z1058 86),Z2690,(R (R Z4033 u23 23) u87 87),(R u86 Z1058 86)⟩,⟨(R Z1470 u61 61),Z2966,(R Z1470 u61 61),(R Z1470 u61 61)⟩⟩,⟨⟨(R u86 Z276 86),(R u98 Z1936 98),Z3578,(R u86 Z276 86)⟩,⟨(R u79 Z646 79),Z2329,Z3828,(R u79 Z646 79)⟩,⟨(R u86 Z1223 86),Z2753,(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u86 Z1534 86),(R Z3092 u59 59),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩,⟨⟨Z406,(R u48 (R u39 Z2016 39) 48),Z3639,Z406⟩,⟨Z789,(R u48 (R Z2460 u47 47) 48),Z3868,Z789⟩,⟨Z1311,(R u86 Z2795 86),Z1311,Z1311⟩,⟨Z1643,(R Z3200 u61 61),Z1643,Z1643⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u34 Z1802 34),Z3318,(R u1 Z101 1)⟩,⟨(R u43 Z532 43),(R u98 Z2152 98),Z3756,(R u43 Z532 43)⟩,⟨Z963,Z2652,Z3938,Z963⟩,⟨Z1414,Z2912,Z1414,Z1414⟩⟩,⟨⟨(R u1 Z207 1),(R u45 (R u39 Z1866 39) 45),Z3458,(R u1 Z207 1)⟩,⟨Z612,(R u43 Z2233 43),Z3794,Z612⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2700,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2990 u50 50),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u98 Z1950 98),Z3606,(R (R Z321 u15 15) u23 23)⟩,⟨Z671,(R u48 (R u45 Z2333 45) 48),Z3833,Z671⟩,⟨Z1242,Z2767,Z1242,Z1242⟩,⟨(R u86 Z1541 86),Z3111,(R u86 Z1541 86),(R u86 Z1541 86)⟩⟩,⟨⟨(R u1 Z424 1),(R u48 Z2028 48),Z3675,(R u1 Z424 1)⟩,⟨(R u48 Z795 48),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3876,(R u48 Z795 48)⟩,⟨Z1358,(R u63 Z2817 63),Z1358,Z1358⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3226 u125 125) u128 128),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1824,Z3327,(R u65 Z126 65)⟩,⟨(R u79 Z550 79),(R u98 Z2160 98),Z3761,(R u79 Z550 79)⟩,⟨(R u18 Z981 18),Z2656,(R (R Z4017 u23 23) u87 87),(R u18 Z981 18)⟩,⟨Z1439,(R (R Z2938 u59 59) u61 61),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1899 u97 97) u103 103) u109 109),Z3495,(R u65 Z233 65)⟩,⟨Z618,Z2265,Z3803,Z618⟩,⟨(R u86 (R u82 Z1115 82) 86),(R Z2726 u61 61),(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1504,Z3003,Z1504,Z1504⟩⟩,⟨⟨Z358,(R u39 Z1970 39),Z3615,Z358⟩,⟨Z722,Z2374,Z3847,Z722⟩,⟨Z1277,Z2781,Z1277,Z1277⟩,⟨(R u63 Z1560 63),(R (R Z3118 u123 123) u128 128),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z2059 u103 103) u112 112),Z3686,(R u65 Z450 65)⟩,⟨(R u79 Z806 79),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3882,(R u79 Z806 79)⟩,⟨Z1370,Z2872,Z1370,Z1370⟩,⟨(R u98 Z1735 98),(R u63 Z3245 63),(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u43 (R u39 Z1751 39) 43),(R u63 Z3269 63),(R u65 Z24 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u45 (R u43 Z2077 43) 45),Z3722,(R (R Z510 u66 66) u90 90)⟩,⟨Z815,(R Z2619 u59 59),Z3895,Z815⟩,⟨(R (R Z1393 u95 95) u123 123),Z2897,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z146,(R u98 Z1837 98),Z3339,Z146⟩,⟨Z587,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3773,Z587⟩,⟨Z1043,(R Z2673 u50 50),(R (R Z4030 u23 23) u87 87),Z1043⟩,⟨Z1450,(R (R Z2961 u123 123) u125 125),Z1450,Z1450⟩⟩,⟨⟨Z249,(R u34 Z1924 34),Z3546,Z249⟩,⟨(R u45 Z637 45),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3816,(R u45 Z637 45)⟩,⟨Z1202,(R (R Z2750 u119 119) u125 125),Z1202,Z1202⟩,⟨Z1519,Z3071,Z1519,Z1519⟩⟩,⟨⟨Z401,Z2011,Z3633,Z401⟩,⟨(R u111 (R u79 Z768 79) 111),(R u48 (R Z2457 u47 47) 48),Z3861,(R u111 (R u79 Z768 79) 111)⟩,⟨(R u18 Z1299 18),(R u86 Z2789 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1629,Z3194,Z1629,Z1629⟩⟩⟩,⟨⟨⟨Z88,(R u43 (R u39 Z1764 39) 43),(R u63 Z3273 63),Z88⟩,⟨(R u43 Z521 43),(R u98 Z2145 98),Z3738,(R u43 Z521 43)⟩,⟨Z917,(R (R Z2645 u119 119) u123 123),(R (R Z3922 u23 23) u87 87),Z917⟩,⟨Z1407,(R (R Z2907 u119 119) u128 128),Z1407,Z1407⟩⟩,⟨⟨Z194,(R u45 (R u39 Z1854 39) 45),Z3432,Z194⟩,⟨Z607,(R u48 (R u43 Z2228 43) 48),Z3787,Z607⟩,⟨(R u86 Z1059 86),(R (R Z2696 u84 84) u114 114),Z4046,(R u86 Z1059 86)⟩,⟨(R Z1471 u61 61),Z2969,(R Z1471 u61 61),(R Z1471 u61 61)⟩⟩,⟨⟨(R u86 Z281 86),(R u98 Z1937 98),Z3579,(R u86 Z281 86)⟩,⟨(R u79 Z647 79),(R u48 (R u45 Z2330 45) 48),Z3829,(R u79 Z647 79)⟩,⟨(R u86 Z1224 86),Z2755,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u86 Z1535 86),(R Z3093 u59 59),(R u86 Z1535 86),(R u86 Z1535 86)⟩⟩,⟨⟨(R u1 Z417 1),(R u48 (R u39 Z2019 39) 48),Z3641,(R u1 Z417 1)⟩,⟨(R u48 Z790 48),(R u48 Z2461 48),Z3873,(R u48 Z790 48)⟩,⟨Z1341,(R u63 Z2808 63),Z1341,Z1341⟩,⟨Z1649,(R Z3201 u61 61),Z1649,Z1649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1803 34),Z3319,(R u1 Z102 1)⟩,⟨Z541,(R u98 Z2154 98),Z3758,Z541⟩,⟨(R (R (R Z964 u81 81) u84 84) u87 87),Z2653,Z3939,(R (R (R Z964 u81 81) u84 84) u87 87)⟩,⟨Z1426,(R (R Z2933 u59 59) u61 61),Z1426,Z1426⟩⟩,⟨⟨(R u1 Z211 1),(R u45 (R u39 Z1867 39) 45),Z3488,(R u1 Z211 1)⟩,⟨Z614,(R u48 Z2235 48),Z3799,Z614⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z2721 u61 61),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2992,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R u39 Z1959 39),Z3608,(R u79 Z328 79)⟩,⟨Z674,(R u45 Z2339 45),Z3835,Z674⟩,⟨(R Z1256 u17 17),(R (R Z2776 u22 22) u50 50),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1542,Z3112,Z1542,Z1542⟩⟩,⟨⟨(R u65 Z440 65),(R u48 Z2031 48),Z3680,(R u65 Z440 65)⟩,⟨(R u48 Z796 48),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3878,(R u48 Z796 48)⟩,⟨(R Z1364 u59 59),(R u63 (R u39 Z2820 39) 63),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R Z1657 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1826 98),Z3328,(R u65 Z128 65)⟩,⟨(R u79 Z555 79),(R u98 Z2163 98),Z3762,(R u79 Z555 79)⟩,⟨(R u18 Z983 18),Z2664,(R (R Z4018 u23 23) u87 87),(R u18 Z983 18)⟩,⟨(R (R Z1442 u84 84) u90 90),Z2946,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3496,(R u65 Z237 65)⟩,⟨(R u45 Z625 45),(R (R Z2271 u107 107) u112 112),Z3806,(R u45 Z625 45)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2732,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1506,(R (R Z3013 u90 90) u114 114),Z1506,Z1506⟩⟩,⟨⟨Z378,(R (R u39 Z1979 39) u47 47),Z3616,Z378⟩,⟨Z723,Z2375,Z3854,Z723⟩,⟨Z1280,Z2782,Z1280,Z1280⟩,⟨(R u63 Z1566 63),(R (R Z3119 u123 123) u128 128),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u65 Z452 65),Z2064,Z3716,(R u65 Z452 65)⟩,⟨(R u79 Z808 79),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3883,(R u79 Z808 79)⟩,⟨Z1381,Z2878,Z1381,Z1381⟩,⟨(R u98 Z1736 98),(R u63 (R (R (R Z3247 u47 47) u59 59) u61 61) 63),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u39 Z1752 39),(R u63 (R u48 Z3270 48) 63),(R u65 Z25 65)⟩,⟨Z512,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3733,Z512⟩,⟨Z820,(R Z2620 u59 59),(R (R Z3900 u23 23) u87 87),Z820⟩,⟨Z1394,Z2898,Z1394,Z1394⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1839 98),Z3341,(R Z189 u66 66)⟩,⟨Z590,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3774,Z590⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),Z2678,(R (R Z4031 u23 23) u87 87),(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨Z1464,(R (R Z2964 u123 123) u125 125),Z1464,Z1464⟩⟩,⟨⟨Z262,Z1929,Z3553,Z262⟩,⟨(R u45 Z638 45),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3823,(R u45 Z638 45)⟩,⟨(R (R Z1203 u22 22) u23 23),(R Z2751 u125 125),(R (R Z1203 u22 22) u23 23),(R (R Z1203 u22 22) u23 23)⟩,⟨(R u86 Z1528 86),Z3086,(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩,⟨⟨Z403,(R u48 (R u39 Z2013 39) 48),Z3635,Z403⟩,⟨(R (R u79 Z771 79) u95 95),(R u48 (R Z2458 u47 47) 48),Z3863,(R (R u79 Z771 79) u95 95)⟩,⟨(R u18 Z1302 18),Z2793,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z1630,(R Z3198 u61 61),Z1630,Z1630⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1794 u97 97) u103 103) u107 107),(R u63 (R u48 Z3274 48) 63),(R u1 Z99 1)⟩,⟨(R u43 Z522 43),(R u98 Z2148 98),Z3739,(R u43 Z522 43)⟩,⟨Z937,(R (R Z2646 u119 119) u123 123),Z3925,Z937⟩,⟨Z1410,(R (R Z2909 u119 119) u128 128),Z1410,Z1410⟩⟩,⟨⟨(R u1 Z205 1),(R u39 Z1855 39),Z3439,(R u1 Z205 1)⟩,⟨Z608,(R u48 (R u43 Z2229 43) 48),Z3789,Z608⟩,⟨Z1069,(R (R Z2697 u84 84) u114 114),Z4078,Z1069⟩,⟨Z1479,Z2977,Z1479,Z1479⟩⟩,⟨⟨Z300,(R u98 Z1942 98),Z3589,Z300⟩,⟨(R u79 Z656 79),(R u48 (R u45 Z2331 45) 48),Z3830,(R u79 Z656 79)⟩,⟨Z1228,Z2756,Z1228,Z1228⟩,⟨Z1536,(R Z3094 u59 59),Z1536,Z1536⟩⟩,⟨⟨(R u1 Z420 1),(R u48 (R u39 Z2020 39) 48),Z3652,(R u1 Z420 1)⟩,⟨(R u48 Z792 48),Z2488,Z3874,(R u48 Z792 48)⟩,⟨Z1342,(R u63 Z2811 63),Z1342,Z1342⟩,⟨(R (R Z1654 u95 95) u128 128),(R (R Z3224 u125 125) u128 128),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1811 34),Z3321,(R u65 Z117 65)⟩,⟨(R u79 Z544 79),(R u98 Z2157 98),Z3759,(R u79 Z544 79)⟩,⟨(R (R (R Z966 u81 81) u84 84) u87 87),Z2654,(R (R Z3943 u23 23) u87 87),(R (R (R Z966 u81 81) u84 84) u87 87)⟩,⟨Z1427,(R (R Z2934 u59 59) u61 61),Z1427,Z1427⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z1868 39),Z3489,(R u65 Z226 65)⟩,⟨Z615,(R u48 Z2240 48),Z3800,Z615⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2722 u61 61),(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2994,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z331 79),(R u39 Z1961 39),Z3613,(R u79 Z331 79)⟩,⟨Z694,(R u48 Z2341 48),Z3837,Z694⟩,⟨Z1273,(R (R Z2778 u22 22) u50 50),Z1273,Z1273⟩,⟨(R u86 Z1546 86),Z3113,(R u86 Z1546 86),(R u86 Z1546 86)⟩⟩,⟨⟨(R u65 Z446 65),Z2053,Z3683,(R u65 Z446 65)⟩,⟨(R u48 Z797 48),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3880,(R u48 Z797 48)⟩,⟨(R Z1365 u59 59),(R u63 (R u39 Z2823 39) 63),(R Z1365 u59 59),(R Z1365 u59 59)⟩,⟨(R Z1658 u128 128),(R Z3229 u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1827 98),Z3333,(R u65 Z129 65)⟩,⟨(R Z562 u107 107),(R u43 Z2172 43),Z3763,(R Z562 u107 107)⟩,⟨(R u18 Z985 18),Z2665,(R (R Z4019 u23 23) u87 87),(R u18 Z985 18)⟩,⟨(R (R Z1444 u84 84) u90 90),Z2947,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨(R u65 Z238 65),Z1905,Z3506,(R u65 Z238 65)⟩,⟨Z626,(R u45 Z2281 45),Z3808,Z626⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2733,(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1510,(R (R Z3015 u90 90) u114 114),Z1510,Z1510⟩⟩,⟨⟨Z379,(R (R u39 Z1982 39) u47 47),Z3619,Z379⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z2377 u109 109) u112 112),Z3858,(R u111 (R u79 Z754 79) 111)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u86 Z2783 86),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z3120 u123 123) u128 128),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩⟩,⟨⟨Z460,(R u45 (R u43 Z2065 43) 45),Z3718,Z460⟩,⟨(R u79 Z809 79),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3884,(R u79 Z809 79)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2880,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),(R u63 Z3265 63),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u43 Z1754 43),(R u63 Z3271 63),(R u65 Z28 65)⟩,⟨(R u43 Z516 43),Z2117,Z3735,(R u43 Z516 43)⟩,⟨(R Z829 u112 112),(R (R Z2641 u119 119) u123 123),Z3903,(R Z829 u112 112)⟩,⟨Z1401,Z2901,Z1401,Z1401⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1841 98),Z3384,(R (R Z190 u66 66) u84 84)⟩,⟨Z591,Z2223,Z3784,Z591⟩,⟨(R u86 Z1057 86),Z2681,(R (R Z4032 u23 23) u87 87),(R u86 Z1057 86)⟩,⟨(R Z1469 u61 61),Z2965,(R Z1469 u61 61),(R Z1469 u61 61)⟩⟩,⟨⟨Z275,(R u98 Z1932 98),Z3569,Z275⟩,⟨(R Z639 u15 15),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3826,(R Z639 u15 15)⟩,⟨(R u86 Z1222 86),(R (R Z2752 u119 119) u125 125),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z1530,Z3091,Z1530,Z1530⟩⟩,⟨⟨Z404,(R u39 Z2014 39),Z3637,Z404⟩,⟨Z777,(R u48 (R Z2459 u47 47) 48),Z3866,Z777⟩,⟨(R u18 Z1303 18),(R u86 Z2794 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1631,(R Z3199 u61 61),Z1631,Z1631⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1799,Z3317,(R u1 Z100 1)⟩,⟨(R u43 Z528 43),(R u98 Z2151 98),Z3741,(R u43 Z528 43)⟩,⟨(R (R Z938 u17 17) u23 23),Z2647,Z3936,(R (R Z938 u17 17) u23 23)⟩,⟨Z1413,(R (R Z2910 u119 119) u128 128),Z1413,Z1413⟩⟩,⟨⟨(R u1 Z206 1),Z1862,Z3445,(R u1 Z206 1)⟩,⟨Z610,(R u48 (R u43 Z2230 43) 48),Z3791,Z610⟩,⟨(R u86 (R u82 Z1103 82) 86),(R (R Z2699 u84 84) u114 114),Z4167,(R u86 (R u82 Z1103 82) 86)⟩,⟨(R (R Z1495 u95 95) u125 125),Z2978,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1943 98),Z3596,(R u39 Z307 39)⟩,⟨(R u79 Z658 79),(R u48 (R u45 Z2332 45) 48),Z3831,(R u79 Z658 79)⟩,⟨Z1235,Z2761,Z1235,Z1235⟩,⟨(R u86 Z1540 86),(R Z3096 u59 59),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩,⟨⟨(R u1 Z423 1),(R u39 Z2021 39),Z3672,(R u1 Z423 1)⟩,⟨(R u48 Z793 48),Z2499,Z3875,(R u48 Z793 48)⟩,⟨Z1347,(R u63 (R u39 Z2814 39) 63),Z1347,Z1347⟩,⟨(R (R Z1655 u95 95) u128 128),(R (R Z3225 u125 125) u128 128),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1815 34),Z3325,(R u65 Z125 65)⟩,⟨Z546,(R u98 Z2158 98),Z3760,Z546⟩,⟨(R u18 Z974 18),Z2655,Z3960,(R u18 Z974 18)⟩,⟨Z1430,(R (R Z2935 u59 59) u61 61),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z232 65),Z1888,Z3491,(R u65 Z232 65)⟩,⟨Z616,(R u48 Z2242 48),Z3801,Z616⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z2724 u61 61),(R u86 (R u82 Z1114 82) 86),(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1500,Z2997,Z1500,Z1500⟩⟩,⟨⟨Z353,(R u39 Z1964 39),Z3614,Z353⟩,⟨Z720,(R u48 Z2345 48),Z3840,Z720⟩,⟨Z1274,(R (R Z2779 u22 22) u50 50),Z1274,Z1274⟩,⟨(R u63 Z1557 63),Z3117,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z2058 u103 103) u112 112),Z3684,(R u65 Z449 65)⟩,⟨(R u79 Z804 79),Z2525,Z3881,(R u79 Z804 79)⟩,⟨Z1369,Z2859,Z1369,Z1369⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3236 63),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1828 98),Z3335,(R u65 Z130 65)⟩,⟨Z569,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3764,Z569⟩,⟨(R u18 Z986 18),(R Z2670 u50 50),(R (R Z4028 u23 23) u87 87),(R u18 Z986 18)⟩,⟨Z1447,(R (R Z2959 u123 123) u125 125),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1911 34),Z3517,(R u65 Z239 65)⟩,⟨(R u45 Z627 45),(R u45 Z2283 45),Z3810,(R u45 Z627 45)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2747 u119 119) u125 125),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1513,(R (R Z3016 u90 90) u114 114),Z1513,Z1513⟩⟩,⟨⟨Z393,(R (R u39 Z1983 39) u47 47),Z3620,Z393⟩,⟨(R u111 (R u79 Z757 79) 111),(R u48 Z2450 48),Z3859,(R u111 (R u79 Z757 79) 111)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2787,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z1606,(R (R Z3122 u123 123) u128 128),Z1606,Z1606⟩⟩,⟨⟨Z471,Z2074,Z3719,Z471⟩,⟨(R u79 Z811 79),Z2594,Z3885,(R u79 Z811 79)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2883,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3266 63),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
