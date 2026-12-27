import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2568333 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11946770586) (lf 2040053) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 1504245711217672206) (lf 3309863) (lf 7674638256168252850312)) (node (lf 6510092321) (lf 9076798002144061571270) (lf 105563317338136) (lf 6510092321)) (node (lf 1360113478899417126) (lf 1859683) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 110511187370119) (lf 1679561) (lf 1693419988130267224) (lf 110511187370119)) (node (lf 1237015) (lf 132505178595533) (lf 3547567) (lf 1237015)) (node (lf 368681) (lf 119311441666201) (lf 1687630) (lf 368681)) (node (lf 97318524526737) (lf 136905372803241) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 11476885643) (lf 1035945575462789254) (lf 1933532) (lf 11476885643)) (node (lf 7969714099905612644488) (lf 8855378520966094717072) (lf 3342691) (lf 7969714099905612644488)) (node (lf 7046832169) (lf 679963) (lf 123159664394326) (lf 7046832169)) (node (lf 1482931) (lf 1974509) (lf 1482931) (lf 1482931))) (node (node (lf 113811198697611) (lf 13893214411) (lf 3293449) (lf 113811198697611)) (node (lf 990879889489084556) (lf 16443449557) (lf 3449251) (lf 990879889489084556)) (node (lf 1417387) (lf 14967038159) (lf 1417387) (lf 1417387)) (node (lf 106115288703129) (lf 132506990739664) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 9799024774) (lf 1423171020843745308) (lf 2007221) (lf 9799024774)) (node (lf 10403094675) (lf 936862535504150670) (lf 3506479) (lf 10403094675)) (node (lf 123705863938201) (lf 9076798001593970114710) (lf 126454038577176) (lf 123705863938201)) (node (lf 96768768688294) (lf 1612345848116297766) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 110512261177481) (lf 1630279) (lf 136905775554793) (lf 110512261177481)) (node (lf 10256777027746147745798) (lf 114912858284177) (lf 3457359) (lf 10256777027746147745798)) (node (lf 1482925) (lf 136903762026649) (lf 1966192) (lf 1482925)) (node (lf 106114751766673) (lf 1117020816129196200) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 95118293082253) (lf 15638012103) (lf 2015454) (lf 95118293082253)) (node (lf 7969822190145161560200) (lf 1728595) (lf 3244397) (lf 7969822190145161560200)) (node (lf 15637749927) (lf 6510321741) (lf 136354475212896) (lf 15637749927)) (node (lf 7852236853) (lf 1941677) (lf 7852236853) (lf 7852236853))) (node (node (lf 927837190414786698) (lf 14027432139) (lf 3375385) (lf 927837190414786698)) (node (lf 157232310468622) (lf 1761367) (lf 3219847) (lf 157232310468622)) (node (lf 1417261) (lf 1585320401323032608) (lf 1417261) (lf 1417261)) (node (lf 136902151184553) (lf 16577896675) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 11208351879) (lf 1441187618913386528) (lf 2040055) (lf 11208351879)) (node (lf 14161207443) (lf 1712209) (lf 3277117) (lf 14161207443)) (node (lf 106113677861009) (lf 66526426882073) (lf 105563585773596) (lf 106113677861009)) (node (lf 1450033) (lf 1108013067185733798) (lf 1450033) (lf 1450033))) (node (node (lf 2885787659) (lf 118211393167559) (lf 1121531563521933496) (lf 2885787659)) (node (lf 117657945956498) (lf 132506252353741) (lf 3539287) (lf 117657945956498)) (node (lf 1324114368224616454) (lf 136903761928345) (lf 123158187999296) (lf 1324114368224616454)) (node (lf 132504104607913) (lf 15235375275) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 3154255887) (lf 14027399305) (lf 3285391) (lf 3154255887)) (node (lf 221195) (lf 118211795902611) (lf 3482023) (lf 221195)) (node (lf 12416524425) (lf 15101305037) (lf 12416524425) (lf 12416524425)) (node (lf 12416622741) (lf 15906480301) (lf 12416622741) (lf 12416622741))) (node (node (lf 82209907429036952849072140) (lf 14832771277) (lf 3490079) (lf 82209907429036952849072140)) (node (lf 2214830097) (lf 1540278906820018198) (lf 95667175669776) (lf 2214830097)) (node (lf 11879686315) (lf 123710025212065) (lf 11879686315) (lf 11879686315)) (node (lf 1116998273120764072) (lf 16577749171) (lf 1116998273120764072) (lf 1116998273120764072)))) (node (node (node (lf 13356032135) (lf 12953518240) (lf 2023639) (lf 13356032135)) (node (lf 99516071190675) (lf 62128917192781) (lf 3440961) (lf 99516071190675)) (node (lf 864779649611399312) (lf 119311441764505) (lf 1425454) (lf 864779649611399312)) (node (lf 62126769446957) (lf 13282160193960348811304) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 10403029131) (lf 118211393151111) (lf 16443613405) (lf 10403029131)) (node (lf 84628054252200188107210772) (lf 123709085524113) (lf 3473761) (lf 84628054252200188107210772)) (node (lf 95668787273862) (lf 761939) (lf 123159127523406) (lf 95668787273862)) (node (lf 8855234388183685070992) (lf 129757540335786) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 3154239495) (lf 8560262142083443769480) (lf 3482023) (lf 3154239495)) (node (lf 1286173) (lf 14564368595) (lf 3342709) (lf 1286173)) (node (lf 163830185680906) (lf 14832738461) (lf 163830185680906) (lf 163830185680906)) (node (lf 66524816023605) (lf 1657386792527724592) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 114910844690577) (lf 15906480269) (lf 3227941) (lf 114910844690577)) (node (lf 4362346521) (lf 122609976631495) (lf 123154966773776) (lf 4362346521)) (node (lf 15906250925) (lf 1013431976714764448) (lf 15906250925) (lf 15906250925)) (node (lf 12013887643) (lf 134155586912434) (lf 12013887643) (lf 12013887643))))) (node (node (node (node (lf 1138823) (lf 11946770586) (lf 16712114389) (lf 1138823)) (node (lf 7674638256168252833928) (lf 114912858300559) (lf 3162411) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 9076798002144061571222) (lf 113259898847256) (lf 35736342732817)) (node (lf 1360113478899417102) (lf 2900067) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 110512261111943) (lf 1745097) (lf 1693419988130267192) (lf 110512261111943)) (node (lf 5838675991) (lf 114912858316945) (lf 3178821) (lf 5838675991)) (node (lf 160532187676712) (lf 136903762043033) (lf 1753174) (lf 160532187676712)) (node (lf 132503030849709) (lf 132506789159081) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 13624369291) (lf 1646665) (lf 16376496348) (lf 13624369291)) (node (lf 7969822190145161576596) (lf 8855446076609906966672) (lf 3359079) (lf 7969822190145161576596)) (node (lf 7046897705) (lf 614427) (lf 136353804124246) (lf 7046897705)) (node (lf 1466515) (lf 16175177933) (lf 1466515) (lf 1466515))) (node (node (lf 113811198697607) (lf 13893197963) (lf 3457297) (lf 113811198697607)) (node (lf 990878240020267148) (lf 16443482325) (lf 3506553) (lf 990878240020267148)) (node (lf 11745452171) (lf 123160269340878) (lf 11745452171) (lf 11745452171)) (node (lf 136902151184565) (lf 132506990739632) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 2617434119) (lf 1581121) (lf 16712114389) (lf 2617434119)) (node (lf 12013707411) (lf 999913480378728590) (lf 3522863) (lf 12013707411)) (node (lf 106113677893777) (lf 1777753) (lf 131951596797976) (lf 106113677893777)) (node (lf 96768768688270) (lf 128108608643271) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 110512261243017) (lf 47834058006599) (lf 136905641238713) (lf 110512261243017)) (node (lf 118207768879251) (lf 132506252353743) (lf 3539279) (lf 118207768879251)) (node (lf 12081004712) (lf 136904298930377) (lf 2031736) (lf 12081004712)) (node (lf 132504104607917) (lf 15906660555) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 918828891648401546) (lf 13490512009) (lf 3162371) (lf 918828891648401546)) (node (lf 1269787) (lf 5839167571) (lf 3375473) (lf 1269787)) (node (lf 12416589993) (lf 6510321693) (lf 136354877866086) (lf 12416589993)) (node (lf 12416622771) (lf 16175177933) (lf 12416622771) (lf 12416622771))) (node (node (lf 927837190414786694) (lf 14832738507) (lf 3359007) (lf 927837190414786694)) (node (lf 157232310435854) (lf 1540279456911474758) (lf 3383707) (lf 157232310435854)) (node (lf 4094009387) (lf 1585320401054597152) (lf 4094009387) (lf 4094009387)) (node (lf 136902151184537) (lf 16577896627) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 13355835527) (lf 1441187618644951072) (lf 16712130791) (lf 13355835527)) (node (lf 12013756563) (lf 62128917192783) (lf 3309885) (lf 12013756563)) (node (lf 123705863905425) (lf 66526963769369) (lf 113260167282716) (lf 123705863905425)) (node (lf 35737416622097) (lf 1108012517094375590) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 2885804043) (lf 127007486189767) (lf 1121531563521802424) (lf 2885804043)) (node (lf 117657945956486) (lf 123709085556881) (lf 3318163) (lf 117657945956486)) (node (lf 127005338443943) (lf 8265118743802991411352) (lf 126456722931776) (lf 127005338443943)) (node (lf 132503030800529) (lf 15839543498) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5301739535) (lf 15638143177) (lf 3293443) (lf 5301739535)) (node (lf 10537361555) (lf 14430134419) (lf 3506545) (lf 10537361555)) (node (lf 15637881001) (lf 123709890863261) (lf 15637881001) (lf 15637881001)) (node (lf 16443187381) (lf 1974385) (lf 16443187381) (lf 16443187381))) (node (node (lf 82209907429036952849072136) (lf 15906513101) (lf 3522847) (lf 82209907429036952849072136)) (node (lf 4362346525) (lf 122610110882003) (lf 1179664) (lf 4362346525)) (node (lf 11611234445) (lf 123709890961569) (lf 11611234445) (lf 11611234445)) (node (lf 1116998273120764056) (lf 135256306630866) (lf 1116998273120764056) (lf 1116998273120764056)))) (node (node (node (lf 7305658333200028598407) (lf 12953452704) (lf 16577781975) (lf 7305658333200028598407)) (node (lf 117108525703317) (lf 62128917192777) (lf 3473729) (lf 117108525703317)) (node (lf 1008894837687255184) (lf 123709622509769) (lf 105564793733166) (lf 1008894837687255184)) (node (lf 62126769446953) (lf 136905372803303) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 10403045515) (lf 127007486173319) (lf 16376496348) (lf 10403045515)) (node (lf 119309428007061) (lf 132505178546321) (lf 3490145) (lf 119309428007061)) (node (lf 126455112851590) (lf 761931) (lf 126457662455886) (lf 126455112851590)) (node (lf 8855301943827497320592) (lf 15168258218) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 5301985295) (lf 1663051) (lf 3514795) (lf 5301985295)) (node (lf 121506840682651) (lf 14832804051) (lf 3252619) (lf 121506840682651)) (node (lf 11745468587) (lf 1008927826794610844) (lf 11745468587) (lf 11745468587)) (node (lf 66524816023593) (lf 1657386792259289136) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 7674566190327676371080) (lf 1695823) (lf 3260709) (lf 7674566190327676371080)) (node (lf 6509830169) (lf 122609976631447) (lf 131951059927056) (lf 6509830169)) (node (lf 15906218125) (lf 1013431976714698912) (lf 15906218125) (lf 15906218125)) (node (lf 1458346) (lf 135255098540210) (lf 1458346) (lf 1458346))))) (node (node (node (node (lf 1204359) (lf 35738221977629) (lf 16712114357) (lf 1204359)) (node (lf 1812127763) (lf 122609439694991) (lf 3359023) (lf 1812127763)) (node (lf 88521223381137) (lf 9076770979996205891734) (lf 117657945423896) (lf 88521223381137)) (node (lf 1360113478899384334) (lf 1892579) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 92919001391241) (lf 1745101) (lf 1693419988130136120) (lf 92919001391241)) (node (lf 5838659603) (lf 123709085573321) (lf 3293509) (lf 5838659603)) (node (lf 1417385) (lf 136904298930389) (lf 1835104) (lf 1417385)) (node (lf 106114751783081) (lf 136904835670185) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 13624500363) (lf 14027399367) (lf 16376496348) (lf 13624500363)) (node (lf 7969822186296669536392) (lf 8855446076609906933904) (lf 3539303) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 1810525) (lf 126458870415456) (lf 11879653543)) (node (lf 4094107701) (lf 16175177901) (lf 4094107701) (lf 4094107701))) (node (node (lf 783705509597364358) (lf 113263389532298) (lf 3522833) (lf 783705509597364358)) (node (lf 990879889489035404) (lf 14832803989) (lf 3539321) (lf 990879889489035404)) (node (lf 1433771) (lf 1843297) (lf 1433771) (lf 1433771)) (node (lf 136901614280857) (lf 132506990543024) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 10134560903) (lf 35738222010417) (lf 16712114357) (lf 10134560903)) (node (lf 10403111059) (lf 999913480378695822) (lf 3211577) (lf 10403111059)) (node (lf 123705863938193) (lf 66526963769431) (lf 136349643374616) (lf 123705863938193)) (node (lf 96768768655502) (lf 1108013067185963206) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 900812294115631238) (lf 56630687948871) (lf 136905641107641) (lf 900812294115631238)) (node (lf 118207768879239) (lf 123709085573265) (lf 3359063) (lf 118207768879239)) (node (lf 1368103) (lf 123709622395033) (lf 113262583201856) (lf 1368103)) (node (lf 132503030833297) (lf 15906660523) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 918828892453707914) (lf 14564335817) (lf 3187075) (lf 918828892453707914)) (node (lf 237595) (lf 5839151123) (lf 3441009) (lf 237595)) (node (lf 11879653513) (lf 15101305045) (lf 136355548954736) (lf 11879653513)) (node (lf 12148170901) (lf 16175177901) (lf 12148170901) (lf 12148170901))) (node (node (lf 927837190347636870) (lf 15906480331) (lf 3440927) (lf 927837190347636870)) (node (lf 1318945) (lf 1540279456911474710) (lf 83572547584016) (lf 1318945)) (node (lf 4094042157) (lf 123710025212121) (lf 4094042157) (lf 4094042157)) (node (lf 136901614182553) (lf 16443531443) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 11208417415) (lf 106115288670369) (lf 16712130775) (lf 11208417415)) (node (lf 14161240211) (lf 53331750412305) (lf 3350935) (lf 14161240211)) (node (lf 123708011454617) (lf 123709622509781) (lf 123155772080156) (lf 123708011454617)) (node (lf 62126769446959) (lf 1908841) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 2885902347) (lf 127008023060679) (lf 1121531562716496056) (lf 2885902347)) (node (lf 117657878806662) (lf 132505178579089) (lf 3375457) (lf 117657878806662)) (node (lf 127004935774343) (lf 9150562459341049888920) (lf 131954281152576) (lf 127004935774343)) (node (lf 132504104607889) (lf 15839543466) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 43433863553039) (lf 14564270217) (lf 3326211) (lf 43433863553039)) (node (lf 10537361547) (lf 117661972979858) (lf 3539313) (lf 10537361547)) (node (lf 8560118009301034123400) (lf 15101304989) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16443154581) (lf 1657386792527921232) (lf 16443154581) (lf 16443154581))) (node (node (lf 97317584773263) (lf 14027432077) (lf 3178789) (lf 97317584773263)) (node (lf 6509830173) (lf 122610110881991) (lf 105562780467216) (lf 6509830173)) (node (lf 15906218155) (lf 123709890896033) (lf 15906218155) (lf 15906218155)) (node (lf 1116994424494424216) (lf 135256306630834) (lf 1116994424494424216) (lf 1116994424494424216)))) (node (node (node (lf 1122313) (lf 106115221553312) (lf 2039929) (lf 1122313)) (node (lf 954862087250813074) (lf 62128917192721) (lf 3506497) (lf 954862087250813074)) (node (lf 1008911880453062800) (lf 136904298930391) (lf 131953073193006) (lf 1008911880453062800)) (node (lf 62126769446929) (lf 132506789404841) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 11476787339) (lf 127008023044231) (lf 1999084) (lf 11476787339)) (node (lf 101715631349897) (lf 132506252353681) (lf 3514795) (lf 101715631349897)) (node (lf 1384489) (lf 761883) (lf 131955220676686) (lf 1384489)) (node (lf 8855301943827497287824) (lf 1941613) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 113809185431691) (lf 5302231115) (lf 3547567) (lf 113809185431691)) (node (lf 121506572230805) (lf 16443416787) (lf 3375481) (lf 121506572230805)) (node (lf 11745468587) (lf 15101321431) (lf 11745468587) (lf 11745468587)) (node (lf 66524816023577) (lf 132507057856721) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 7674638247921714299016) (lf 1504246261309063182) (lf 3309861) (lf 7674638247921714299016)) (node (lf 4362346513) (lf 135804116164759) (lf 85772107743256) (lf 4362346513)) (node (lf 1062946280693907596) (lf 1013431976446263456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1458330) (lf 2007157) (lf 1458330) (lf 1458330))))) (node (node (node (node (lf 1204363) (lf 35738221912093) (lf 2007253) (lf 1204363)) (node (lf 10134659219) (lf 999913480378728646) (lf 3457327) (lf 10134659219)) (node (lf 106113677893785) (lf 9076798002144061472918) (lf 123155503644696) (lf 106113677893785)) (node (lf 1360112928808026126) (lf 1612345848116297798) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 110511187435657) (lf 14228750536) (lf 1693419987324829752) (lf 110511187435657)) (node (lf 5838659591) (lf 132505178595529) (lf 3359055) (lf 5838659591)) (node (lf 1482921) (lf 123709622493337) (lf 1884262) (lf 1482921)) (node (lf 97318524493969) (lf 1080992019110232232) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 42333143965709) (lf 14564270279) (lf 2023647) (lf 42333143965709)) (node (lf 7969822190145161576584) (lf 8855446076609772716176) (lf 3211625) (lf 7969822190145161576584)) (node (lf 12416524455) (lf 6510321749) (lf 131956428636256) (lf 12416524455)) (node (lf 7852204085) (lf 1941709) (lf 7852204085) (lf 7852204085))) (node (node (lf 927820697673220230) (lf 7315529805) (lf 3211543) (lf 927820697673220230)) (node (lf 157232310468630) (lf 9003002018649834406036) (lf 3187075) (lf 157232310468630)) (node (lf 1400971) (lf 1585320401323098144) (lf 1400971) (lf 1400971)) (node (lf 106115288604825) (lf 132506722107568) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 10134610055) (lf 1441187618913452064) (lf 16443416757) (lf 10134610055)) (node (lf 12013723795) (lf 999912930287337614) (lf 3309881) (lf 12013723795)) (node (lf 123708011454621) (lf 53332287348761) (lf 1277980) (lf 123708011454621)) (node (lf 96218677297294) (lf 1108013067185963174) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 900812294652502150) (lf 47834057990151) (lf 1121531563521933528) (lf 900812294652502150)) (node (lf 83573018345606) (lf 132505178595473) (lf 3424599) (lf 83573018345606)) (node (lf 56628003266567) (lf 136904298930329) (lf 117660629778496) (lf 56628003266567)) (node (lf 106114751733905) (lf 15906463915) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1171471) (lf 15638077641) (lf 3195139) (lf 1171471)) (node (lf 221203) (lf 14430150867) (lf 3457393) (lf 221203)) (node (lf 15637815465) (lf 123709890928797) (lf 15637815465) (lf 15637815465)) (node (lf 16443154611) (lf 132507057627309) (lf 16443154611) (lf 16443154611))) (node (node (lf 82208726765350394861289480) (lf 13758980237) (lf 3473695) (lf 82208726765350394861289480)) (node (lf 2214830105) (lf 1540279456911376406) (lf 85771570872336) (lf 2214830105)) (node (lf 7315365933) (lf 123710025212113) (lf 7315365933) (lf 7315365933)) (node (lf 864792845361676440) (lf 16443400371) (lf 864792845361676440) (lf 864792845361676440)))) (node (node (node (lf 13355901063) (lf 12953518256) (lf 2023655) (lf 13355901063)) (node (lf 14161436819) (lf 62127843434513) (lf 3375425) (lf 14161436819)) (node (lf 123708011454609) (lf 136903762043093) (lf 131951865233436) (lf 123708011454609)) (node (lf 62125695688721) (lf 66528037642343) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 9597722763) (lf 118210990497927) (lf 1121530463204868280) (lf 9597722763)) (node (lf 1253401) (lf 132506252353737) (lf 3440993) (lf 1253401)) (node (lf 127005338427527) (lf 9150593986187708924056) (lf 136352327729216) (lf 127005338427527)) (node (lf 7084346957107568115856) (lf 15839346858) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 3154239499) (lf 15638012041) (lf 3350935) (lf 3154239499)) (node (lf 85772310036618) (lf 7852433429) (lf 3309941) (lf 85772310036618)) (node (lf 1400875) (lf 14832803997) (lf 1400875) (lf 1400875)) (node (lf 1515577) (lf 1657386792527921200) (lf 1515577) (lf 1515577))) (node (node (lf 114910844559501) (lf 15906611405) (lf 3195173) (lf 114910844559501)) (node (lf 2214797329) (lf 122610110881943) (lf 113259361976336) (lf 2214797329)) (node (lf 11879686285) (lf 1013431976714764496) (lf 11879686285) (lf 11879686285)) (node (lf 1116998273120665752) (lf 135256306499762) (lf 1116998273120665752) (lf 1116998273120665752)))) (node (node (node (lf 9740205152083657170950) (lf 178126521466952) (lf 66527500640313) (lf 9740205152083657170950)) (node (lf 954862087519248530) (lf 123709085573325) (lf 3522881) (lf 954862087519248530)) (node (lf 1008911880453030032) (lf 136903762043081) (lf 1572928) (lf 1008911880453030032)) (node (lf 106114751783085) (lf 136905372803273) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 13624270987) (lf 1035941177416278150) (lf 1999068) (lf 13624270987)) (node (lf 6789122479188201341064) (lf 8855446076609906966728) (lf 3539297) (lf 6789122479188201341064)) (node (lf 3825541159) (lf 680011) (lf 136353267253326) (lf 3825541159)) (node (lf 12148170899) (lf 200118431744044) (lf 12148170899) (lf 12148170899))) (node (node (lf 113809185431687) (lf 5302214667) (lf 3383707) (lf 113809185431687)) (node (lf 990879889489084564) (lf 14832836821) (lf 3424633) (lf 990879889489084564)) (node (lf 11611234443) (lf 15101321423) (lf 11611234443) (lf 11611234443)) (node (lf 11511308765289616048152) (lf 132507057856689) (lf 11511308765289616048152) (lf 11511308765289616048152))) (node (node (lf 7674638256168252850316) (lf 1504246261309030414) (lf 3326245) (lf 7674638256168252850316)) (node (lf 6509830161) (lf 122609976533143) (lf 1245208) (lf 6509830161)) (node (lf 1433647) (lf 1013430876934635680) (lf 1433647) (lf 1433647)) (node (lf 1392794) (lf 204517015191604) (lf 1392794) (lf 1392794))))))
set_option maxRecDepth 65536 in
private def p2568333 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146e0cb819d0a35 0x146c278819509e9 0x146e126822689e3 0x11aa2a7c0510305) (w 0x154e24b855189d6 0x15562a283970a91 0xe5c284c3130a11 0x156627584968aaf)) (q (w 0x15342a383130a15 0x1576151828a8ab7 0x151224fc45d093d 0x1272284c54b0a12) (w 0x1516238821308b6 0x137a2a5c3970a55 0x158624c855f89c2 0x133626f84e10999))) (q (q (w 0x89a2b1c3850719 0x13ac24245658642 0x137c27084b68acf 0x109426fc36b096f) (w 0x15ae080836a8ad3 0x12122b6c5510969 0x9a428d45598ab2 0x13ac265456f851a)) (q (w 0xa8c15482268ae3 0x11ce22e84728553 0xefc23c84db0991 0x5940c743bf8246) (w 0x13260ab81fe88f3 0x3a426dc1830196 0x117c23584850ae7 0x11ae2b384ca88bf)))) (q (q (q (w 0x145a242c1950425 0x134423745758696 0x2b41834577890e 0x15be2b7828e8af3) (w 0x15ee08080fd09f1 0x84c1b5841f07b5 0x107e24b84b50996 0xc1a2bec1c30011)) (q (w 0x130a2bfc245049a 0x15dc07444c38ae2 0x16060ba843c8ae3 0x1146228847b0245) (w 0x10d223dc3c107c1 0x154c07545838646 0x78409545858422 0x162620d84488b0f))) (q (q (w 0x12742c5c4bd0975 0x12a626884a88b1b 0xda22c7c2b706f9 0x35400445918ada) (w 0xa94113459381a6 0xdf42cac351069a 0xd34113459786f2 0x5e410d459986a2)) (q (w 0x79c2c3459b8882 0x159618c85648b3b 0x89a243c459090d 0xcb4193829f853e) (w 0x2d22cfc37906f6 0x138425745a1811a 0xbbc270c46d095f 0x12b627584ac8b47))))) (q (q (q (q (w 0x14aa22ec45d0915 0x122e2928523061a 0x11c22d2c4ad0969 0x13a423b445b88b6) (w 0x4aa238c123091a 0x67c095448d834a 0x169e251821e833f 0x115e091845708fd)) (q (w 0x10ca23fc03b031d 0x6940cf45a98802 0x85c0b881fa833f 0x11de23b81228b57) (w 0x16b60fe804103f5 0x8422d7c5670969 0x5941db45b18b1a 0x11c623881de8b67))) (q (q (w 0x129a2dac35f0891 0xadc2cc44a789d6 0x100421744eb8a52 0x12a423745b78822) (w 0x4aa2ddc27f0b73 0x168c07545bd829e 0x17062a280ea8b7f 0x11fe0b1847f03fd)) (q (w 0x22417280dd013d 0x7360e6809e8b87 0x3aa2e2c0cd0a29 0xb4418145778aee) (w 0x93c1d442d18632 0xf9a2e3c3e507c6 0x133a2e4c24d04a6 0x49c0f945cb88b2)))) (q (q (q (w 0x4a40fa41f383ee 0x64c10941f7824a 0x173e23583d68b9b 0x1746092812903e1) (w 0x7f22e9c2910519 0x5c409545d58396 0x1766273844a8baf 0x176e091800108ea)) (q (w 0x17760c185590421 0x112e226844b0001 0x85a226c0170519 0xa9c11345df8362) (w 0x10402183ba8bc3 0xf401f83ba8bc7 0x179e1cb84268bcb 0x126a2f4c3c10769))) (q (q (w 0xb8c1ad445988b2 0x17b60b2818a8bd7 0x10fa22cc459099d 0xf0421d44cf87fa) (w 0x173e2e781828bdf 0x11022f8c1450315 0x11ac0c145f3877a 0x17d6155837688d7)) (q (w 0x65428e819309f5 0x8c4113451d82fe 0x17e616f82268bef 0x15fe138857f0606) (w 0xf841f2814f0751 0x17ee17082268753 0xc5618a831b044d 0x89a184c2390611)))))) (q (q (q (q (q (w 0xc44212432b8656 0x6f409281ba8bfb 0x6f60e581ee8377 0x10bc2198153074d) (w 0x18060a784348bff 0xf6214fc2a5053d 0x6e410d42a588d6 0x128a235c1270252)) (q (w 0x128e10f80010bb2 0x86c10c814b03e9 0xade15b82268bb3 0xde2301c2b9044d) (w 0x10ea302c37b049a 0xa4113460785c2 0x16c62d883668053 0x134a304c29d06d5))) (q (q (w 0x15942bc44bd897a 0x15e617183f289a7 0x182e01d80110011 0x10ba2d4c4110b51) (w 0x10ca306c3a5063e 0x13ca307c42f02a6 0x184e28c861180a2 0x185607384e105d9)) (q (w 0x185e073856d06cd 0x128a30cc0a301cd 0xb0212ec25d04be 0x88c1bb8379021a) (w 0xe6c1f3425f844a 0x128e08382188583 0x89a30dc4130861 0xcaa30ec32d064e)))) (q (q (q (w 0xac415b432b864a 0x187e0e781fa856f 0x109a310c56d06d5 0x137e1cb831309be) (w 0xeca2f8c5f1031d 0x12ea311c261078e 0x52409c44bb897a 0x3aa09cc38d0726)) (q (w 0x39a25ec2ed09c2 0xf7421744e18b46 0x18960b3857c8b47 0xc0a266c4cd07a9) (w 0xa1a00bc301002e 0x862009c28b0026 0x8fc1804627822a 0x4c1204017802e))) (q (q (w 0xa4c1ec4013850e 0xd841208288850f 0x71e0e383fe8513 0x10ba1c3c397070d) (w 0x100421d46298736 0x18b60a783a68c57 0x87a009c2610025 0xcec13e421f894a)) (q (w 0xb34165825c894b 0x26e04d82e684bb 0xed41d9804504c9 0x101c1a6843a808b) (w 0xb360d5812a8597 0x6cc173c1ad0255 0xdec16f837c8c5f 0x18ce2cc843a8c63))))) (q (q (q (q (w 0xf822fac35f0be9 0x16ec07446358736 0x22c0e645bb80a6 0x104e2098628839b) (w 0xc22055c0ab05a1 0x105430642d186c2 0x165e1af85968613 0x212fc34f04bd)) (q (w 0x1154000445388a6 0x6227800088ab 0x48a227c4750245 0x1344231412388fa) (w 0x1196250846488c7 0x223ac4e70905 0x13a423b400189d2 0x1186259846088ef))) (q (q (w 0x87a229c4b308a5 0x125422a421f8966 0x6ac0d8812a88ab 0x120e1e583a888fb) (w 0xfea24ac2db0af1 0x4aa250c3f505ba 0x16e407444b3879a 0x139e201841289a3)) (q (w 0x130204bc09705a9 0x4341bd445588aa 0x109a260c3530566 0xe54274c2130ac2) (w 0x15861f283e10322 0xa5c268c4d104f9 0xc94273457980a6 0x78c0f4812a89cf)))) (q (q (q (w 0x38403b821a8b73 0x1836050830681c3 0xc4405180f70979 0x18a61e08044897b) (w 0x137431bc4cf0849 0x131c1cc4639895a 0x9ac1d9439988ee 0x131e204812a88ef)) (q (w 0x18ee1ab8359044d 0x26e20382cf0135 0x86a303c2df0c0d 0x9141f0463d836a) (w 0x93c1f1463f8492 0xe141d9464187ca 0x71e0e384268c87 0x106420382cf07e5))) (q (q (w 0x71e0e384208c8b 0xe3a323c40907e9 0x112324c3930492 0x190e1c2864304d6) (w 0x11ea325c59101cd 0x7fa326c24d04a6 0x19460b3864f81aa 0x1122329c2b706f5)) (q (w 0x105c2b14655882e 0x195e0b081fe8ac7 0x31c0648087013d 0x19661cf8226810f) (w 0xc5e18f8317044d 0xc7e1988329044d 0x146e16f82710a35 0x110232dc3c307c1))))))) (q (q (q (q (q (q (w 0xf1c113465d8792 0x1986206843e8cbf 0xe841f1814b0869 0x103409546638782) (w 0x6de0b881b68ccb 0x196a333c2b708f5 0xef421e465b856e 0x10140e083f68cd3)) (q (w 0x19b6200843c8cd7 0xfd2337c3cd0879 0x89a04bc3f3012e 0x174004467184c2) (w 0xf2421e405f80be 0x12de25b83668ce7 0x115a33ac22306b5 0x3a20ccc1990336))) (q (q (w 0xd04073419b8196 0x98c145445785da 0x1576130855c8cef 0x4a150c2a10bc1) (w 0x181c11340138442 0xf9a2f0c3c10c9a 0x87c26b46798296 0x135e25d836a843f)) (q (w 0xf6a2e9c2290ba5 0xa74304867b8976 0x19fe1cb83da8cfb 0x10ea340c57d03f9) (w 0x102421e443b878e 0x1a161e685b88d07 0x1a1e0d781a90255 0x14aa1dcc3ed0771)))) (q (q (q (w 0x594101468983ba 0x1a2e1c283ba8407 0x8e418382d90add 0x17b428c42d185a2) (w 0x15662ac81828adf 0x14622f6c5f7060d 0x34422945f782ca 0xd3c113468d819e)) (q (w 0xb641f9468f86a6 0x5940ff469185c2 0xb6616c82d48d27 0x1a562f8813b031d) (w 0x11222b5c5a50ad5 0x28c2df45a586c2 0x1a5e099838e8b7f 0x99234cc1c103f5))) (q (q (w 0x1a6e1dd83b504da 0x8720e3c21f038d 0x86210fc1af03ce 0x6a410d469d83c2) (w 0x1a860e181fc8d3f 0x13a2351c0ef0a1d 0x622274c195072e 0x24c0fd46a58266)) (q (w 0x33407446a783fe 0x1aae22e81828d53 0xd6a2edc16b0bb5 0x10fc21e86ad84ee) (w 0x1ac60d582168d5f 0x9261298249060d 0xc1e1be834f053d 0xf821e8c3d10881))))) (q (q (q (q (w 0xf2409546b3873e 0x1ade1e3843c8d6b 0x100435b8317012d 0x4aa348c4110d22) (w 0x183c0e586b78ce6 0x10041fa86910866 0x9b41dd46918822 0x6542e7426d876a)) (q (w 0x16c02884f68b9f 0x1aee14b83da8d73 0x14a22bdc57b0a3d 0x65429646bd832a) (w 0x1afe1ea83d70526 0xef4360c3450881 0xec35380088d87 0x7fc0c581890022))) (q (q (w 0x622363c15b0d8b 0x4aa305c18b0c16 0x56c09546c98d8e 0x12de25b84248d97) (w 0x1b360a381cb03e1 0x14ba367c3850725 0xe3a297c533045a 0xb6c16a46d1870a)) (q (w 0x1b561e483b48da7 0x14f236bc1cb03f5 0xf9a36cc295053a 0xf041f146db856e) (w 0x1b7e20c84488dbb 0xd4c1bd827501c9 0x1b860a585d684eb 0x1482371c4110891)))) (q (q (q (w 0x59436b46e5845a 0x1ba60b2869a8dcf 0x872375c1650775 0xd74224421d83d2) (w 0x1b9e37382188ddb 0xfd41fc84190da5 0xace159860287eb 0x9cc12783dd057d)) (q (w 0x1bbe0ba812a8c07 0x18ec138859906b5 0x5e436346f185c6 0xb0c11082c48d8f) (w 0x187c02081fc8587 0xa4c1b44041839e 0x1bce1cb83d6858b 0x17cc1ec46f5832a))) (q (q (w 0xdac25c85cb0def 0x1bee1e084408df3 0x1bc621e86f10881 0x85a37ec40d0879) (w 0xadc1bb46ff83d2 0x1c0e1e0843c8e03 0x1a42382c2bb044d 0x18ec2224707870a)) (q (w 0x14ac18884fe888b 0xc3418885068e13 0x143418785488e17 0xc4c28245498e16) (w 0x14162a485430a82 0xf60c6803d0311 0x15060a385d50255 0x14822a1c1650c3d)))))) (q (q (q (q (q (w 0x1c2e29485498526 0x16c30982a30a41 0xc541be470d8a32 0x1c4602d85208e1f) (w 0xcce11082250665 0x87a34ec1070d39 0xa9c359421f8222 0x26e18c809a8d67)) (q (w 0x1a6034800300d5 0x1ae05880050165 0x38204dc3570135 0xd8416840b18216) (w 0x3860fb82168167 0x25a0fbc3c10a51 0xa5c29c42d1892a 0x184004449589f2))) (q (q (w 0x1c5604680d68e27 0x23c38bc08d03f9 0x1c6606d811a811f 0x1c6e15782ab0235) (w 0x110213cc2790099 0x5d40fd471d879a 0x114622884908e3f 0xe9a0cfc19f0d89)) (q (w 0x10c06b43a7849e 0x148a248c1ff0d4e 0xe5c21147218e12 0x1c8e1af85208847) (w 0x16920cfc1c1033d 0x7bc21947258832 0x1ca60ad86a68e4f 0x6ac2ef86650e05)))) (q (q (q (w 0x100421845df842e 0x1a142ef472b8822 0x16e62dc85de8d0b 0x177c1f1842b0cdd) (w 0xf8e34285b90356 0x39406f80390095 0x13fc05185228097 0x3dc07d84f88857)) (q (w 0x16be2d781828b73 0x177e116805b0501 0x6140c080330bb5 0x6060e086468067) (w 0x842342c1610da9 0x1442e046d5832a 0x13c429a472d8326 0xd4c30e44f18a3a))) (q (q (w 0xb8617083348e5f 0x16d2398c22d04fd 0x15442344733882e 0x1cd602880e888d3) (w 0x186a0ccc19909b1 0x9841db44d98736 0xde41a782b28c37 0xd3e260861d06fa)) (q (w 0xb5239bc19d0d75 0x4ea39cc3fb0942 0x139c15b473b828a 0x154425a82c48e7b) (w 0xf6436183688e7f 0x126c24e85cb0b16 0x194c19283788b17 0xdec19382b28ca7))))) (q (q (q (q (w 0x100421f432786f2 0x189e0f086268e83 0xdec1be83530655 0x1d0e20582a086a7) (w 0x114e02c805708a5 0xf923a2c407087d 0x2541fa47478782 0x16641bc43f587f2)) (q (w 0x5c40bc83b687f3 0xf9c1e786588e93 0xad438243cf87ca 0x1fe024807e8cb3) (w 0x1bc2382c1d30879 0x94c316474b8c82 0x18ea316c5a90e56 0x16a4395874104a6))) (q (q (w 0x1cae1d1822684a7 0xc9a3a6c32b06f1 0x58c32743278226 0x1d3e0b980e28c9f) (w 0x6323a8c17503fd 0x154c074475380c6 0x182e30585188aa7 0x8223a7c74f03fd)) (q (w 0xce430a445188a2 0x89c1d284348673 0x1856031818e874b 0x1aa23aac61301d1) (w 0x143c30983670ada 0xe6c294456d8916 0xa4c27d439b8a4e 0x7fa27bc6d909ee)))) (q (q (q (w 0x33430b44fb82e2 0x1b6602c868c8c2f 0xf9a3abc0db03f9 0x1d6615783a10366) (w 0x1d6e0ad81a10315 0x3aa344c68909fd 0x36c3a0475d80b6 0x10340f284328ebf)) (q (w 0x14a23b1c4470ec3 0x12fc24f8765890a 0x5e403e829106d2 0x75c05e812b0cde) (w 0x17401c860f068a 0x10043a085a90cda 0x24c3af811d01ae 0x2f63b180ed088e))) (q (q (w 0x1d9e09581ed0b51 0x7fc3b4c76302c2 0xa8c38382888ed7 0xcc4001805d063e) (w 0x2f406b811d0922 0x2f60fc80930ebe 0x1dac198863b0e81 0xa8e3b187668513)) (q (w 0xca43a086ad0cd9 0xcc60ff87690653 0xcc230dc3c70c35 0x147c28c80bd0512) (w 0x111c1d240bd8a4a 0x4ac1e3831f03da 0x110421f81750816 0xa263ab81fb0cc2)))))))) (q (q (q (q (q (q (q (w 0x9601281ed0189 0x22401281610255 0x7ec2d680d7011a 0x4aa012c76303fa) (w 0xeca046c4010c1e 0xca401243318ce2 0x9605e8289023a 0x5841e48491076d)) (q (w 0x2a40008466817b 0x149c11985628003 0x1be41ca83970c76 0x16f2054c29d0cfa) (w 0x1904144c3e102c2 0xfb431d82a10bd2 0xf0421e8441080e 0x64c0e080a90a52))) (q (q (w 0x3b4279848b0a56 0x41428f851906c2 0x81c09140a9804a 0xe9610881db03b2) (w 0x1d1a233c195090a 0x119c29482af0c5e 0x39c05284530382 0x12fc24f84730d52)) (q (w 0x143c1a580cd06ce 0x147c1b0848b0a56 0x146407680a9023a 0xeb439c40a9804a) (w 0x11040fe81fb01a6 0x34e1b084470eae 0x119a2dec2af0ac1 0x39c29480a508a6)))) (q (q (q (w 0x127c23983c10d52 0xd2c0668367097e 0xe92317c30d0a1e 0xabc3a385bd0322) (w 0x29422984670a52 0x127c23986a901ce 0xd2c0668367097e 0x14ac186862f0a1e)) (q (w 0x47428f83a58a32 0x2a401280ed01a6 0x2a61a58616804b 0xd8429180250a49) (w 0x941748362804b 0x119e2d7836881a7 0x11040ff834502ae 0x102c3a583ce8b5f))) (q (q (w 0x1d440ff866f02e2 0x185e0128362879f 0xb12143c195050d 0xb1225dc2870976) (w 0x192a317c2930cf6 0x19f603e867b8522 0x146427b84f108cd 0x1ab6065874e88cf)) (q (w 0x145a39cc03b01ad 0x1634242474f819a 0x8fc1824751858a 0x7fc239819a847f) (w 0x119c1b48157097e 0xf04336446789ee 0x5ac09f84508ebf 0x8440c18185038a))))) (q (q (q (q (w 0x12fc24f845d0b9a 0x13cc14a819306d2 0x1da60b584508ecf 0x1dae28c86b90ecd) (w 0x32c1e786630255 0xda425f847301d2 0x1dac27a8467052a 0xf3e28c86b9088e)) (q (w 0xf3c233c3450e81 0x1d8c08e80d90a42 0x9407686170646 0x147c06c8766879f) (w 0x146429086b90a32 0x135414381f68c2f 0x7643b441f7877a 0x8440c181db0cc7))) (q (q (w 0x1d9e24f845d0b9a 0x13cc295819303ee 0x12920fbc3450882 0x7dc28f44a58956) (w 0x1ae406c85210c2e 0xf3c28c80ed023a 0x117c24b411d804a 0x47608e852483ef)) (q (w 0xd6a1e7c3230545 0xf3a22fc3e5056a 0xf3e0828523017a 0x107a0fbc1f70425) (w 0x143c29586a90aa2 0x185e02d8293032a 0xf3438e82e308bd 0xad42f5445f8cde)))) (q (q (q (w 0xf043a38441087a 0x117e0d6845e856b 0x19be21e81b3098d 0x14a422f83c1056a) (w 0x149428f85190c2e 0x47408283cf0a42 0x96069802501da 0x11c2069c1930ecd)) (q (w 0x6141028207027e 0x122424e82110426 0xad61b08520823b 0x11c21e7c74b0e8d) (w 0x84409f816b038a 0x125c0c281830b9a 0x4042378551090e 0x5ae0288193083a))) (q (q (w 0x7140ef81210411 0x1772090c10103ee 0x107406c81210992 0x124c24780cb0326) (w 0x3ac07480a70d1a 0x14408080b702d6 0x48628c84f30a46 0x14a41b383c10d81)) (q (w 0x34c25f86090916 0x364080848b0a56 0x146409084f300a2 0x143c2a886a881a7) (w 0x116c3544121892e 0x144080850f023a 0x34c28c80b70326 0x15b208ec4f3083a)))))) (q (q (q (q (q (w 0x4740b5c50f0696 0x1d1a069c0d30202 0x7b435a411d85ce 0xc2c3b182530cda) (w 0x94c0eb848483bf 0x77c1b384bf093e 0x1fa0efc4670202 0x1d7c294407f835a)) (q (w 0xcf419c41df83be 0x7de383852683db 0x16a20efc1df0a31 0xc2c15142e78652) (w 0x12140eb82e68547 0xca61b384bf093e 0x1d641e086fd0239 0xa8c1948529055e))) (q (q (w 0x1464287834b017a 0x47606981df0202 0x12d423984ad08ad 0x7b41b341df897e) (w 0x1bd409841df83be 0x764104803302de 0x65424285b103b6 0x172c25f845d093e)) (q (w 0x1d1a019c3670972 0xabc03f83c10cde 0x1be414d85a680ff 0xcc1a28349068e) (w 0x124c03f8529032a 0x294229844b0902 0x13c02c805703be 0x4c606c81010a32)))) (q (q (q (w 0x17c019807f0a51 0x1a3435084810926 0x12fc23980e90196 0xce06c810106ce) (w 0x121410886630305 0x121c24b813d032a 0x11bc2a8812b0a52 0x197407484090782)) (q (w 0xd1419e843f0882 0x77c05280a70066 0x94245852b0262 0x47406981010a32) (w 0xe92012c52301b2 0x47401285230202 0x7fa012c52101a6 0x1406b403382be))) (q (q (w 0x19442be405f8006 0x9ec1b1407f83fa 0x3c05a4025804a 0x4761ac83d081a7) (w 0x15ca098c3c90cd9 0x4f6080845d08e6 0x57e25f84a506d1 0x10f40d981ad098d)) (q (w 0x13cc29483c10e8e 0x57c14882950526 0x146402d8101027a 0x57e1e083ce827b) (w 0x4f40c881950a52 0x9628c8025056a 0x149209ec19102bd 0x9941db4025804a))))) (q (q (q (q (w 0xd8408e81610792 0x57e1d681fa823b 0x10f421f83ad05a1 0xfb421e41ed888e) (w 0xf1c198420983f6 0xeac10442a3844e 0x101421842b58762 0xca6312826c85a3)) (q (w 0x1442012c0250a3d 0x66c0ff433181ea 0x86c0f382cc8337 0xb3634e81070946) (w 0xce621e840908f9 0xd261a585910d51 0xe9607a80ff09dd 0x6e21d5c59d0945))) (q (q (w 0x15d21d8c1270252 0x12d41b483450dee 0xf3e23785510b96 0x86a20ec1110c79) (w 0xd0c13e4107820e 0xd0e23984a701d2 0xf14248868b0b8d 0x79c0f0812b02c2)) (q (w 0x786083821703d6 0xc2c35584bf06cd 0x88438b802d018a 0x7f402f835b01ae) (w 0x7540e780ed02ae 0x149430f8041081e 0x10f410c812b068a 0x1ae40c883c10882)))) (q (q (q (w 0x10740f081b10356 0xb601285190946 0xb2020c5710305 0x940f081ab0b3a) (w 0x5842488748805b 0x86410b81110372 0x75601680250946 0x5843a482b50d35)) (q (w 0x75432881070b3a 0x2f42c341e1804a 0x75601281d503c2 0x16bc0ab83bd0549) (w 0x3a4065874f03fe 0x78635c84f7079e 0x172c1c885550d75 0x1aa42dd846f0452))) (q (q (w 0x145427c85c5092a 0x160c0f085390a8e 0x1ae4251844706c6 0x85c0c8821901da) (w 0x87c10b814f028a 0x146401681d503ce 0x9842f5402d804a 0x5e43a48441087a)) (q (w 0x86410b81110372 0xe941a2856c83ab 0xd841f1841d0df6 0x149401282cd005a) (w 0x1d2415a868483c3 0x41e25181070b3a 0x41c05e859d03a9 0x2f6012802d03c2))))))) (q (q (q (q (q (q (w 0x41e1b083a502d5 0x128c08384a305cd 0x9405e821f03ce 0x35a012c525005a) (w 0x1402016c1fd0b5a 0x77a05ec10101f6 0x13f2051c0a3061e 0x14fa083c0fb01ea)) (q (w 0x13b20b5c5030626 0x16fa0eac0ff01f6 0x59c1dd41df845a 0x6e60bc81b883c3) (w 0x13c210fc17b04f1 0x354019426182fe 0x4141a74033823a 0x41607e872c81ab))) (q (q (w 0x4761c2841707e5 0x2a213cc4110cd5 0x3d41a440a981ea 0x9f614a827c854b) (w 0xcd214ac22904b1 0x1aa215ac37d0c62 0x18741be42cd81e2 0xc3e14b873085cf)) (q (w 0x13a2189c2290c19 0x135c1ed434983ba 0x17602e8676869f 0xcc21d2c2cf07ed) (w 0x120c11343318202 0x91c12580c4878b 0xe8c0148258818b 0x12e08f804a8053)))) (q (q (q (w 0x1b2a08fc28304c9 0x91e0c6818f0296 0x92e11083c70c65 0xfea141c4070749) (w 0x9cc22043a385a6 0xe9624883ba84e7 0xeee13582770765 0x14a20bbc1770099)) (q (w 0xf3e29084f30e6e 0xc02207c1630d29 0x74404f441d848a 0x13ca218c0c1018e) (w 0x115e290844b80a6 0x117e07e80f309dd 0x7560ea85b90a0d 0x14c4233c0f90a0d))) (q (q (w 0x12060a9812a88e3 0x3be28880ef0a01 0x1bb2241c0f909f9 0x101420944898832) (w 0x123e08085248827 0xe2e217838b07e5 0x7a60f486010439 0xdf210ec0f30905)) (q (w 0x14921bec2b90226 0xf0432043318662 0x9dc322835a8907 0x19d2249c643070a) (w 0xe2c18244958442 0x116435f438b8832 0x2f42924459890a 0xf0437883a8894b))))) (q (q (q (q (w 0xf0419c8482898f 0x1a2410943398c76 0x3be10e80ee8993 0x143a10ec35d0b11) (w 0x143a26bc51f01e6 0x193c34044f18d52 0x6ac07045078b26 0x14563a885288357)) (q (w 0x4de11e81370725 0x60a2aac1910d89 0x1af40c1456d8d72 0x9e430787268ae3) (w 0x15f22b9c2db05c6 0x874249403d807a 0x124e24a84c6843b 0x15ba2aac5550425))) (q (q (w 0x18bc027805b0322 0x14a41498397054a 0x14ac28785250a4e 0x8741a285210926) (w 0xcc624483310912 0x1322233c10108cd 0x96402783210aa6 0x534161857b031e)) (q (w 0x4ac0d38145029e 0xf040c880cb0382 0x1b140ff81fb046e 0x69e0b285070b66) (w 0x125c0d985670ad9 0x10240ab84c90256 0x120c21e83b70322 0x145429241b38782)))) (q (q (q (w 0x119c34485210366 0x9940d38519004a 0xd641a286510066 0xcc436f863b06aa) (w 0x11ac2ec41a78a3e 0x5940cf81fa8367 0xb4c047823e833f 0x7f4016833700be)) (q (w 0x1f211fc4190506 0xedc01d8277057e 0x7fc24880d70072 0xeb421e403b892a) (w 0xeec1ad407d87da 0x54401d42838c8a 0x46c35b8687042e 0x70c2ec83ed00fa))) (q (q (w 0xa0c24a823f0382 0x131c0cf802506ba 0xd740d38495043a 0x704246403b8dbe) (w 0x8760b281fb0d8a 0x17640c083ad0e09 0x8fe0fd87570432 0xbec12c81490035)) (q (w 0x11421c83f305e6 0x7fc161806900fa 0x8dc01180db0216 0x7042be812b0bb2) (w 0xd641ae8419047e 0x87432883390c76 0x69c36f803b0066 0xec019821d004a)))))) (q (q (q (q (q (w 0x8e0d386df06ba 0x15ca019c14b0c59 0x100420c86af05be 0x5e4362403b86ba) (w 0x183c095815b0cda 0xec1918763004a 0x100420c86df06ba 0x2bc124403b8046)) (q (w 0x1f61ae859900be 0xb6c1c5805f015d 0x1f424a86af0bfe 0x7ac37781ff0d4e) (w 0x16a4217860f03c6 0xf8c21e8277062e 0x8c20084190076 0xeb436b812a8077))) (q (q (w 0x94c18486910792 0xec336863b0802 0x91c28c40238046 0x46008813a8077) (w 0xfda03ec4130255 0x100c16d8433037a 0x55c02041a78822 0x8fe2bb8182837b)) (q (w 0x9fa123c05301d5 0x162c10942498626 0x1d74149862084a7 0x2c09f85da84ef) (w 0x6140c18085006a 0x11cc22e80eb01d2 0x5e4160400b838a 0x2c10840358c6a)))) (q (q (q (w 0x392005c49f0426 0x170c060407780ee 0x133c2fe408586f2 0x7760ee846d0abe) (w 0xa0e236855f0c6d 0xb06089861d06fd 0x153a08fc269023d 0x185438942df832e)) (q (w 0x1fe2c9807e8613 0xee027805b0075 0xac432d839d0789 0x199a158c221044a) (w 0x9ac13243138e56 0x89c31a801284d7 0x1bc218bc6b30542 0x19e2190c43707ba))) (q (q (w 0x1d414643318742 0x147a03ac3e50c7e 0x4341bc43398d12 0x11e428c435986aa) (w 0xeee2c783f88717 0x10bc1e683310cc9 0x12ca198c3e1086a 0xf1633683310742)) (q (w 0x69c31d85990d5d 0xf1420687610e82 0x69e198839f0742 0x1d1c21483df0879) (w 0x1bc20d3c47b034e 0x111c150840b0b46 0xf343784331854e 0xe7e0d3812b054e))))) (q (q (q (q (w 0xe8421b814b0db9 0x69c1cf82a10816 0x192c06585d4873f 0x10542bf43a18522) (w 0x14921e2c0a10856 0xb6c0f283c50742 0x1034150843f0642 0xaac2bd82a7073e)) (q (w 0x7960d38331055e 0x7941a28743087d 0x9a402241a7834e 0x69c29040458766) (w 0x7960b28554834f 0x25a134c1170435 0x111c321834d0872 0x25e1c2835d06be))) (q (q (w 0x197432b804304d5 0x3e430c40438e92 0xdb421d832a8643 0x872198c4470866) (w 0x11c1df421d8cba 0xf640e28207027e 0x1214108818500e2 0x127c22e84650996)) (q (w 0x11e08184ab094e 0x128a038c2af07c9 0xe741f3410383ce 0x27e172809e827f) (w 0x920f1c1e305a1 0x16c2ac42d1822a 0xb52172c195090a 0xfec250839d812a)))) (q (q (q (w 0x6221cfc1c103fa 0xda2008c18b0022 0xcb41be4189853a 0x19b2193c3270b32) (w 0xa4c1b5432d82f2 0x62436183d886fb 0x187c21e4189853a 0x5060a08398853b)) (q (w 0xe721ccc3c10e09 0xf3c28f439d85b6 0x14ac2f385268743 0x86c37082188767) (w 0xf3e07f8524878b 0xf042d943dd89e6 0xce421585c087bf 0xfe61c2869a87c3))) (q (q (w 0xee61e483b90ce5 0xec2201c4170da1 0x10f21d8c21b0dce 0xfa61f483f102be) (w 0xc5a0d3c5e1034d 0x154c10843178786 0x97e12f82be8423 0xafe3a3814f08f5)) (q (w 0x654162800b097d 0x4241bd42c580b6 0x5942f8440b86aa 0x24e0498738881b) (w 0x2fc06182550bf1 0xfe01f811e817f 0x1da08fc29309bd 0x4343a6407780f2))))))))) (q (q (q (q (q (q (q (q (w 0xf4203cc68f0982 0x2a428b43d186a2 0x178c0ff40a98a8e 0xed60b283b48827) (w 0xd220ac7250045 0xa5c13f44298e7a 0x1c8c14f835284ff 0x1d6c279429f8a42)) (q (w 0x13c02d80530a32 0xdec3268598885f 0xd9a219c2ab0b2e 0x16c0054367861a) (w 0xffc0cc8140886f 0x2e40b681c905ae 0x146205cc20f0426 0x3c427a4141890a))) (q (q (w 0x4da0b6c45f0a22 0x111c1cf41378836 0x72636383b48333 0x1c3a107c35f0865) (w 0xf8c0d342d786ba 0x28e07d80a2834f 0x1162014c2230051 0xabc03a420b8416)) (q (w 0x97e111825e80eb 0x78a162c1010589 0xaec01441e38822 0x97e112825e8053) (w 0x84602881930421 0xfda15dc63905d9 0x10fc1fa839d07d2 0xc3425b439f83fa)))) (q (q (q (w 0xfd6292852b076b 0x14921ffc0690035 0xef41ec43b5876a 0x96c0ab85cb076e) (w 0x3a42bc804108de 0x103212dc197052e 0xf9220dc6e90bca 0x9b41e180450512)) (q (w 0x3b406f80ee808b 0x9b6209869a81bf 0x58c23f873b0d89 0x3b42ec80bc8513) (w 0x11040bc86c8817b 0x53c01e43c38256 0xf61e181330d2e 0x4e411a8329044d))) (q (q (w 0x191420a8419007a 0x1a5c0a786a4807b 0x61c0ab83f88267 0x143a0c3c46f090e) (w 0x61c35480e90d5a 0xd8407d8521085e 0x10641c9812d082a 0x5cc0ea819a846b)) (q (w 0x3b407440498092 0x12407180e50196 0x41c35484fc8093 0x140c02d81870092) (w 0x2740018415046a 0x4ac29281c30c8a 0x8f41c9812d026a 0x4dc01285190832))))) (q (q (q (q (w 0xf61b0835d007a 0x524095871f0881 0xfec17c838d0726 0xf620a8419007a) (w 0x14a2024c15d0021 0x70c1fd40e385ca 0x19a072c41905a6 0xe8a033c005000e)) (q (w 0x22e20c809d0116 0x18a204ec4850a3d 0x10543a04045808a 0x4b620a843e820f) (w 0xd841ae841b0049 0x526072802c826f 0x14dc280811f0a69 0x47e298852d0a66))) (q (q (w 0xce408f80e30a41 0x2f605e847081c7 0x576071841b0a31 0xf2c11380290095) (w 0x2f40ae4029824a 0x7ec0ab84410052 0x155c26684228053 0x12e29585690a12)) (q (w 0x12c2a6855b0ad1 0x5341ff404b89ee 0x149205ec1a5028a 0x1b741de804b8096) (w 0x2f410b81d702a6 0xa42ec80ed0216 0x52422085ad0012 0x10541ae81370116)))) (q (q (q (w 0x3941b0803d0c8a 0xff417c82fb020e 0x9b2014c12d07de 0x8dc32f40bd82ce) (w 0xd8432280bd0afa 0x4de20c83fb017b 0x3b438a810b0095 0x526152850e8097)) (q (w 0x14f429f84df0a05 0x14940a4803b0a76 0x96414882c30162 0xd7402583c7044e) (w 0xf41b08645082a 0x176407683bd03ae 0x2b4022810703e6 0xc141f983fd06c2))) (q (q (w 0x3940048419026e 0x11fc01280ae8077 0x4dc182803b0006 0x51c0a981510882) (w 0x1064072841506ba 0x15f41fd403b8052 0x9405682890832 0x12e014803d06ba)) (q (w 0x2b629c82e50a8d 0x47c056820b0a51 0x9b40ab81f901be 0xe5422083bd008a) (w 0x6340aa83390a32 0xd8420a835d042e 0xf4083841907f6 0x54322808b0076)))))) (q (q (q (q (q (w 0x12c057800d001e 0x2a201dc0e50052 0x1dc05682530ab6 0x37c12c811f0522) (w 0x6ec0ab81f9044e 0xd74022826d078e 0x19140458361007a 0x105422085190322)) (q (w 0x197a022c1070672 0x6c40d782c304b2 0x10541ae8441008a 0xbfc05083610c8a) (w 0x39402580af001a 0xa41fd803b029e 0x361b0841b0832 0x110201dc3610835))) (q (q (w 0xc141fd8415017a 0x360148419001a 0x146401280df01c5 0x12dc2a485748053) (w 0x42c292852b0ad2 0x75c0a3801b00d2 0xa42ec821701da 0x9b40ab862503f2)) (q (w 0xbdc18583610b92 0xf41f983fd05ea 0x106417983fb082a 0x9419b82550116) (w 0xd7408386450076 0x132408f4029801a 0x159c19c80df092e 0x13c0348183035e)))) (q (q (q (w 0x55c31281f90036 0x64428c802504da 0x95401485e1028a 0x9404583370442) (w 0xbdc17a83fb0076 0xd7420c800d05e6 0xd8401e8645082a 0x1974095400d820e)) (q (w 0x992006c415001a 0x5ec01c83b704de 0x11041f6815e8037 0x360068415087e) (w 0x140c29f816b0691 0x4b2014c53b0a7a 0x63a006c00d0812 0xac04340398612))) (q (q (w 0xbac37285268077 0x1bcc2618386807b 0xd4c15c8078808b 0xacc15e825e8097) (w 0xd6430285fa80d3 0xab4034407786aa 0x1a626082d7062a 0x79c30e803b0b31)) (q (w 0xd441a68355024e 0x22e39083b280f3 0x14d4299867f0a6d 0xee01d812a8153) (w 0x2b60e081ed03f5 0x9fc1ca801d0529 0x118c254873700e6 0x760ce82970b96))))) (q (q (q (q (w 0x3240e680990059 0x7440604073810e 0x174404340af818e 0xea058c129065a) (w 0xeda01dc12b0296 0x9ac026821f02e6 0xd441aa835f006e 0x7fc04981fa806f)) (q (w 0x1c0d0806c817b 0x2bc218812b000a 0x1b62eb80bc800b 0x1b40e585a103f9) (w 0x160a58005001e 0x20a036c0f30425 0xd741af8037000a 0xdc41b7834d06aa))) (q (q (w 0x2d4218400586da 0x2040bb8003000e 0xd541ae800500f6 0xdc41b78351069a) (w 0xc05a400586da 0x34c094807b009a 0x32406380870132 0xd341aa835d000a)) (q (w 0xdb41b8836f06a2 0xde0eb8072800b 0x1aa42a8849700da 0xdb41b8834d0896) (w 0x141aa816d0322 0x84a026c51f0e46 0x2840574037806e 0x154412380b10076)))) (q (q (q (w 0x5b41b68371069a 0x144c00284ef0b32 0xda01dc35506be 0x134288803b092e) (w 0x5b41b68371069a 0xde002819106aa 0x2bc0e685c303f9 0xe64240403b8182)) (q (w 0x14741f283e7079a 0x14640eb816d0426 0x146435c851f0242 0xd540b6836f06be) (w 0xec38a8540809b 0x62c0ad816300e6 0xdc039804d031a 0x141b68371069a))) (q (q (w 0x34c218403786aa 0xd7c002803700ce 0xdc41a6835506ba 0x1a4c28c400586da) (w 0x2fc2e18680806f 0x1ca435381b7009a 0xdc41a8812b011e 0xac0108009004e)) (q (w 0xfda013c0050b32 0x30c0fe81d3073a 0x9c04c81bf011e 0xdc41ae84470012) (w 0x142cc802106da 0xee05a80be804f 0xb601681cd0396 0x1c016809f0075))))))) (q (q (q (q (q (q (w 0xd341a883710042 0x142cc835506ba 0xec2db81f08077 0xd740138007005a) (w 0xdc41a8834d06aa 0x8412b802b06da 0x86a002c0050b32 0x189c1af812b0086)) (q (w 0x16002837100f2 0x4a410d832d0bb1 0x74c0e5839e800f 0xd741b882190043) (w 0x4ac0f485d8804f 0xdb40028007004e 0x5f2013c44706e2 0x195c0b080430036))) (q (q (w 0x4ac00dc35f0792 0xb6200860e8057 0x8b4297822b0171 0xc442fe84e1084e) (w 0x148c29584e3093a 0x142c0f281408077 0x11a401d40438a02 0x27428c403b81ce)) (q (w 0xec065874f0d26 0xee19c849d0086 0x39c3ae80cb006d 0x10ac04b803b08b6) (w 0xac01682bf0e46 0xdb41b7835d088e 0xd54002802701de 0x1420480ac800b)))) (q (q (q (w 0x1024381400586ba 0x5b415982c0804f 0xee0d8813e8057 0x10e1e082cb0625) (w 0x13628f80fd09e5 0x111c00286610119 0x14216843e80cf 0x1b4200833080db)) (q (w 0x16c278406780ce 0x1ce206851880db 0x9a2015c02b01dd 0x43c2ec4079835e) (w 0x102409580670206 0x96a03dc005087e 0x143c29480cd01e2 0x87428c86b909e6))) (q (q (w 0x1e4391807b0df6 0x10fc204812b06be 0x121c2b84079800a 0xac02d806d08de) (w 0x152c2e7402b8e46 0x1fa036c05b0a52 0x149c2b1838f0032 0x14a422385cf072a)) (q (w 0xeb4391805b00da 0x55c0b285190056 0x1e428f83c1078e 0x11041de843f080e) (w 0x9b2015c00500ce 0xd7c01581fb07da 0x1600d8005087e 0x19c200dc19507b1))))) (q (q (q (q (w 0x7041e2402b8462 0xc5a033c1fd03fe 0xc64181406d844a 0x1d1203cc00d059e) (w 0x3432a407b86ae 0x20620b86ce80ff 0x80a041c0630a31 0x11dc31440878afa)) (q (w 0xcc37f408f8782 0x2a019c6990256 0x113204bc19300a2 0x6541a74099801e) (w 0xc030840e813b 0x18600283268007 0x27e242858d06f9 0x5a056c00d0dbd))) (q (q (w 0x4340344017883a 0x7e00f806e80d3 0x17a40c88157047d 0x99c1df406f8e8e) (w 0x540078478815f 0xd7c08a859e801f 0xbbc2e9836a8163 0x11b42a884af096a)) (q (w 0x30608a82e68173 0xddc38082cf002d 0x5e20c835d0bea 0x30e0298249048d) (w 0xf0432686070669 0x132c25a8188818f 0x1cd402884da8193 0x34e0b2869880a3)))) (q (q (q (w 0x16040b8840101c1 0x1d040dc80e081bf 0xee2070c1250882 0x45c07080db0922) (w 0x37c0ff81fb000e 0x94404240e3833e 0x2d406085990c3a 0xf141aa86a700be)) (q (w 0x4a408a80670b36 0x6aa033c3d1000a 0x19e03380e307c6 0x10f41fe83dd07e9) (w 0x75c0f58179068a 0x86410d869f0b36 0x1d52042c0670a46 0x109427280c188e6))) (q (q (w 0xed2071c525061a 0x3960ba8441068a 0x19c0cf80e30a45 0x75c042811101da) (w 0x32c07281fe81c7 0x3b4033852301c6 0x12fa071c1d7010a 0x32c29283670182)) (q (w 0x10fc2c0834503fe 0x19c29180e307fa 0x21408880ed033e 0x1122042c1eb0a56) (w 0x85c0bc843d07d6 0x67c01280850b56 0x1c64070408580ce 0x67c10b86b10352)))))) (q (q (q (q (q (w 0x37c0ff800700ce 0xbc33e40c1810a 0x85424a805f0126 0x10ac336817b068a) (w 0x7d43a080db0236 0x7fc06581250252 0x1c07680c100ce 0x149404280df03f6)) (q (w 0xeb4019400780ce 0x1c33687070d22 0x11dc1ad402f87c6 0xf5c1fe86688067) (w 0x11bc2af85cb0842 0x3ac1cb819708da 0x14ac27985290a4e 0x146421587090c26))) (q (q (w 0x67c29181b301da 0xfa40374067805e 0x8b429084490e36 0x184c27f85270b7e) (w 0x1401785230e12 0x146408780ed00ce 0x1762037c42b033e 0x19c03782190732)) (q (w 0x842ec4067805e 0x19c08b80218432 0x7041cf4067805e 0x19c292406f8812) (w 0x148c05184fe80cf 0x148a033c067010b 0x1ccc29240938146 0x2162908067010a)))) (q (q (q (w 0x8642ec83990761 0x8bc115825c8183 0x386002865481bf 0x12a406f827d0a4a) (w 0x91c2df84bd08de 0x1c2403380ed0856 0x13fc017852b0a46 0x2140cf851900aa)) (q (w 0x15601784f30182 0x4aa010c02f0041 0x85c14883990076 0x14a425a81b506d6) (w 0x10ac3ae82770aa2 0x8407681170a4a 0x1c2428c808500aa 0xbc003819f0a46))) (q (q (w 0x1bc095402180ce 0x1c2ce82170362 0x6f41d2402f8042 0x194163828d0d72) (w 0x32c28c85e3078e 0xee22484170482 0x31414786b90379 0x243538089075e)) (q (w 0x146401d85e300ca 0x17c0c885a10196 0x45407682170756 0x167410c82d10222) (w 0xbc010819f000e 0x10f41718032805f 0x4541d5802f0882 0x84003859d0432))))) (q (q (q (q (w 0x864168844907d2 0x840cf80070b3a 0xb7c2b380c8805f 0x7fc0ab851909e6) (w 0xce0c885250a52 0xcc23e81cf0e05 0x454088802f03fa 0x167410b821901da)) (q (w 0x1e0cf80070042 0x1f2010c2cd0a1d 0x10443b0402f806a 0x3f407c84ec8067) (w 0xee0028378806b 0x75c21a83950741 0x196398852680ab 0xeaa033c06109e5))) (q (q (w 0x1f6279806f8d3e 0x11cc22e819700a1 0x13cc309802080a3 0x8615382af0c76) (w 0x149c1cb866907a9 0xaa420382db023a 0x84294805109e6 0x12fc25c84730b96)) (q (w 0xd140bf829106d2 0x143c03e84fe8043 0x3d407d80ff0a3e 0xd0a028c0ed0202) (w 0x12fc25a85210e22 0x14ac02883690042 0x1112010c3450522 0x1004287824f0c06)))) (q (q (q (w 0xd9401082a50b6e 0x146388851b0522 0x13cc023856300c9 0xacc287824f048a) (w 0xd341aa8599032a 0x147c028852509d6 0x1c440118523000e 0xe9a023c2910a42)) (q (w 0x10442db81a7005a 0x165429280210e0e 0x9c428d804704f6 0x14941aa86a28043) (w 0x1492023c4ff01f6 0x14607a80f100ce 0xd541e74065808e 0x147a033c0650a1e))) (q (q (w 0x13cc037c48f00de 0x194287835500ce 0x1ba023c0ed008e 0x143a032c06101da) (w 0x13fa028c06500a2 0x10fa032c0510d46 0x149400284c100ee 0x14427f806501f6)) (q (w 0x9d2028c04701da 0x864002861d0176 0x3fc27f85250076 0x11c076804d01ee) (w 0x143a023c05109e6 0x144279804701e2 0x1361ae8068808f 0x934170851b087d)))))))) (q (q (q (q (q (q (q (w 0x1a4086804b01aa 0xdea025c00506b2 0x434002804b06aa 0xc841a082ba8097) (w 0x1c28f83390506 0x13fc295842b06aa 0xd7c36f87210a46 0x89436f833480a3)) (q (w 0x148c22b81de80cb 0x148402580470636 0x11c2df40678616 0x148c116830b0a46) (w 0x13fc0338065062a 0x14429086550a4e 0x13cc028852100a6 0xea032c0050096))) (q (q (w 0x129c0614067860e 0x75c2e040698aa2 0x78c21584d90a3e 0xbc095832f080a) (w 0xadc36d8191028a 0xe6c27384290722 0x11c114822d0a4e 0xbe29183d30822)) (q (w 0x8c38084e7002d 0x19a037c35d063a 0x144084859f0e5e 0x9cc205405186be) (w 0xd5401d861d000a 0x1de1aa803a80cf 0x216033807d80ca 0x11bc254830f03ed)))) (q (q (q (w 0x10ac14f824700a6 0xec18e83250a46 0x11c294808506aa 0x14e033804b09e6) (w 0x14c1aa80050ca5 0x125a029c06700fa 0x162400b406780d2 0x774123401786ba)) (q (w 0xd5400b85230856 0x14ac02880650a42 0x147c02584f3008e 0x14c08484ff021e) (w 0xa0419f82f0802f 0x11b423784af0952 0xbc291842b048e 0x11c290845700de))) (q (q (w 0x14c084804b09e6 0x5c20885b5002e 0x14420885b4802f 0x125c20c8068805f) (w 0x100403284c907c2 0x4240238005087e 0x14c087851f033a 0xbc290829708ae)) (q (w 0x12c27980170a52 0x19403384c880a3 0x147c0ce8109008e 0x148414b8053021e) (w 0x13cc00b8529005e 0x19620c835d0096 0x125c26580550425 0x1064032831d00d2))))) (q (q (q (q (w 0x147c0ce804706ba 0x148414b8053021e 0x13cc00b8529005e 0xdd400e40558096) (w 0x144237868f06e6 0x115c02a842b048e 0x5c294802f0a42 0x14c08781090a3e)) (q (w 0x5e023804b09e6 0x114200ec1250091 0x2740b78143038a 0xa4c14384850daa) (w 0x12e42e584bf093e 0x44c1bf402f86fa 0x3c3094049855a 0x28401d80ed01d6))) (q (q (w 0xee1ec84d508e6 0x14a401d83bd0c65 0x9843a985188077 0x2c400a803b0322) (w 0x2d41af80990522 0x1b4c16a822305ba 0x56035809105b2 0x264007c00f0049)) (q (w 0x2d40358015058e 0x24416a82250446 0xb5416e85ee802b 0x5604886d3002a) (w 0x148c245856b05d9 0x284003851f0522 0x1ac00a80490592 0x24416c86d30e82)))) (q (q (q (w 0x149404880b50132 0x1b4c03580150092 0x124007809105b2 0x1ac16c86d3002a) (w 0x1692007c091016a 0x202007c00f05fa 0x4cc0954015826a 0x105c0b281810d0a)) (q (w 0x19641f2403b870a 0x12e00683628093 0x4ea028c54501d1 0x14e28c8479081a) (w 0xd428080f709e9 0x1034142841a806b 0x66437581c90256 0x1b640734055801a))) (q (q (w 0x2b4003406581d6 0x19e04786fa800f 0x1e2034c0050c09 0x141dd406b8832) (w 0xb6208802c80df 0x2ca03cc4110119 0x105c323407d80c6 0x22626a83da810b)) (q (w 0x18aa007c00f0601 0x34049408d878e 0x19e1c28066801b 0x1492047c09f0a51) (w 0x3627f8005001a 0x72048c1a30039 0xec012401d8342 0xc06b403b801a)))))) (q (q (q (q (q (w 0x150c10183f7012a 0x35a049c4470382 0xc00884fb0e52 0x24e049812b02b6) (w 0x24c0b280bd0819 0xec00680250096 0x940ad82088127 0x36c05f4095801a)) (q (w 0x25402a409981ba 0x4ac0ad801102f2 0x34012803b01a6 0x18c2c980868023) (w 0x12c0088003081a 0x34012803b0126 0x4622a8382801b 0x1954002c0050019))) (q (q (w 0xf6c0b780ae801b 0x7640ed820d0de6 0xac40214025872e 0xacc03482b48077) (w 0xd54030804d021a 0x142244043800a 0x13603e85188097 0x1d0202ac5650bd9)) (q (w 0x4d409540638046 0x3c002805480d3 0x1411382310aca 0x10643118645001f) (w 0x1f600286e280ab 0xa32043c00506ed 0x141454093800a 0x27e00280aa812b)))) (q (q (q (w 0x1302055c00509a5 0x1400940af800a 0x2c600287008027 0x172059c0050ab9) (w 0x1403a405d800a 0x1b6002806c80eb 0x1462002c0050171 0x5fc09c40b58be2)) (q (w 0x2ee37485188173 0x146205ec17f0e19 0xe428c40bf87be 0xe00185188073) (w 0x1462048c0910a31 0x1ac007401d803a 0x3b403b84d68183 0x4c138808c80ef))) (q (q (w 0xd405780ee8027 0x1de03b832f0656 0x12ea055c2390155 0x1d043368345077a) (w 0x9ec03681a6815f 0x2d605a812a80db 0xf6291848b0079 0x12e02583f103f5)) (q (w 0x13422180990855 0x1a141e483f107da 0x7ec0e086cd0256 0xe2c029807300be) (w 0x3a4073804f0142 0x2a2026c61b0196 0x6440498291083e 0xe430580830032))))) (q (q (q (q (w 0x172c0fd81c30afa 0x14ac001846f0aa2 0x1c2fb8529009a 0x2ea00cc047006e) (w 0x1a6409540398bc6 0x13c22b8073003a 0xcec39f401d8bee 0x148400e84d101d2)) (q (w 0xdc29480cb0e16 0x1f429280470032 0x2d401f82be8033 0xf0405f829d0256) (w 0x6600c80910bee 0x64353801701ad 0xe00180370bee 0xdc01c85f70095))) (q (q (w 0x22c29440038006 0xe00680028033 0x1702006c4d50049 0x98c0f0401d827a) (w 0x14940578528806f 0x129428f80030a42 0xeb41ce82008073 0x7bc21e81c104f2)) (q (w 0x10042d4802d0e82 0xccc2f0402d8d22 0xe6031802d0072 0xb401c824b0655) (w 0x3aa016c40100c6 0xbbc25884730e22 0x105c1c280b90452 0xa201cc5230006)))) (q (q (q (w 0xce408f8525011e 0x109c29f4029894a 0x12b423984dd0eba 0xe5411482ef0962) (w 0x4ac09a84030102 0xe1401c81810d0a 0x10ac2828029082e 0xce400180ad0a46)) (q (w 0x72014c4a5005a 0x28c29c401d80b6 0x10ac28f801d0a06 0x129401480ad0a46) (w 0x7601683390006 0x157c070830b0765 0xc02384850932 0xa442f9801a8053))) (q (q (w 0x126c2e58029010e 0x11c28f8023090a 0xc0168339003a 0x6c37d85288037) (w 0x1c442e0401b8046 0xce428f8529032a 0xd403d80428047 0x6b408c402989ae)) (q (w 0x2c434183550256 0x31c16585c700de 0xa401183c10076 0x74070801b0856) (w 0x24a00dc02d0006 0x2e200ec0950056 0xa8c119864900d2 0xe1404284a10d0a))))))) (q (q (q (q (q (w 0x62011c003082e 0x663b284990abe 0x15f4095823b0029 0x8c0c080370d0a) (w 0x6200ac417070a 0xc28f807d0672 0x66056801b002a 0x8e28080a30a61)) (q (w 0xae1e085610a55 0xac15780a309f1 0x14342de84ec8057 0x141401181050056) (w 0xce421585230782 0x1d41aa81188047 0xaac10785f50752 0x2b403680c70046))) (q (q (w 0xc00a80190782 0x1dc01440198036 0x660038019094a 0x64019813100f1) (w 0x64c02484f28037 0x14a2011c0030322 0x147c2928521058a 0xc7c009808d068a)) (q (w 0x64001801b0646 0xa9401740138e0e 0x1484388848b0e16 0x5428f80030a4a) (w 0xa6294801300fe 0x148438584370111 0x342c2402b832a 0x360ca800b0b82)))) (q (q (q (w 0x174066834b0cf5 0x26c04f80090a1e 0x6420c80ab001e 0x3e0b780448013) (w 0x48c11485b10022 0x194049833d019e 0x76c0ec829101ce 0x122c274809d000a)) (q (w 0x15c05980090a46 0x3402780590c22 0xe5c2928003032a 0x4bc00040058a56) (w 0x131406880cf0712 0x2dc001800b0082 0x2f400e40018032 0x186c0ab8001009e))) (q (q (w 0x15403580c10702 0x6400182e90832 0x71a000c0a10a4e 0x12fc2728367068e) (w 0x48c114800e8013 0x15c22980930022 0x127c00586d5009e 0xa4414d82990012)) (q (w 0x13a404e81db03b2 0x148c24580a5014e 0xe5c01580050002 0x65429285270a56) (w 0x4c01480030a3e 0x5403340018a52 0x101c01085ee800b 0xc0c880230e8e))))) (q (q (q (w 0xcfc01e40098782 0x2c25584b10bbe 0x1d7c05685230012 0xc38885210a4e) (w 0x5a42284009800a 0x16c40ed81d90256 0xa841a28561057e 0x143c013807b0882)) (q (w 0x1254220400b8782 0xf0400580d9098e 0x2b42458525000a 0x1c427940058ebe) (w 0x14ac00281910326 0xf04001851f0012 0x6a000c0010ebe 0x160008019065e))) (q (q (w 0x5641218031003d 0x118423a84c7025e 0x48c2278529030a 0x76c0128463090e) (w 0x13542378207040a 0xb3410880510082 0x13cc3088193012e 0x14ac00c80b700c2)) (w 0x143c06680030a4e 0x14070851f002e 0x380470002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568333 : (runProg 5 (evenMask 217) (s2568333,get4 s2568333 0) p2568333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h27 h31 h55 h61 h79 h91 h94 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R (R (R Z4034 u27 27) u29 29) u91 91)
  have u117 := (R (R (R Z4045 u27 27) u53 53) u91 91)
  have u121 := (R (R (R Z4047 u27 27) u57 57) u91 91)
  have u126 := (R (R (R Z4049 u27 27) u62 62) u91 91)
  have good : Claims4 f s2568333 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u126 (R u121 Z2992 121) 126),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,(R (R Z1984 u47 47) u55 55),Z3505,Z404⟩,⟨(R u15 Z787 15),Z2217,Z3925,(R u15 Z787 15)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2488,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z176,(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),Z176⟩,⟨Z512,Z2040,Z3620,Z512⟩,⟨(R u18 Z890 18),Z2258,(R (R Z4038 u27 27) u91 91),(R u18 Z890 18)⟩,⟨Z1211,Z2691,Z1211,Z1211⟩⟩,⟨⟨(R u65 Z237 65),(R Z1796 u97 97),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),(R u65 Z237 65)⟩,⟨Z613,Z2060,Z3774,Z613⟩,⟨(R u18 Z983 18),(R u61 (R u45 Z2295 45) 61),Z4115,(R u18 Z983 18)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u126 (R u117 Z2781 117) 126),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨Z342,(R u117 Z1881 117),Z3357,Z342⟩,⟨(R Z721 u94 94),(R u98 Z2157 98),Z3861,(R Z721 u94 94)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R u127 Z2425 127),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1432,(R (R Z2906 u119 119) u128 128),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1525 u29 29) u62 62),(R u126 (R u121 Z2998 121) 126),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z437 65),(R Z2007 u119 119),Z3542,(R u65 Z437 65)⟩,⟨Z816,Z2222,Z3934,Z816⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z186,Z1746,Z3099,Z186⟩,⟨(R Z536 u27 27),Z2044,Z3684,(R Z536 u27 27)⟩,⟨(R u82 Z910 82),Z2265,(R (R Z4046 u27 27) u91 91),(R u82 Z910 82)⟩,⟨Z1222,(R Z2697 u114 114),Z1222,Z1222⟩⟩,⟨⟨Z287,(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z287⟩,⟨Z617,Z2064,Z3813,Z617⟩,⟨(R u82 Z1000 82),(R u45 Z2331 45),Z4139,(R u82 Z1000 82)⟩,⟨(R u18 Z1306 18),(R u126 (R u117 Z2788 117) 126),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z350 u79 79),(R u98 Z1932 98),Z3432,(R Z350 u79 79)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2170,Z3868,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1076,(R (R Z2459 u47 47) u64 64),Z1076,Z1076⟩,⟨Z1438,(R u121 Z2940 121),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1630 u31 31) u64 64),(R u127 (R u121 Z3045 121) 127),(R u65 Z126 65)⟩,⟨(R u65 Z447 65),Z2011,Z3602,(R u65 Z447 65)⟩,⟨Z820,Z2233,Z3946,Z820⟩,⟨Z1182,(R Z2645 u119 119),Z1182,Z1182⟩⟩,⟨⟨(R u1 Z200 1),Z1777,(R Z3119 u128 128),(R u1 Z200 1)⟩,⟨(R (R Z561 u79 79) u91 91),Z2051,Z3724,(R (R Z561 u79 79) u91 91)⟩,⟨(R (R Z941 u17 17) u27 27),Z2269,Z4070,(R (R Z941 u17 17) u27 27)⟩,⟨Z1226,(R u117 Z2745 117),Z1226,Z1226⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1838 98),Z3324,(R u15 Z308 15)⟩,⟨(R u45 (R u15 Z633 15) 45),Z2094,Z3830,(R u45 (R u15 Z633 15) 45)⟩,⟨(R u82 Z1010 82),(R u126 Z2369 126),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u82 Z1328 82),(R u126 Z2799 126),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z377,(R u98 Z1942 98),Z3465,Z377⟩,⟨(R u15 Z779 15),(R (R Z2196 u47 47) u59 59),Z3900,(R u15 Z779 15)⟩,⟨(R u82 Z1103 82),Z2465,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1442 u91 91),(R u121 Z2953 121),(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 (R u121 Z3056 121) 127),(R u65 Z130 65)⟩,⟨Z488,Z2025,Z3616,Z488⟩,⟨(R Z824 u79 79),Z2253,(R (R Z4017 u27 27) u91 91),(R Z824 u79 79)⟩,⟨Z1197,(R Z2670 u50 50),Z1197,Z1197⟩⟩,⟨⟨(R u65 Z225 65),Z1790,(R u126 Z3220 126),(R u65 Z225 65)⟩,⟨Z588,Z2055,Z3761,Z588⟩,⟨(R (R Z964 u81 81) u91 91),(R u61 (R u45 Z2282 45) 61),Z4105,(R (R Z964 u81 81) u91 91)⟩,⟨Z1231,(R (R u117 Z2751 117) u125 125),Z1231,Z1231⟩⟩,⟨⟨(R u15 Z317 15),Z1850,Z3335,(R u15 Z317 15)⟩,⟨Z671,(R u98 Z2145 98),Z3849,Z671⟩,⟨(R (R (R Z1048 u17 17) u29 29) u53 53),(R u126 Z2375 126),(R (R (R Z1048 u17 17) u29 29) u53 53),(R (R (R Z1048 u17 17) u29 29) u53 53)⟩,⟨Z1407,(R (R Z2883 u55 55) u64 64),Z1407,Z1407⟩⟩,⟨⟨Z399,(R u98 Z1950 98),Z3491,Z399⟩,⟨(R u15 Z783 15),Z2207,Z3909,(R u15 Z783 15)⟩,⟨(R u82 Z1115 82),(R Z2484 u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u93 Z1490 93),(R (R u121 Z2963 121) u125 125),(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u93 Z1499 93) u95 95) u125 125),(R u121 Z2994 121),(R u65 Z24 65)⟩,⟨Z405,Z1988,Z3517,Z405⟩,⟨Z791,Z2219,Z3928,Z791⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53) u57 57),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z177,(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),Z177⟩,⟨(R u15 Z519 15),Z2041,Z3632,(R u15 Z519 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2259,(R (R Z4039 u27 27) u91 91),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1212,Z2692,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z238 65),Z1799,(R u126 (R (R Z3228 u94 94) u125 125) 126),(R u65 Z238 65)⟩,⟨Z614,Z2061,Z3784,Z614⟩,⟨(R u18 Z985 18),(R u61 (R u45 Z2296 45) 61),Z4122,(R u18 Z985 18)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R u117 Z2782 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨Z345,(R u117 Z1894 117),Z3395,Z345⟩,⟨(R Z722 u94 94),(R u98 Z2160 98),Z3863,(R Z722 u94 94)⟩,⟨(R u93 Z1063 93),(R (R Z2430 u79 79) u109 109),(R u93 Z1063 93),(R u93 Z1063 93)⟩,⟨Z1433,(R (R Z2907 u119 119) u128 128),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1606,(R u126 Z3003 126),(R u1 Z102 1)⟩,⟨(R u65 Z440 65),(R Z2008 u119 119),Z3543,(R u65 Z440 65)⟩,⟨Z817,Z2223,Z3936,Z817⟩,⟨(R (R Z1179 u95 95) u119 119),Z2623,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z187,Z1751,Z3112,Z187⟩,⟨Z542,Z2045,Z3688,Z542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2266,(R (R Z4048 u27 27) u91 91),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1223,(R u117 Z2732 117),Z1223,Z1223⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1829 98),Z3317,(R Z296 u66 66)⟩,⟨Z618,(R u45 Z2065 45),Z3826,Z618⟩,⟨(R u82 Z1007 82),(R u45 Z2333 45),Z4156,(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R u126 Z2793 126),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z351 u79 79),(R u98 Z1936 98),Z3460,(R Z351 u79 79)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z2191 u47 47) u59 59),Z3881,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u18 Z1081 18),(R (R Z2460 u47 47) u64 64),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1439,(R u121 Z2942 121),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1631 u31 31) u64 64),(R u127 Z3049 127),(R u65 Z127 65)⟩,⟨(R u65 Z449 65),Z2019,Z3603,(R u65 Z449 65)⟩,⟨Z821,Z2242,Z3949,Z821⟩,⟨Z1190,(R Z2646 u119 119),Z1190,Z1190⟩⟩,⟨⟨(R u1 Z206 1),Z1778,(R Z3120 u128 128),(R u1 Z206 1)⟩,⟨(R (R Z563 u79 79) u91 91),Z2052,Z3756,(R (R Z563 u79 79) u91 91)⟩,⟨Z950,Z2271,Z4073,Z950⟩,⟨Z1227,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1227,Z1227⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1839 98),Z3325,(R u15 Z309 15)⟩,⟨(R u93 Z650 93),(R u121 Z2106 121),Z3831,(R u93 Z650 93)⟩,⟨(R u82 Z1011 82),Z2370,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1329 82),Z2859,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z378,(R u98 Z1943 98),Z3467,Z378⟩,⟨(R u15 Z780 15),Z2197,(R (R Z3901 u27 27) u91 91),(R u15 Z780 15)⟩,⟨(R u82 Z1108 82),Z2474,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1443 u91 91),(R (R u121 Z2959 121) u125 125),(R Z1443 u91 91),(R Z1443 u91 91)⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z3061 127),Z139⟩,⟨Z498,Z2028,Z3617,Z498⟩,⟨(R Z825 u79 79),Z2254,Z4019,(R Z825 u79 79)⟩,⟨Z1200,Z2678,Z1200,Z1200⟩⟩,⟨⟨(R u65 Z231 65),Z1791,(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z231 65)⟩,⟨Z607,Z2056,Z3762,Z607⟩,⟨(R (R Z967 u81 81) u91 91),(R u61 (R u45 Z2284 45) 61),Z4108,(R (R Z967 u81 81) u91 91)⟩,⟨Z1232,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1232,Z1232⟩⟩,⟨⟨(R u15 Z320 15),Z1852,Z3337,(R u15 Z320 15)⟩,⟨Z701,(R u98 Z2148 98),Z3854,Z701⟩,⟨(R u93 Z1051 93),(R Z2377 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1412,(R (R Z2884 u55 55) u64 64),Z1412,Z1412⟩⟩,⟨⟨Z401,Z1958,Z3493,Z401⟩,⟨(R u15 Z784 15),Z2209,Z3914,(R u15 Z784 15)⟩,⟨(R u82 Z1121 82),(R Z2485 u128 128),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R u121 Z2964 121) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1512,(R u121 Z2995 121),(R u65 Z25 65)⟩,⟨(R u1 Z417 1),Z1999,Z3536,(R u1 Z417 1)⟩,⟨Z814,Z2220,Z3929,Z814⟩,⟨(R (R Z1154 u31 31) u55 55),(R u121 (R u117 Z2525 117) 121),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z184,(R u98 Z1739 98),(R (R Z3094 u59 59) u64 64),Z184⟩,⟨(R u15 Z525 15),Z2042,Z3639,(R u15 Z525 15)⟩,⟨(R u82 Z906 82),Z2261,(R (R Z4041 u27 27) u91 91),(R u82 Z906 82)⟩,⟨Z1213,Z2693,Z1213,Z1213⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1826 98),(R (R u126 (R Z3229 u94 94) 126) u128 128),(R u65 Z239 65)⟩,⟨Z615,Z2062,Z3792,Z615⟩,⟨(R u82 Z997 82),Z2329,Z4135,(R u82 Z997 82)⟩,⟨(R u18 Z1299 18),(R u117 Z2783 117),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1900 u97 97) u109 109),Z3399,(R Z347 u79 79)⟩,⟨(R Z723 u94 94),(R u98 Z2161 98),Z3864,(R Z723 u94 94)⟩,⟨(R u117 (R u93 Z1064 93) 117),Z2435,(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨Z1436,(R (R Z2909 u119 119) u128 128),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1617,(R u126 Z3004 126),(R u65 Z116 65)⟩,⟨(R u65 Z443 65),(R Z2009 u119 119),Z3582,(R u65 Z443 65)⟩,⟨Z818,Z2229,Z3938,Z818⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2641 u119 119),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z190 u66 66),Z1763,Z3113,(R Z190 u66 66)⟩,⟨Z547,Z2046,Z3716,Z547⟩,⟨Z917,Z2267,Z4067,Z917⟩,⟨Z1224,(R u117 Z2733 117),Z1224,Z1224⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1836 98),Z3318,(R Z298 u66 66)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u45 Z2077 45),Z3828,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u82 Z1008 82),(R u126 Z2367 126),Z4163,(R u82 Z1008 82)⟩,⟨(R u82 Z1322 82),(R u126 Z2794 126),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1937 98),Z3463,(R Z352 u79 79)⟩,⟨Z777,(R (R Z2193 u47 47) u59 59),Z3895,Z777⟩,⟨(R u18 Z1087 18),Z2462,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1440,(R u121 Z2947 121),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1649,(R u127 Z3050 127),(R u65 Z128 65)⟩,⟨(R u65 Z450 65),Z2020,Z3613,(R u65 Z450 65)⟩,⟨Z822,Z2250,Z3952,Z822⟩,⟨Z1191,Z2647,Z1191,Z1191⟩⟩,⟨⟨(R u1 Z211 1),Z1780,(R Z3122 u128 128),(R u1 Z211 1)⟩,⟨(R (R Z564 u79 79) u91 91),Z2053,Z3758,(R (R Z564 u79 79) u91 91)⟩,⟨Z953,Z2273,Z4075,Z953⟩,⟨Z1228,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1228,Z1228⟩⟩,⟨⟨Z310,(R u98 Z1840 98),Z3327,Z310⟩,⟨(R u93 Z652 93),(R (R Z2112 u97 97) u109 109),Z3832,(R u93 Z652 93)⟩,⟨Z1021,(R u126 Z2371 126),Z1021,Z1021⟩,⟨(R u82 Z1334 82),(R (R Z2880 u55 55) u64 64),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z387,(R u98 Z1944 98),Z3488,Z387⟩,⟨(R u15 Z781 15),Z2201,Z3903,(R u15 Z781 15)⟩,⟨(R u82 Z1109 82),Z2476,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1444 u91 91),(R (R u121 Z2960 121) u125 125),(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1657 u95 95) u128 128),Z3071,Z141⟩,⟨(R Z509 u66 66),Z2031,Z3618,(R Z509 u66 66)⟩,⟨(R Z827 u79 79),Z2255,Z4030,(R Z827 u79 79)⟩,⟨Z1202,Z2680,Z1202,Z1202⟩⟩,⟨⟨(R u65 Z232 65),Z1792,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R u65 Z232 65)⟩,⟨Z608,Z2057,Z3763,Z608⟩,⟨Z970,(R u61 (R u45 Z2286 45) 61),Z4110,Z970⟩,⟨Z1233,Z2753,Z1233,Z1233⟩⟩,⟨⟨Z330,(R u45 Z1854 45),Z3339,Z330⟩,⟨Z704,(R u98 Z2151 98),Z3858,Z704⟩,⟨(R u117 Z1053 117),(R u127 Z2414 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1413,Z2897,Z1413,Z1413⟩⟩,⟨⟨Z402,(R (R Z1982 u47 47) u55 55),Z3495,Z402⟩,⟨(R u15 Z785 15),Z2212,Z3918,(R u15 Z785 15)⟩,⟨(R Z1126 u94 94),(R Z2486 u128 128),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z2965,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1514,(R u126 (R u121 Z2997 121) 126),(R u65 Z28 65)⟩,⟨(R u65 Z434 65),(R Z2005 u119 119),Z3540,(R u65 Z434 65)⟩,⟨Z815,Z2221,Z3931,Z815⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2615 u55 55) u59 59),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z185,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3096 u59 59) u64 64),Z185⟩,⟨(R u15 Z530 15),Z2043,Z3680,(R u15 Z530 15)⟩,⟨(R u82 Z907 82),Z2262,(R (R Z4044 u27 27) u91 91),(R u82 Z907 82)⟩,⟨Z1214,(R Z2696 u114 114),Z1214,Z1214⟩⟩,⟨⟨Z262,(R u98 Z1827 98),(R u127 Z3258 127),Z262⟩,⟨Z616,Z2063,Z3794,Z616⟩,⟨(R u82 Z998 82),(R u45 Z2330 45),Z4137,(R u82 Z998 82)⟩,⟨(R u18 Z1303 18),(R u126 (R u117 Z2787 117) 126),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨(R Z348 u79 79),(R u34 Z1917 34),Z3424,(R Z348 u79 79)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2166,Z3866,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R (R Z2458 u47 47) u64 64),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨Z1437,(R (R Z2910 u119 119) u128 128),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1629 u31 31) u64 64),(R u126 Z3010 126),(R u65 Z125 65)⟩,⟨(R u65 Z446 65),(R Z2010 u119 119),Z3586,(R u65 Z446 65)⟩,⟨Z819,Z2230,(R (R Z3944 u27 27) u91 91),Z819⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2642 u119 119),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z191 u66 66),Z1764,(R Z3118 u128 128),(R Z191 u66 66)⟩,⟨(R (R Z559 u79 79) u91 91),Z2047,Z3719,(R (R Z559 u79 79) u91 91)⟩,⟨Z936,Z2268,Z4068,Z936⟩,⟨Z1225,(R u117 Z2736 117),Z1225,Z1225⟩⟩,⟨⟨Z300,(R u98 Z1837 98),Z3319,Z300⟩,⟨(R u45 (R u15 Z631 15) 45),(R u121 Z2093 121),Z3829,(R u45 (R u15 Z631 15) 45)⟩,⟨(R u82 Z1009 82),Z2368,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2795,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z374,(R u98 Z1938 98),Z3464,Z374⟩,⟨(R u15 Z778 15),(R (R Z2195 u47 47) u59 59),Z3896,(R u15 Z778 15)⟩,⟨(R u18 Z1094 18),Z2463,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z1441 u91 91),(R u121 Z2948 121),(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 (R u121 Z3055 121) 127),(R u65 Z129 65)⟩,⟨(R u65 Z452 65),Z2021,Z3614,(R u65 Z452 65)⟩,⟨Z823,Z2252,Z3957,Z823⟩,⟨Z1192,Z2652,Z1192,Z1192⟩⟩,⟨⟨(R u65 Z221 65),Z1781,(R Z3123 u128 128),(R u65 Z221 65)⟩,⟨Z565,Z2054,Z3760,Z565⟩,⟨Z962,Z2275,Z4077,Z962⟩,⟨Z1229,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1229,Z1229⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1841 98),Z3328,(R u15 Z314 15)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z2137 34),Z3848,(R (R Z666 u79 79) u109 109)⟩,⟨Z1023,(R u126 Z2374 126),Z1023,Z1023⟩,⟨Z1394,(R (R Z2881 u55 55) u64 64),Z1394,Z1394⟩⟩,⟨⟨Z395,(R u98 Z1948 98),Z3489,Z395⟩,⟨(R u15 Z782 15),Z2203,Z3906,(R u15 Z782 15)⟩,⟨(R u82 Z1114 82),(R Z2482 u128 128),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1445 u91 91),(R (R u121 Z2961 121) u125 125),(R Z1445 u91 91),(R Z1445 u91 91)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3091,(R Z165 u2 2)⟩,⟨(R Z510 u66 66),Z2039,Z3619,(R Z510 u66 66)⟩,⟨(R Z828 u79 79),Z2257,(R (R Z4035 u27 27) u91 91),(R Z828 u79 79)⟩,⟨Z1210,Z2690,Z1210,Z1210⟩⟩,⟨⟨(R u65 Z233 65),(R Z1795 u97 97),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),(R u65 Z233 65)⟩,⟨Z612,Z2058,Z3764,Z612⟩,⟨(R u18 Z972 18),(R u61 (R u45 Z2293 45) 61),Z4112,(R u18 Z972 18)⟩,⟨(R u93 Z1267 93),(R (R (R Z2778 u50 50) u53 53) u62 62),(R u93 Z1267 93),(R u93 Z1267 93)⟩⟩,⟨⟨Z333,(R u45 Z1867 45),Z3341,Z333⟩,⟨(R Z720 u94 94),(R u98 Z2154 98),Z3860,(R Z720 u94 94)⟩,⟨(R u93 Z1057 93),(R u127 Z2416 127),(R u93 Z1057 93),(R u93 Z1057 93)⟩,⟨(R Z1418 u27 27),Z2898,(R Z1418 u27 27),(R Z1418 u27 27)⟩⟩,⟨⟨Z403,(R (R Z1983 u47 47) u55 55),Z3496,Z403⟩,⟨(R u15 Z786 15),Z2214,(R (R Z3923 u27 27) u91 91),(R u15 Z786 15)⟩,⟨Z1129,(R Z2487 u128 128),Z1129,Z1129⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R Z2990 u50 50) u57 57) u62 62),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568333 ok2568333)
