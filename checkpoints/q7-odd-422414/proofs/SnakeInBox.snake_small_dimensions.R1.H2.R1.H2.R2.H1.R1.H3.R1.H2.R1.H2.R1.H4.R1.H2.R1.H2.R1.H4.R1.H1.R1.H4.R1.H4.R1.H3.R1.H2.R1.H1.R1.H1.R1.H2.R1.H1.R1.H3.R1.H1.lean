import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879686285) (lf 119311441666201) (lf 117658213859356)) (node (lf 113811198828687) (lf 12416622741) (lf 1117024664621220008) (lf 2031736)) (node (lf 3246879176145877778452) (lf 4722659250934311747616) (lf 134156727763122) (lf 3246879176145877778452)) (node (lf 88521357598865) (lf 14832738445) (lf 778303) (lf 88521357598865))) (node (node (lf 84122371432583) (lf 792729753094504590) (lf 68725718556701) (lf 138549069316126)) (node (lf 14161191059) (lf 101167352037526) (lf 1062978719843958954) (lf 138555109113976)) (node (lf 7969822190145161576584) (lf 12027664488512367419398) (lf 1135041812513849524) (lf 7969822190145161576584)) (node (lf 1368103) (lf 132505178595529) (lf 3326245) (lf 1368103))) (node (node (lf 11476787339) (lf 106114751766673) (lf 16242229475) (lf 128655075131446)) (node (lf 954862087519273109) (lf 136902151184567) (lf 1974447) (lf 954862087519273109)) (node (lf 1269899) (lf 1646665) (lf 4722911483302723125304) (lf 1269899)) (node (lf 3288670247) (lf 133605092909203) (lf 3187075) (lf 3288670247))) (node (node (lf 43432789811215) (lf 133602945179827) (lf 66528037642343) (lf 126457662455886)) (node (lf 118209782161559) (lf 1458346) (lf 16175145137) (lf 118209782161559)) (node (lf 87971601760398) (lf 13893214411) (lf 139104664527069) (lf 87971601760398)) (node (lf 58827026571307) (lf 4353854988144777674774) (lf 138548129792016) (lf 58827026571307)))) (node (node (node (lf 1204363) (lf 1433647) (lf 977398781112287384) (lf 138548935098396)) (node (lf 44533509529617) (lf 65424767508519) (lf 58830516477995) (lf 133056342933606)) (node (lf 101715631349911) (lf 106115221553312) (lf 68727329415253) (lf 101715631349911)) (node (lf 106113677893785) (lf 423382350740111374) (lf 8658067521) (lf 106113677893785))) (node (node (lf 92919001391241) (lf 35737416622097) (lf 14832738461) (lf 117659421818926)) (node (lf 12013756563) (lf 31339772813337) (lf 139104396091627) (lf 12013756563)) (node (lf 10671595675) (lf 113812943986823) (lf 8121147479) (lf 10671595675)) (node (lf 100617059377319) (lf 132505178546321) (lf 3195205) (lf 100617059377319))) (node (node (lf 13624500363) (lf 132504104607913) (lf 531481937547378758) (lf 138550679928886)) (node (lf 47832447000599) (lf 106115288703129) (lf 1892559) (lf 47832447000599)) (node (lf 720662262378037388) (lf 7047159881) (lf 136904835801273) (lf 720662262378037388)) (node (lf 7046897705) (lf 14564368595) (lf 86871082516496) (lf 7046897705))) (node (node (lf 87420906365067) (lf 16308953267) (lf 13282196222757367775272) (lf 136353267253326)) (node (lf 100615985488007) (lf 11946770586) (lf 67627683438643) (lf 100615985488007)) (node (lf 18144022470673) (lf 15772278987) (lf 16980476124) (lf 18144022470673)) (node (lf 11611234443) (lf 118211661586583) (lf 100065759117336) (lf 11611234443)))) (node (node (node (lf 13355786375) (lf 279249568330465294) (lf 14832722075) (lf 113260301500446)) (node (lf 7674566190327676371080) (lf 4353710854812276670486) (lf 15906726091) (lf 133056611369066)) (node (lf 119307817394325) (lf 106115221553312) (lf 136905641320661) (lf 119307817394325)) (node (lf 864779649745649816) (lf 14027448519) (lf 3162371) (lf 864779649745649816))) (node (node (lf 900803498022609030) (lf 62126769446929) (lf 6376054863) (lf 131953073193006)) (node (lf 46731190542357) (lf 31339772715033) (lf 139104396091597) (lf 46731190542357)) (node (lf 10537361547) (lf 127008023109831) (lf 7986896951) (lf 10537361547)) (node (lf 100617059360903) (lf 1080978823360086160) (lf 3342663) (lf 100617059360903))) (node (node (lf 95118293049483) (lf 8855234388183685070992) (lf 15638257891) (lf 126456722931776)) (node (lf 87421443301523) (lf 136902151184553) (lf 1974385) (lf 87421443301523)) (node (lf 990878240020267148) (lf 13490512009) (lf 136904768684216) (lf 990878240020267148)) (node (lf 12416589993) (lf 14832836821) (lf 113259361976336) (lf 12416589993))) (node (node (lf 113809185431687) (lf 1482805) (lf 136904835915945) (lf 128657222615126)) (node (lf 6715326495144419672198) (lf 11658900734476825231388) (lf 4501537042520552914994) (lf 6715326495144419672198)) (node (lf 35736342749201) (lf 1679437) (lf 1056887) (lf 35736342749201)) (node (lf 15771984011) (lf 118761685827734) (lf 1245208) (lf 15771984011)))) (node (node (node (lf 11208417415) (lf 11879702695) (lf 14765605018) (lf 128653464518686)) (node (lf 7674638256168252833928) (lf 100617327796375) (lf 130307900137643) (lf 136355548954736)) (node (lf 6789122479188201341064) (lf 1745101) (lf 139104933028053) (lf 6789122479188201341064)) (node (lf 1417385) (lf 936862535504150670) (lf 3178789) (lf 1417385))) (node (node (lf 2885804043) (lf 97318524493969) (lf 1859683) (lf 113261912113206)) (node (lf 117108525703317) (lf 101717107974297) (lf 1135037413930401964) (lf 117108525703317)) (node (lf 10671579275) (lf 963883583378350214) (lf 2039929) (lf 10671579275)) (node (lf 1035927981531660455) (lf 118211795902611) (lf 3309929) (lf 1035927981531660455))) (node (node (lf 112711552966797) (lf 63225475784723) (lf 127008828350631) (lf 136352327729216)) (node (lf 100615985504407) (lf 9150418326558640242840) (lf 576522881690370096) (lf 100615985504407)) (node (lf 88521357615247) (lf 14564270217) (lf 8255332459) (lf 88521357615247)) (node (lf 15637881001) (lf 14832803989) (lf 128652524994576) (lf 15637881001))) (node (node (lf 113810124955787) (lf 4094107701) (lf 136904835670185) (lf 1884262)) (node (lf 7896026205551489900678) (lf 4228309039) (lf 134706483585203) (lf 7896026205551489900678)) (node (lf 35736342700049) (lf 14832771277) (lf 1007711) (lf 35736342700049)) (node (lf 7315365933) (lf 66526426882073) (lf 136349643374616) (lf 7315365933))))) (node (node (node (node (lf 141838208024582) (lf 15906250925) (lf 136903762043033) (lf 1277980)) (node (lf 7600842263877932630150) (lf 16443187381) (lf 1925227) (lf 2064508)) (node (lf 101715094462613) (lf 4722659250934311682080) (lf 133605831098546) (lf 101715094462613)) (node (lf 106113677910169) (lf 15906480269) (lf 576527830432333886) (lf 106113677910169))) (node (node (lf 110510650499207) (lf 1450033) (lf 16980353237) (lf 100067235512366)) (node (lf 10403111059) (lf 100617260679318) (lf 1941613) (lf 10403111059)) (node (lf 7969822190145161560200) (lf 12027736546106405347334) (lf 1135043461982617780) (lf 7969822190145161560200)) (node (lf 56628003282983) (lf 114912858284177) (lf 3162411) (lf 56628003282983))) (node (node (lf 13624270987) (lf 132504104607917) (lf 16242262243) (lf 131953610063926)) (node (lf 1237015) (lf 101717107875993) (lf 1925351) (lf 1237015)) (node (lf 1286173) (lf 5436416071) (lf 136905641238745) (lf 1286173)) (node (lf 3825541159) (lf 16309182611) (lf 3219847) (lf 3825541159))) (node (node (lf 43433863553039) (lf 12148170899) (lf 62129454243913) (lf 128656685744206)) (node (lf 100615985488019) (lf 1458330) (lf 16174948529) (lf 100615985488019)) (node (lf 87421510402190) (lf 113813212455051) (lf 139104597410012) (lf 87421510402190)) (node (lf 58827026554891) (lf 4353854987594686316566) (lf 85772107743256) (lf 58827026554891)))) (node (node (node (lf 9799024774) (lf 26941189349415) (lf 1117012018828214424) (lf 95668115193886)) (node (lf 2951695242168969052172) (lf 4353710855362368127014) (lf 549498535348551754) (lf 136354877866086)) (node (lf 119307817394327) (lf 12953518256) (lf 68727329169461) (lf 119307817394327)) (node (lf 106113677893777) (lf 423381800648753166) (lf 8658034801) (lf 106113677893777))) (node (node (lf 110511187435657) (lf 62126769446959) (lf 16980353181) (lf 1425454)) (node (lf 14161240211) (lf 35737953558569) (lf 139104127639757) (lf 14161240211)) (node (lf 10671595675) (lf 127008023060679) (lf 8121147447) (lf 10671595675)) (node (lf 96218610196615) (lf 1080978823360118984) (lf 3342661) (lf 96218610196615))) (node (node (lf 7453250302387237781643) (lf 132503030800529) (lf 531481937547378726) (lf 113262583201856)) (node (lf 30238650327059) (lf 136902151184565) (lf 1892527) (lf 30238650327059)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 136905574121688) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 14832804051) (lf 95667175669776) (lf 11879653543))) (node (node (lf 113809185431691) (lf 133602945163411) (lf 13282196226605859799080) (lf 138552290541646)) (node (lf 118208171532423) (lf 35738221912093) (lf 63228563054643) (lf 118208171532423)) (node (lf 35736342749213) (lf 13893197963) (lf 139104597410012) (lf 35736342749213)) (node (lf 15772000427) (lf 118761685926086) (lf 105563317338136) (lf 15772000427)))) (node (node (node (lf 10134610055) (lf 279249018239107086) (lf 14161633435) (lf 117658348077086)) (node (lf 7674638247921714299016) (lf 101717107957927) (lf 15906726059) (lf 136355146301546)) (node (lf 119309428007061) (lf 178126521466952) (lf 136905641320629) (lf 119309428007061)) (node (lf 864779649611399312) (lf 13893198023) (lf 3187075) (lf 864779649611399312))) (node (node (lf 900812294115631238) (lf 106114751783085) (lf 6376054815) (lf 133052584837166)) (node (lf 86321931657363) (lf 66524279136281) (lf 139104396091565) (lf 86321931657363)) (node (lf 1286299) (lf 118211393151111) (lf 7986798679) (lf 1286299)) (node (lf 127005875364007) (lf 1728595) (lf 3318163) (lf 127005875364007))) (node (node (lf 112710479093899) (lf 8855301943827497287824) (lf 128108608643271) (lf 128655746220096)) (node (lf 100615582834835) (lf 136902151184537) (lf 576522881959002192) (lf 100615582834835)) (node (lf 990879889489035404) (lf 14564335817) (lf 1121530463204868280) (lf 990879889489035404)) (node (lf 11879653513) (lf 16443449557) (lf 117657408552976) (lf 11879653513))) (node (node (lf 96217938927759) (lf 3825639475) (lf 136905372803273) (lf 131955757547606)) (node (lf 7895918115861830975622) (lf 4362592311) (lf 4501537041969656250418) (lf 7895918115861830975622)) (node (lf 18143888220177) (lf 14027432139) (lf 1056863) (lf 18143888220177)) (node (lf 1053937981860438154) (lf 118211594469526) (lf 126454038577176) (lf 1053937981860438154)))) (node (node (node (lf 13355901063) (lf 96218744414351) (lf 120960373571738) (lf 131951999451166)) (node (lf 5570453523) (lf 828762948696850582) (lf 15772442827) (lf 138554572243056)) (node (lf 7969714099905612644488) (lf 14228750536) (lf 139104933028021) (lf 7969714099905612644488)) (node (lf 1482921) (lf 1712209) (lf 3195173) (lf 1482921))) (node (node (lf 9597722763) (lf 132503030849705) (lf 63229100089443) (lf 117659958689846)) (node (lf 954848893111279762) (lf 136901614297269) (lf 1974507) (lf 954848893111279762)) (node (lf 10671579275) (lf 1035941177416278150) (lf 4722911483303528562776) (lf 10671579275)) (node (lf 1035923583082487942) (lf 16309199059) (lf 3342697) (lf 1035923583082487942))) (node (node (lf 918828892453707914) (lf 63225610002451) (lf 15503777959) (lf 138551351017536)) (node (lf 118208171548823) (lf 9150449853405299277976) (lf 16175177961) (lf 118208171548823)) (node (lf 88521357582479) (lf 15638012041) (lf 2072701) (lf 88521357582479)) (node (lf 15637749897) (lf 1761367) (lf 131951059927056) (lf 15637749897))) (node (node (lf 113811198697611) (lf 12416622771) (lf 1117024664621465800) (lf 1917034)) (node (lf 7896026205551422750854) (lf 4228309023) (lf 133605898215603) (lf 7896026205551422750854)) (node (lf 88521357631641) (lf 15906513101) (lf 1007679) (lf 88521357631641)) (node (lf 11879686315) (lf 136903762043093) (lf 138548666662936) (lf 11879686315))))) (node (node (node (node (lf 1138823) (lf 15906218125) (lf 136903762026649) (lf 126454307012636)) (node (lf 1187857) (lf 1098979476296319124) (lf 67627280851019) (lf 128658296356966)) (node (lf 119307280507029) (lf 4722659250934043246624) (lf 2007157) (lf 119307280507029)) (node (lf 106113677910161) (lf 1695823) (lf 8658067577) (lf 106113677910161))) (node (node (lf 92919001325703) (lf 35737416622125) (lf 14832803997) (lf 105564793733166)) (node (lf 12013723795) (lf 1515577) (lf 68727060930667) (lf 12013723795)) (node (lf 87421711769747) (lf 12027736550504451858438) (lf 8121147507) (lf 87421711769747)) (node (lf 56628540203047) (lf 132505178595473) (lf 3162419) (lf 56628540203047))) (node (node (lf 11476885643) (lf 132503030833297) (lf 1892455) (lf 133053121708086)) (node (lf 30238650343447) (lf 136901614297257) (lf 1925327) (lf 30238650343447)) (node (lf 121506840682651) (lf 7047028807) (lf 136905641238713) (lf 121506840682651)) (node (lf 7046832169) (lf 1089988771796639890) (lf 83572547584016) (lf 7046832169))) (node (node (lf 25840603750407) (lf 16308936883) (lf 62129454243881) (lf 131955220676686)) (node (lf 118208171532435) (lf 1392794) (lf 1085497268139327664) (lf 118208171532435)) (node (lf 1318945) (lf 15772262603) (lf 16980541676) (lf 1318945)) (node (lf 1342130966025822218) (lf 119311441748119) (lf 86871619387416) (lf 1342130966025822218)))) (node (node (node (lf 1105927) (lf 279249568330498086) (lf 14832787659) (lf 100066161770526)) (node (lf 114909770817679) (lf 4353710855362368126998) (lf 549498535348551722) (lf 138553901154406)) (node (lf 101715094462601) (lf 12953518240) (lf 13724936101522781667380) (lf 101715094462601)) (node (lf 106113677861009) (lf 14027448523) (lf 8658034753) (lf 106113677861009))) (node (node (lf 110512261243017) (lf 62125695688721) (lf 139103053652125) (lf 126455514972206)) (node (lf 14161436819) (lf 35737953558553) (lf 139104127639725) (lf 14161436819)) (node (lf 10537361555) (lf 118210990497927) (lf 7986896999) (lf 10537361555)) (node (lf 100616656707719) (lf 941365585509941392) (lf 3211591) (lf 100616656707719))) (node (node (lf 1155085) (lf 132504104607889) (lf 531481937547149350) (lf 117660629778496)) (node (lf 30238650327047) (lf 136901614280857) (lf 1695919) (lf 30238650327047)) (node (lf 990879889489084564) (lf 14564270279) (lf 136905574121656) (lf 990879889489084564)) (node (lf 12416524455) (lf 16443416787) (lf 100065222246416) (lf 12416524455))) (node (node (lf 87420906365063) (lf 16308920467) (lf 136905372803303) (lf 1753174)) (node (lf 118209782210711) (lf 68723839311917) (lf 4501537042520553046098) (lf 118209782210711)) (node (lf 18144022437905) (lf 15772246155) (lf 139104597410012) (lf 18144022437905)) (node (lf 11745452171) (lf 972895731106496662) (lf 113259898847256) (lf 11745452171)))) (node (node (node (lf 11208351879) (lf 97318524510375) (lf 14765670602) (lf 1294366)) (node (lf 7674638256168252850316) (lf 101717107957911) (lf 130307900334283) (lf 138554169589866)) (node (lf 101715631349897) (lf 1679561) (lf 139104664576213) (lf 101715631349897)) (node (lf 368681) (lf 113813078204559) (lf 3195139) (lf 368681))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 6375989279) (lf 136351119769646)) (node (lf 117108257235091) (lf 66524816023577) (lf 139104127393965) (lf 117108257235091)) (node (lf 10671579283) (lf 127008023044231) (lf 7986798647) (lf 10671579283)) (node (lf 127005875298439) (lf 14430150867) (lf 3342687) (lf 127005875298439))) (node (node (lf 95118293082253) (lf 1466419) (lf 15504007367) (lf 131954281152576)) (node (lf 118207768879251) (lf 7084382990303170461848) (lf 576522881959002160) (lf 118207768879251)) (node (lf 1302559) (lf 15638077641) (lf 8389615731) (lf 1302559)) (node (lf 15637815465) (lf 14564368533) (lf 1179664) (lf 15637815465))) (node (node (lf 113810124972175) (lf 4094074931) (lf 136905372803241) (lf 133055269191766)) (node (lf 7896026205551489900690) (lf 4362592303) (lf 134706483716307) (lf 7896026205551489900690)) (node (lf 35736342732825) (lf 14832738507) (lf 1056831) (lf 35736342732825)) (node (lf 4094009387) (lf 1777753) (lf 128653061865496) (lf 4094009387)))) (node (node (node (lf 13356032135) (lf 11745452199) (lf 14094516378) (lf 133051511095326)) (node (lf 10403094675) (lf 101167352135846) (lf 15772442795) (lf 136355683172466)) (node (lf 7969822190145161576596) (lf 1630279) (lf 1135043461982863540) (lf 7969822190145161576596)) (node (lf 1482925) (lf 62127843434513) (lf 3260709) (lf 1482925))) (node (node (lf 11476770955) (lf 106114751783057) (lf 133606435250403) (lf 1490998)) (node (lf 954862087250813074) (lf 106115288719529) (lf 1974503) (lf 954862087250813074)) (node (lf 1302683) (lf 1035945575462789254) (lf 4722911483303528562744) (lf 1302683)) (node (lf 1035927981128999046) (lf 16309215443) (lf 3285391) (lf 1035927981128999046))) (node (node (lf 1171471) (lf 1378164161628233746) (lf 1044962122311188646) (lf 117661569302606)) (node (lf 100615582834823) (lf 12013887643) (lf 16175177937) (lf 100615582834823)) (node (lf 87971601793174) (lf 8560262142083443769480) (lf 4722929499901061333084) (lf 87971601793174)) (node (lf 8560118009301034123400) (lf 4353854988144777773126) (lf 133050571571216) (lf 8560118009301034123400))) (node (node (lf 96217938911367) (lf 12148170901) (lf 1117024664621465768) (lf 1966192)) (node (lf 1253401) (lf 4228243487) (lf 134156727894226) (lf 1253401)) (node (lf 88521357631633) (lf 14027432077) (lf 974943) (lf 88521357631633)) (node (lf 11611234445) (lf 119311441764505) (lf 86871887822876) (lf 11611234445))))) (node (node (node (node (lf 1204359) (lf 1062946280693907596) (lf 136903761928345) (lf 128653330300956)) (node (lf 44532435656719) (lf 1499191) (lf 67627280850987) (lf 131956831289446)) (node (lf 88520954929289) (lf 106115288670369) (lf 68727597867123) (lf 88520954929289)) (node (lf 88521223381137) (lf 423382350740144142) (lf 8658067569) (lf 88521223381137))) (node (node (lf 110511187370119) (lf 35737416622121) (lf 16980353229) (lf 113261375242286)) (node (lf 14161207443) (lf 35737953558581) (lf 68727060930605) (lf 14161207443)) (node (lf 87421711769739) (lf 118211393167559) (lf 8121147495) (lf 87421711769739)) (node (lf 56628003266567) (lf 132505178579089) (lf 3277117) (lf 56628003266567))) (node (node (lf 13624369291) (lf 106114751733905) (lf 57731273252903) (lf 136351656640566)) (node (lf 47830836387863) (lf 136901614297241) (lf 1925295) (lf 47830836387863)) (node (lf 121506572230805) (lf 7047094345) (lf 136905641107641) (lf 121506572230805)) (node (lf 3825541129) (lf 7852466261) (lf 85771570872336) (lf 3825541129))) (node (node (lf 43433863667727) (lf 12282388627) (lf 13282160193960348811304) (lf 133054732320846)) (node (lf 118209782145171) (lf 11946770586) (lf 1990771) (lf 118209782145171)) (node (lf 18144022470681) (lf 13758980235) (lf 16980541660) (lf 18144022470681)) (node (lf 11745468587) (lf 119311441649815) (lf 95667712540696) (lf 11745468587)))) (node (node (node (lf 10134560903) (lf 279249568330498062) (lf 14832787611) (lf 105563719991326)) (node (lf 6493974569610265067656) (lf 4353710855362368028694) (lf 15906726115) (lf 131957099724906)) (node (lf 119307280507017) (lf 12953452704) (lf 139104933028083) (lf 119307280507017)) (node (lf 725166411895472272) (lf 114912858300559) (lf 8657969217) (lf 725166411895472272))) (node (node (lf 756688309946753158) (lf 62126769446953) (lf 1135028616360984732) (lf 128654538260526)) (node (lf 7748434236364146507923) (lf 66524816023607) (lf 130307900154029) (lf 7748434236364146507923)) (node (lf 10537361547) (lf 127007083520135) (lf 7986896983) (lf 10537361547)) (node (lf 127005875314855) (lf 1080978823360118928) (lf 3293511) (lf 127005875314855))) (node (node (lf 86321394720907) (lf 7084346957107568115856) (lf 531481387455791142) (lf 1572928)) (node (lf 47832447049751) (lf 106115288604825) (lf 1080992568866095278) (lf 47832447049751)) (node (lf 990879889489084556) (lf 15638012103) (lf 136905573990584) (lf 990879889489084556)) (node (lf 15637749927) (lf 14295916693) (lf 105562780467216) (lf 15637749927))) (node (node (lf 96216999387271) (lf 1089971177462849682) (lf 136904835915977) (lf 126458199326806)) (node (lf 118209782145159) (lf 68723839311901) (lf 4501537042520553046066) (lf 118209782145159)) (node (lf 35736342749209) (lf 1053955576194228362) (lf 1056891) (lf 35736342749209)) (node (lf 15772016811) (lf 118761685926038) (lf 117657945423896) (lf 15772016811)))) (node (node (node (lf 13355835527) (lf 11879702699) (lf 14765670554) (lf 126454441230366)) (node (lf 7674638256168252850312) (lf 101717107859607) (lf 130307900334251) (lf 133057014022256)) (node (lf 119309428072601) (lf 1745097) (lf 139104664576181) (lf 119309428072601)) (node (lf 160532187676712) (lf 13893197967) (lf 3350935) (lf 160532187676712))) (node (node (lf 1138699) (lf 106114751783081) (lf 1576312102153994270) (lf 105565330604086)) (node (lf 99516339658901) (lf 106115288719541) (lf 1080994218401956012) (lf 99516339658901)) (node (lf 10671579283) (lf 1035945575865450695) (lf 7986667575) (lf 10671579283)) (node (lf 819750800968704134) (lf 133605092925651) (lf 3211625) (lf 819750800968704134))) (node (node (lf 112710479126669) (lf 63225610018867) (lf 15504007335) (lf 133053792796736)) (node (lf 87421443301511) (lf 9150449853405433594024) (lf 576522881958805552) (lf 87421443301511)) (node (lf 88521357615255) (lf 15638143177) (lf 8389615723) (lf 88521357615255)) (node (lf 12416524425) (lf 16443482325) (lf 126453501706256) (lf 12416524425))) (node (node (lf 96217938911371) (lf 7852171315) (lf 132506789159081) (lf 136353804124246)) (node (lf 7896026202252887867526) (lf 4362592287) (lf 134706483716275) (lf 7896026202252887867526)) (node (lf 35736342732817) (lf 15906480331) (lf 1007735) (lf 35736342732817)) (node (lf 4094042157) (lf 66526426882121) (lf 131951596797976) (lf 4094042157)))) (node (node (node (lf 7305658333200028598407) (lf 11745452175) (lf 1810525) (lf 136350046027806)) (node (lf 12013707411) (lf 101167352135830) (lf 15772246187) (lf 138554706460786)) (node (lf 7969822186296669536392) (lf 56630687948871) (lf 1117027414004367540) (lf 7969822186296669536392)) (node (lf 12081004712) (lf 114912858316945) (lf 3309861) (lf 12081004712))) (node (node (lf 10403045515) (lf 132504104607919) (lf 15705358563) (lf 126456051843126)) (node (lf 954862087519248530) (lf 106115288719513) (lf 1974479) (lf 954862087519248530)) (node (lf 1269907) (lf 1035945575865442438) (lf 4722911483303528431672) (lf 1269907)) (node (lf 1035927981531652230) (lf 14430134419) (lf 3342709) (lf 1035927981531652230))) (node (node (lf 25840603766799) (lf 12282405043) (lf 1908841) (lf 1687630)) (node (lf 118207768879239) (lf 11946770586) (lf 16175177905) (lf 118207768879239)) (node (lf 87971601793166) (lf 1663051) (lf 4722929499900524331068) (lf 87971601793166)) (node (lf 1400875) (lf 4353854988144777773078) (lf 136349106503696) (lf 1400875))) (node (node (lf 113810124955783) (lf 16443154611) (lf 1080992019110232232) (lf 1982578)) (node (lf 3246771085906328846344) (lf 1581121) (lf 134156727894194) (lf 3246771085906328846344)) (node (lf 106113677910173) (lf 15906611405) (lf 974911) (lf 106113677910173)) (node (lf 15906218155) (lf 136903762043081) (lf 105563585773596) (lf 15906218155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18aa351c3bd07d5 0x1892352c5d5045a 0x173a353c22d0462 0x172e35385cb0456) (w 0x83a353c3530635 0x8a418246a980be 0x1ab60d2844e8d57 0x1abe33c84610d01)) (q (w 0x102a358c2310609 0x7bc31546b386a6 0x100418d46b585ea 0xbd417986228d6f) (w 0x1aee0e6829e8d73 0x1af617982af0515 0xc6a35fc3730d4d 0x832360c39f0746))) (q (q (w 0x9a417046c3834a 0x1b1e11583048d8b 0x1b2631b82fb0c1d 0x19ba365c0df07e1) (w 0x19da366c5270a52 0x1b36366868b0a66 0x1b3e29485370c8d 0x1b3c33b852b0c75)) (q (w 0xec12982068d9f 0x67c020807b00d6 0x149c295863e8077 0x191c29a868a80f7) (w 0x5c42ea407b80f6 0x1b46136800a84a7 0x58a2d2c5c10b49 0xa0c29146d381da)))) (q (q (q (w 0x1b5e115820c8dab 0x1b661a5835307e1 0x150236dc4610899 0x116c1f846dd88c2) (w 0x1b860ff85648dbf 0x1402371c4030aa1 0xbdc18146e58a1e 0x1ba6164819e8dcf)) (q (w 0x57a375c0db02c1 0x1dc00546ed8102 0x92418846ef8c46 0x1bce2c486828de3) (w 0x1bd62b48203061d 0x1062374c2cf0dd1 0x1ada37bc42706c2 0x1e432f46b787fa))) (q (q (w 0x10c433646f98016 0x189237ec6f90df7 0x2a37fc64b099a 0x1c0e09b87018276) (w 0x1c16334852b0c71 0xc6a383c233061d 0x100c2a74709884e 0x1c360e7819e8e17)) (q (w 0x18f432782af0d01 0x19b429486808e1f 0x1c4e163829e8e23 0x1c5609c807902bd) (w 0x187a38bc233033d 0x168238cc60d0a56 0x18322cbc1970b2e 0x1dc0af45a185e6))))) (q (q (q (q (w 0x1c76068815c8e37 0x143c2a7471f826a 0x1c8e21986148e43 0xb82392c14105c9) (w 0x1c32393c30b03f6 0x1c362a785510a26 0x1ca6171804505c1 0x2a395c13d02c5)) (q (w 0x1cbe315872d83da 0x58a398c0790015 0x1892399c13900ee 0xbcc31e473585f2) (w 0x14ac32c47378c9e 0x14ac34047398c6e 0x13fa39ec63d0e77 0x4dc0ae473f8a1e))) (q (q (w 0x1d0e287854a8e83 0x1a023a2c5850d01 0x163434047478b16 0x90c18747498c9e) (w 0x1d361b584148e97 0x1a523a7c5550b05 0x182a3a8c60705de 0x18923a9c60f05ea)) (q (w 0x18963a982f705fa 0x2fa3a9c2f70609 0x51e04e83d9028e 0x19ea3aac7230cd9) (w 0x1d6633f87578876 0x52a3adc27d017d 0xbf4108475d8852 0x14cc29686748ebf)))) (q (q (q (w 0x1d1e3a3867c8ec3 0xa7a3b1c25f05c1 0x1d9e069876584ce 0xa3a3b4c5070a7d) (w 0xbbc180476b8192 0x6640ce82d88edb 0x1dc61fc853e8edf 0x23a3b9c133031d)) (q (w 0x12323bac03d0082 0x5ec0ae4777894a 0xfb23bdc0db0ef3 0x67416b477d876a) (w 0x74412742d78332 0x1dfe0e681b8849f 0x10ba3c0c3b309d9 0x954277478386f2))) (q (q (w 0x1e1e0ec835c8f0b 0x57a3c4c27b05c5 0x17042c8478b827a 0x1e360cb80030b32) (w 0x8423c7c5070c3d 0xabc32947918446 0x1e3c31047938d26 0x164c2c880028f1f)) (q (w 0x164e12a82908b23 0x13c22afc4a50abd 0xacc14744f18a0e 0x1e5e1e5842e8f2b) (w 0x17e23ccc2550519 0x105a3cdc2ad055e 0xacc29f479d827a 0x1e860d282128f3f)))))) (q (q (q (q (q (w 0x58237ec07f0df9 0x95417447a380fe 0xacc0c185f08f4b 0x1e9e34082870e1e) (w 0x18523d4c1a50515 0xda43d5c65f086a 0x1ebe28285628f5b 0x1ec625186af09a9)) (q (w 0x183a3d9c5050acd 0x1a9410747b5855e 0x1ee6116820e8f6f 0x1054384c4230e11) (w 0x1ef637d865e8f77 0x1ede2c087b70c55 0x1efe09f83bf0839 0x147a3e0c5810f41))) (q (q (w 0x69410847c387a6 0x1f1e062828c8f8b 0x1ebe27684a30f5d 0x105a3e4c40f05c9) (w 0xf341e247cb827e 0x1f3e15e830a8f9b 0x1f023e8c13d05d1 0xf5c2b447d380ba)) (q (w 0x1f5e282853e8fab 0x176a3ecc3690839 0x8ac318c6310452 0x172c31847db8412) (w 0x15f42b986dc8c63 0x1f76282853c8dbb 0x58a3efc2b30cb1 0x3023f0c07f0032)))) (q (q (q (w 0x306057828107aa 0x10623f1c32707e1 0xef420e47e5827a 0x1fa625284d68fcf) (w 0x14f235dc6bb0375 0x741f947eb88c2 0xf4418d47ed8032 0x5400e83988fdf)) (q (w 0x1fce09b81628fe3 0xc6a3fac34d07dd 0xfca3fbc3d306b2 0x15f43ca47f98666) (w 0x66416d47958b02 0x1ff61ba84168ff7 0x152c2a882830a41 0x2006283853c8fff))) (q (q (w 0x122a401c1a50895 0x118426a448b8f5e 0x1e560d287948f5f 0x152c2a781d908fd) (w 0x201e35d82a2900b 0x10fa404c7d70a01 0x200a405c4cb098e 0x1440a4480d88c2)) (q (w 0x20362be880c80a3 0xc3c18681d105b1 0x203e034815e85b3 0xa8a408c43909fd) (w 0x9a4174481384d2 0x205e2878562902b 0x6942be85810521 0x1f9c05380f69033))))) (q (q (q (q (w 0xd3419c481b883a 0x20761de83ee8673 0x207e21383650831 0x13f2365c6b70d95) (w 0x7642a7482187ae 0x1fd41f948238a96 0xde41c080928feb 0x15e42bb83de904b)) (q (w 0x1ff63fe841c904f 0x160a414c2690a05 0x11c1b7482b8a4a 0x1db2023c417082a) (w 0x13e428f45898b12 0x4f4171476d84fe 0x20be2c78582905b 0xb82418c1890619))) (q (q (w 0x5a42f1483384fe 0xcc41f948358b8a 0x20e60c08160906f 0x205241dc26909fd) (w 0xc7c1f0483d83e2 0x6b416182a0907f 0x16ae2d583129083 0x1f1a421c2fb0c45)) (q (w 0x1e40b147c785f6 0x211e0f886d0908b 0x21261f5801b07dd 0xfaa425c2490615) (w 0x6ea426c8490676 0x213e14e829f0032 0x1052428c0c707c1 0xf72429c37f06ee)))) (q (q (q (w 0xe742694855863e 0x21660e882a090af 0xa7a42dc2bd0539 0x11b42a5485d814e) (w 0x218616082a090bf 0x11fa431c5350b05 0x21962a881cf839e 0x1052433c1cf0541)) (q (w 0x9fc291486986ca 0x14ea435c4fd0a06 0x21b623085270b16 0x1072437c0610711) (w 0xc7c22448718282 0x21d613486b890e7 0x572305c8430c15 0xcc41f54843814a))) (q (q (w 0x2156299885490ef 0xa7243cc2ad0609 0x1d6a43dc29f0032 0xbfc318409f813e) (w 0x1d6e06e88408c63 0xa32420c7a70f55 0x10d4437487d85f6 0x21fe29b858290df)) (q (w 0x65a001c5950005 0x166c0cb45958b32 0x166e2ce81968b33 0xc4a0cbc59f032d) (w 0x16d421b43138b52 0x16762e085a2886f 0x1662001c5c30005 0x170c18945998b86))))))) (q (q (q (q (q (q (w 0x166e2de859a8627 0x1db22cfc5b30b5d 0x14ac35e45a3879a 0x16be00980f68b53) (w 0x201a2d9c04503e5 0xb8a2dac007014e 0xf2c41045bd8156 0x13fc1e685028b83)) (q (w 0x1af6067887c8b87 0x1db607480e30015 0x2042410c04103e5 0x3bc005481184aa) (w 0x72c14e488181ce 0x2216160830c9107 0x160a443c26905c5 0x13b2413c0c7104e))) (q (q (w 0xb440cf48898876 0x31c1ef488b8596 0xf342b3488d87f2 0x224628284ec911f) (w 0x119e2cc85b708cd 0x582449c39307d5 0x15642c1489580da 0x22661528304912f)) (q (w 0x158a44dc5190acd 0x2b42da489d8a32 0x227e00b83f28b6b 0xfc2450c24d061d) (w 0xedc27e48a381b6 0x145c27f48a58a2a 0xdba130c261114f 0x37c1f948a986ee)))) (q (q (q (w 0x165c2dd48ab866a 0x22be09e815c915b 0xb8a1bbc3770ad1 0xcd41f848b18266) (w 0x22d602482e49167 0x22de28b826509fd 0x7c445cc12f05c9 0x106405583c49177)) (q (w 0x22fe054829e917b 0xf142dec0ad0b79 0x230e0f582e49183 0x2ac462c36f0831) (w 0x231e02383c50012 0xc6a464c2690539 0x22ca212c429084a 0xcb41f848cb81d6))) (q (q (w 0x233e160830a919b 0x122a468c4b10ac5 0x105c20c83b306be 0xffc1fd831a8917) (w 0x22ce07788b291a7 0x101620384050635 0x1ffa46ac2d30621 0xde435348d787ae)) (q (w 0x11cc3ff46a787a2 0x22f420a48d9862e 0x236e1698550917b 0x640e68297036d) (w 0x15a246ec3f108ba 0xaec2a648df896a 0x23742a848e18a36 0x12b42b448dd8656))))) (q (q (q (q (w 0x239628d856691c7 0x9ba473c4ab0ad1 0x23a617082e50152 0xa8a475c4c30881) (w 0xb142a848ed84ce 0x482478c47111df 0x97c0cf48f38052 0xa8414f81af11eb)) (q (w 0x9a40f582e091ef 0x23ee1e1850291f3 0x234a47ec427102d 0x159a47fc3bd10a6) (w 0xde418d49018a1e 0x234c47f88fc9207 0x23fe02a808e91fb 0x205a482c4b30ac9))) (q (q (w 0x1c2440bc31b0962 0x9a442749078776 0x242e00280f09213 0x2012486c1d508fd) (w 0x6ea402c3170a32 0x1592487c47508da 0x226c18d4911895a 0x1c2444e831a9227)) (q (w 0x15ae2d1856a913b 0x1352057c0b5015d 0x1534185845f0446 0x24560c5830c816b) (w 0x13f248bc1411079 0x4fc20e49198a22 0x1f242b3491b8786 0x247e12a84f2923b)))) (q (q (q (w 0xcc41f880a710ed 0xf94433854c9243 0x12da491c823058a 0x1adc45149258632) (w 0x249e071815c9147 0x153a494c5610a95 0x2b41e2492b8a36 0x24be1688550925b)) (q (w 0x1592498c78107d5 0xf4c29049338406 0x136249bc54d126b 0x1c3c29e493988be) (w 0x24f6053800a9277 0xccc1f8493f8032 0x250e0f682e49283 0x10724a2c1df041d))) (q (q (w 0x251e1df83f3072a 0xba24a4c2b50c8d 0x155c2af494b83e2 0x253611583028abf) (w 0xb924a7c13d0839 0xf2427e49518266 0x3440b1495387a6 0x9941704955826e)) (q (w 0x91c167831092af 0x256e164830c92b3 0xb8a4aec241061d 0x144c27f495f84da) (w 0x2a4170451384ca 0x2514174496185ca 0xe541c7835c92c7 0x1c24213841d06de)))))) (q (q (q (q (q (w 0x9a433f438f882e 0x2a4b2c555072b 0x4c1cc4967807e 0x2a4b4c3330ff2) (w 0x25b609f896b8282 0x1c2420b496f883a 0x25ce0d0821092e3 0x1eac26486dd0cf1)) (q (w 0x22043aa49758566 0x15e42be848a92ef 0x25e6051841c8917 0x1eaa46bc8d70a95) (w 0x9fc137497b898a 0x25fe448854a92fb 0x13624c0c1410831 0x4c00549838462))) (q (q (w 0xf4420b4985814a 0x1fe41c9896e930f 0x25be3d5875507e6 0x2c4b486a71091) (w 0x1d5420880a30282 0x17c24b4c96f0f56 0x1adc4bac68112ea 0xfac31e83f511a6)) (q (w 0x10741b5839312ee 0x12fc33e87550ffa 0x2a1c9c96f0f56 0x25a41c9498980d6) (w 0xfd4469897492d3 0xd8431e884901be 0x1d3420a89770016 0x25bc1c980a312d2)))) (q (q (q (w 0x1eac3aa84bf0cfa 0x141c2b386828727 0x19fc340886d0a0a 0x1d541c983bd07ea) (w 0x25a63d584c90cf2 0x15e42be88910acd 0x13143ac867f0766 0x132433c8393077a)) (q (w 0x1232448c7550f56 0x15cc26a844b0416 0x18ac105c5790afa 0x13143ac867b099a) (w 0x19e43aa8393077a 0x12324b7c7ab0992 0x14242d5859703c2 0x118c27984ed04ee))) (q (q (w 0x1a0c252896f08ca 0x25a446983711122 0x19fc1d985790afa 0x1d6433d84cd0c56) (w 0x1d541c983bd098a 0x9de3d584c90cf2 0x19f2231c6af09b1 0x1eac13b8465897e)) (q (w 0x12364bf868084ef 0x5044bb863d101a 0xecc2bc857d06aa 0x18ac1c983bd0cfe) (w 0x1d543d5832707e2 0xe6400989668a13 0xc9c1f885090b57 0x1d541c983bf0f56))))) (q (q (q (q (w 0x1eac1f485aa8a13 0x16ae3aa8393077e 0x16ac1f8833312d5 0x9dc3d58419077e) (w 0x18f22d5c7550726 0x17c0a089770f8a 0xe7c1f885d50d4a 0x142418d85ab0722)) (q (w 0x19f433c862b0eb2 0x132426684c50832 0x18543d58581097e 0x1d541c983b5077a) (w 0x15f4279439184ee 0xe421cfc3b30af2 0x200a1c6c7ab071a 0x117c33c862b0eb2))) (q (q (w 0xe341ae84c9099a 0xfc44bb800f0c7a 0xdac18d800b064e 0x9dc1c887ad06c2) (w 0xed41df87ab0afa 0x9de3aa8393077a 0xe360ef83930f92 0x1c2419387d30731)) (q (w 0x132433c84cd0c56 0xe4c13b840d0f56 0x1ddc34143918eaa 0x19f42bc838d0722) (w 0x19ea1c6c7ab097e 0xe363d5838d098a 0xb144bb85610075 0x15441f8854b0582)))) (q (q (q (w 0x117c35788d311c2 0xc9c1c9840f0dee 0x1d543d582770e12 0x15f4225403b8cfa) (w 0xe4c1de897b0eb2 0x13ca1c8c6790eaa 0x78c2cb800304b2 0xecc2bc857d03c2)) (q (w 0x25ec3ac867b0cfe 0x68c3aa8393077a 0x2622001c679034e 0xe4c1df87ab00e2) (w 0x16c400187b70eaa 0x69c22483210b5a 0x19f4315803b0722 0xe6425f84cd00ba))) (q (q (w 0x15f43848341064e 0xe3431e83850e46 0x19e41de897b0eb2 0x9dc20687ab0992) (w 0x19ea001c7550726 0xef44bd87590416 0x18ac33c87550726 0x15f448f82a28077)) (q (w 0x148449141a38af2 0x68c3f881bb0336 0x1abc46b83e507fe 0xed41d9803b08be) (w 0x1d641c6863d0cfe 0x12942688679077a 0x25ec33d80030d06 0x9dc20687ab0992)))))))) (q (q (q (q (q (q (q (w 0x1eac23283930eaa 0x1aba001c7ab099a 0x15f42b984d912fe 0xe6c33f83b30af2) (w 0x19f435283550d4e 0x13143ac83a30742 0xc6c2648679077a 0xed413b800306f2)) (q (w 0x13343d587550726 0xdcc1d640038f56 0x68e4c3831a8077 0xa320d3c0e50fe5) (w 0x3ac00541e3855a 0x9663c580028417 0x240a13bc0a50015 0xc8620e84190796))) (q (q (w 0x118a1a0c43b089d 0x21e4327438d8aa2 0x57c07587008723 0x1ef400181a702c2) (w 0xe8607287408727 0x1dc03e83a38016 0x13663de80030726 0xfbc284c34d0675)) (q (w 0x2c1df85ab87e6 0xc03b807d02b6 0x133426c87bd0996 0x1544357844c8b63) (w 0x15f40d081bd039a 0xe74183838c837b 0xc2b981850baa 0x130433e865f0996)))) (q (q (q (w 0xe4411184cd09b2 0x1240de82210446 0xfa41f3834f083a 0x16042b9831d0676) (w 0x130433e84cb0cf2 0x36c2f884d902ca 0x4ec0b180ed0c7a 0xc2d881a70016)) (q (w 0x13ca0dec4cd0f7a 0x10ec2bc857d0f4a 0x132c33c84c70cf6 0xfac33f83b303da) (w 0x69c005813b0d46 0x13343de80030b62 0x1e9c36e41bd837a 0xf943fe88d30d02))) (q (q (w 0x3b431e81bd07ea 0x19e4005813b02c6 0x1364260867d0996 0x13343de85b1034e) (w 0xef428141bd8006 0x13f413f85028677 0x7d43c6438d877a 0x6f4075872a8723)) (q (w 0xc26687bd0b62 0x15f42c081e2837b 0x13663f4868283c7 0x64a0d1c7fd0345) (w 0xe942ea44f3822e 0xe9611582290cfa 0x16c62be8581051d 0xb9236ec13d0005))))) (q (q (q (q (w 0x1c8e00587018082 0x574072839301d6 0xc09e80030f7a 0xe5e1cb841c8727) (w 0x2c381815d014e 0xe4c12c807900fe 0x4c39842598006 0x1cc6072815c8727)) (q (w 0x57a3a0c0e50015 0xcac18d413b8276 0x1d6609b815e8eab 0x1a9411581850c9d) (w 0x6f431582590006 0x1e3635788008eef 0x1eae36e81630005 0x15443d6c45f09a9))) (q (q (w 0x1edc1f2841c8f6f 0xac41548597094e 0x3ac00585f106d6 0x1e9c3d580e501b6) (w 0x1b7412c8573054a 0x55421b86830eee 0x10de1ed83850006 0x10dc0b180c30b61)) (q (w 0x18ac36e8003034a 0x1b74369863d037a 0x16742ca44378006 0x16761158878894f) (w 0xfa41da87830731 0x2a2d8c419083a 0x1b4c31e478386d6 0xb8a3d3c0030dba)))) (q (q (q (w 0xd5424647b784aa 0x19ec38487950876 0x131431585f10cfe 0xecc1f283e90732) (w 0xdac3f38419083a 0x1b740de85790afa 0x36c06187a7086e 0x394075800b0006)) (q (w 0x1b7400181630006 0xb8c12a81e2886f 0x15920f1c17f0c9e 0xb8c25b826f04fe) (w 0x78c2d882e503d2 0x10741f4839906f2 0xdac3f38419098a 0x1324005863f0be6))) (q (q (w 0x69c06180db01d6 0x1b74369825902c6 0x78e21b84d10006 0x119221bc2430615) (w 0xd3c1f841e383c6 0x6f4267448d86ae 0x1b76420828c8b63 0x9640ab88b50839)) (q (w 0x1eac07280eb0016 0x11bc36e47958006 0x9642be858108ba 0xc076863d0186) (w 0xef422187ab07d2 0x78c3ca83b50636 0xc542a7848083c7 0x19e422e81e3097a)))))) (q (q (q (q (q (w 0xb940f884431032 0x66c13d827f036e 0x6f4315825504de 0x18f412c81570186) (w 0x394075800b01da 0x1eac1f483e50006 0x55c1718795077a 0x6de3d5800304b2)) (q (w 0x14220f1c7c10c79 0x14261f983ef002e 0x964001815b073e 0x19fc33c843b036e) (w 0x9640db81590f6e 0xa8c0f1439f8006 0x10400580150dbb 0x17412a82e903be))) (q (q (w 0x19e40de862b02b2 0xc0ad8509077e 0x1b723cac1b704b2 0x19e40de862b00ba) (w 0x104005801503be 0x6dc0ad8509077e 0x78a36ec2590006 0x19e40de862b00ba)) (q (w 0x1da434041e3836e 0x97c152819f058a 0xfd436e81e30542 0x2c00a801707e2) (w 0x15cc0ef804103d6 0x1a0c33f83bf0afa 0x14241de839f0cf6 0x6dc12c800302b6)))) (q (q (q (w 0x15e42be84f083c7 0x1e54341867f0766 0x6dc0ad8509077a 0x1282278c00304b2) (w 0x15e61b2841906fe 0xc6c469848d0ffd 0x78c27886810af2 0x19ec22083b502b2)) (q (w 0x56c28483bd073e 0x78e0db82590006 0x9640ac84270915 0x5c391439f8006) (w 0xefc0ac88d307e2 0x964001815b0a12 0x10ec1cf4441836e 0x564220881f0cf6))) (q (q (w 0x14241de867f0cf2 0x6dc12c800302b6 0x168c2b2439f83c6 0x110617282e30926) (w 0xe7c0f181590b62 0xc0db815b0a12 0x168c370448b84b2 0xb94171804103e6)) (q (w 0x78c1cf848b0976 0x56c0ac81bd0a12 0x78e12c8003036e 0xcac0d1439f897a) (w 0x1be20d1c3f307de 0x25cc22e448b873a 0x1604384848d0656 0x6f4315822d00ba))))) (q (q (q (q (w 0xe7c33e80690baa 0x78c26184430832 0x56c0ac80430fce 0x136412c8003036e) (w 0x78c2b984c30cf6 0x122c0de862b045a 0x1400480690baa 0xc0db839f0cfa)) (q (w 0x1366115820e8917 0x110c25287ad08b9 0x15cc34184c30cf6 0x8b400b8015077a) (w 0xefc005806d0baa 0x5640ad81e30346 0x6dc001848b04b2 0x6f4315839f0cfa))) (q (q (w 0x1c241bb8418873f 0x110c22e848d0636 0xe7c2618017002a 0xef41da83bf0016) (w 0x5640f1848b0346 0x96400181b702b6 0x5644a3800a83c7 0x1fc03c825902b6)) (q (w 0x1e600181b703c6 0xf120adc1bd0c55 0x21c420c83cb110e 0x6de071876d06d6) (w 0x21c41e283cb0831 0x6de09e81b6837b 0x78e002800901ed 0x9da12cc76d02c5)))) (q (q (q (w 0xe7e150829d01d2 0x24fc00580ad053d 0x105c1b5839f0fc2 0xc09e87bd0832) (w 0xa640b1448b80f2 0x8440ef805d05d2 0xf12278c1a1041a 0xdac43885738796)) (q (w 0xa741cf80e304d2 0x1ef424584f10542 0x56c3bb8079027a 0x58a245c5810006) (w 0x1ef413382950dfa 0xb8c03c8003027a 0x122e001813d0916 0x1be409e80ad072d))) (q (q (w 0x1bec00187bd00fe 0x160402e896300f2 0xc09e877702b6 0x20642648678872f) (w 0x58c06182e304aa 0x4f4245863d072e 0x56c03c87bd0006 0x69433c40038cfa)) (q (w 0x1e425f87bc82b7 0xeec4b840038006 0x223c4b840798636 0xc0a1cbc3170846) (w 0xd3c19e448b8452 0x15f61a6833c89e3 0x20ea2c0c43b09dd 0x124c48e45b18a1e))))))) (q (q (q (q (q (q (w 0x1b7628784fd0aca 0x1bee2c7839d1305 0x1bf632187a10d0d 0x1da603180670b91) (w 0x1da4308805f0ba1 0x1dde41284188ed3 0x193a3cac05d0ed2 0xc7c1c444d989b2)) (q (w 0x7543ca84d88f4f 0xd5c18d847f03b6 0x172c10744d992a6 0x189426c862a8f57) (w 0x189431587950dfa 0x7540ed89530636 0x1dda26cc35708fe 0x834109863100ba))) (q (q (w 0x190c32a8687034a 0x3ac06b84088c63 0x1eac31846fd86ae 0x11fc0ea81db0636) (w 0x58c036805d06ae 0x18c631589530dfa 0x1ae635c87350c6d 0xd9426284d90c62)) (q (w 0x7bc16e88470616 0x254c18d854903be 0x13fc1ab847f03aa 0xbf417c860c89b3) (w 0x1bf60ad863c8c63 0x254c1ab85790635 0xbbc11586e68af3 0x1a0c301864f0b0e)))) (q (q (q (w 0x1d7a177c67d0c2a 0x14dc1ef46e78456 0xbbc31543df819e 0x131c36e813d0266) (w 0x13642bc85490616 0xbbe1ab847f03aa 0x94e32782530c29 0x4f425083830132)) (q (w 0x76c177816506ca 0x11fc0ea85790616 0xd5c18d84d90a92 0xfd442a42ef92a6) (w 0x15e6262865e89b3 0x18aa39ac7a90c55 0x14d439a877785f2 0x19e42bc84d90c76))) (q (q (w 0xecc12a83bd098e 0xbbc2a68003054a 0x1282177c4ff09fa 0xd941bd832105ba) (w 0x131427f83530756 0xbbe25d84c305de 0x13f226cc5330d79 0x104c1724735877a)) (q (w 0x1eae115864a8f2b 0x18f433684d90c29 0xb9409e82a50cf2 0x67c0f584c30e6a) (w 0xbbc2a7882304f6 0x183a177c4ff04aa 0x1bfa26cc64b00ce 0x1c5a3dbc2fd05ee))))) (q (q (q (q (w 0xbec31e47bd846e 0x60c30a82bf0f83 0xb2438b47c9861e 0x182a38bc7c9059e) (w 0x4f4172460b8c62 0x67c0fd860b0c63 0xb2415f87c90e2e 0xbdc2d04717859e)) (q (w 0xf5c28f45a18d92 0x1f262b486c98aca 0x9a430e878f0a79 0x1f4e30f857f0aea) (w 0x1f862bf85750a79 0x14143c784ff0c39 0x187c23087d30fc2 0x134c1ce85c88c3b))) (q (q (w 0x88401f800b00de 0x15d42b284a30406 0xb9414987dd0c22 0x118430e82e112c2) (w 0x130440586170c36 0x67c0f384cd0996 0xa942bf85750c3e 0xb0c16382b90c4a)) (q (w 0x67a30ec7170b42 0x15d43f5478f83ce 0x132c32847d38afe 0xb1c32c82a50fa6) (w 0x187417b85a10c4a 0x132c31247dd8e2e 0x1bc42b85ce8fe3 0xfc2b2800b0946)))) (q (q (q (w 0x118449982210f6e 0x1f7428287f10ca2 0x25841728293033e 0xb1c32c857505c2) (w 0x168415c82c30f1e 0x1c5c30e82f70c4a 0x1184260865488c3 0x1c5c30e82f70c4a)) (q (w 0x13fc2e186d488c3 0x141c41d86568dab 0x194432a87d30a0a 0x196c26584c11016) (w 0x187417b865908c2 0xa9431285a1058e 0x1f400544618e2e 0x189609e84608c3b))) (q (q (w 0x160230ec0770c39 0x1c5c32746578a0e 0x5404081ba8e2f 0x12b436488e28f6f) (w 0x1f4e0c088948d93 0x10743fe808106dd 0x1f563ea851e8fbb 0x12da3f8c0270235)) (q (w 0x15940f9837f0982 0x159a3f9c6e10ace 0xb8a3ffc5a3081e 0x58a400c8ed0526) (w 0x18740b1480380fa 0x18aa30ec80108c2 0x187630e871705ea 0x18f2400c21f05d1)))))) (q (q (q (q (q (w 0x187638b82f30c3a 0x34408486ef02bd 0x118430e80d901ae 0x187638b82f305ea) (w 0x1872377c27b05c1 0x1f5428e461d8c4a 0x14240d980828a3b 0x1c5e41b87b68c4b)) (q (w 0x1cc23dbc80b09fd 0xf042d54731824a 0x203611e830e8fab 0xdba060c0c107dd) (w 0xb9240cc41d0ffa 0x3ac4014837843e 0xefc3ee81a69083 0x7b409e88410016))) (q (q (w 0x6c415147dd83de 0x1f763ee86309083 0x2a423c15905c9 0x22ba42ac06900da) (w 0x1f7435c80ed108e 0x211c09e86d2908f 0x2a423c7dd0d72 0xa8a42bc041002e)) (q (w 0x4e416e800b0fda 0x3b41f988570da6 0x1c5c0be8624911f 0x23b40608163039a) (w 0x2409a83a104ce 0x306076888f000e 0x1f7435c88470b7a 0x10940a846258c3a)))) (q (q (q (w 0x67c0c983ff03fa 0x193a38bc61d05b6 0x1c5c0cc81f30d6a 0xf24151827b017a) (w 0x215c00583f1002a 0x5740b1804110aa 0x1ae442380c101da 0x4f4312861d0fba)) (q (w 0x189600b81628183 0xef435ac26f05c5 0xb2c160813d077e 0x224c1b747178182) (w 0x18c4461804911a6 0x211e09e841d0ffa 0x215e13b808302c5 0x211a312c0eb0c49))) (q (q (w 0x1c5e060888b0e2e 0x1ad2423c1e905c9 0x223e1de86b58f12 0x107431880490015) (w 0x104369888e9123 0x4f431888910016 0x18ac17c863c911f 0x1dbc26281f29123)) (q (w 0x187417282e304ce 0x3940b180830012 0x1f744478009026a 0x30606081850e2e) (w 0x1b540da849d087d 0x223e134881305c2 0x18941f883f50a7d 0xa942bf8575027a))))) (q (q (q (q (w 0x2244447867f0a0e 0x1a0406080eb0fba 0x1fca447c6830e2e 0xb8c1f984410b46) (w 0x223c09e86310c4a 0x1c5c060800501d6 0x110607588ae8183 0x1c5e09c870102bd)) (q (w 0x223e25d84bd087d 0xba2220c0c10881 0x206c137489384de 0x10c30e878905d2) (w 0x574076815f0082 0xe84220800b0272 0x261417140c18182 0x143c2b2444182be))) (q (q (w 0x25c1be805a8c3b 0x4f4305481b811e 0x57438b8440915f 0x1c5e457860b0883) (w 0x22be38b807d0f15 0x12da45ac2170ddd 0x15940f788d786fe 0x118418649038ace)) (q (w 0x168448ec5e908c3 0x11842f2491f915e 0x168448f82fb08c3 0x11842d048af915e) (w 0x118417d891c88c3 0x29c40c44618b42 0x7bc48fc15d123b 0x4d4040807705d2)))) (q (q (q (w 0x20413b815c8103 0x1c5c03b800b026a 0x2a040c8af08c2 0x20445784610276) (w 0x20623080810eb2 0x1f40ae87dd01ed 0x57c04080fd0e2e 0x11863ac8081827a)) (q (w 0x118404081351001 0x2448f44618e2e 0x4d442184608eb3 0x1f0430a40818102) (w 0x20418785a0826b 0x1f061e1850088c3 0x20062b288d70acd 0xc342d048438506))) (q (q (w 0x22d438b48af8102 0x2042d0830f115e 0x22bc3de8460915f 0x20604085a10e2e) (w 0x11861f7884901e1 0x6ac2d0c06f0441 0x1c242b442398472 0x153c1ab81ce8e2f)) (q (w 0xc5c43248af8a9a 0x2196457852107a6 0xebe1d783150761 0x46a1d8c3190759) (w 0x10ac0c748b58056 0x247e28d856491af 0xc6a491c2d10615 0x4cc20b49478752))))))))) (q (q (q (q (q (q (q (q (w 0x1126296844892c7 0x15240ec83570901 0x12063a2868283b3 0xa722a4c6f30c9d) (w 0xfe42f446f38582 0xb042a847458c8e 0x1a041fc85f092cf 0xc2a4b7c66d12d3)) (q (w 0xd3c42649738432 0x8cc185497587d6 0x25ee15f830c92ef 0x25fe1248243033d) (w 0xc324c1c26305c5 0x91c0cf498585a6 0x19c31c49878482 0x26360c4895a9317))) (q (q (w 0x26124acc18d12b1 0x161c3f449858312 0x157e2c3855e8fd3 0x1f4a1efc43307bd) (w 0x3bc42047d381ae 0x1b260ce86c89083 0x1d622cec2f30b39 0x16144154137826e)) (q (w 0x1d66219888c8b0b 0x21e2446c2f5041d 0x10cc428487985e6 0x263e218883e90a3) (w 0x209a4c8c2f50d8d 0x1c07c44338866 0x109c47340f581ea 0x16762c7859c81f3)))) (q (q (q (w 0x263a2c2c5550b09 0x163c4c848278a66 0x263e0ff84b691cf 0x13fa4c8c76f0615) (w 0x227a4c9c5c30a46 0x133431c489f8026 0x265e15b830a932b 0x266615e82b7033d)) (q (w 0x266e335831f0d19 0x22ba4cec0130541 0x2ac281499f8366 0x38c45f89268157) (w 0x26860bf830c917f 0x1532456c8ad08d1 0x6c400549a388da 0xe7432f49a5873e))) (q (q (w 0xadc3de49a78baa 0x26ae060829e9353 0xd24d6c3cd07dd 0x5140c7403586b6) (w 0xe0e1c1805a935f 0x233a4d8c29305c1 0x28c17149b38486 0x26de2d982e2936b)) (q (w 0x1f3a4dcc19d0ec6 0x38414f49bb8492 0x26fe13486d4937b 0x10fa4e0c4b30ad1) (w 0x15a24e1c993035e 0x147448249c5881e 0xbf430a451d8966 0x2726260862b138f))))) (q (q (q (q (w 0x23221cec39d0fd1 0x1352484c9090396 0x26c411049cb894a 0x67a4e6c03f1363) (w 0x274610e89cf8ec6 0x274e34d85070d2d 0x1d8c4eac2150615 0x166e2cd85a693af)) (q (w 0x169e16882370615 0x10624ecc3bd1091 0xdb443849db8266 0x22e60f688b893bb) (w 0x23d2475c8eb0941 0xc2a4efc241048e 0x6414f49e18396 0xa7a4f1c2691192))) (q (q (w 0x279600c81ad11ea 0x67c47a82bb0539 0x27a614184fe93cf 0x1fba421c19d1085) (w 0x27ae1f783f3069a 0xb824f6c25505c1 0x103c27e47858f0a 0xef444f49ef8ace)) (q (w 0x1f24492851e93e3 0x214c25b49f39002 0x27d6263880090a7 0x27de28c83d10a9d) (w 0x15424cec0151339 0x14824fcc35506a6 0xb824fdc26904be 0x267400549fd84ce)))) (q (q (q (w 0x27cc10187c893ff 0x280e051800a9403 0x259a502c0e7053d 0x281e23a8937926e) (w 0x1842504c0ef0541 0x24d42a84a0b863e 0xb442388a0d8a9a 0x1dae159876a941f)) (q (w 0x24d429083cd1091 0x132c24981f28a43 0x1243f34a1183fe 0x79c4b04a13808a) (w 0x285e15e819e942b 0x286633081a50c71 0x13842a6851b033d 0x212e425830b0486))) (q (q (w 0x67a50dc50f0a99 0x212c16882cb0966 0x287e445884a943b 0xb4c0c783a90e11) (w 0x15942a284e50e96 0x287c1218a1d1096 0x2b440c4a218856 0x4f40f482e30d6a)) (q (w 0x12ec25f8a210c62 0x287c30e884b0582 0x14d43444a1f943a 0x33c06285ee9443) (w 0x287450f85688bdf 0x17a4063863a943b 0x5b42ea40c78bde 0x191c0d2868a8bdf)))))) (q (q (q (q (q (w 0x288e0018582943f 0xef43fe89eb082d 0xd3c1ab86a2944b 0xd2c1a986a2944f) (w 0x28ae21a838a9453 0xe42516c0cf051d 0xe46108820d0072 0x2042517c185061d)) (q (w 0x14f42d4844b0a0a 0x28c60d2876a9023 0x14cc31e80ef0cd9 0x37c0054a338a6a) (w 0x146c3a44a3581aa 0x38c4d24a378a92 0x28e6033865e934b 0x1d3a51dc0670ebd))) (q (q (w 0x8a43a94a3d8006 0x290603185d4947f 0x1952521c2f70c29 0x1b122e5c7db0b96) (w 0x12740f947db83d2 0x6743fd4a459016 0x291e09484408ff7 0x834108803903c9)) (q (w 0x496092871c8073 0x1f2a0f2c1f10e49 0x1cc0af471d8786 0x49e093880e9493) (w 0x1642407c96f0a7d 0xa9443e40cd819a 0x292e10081488b23 0x11aa3f5c58b0fd5)))) (q (q (q (w 0x113e225844f068a 0xc32066c0cb0199 0x19c109446b8596 0x10f621e86dc949b) (w 0x135c26a834708d1 0x184a0fbc1f703f2 0x110c22e41f9818e 0x17c3dc44698986)) (q (w 0x251e1d389468f73 0x293e457827f10c9 0x19d2528c2830ac9 0x34c00546758a4a) (w 0x286c1ab890c81a7 0xd5c2a7490d8e42 0x294e470851b08fe 0x14f42a083c70a19))) (q (q (w 0x143628d8800878f 0x22f247dc26b11f5 0x1a7245ec5190922 0x54252ac5290a5e) (w 0x7fc1724a5783fa 0xbc62cd82f094b3 0x166e2ab85550d21 0xbba356c31f0d59)) (q (w 0x1af252dc4f909f6 0x11e42a84a5d8a6e 0xd6c0194a5f8636 0xc2c0fd82e486b7) (w 0x298e2ab864894c3 0x18fa532c5870cf9 0x1022533c5370a66 0x153c2a683d106ae))))) (q (q (q (q (w 0x262e4c5860c94d3 0x25263cd89490bd1 0x1e6e3cd87df0bd5 0xf6c06380c90bc9) (w 0x29ae23685508fbf 0x179e2f582f50bcd 0x67a35ec2af0d79 0x1b1a536c2450496)) (q (w 0x25141704a6f855e 0x26de4db82e0928b 0x29c62ef82af0b99 0x106c024849903e5) (w 0xb8c2b485a314b2 0x254421581330ace 0x12424c88a894b3 0x93e12785509153))) (q (q (w 0x213a539c0670421 0x23d41714a7591ea 0x29e609f800a94ef 0x28ea446c1df1119) (w 0xbdc18282898512 0x199e292866685ef 0x29ba479c2c311e5 0x14a435e4a6f8b1a)) (q (w 0x1ca443d800a8d7b 0x21ee096800a8e53 0x13c0484a7b825e 0x27ee4fd854e94fb) (w 0x16a630b81a50b51 0x2a53fc3810121 0x19d433b4a81836a 0x2a0421f467594aa)))) (q (q (q (w 0x1a6c2ab868e8cef 0x1ab629b86ac94ab 0x18ea540c26505c5 0x18ee533866f0a6a) (w 0x1d84337852f0d11 0xc0e17a83028ec3 0xc6a541c42b0ad1 0x201452f4a8588f2)) (q (w 0x2a1e2c982e094bf 0x18fa544c1fb033d 0x1912545c5310a5a 0x67a510ca8b1442) (w 0x2a3e4f98a8d8492 0x19fa548c5590d29 0x200244bc67b112e 0x155c3104a93833a))) (q (q (w 0x269c3f44a958c32 0x66c0ce8250952f 0x2a6e29686849533 0x2a7630581830101) (w 0x18520b4c1690c05 0x42c1504a7394e6 0x2a865348566953f 0x2a8e2f485350be5)) (q (w 0xc42517c241145d 0xaf43784aa58316 0x19cc29486988de3 0x2aa64e38582954f) (w 0x221a555c2410611 0x278c14f80f30146 0x29a44804aad84d2 0x2a0c0c74aaf8a1e))))))) (q (q (q (q (q (q (w 0xc3418582410406 0x14760ce851c9507 0x1a7a558c0131025 0x160c2cdc59b1522) (w 0x2ace4ef884e9523 0x2a0c42789df04a1 0x24b2541c2c1119e 0x10ac4b182e3072e)) (q (w 0x16aa1cbc18f0266 0x24b615083f3003a 0x21aa22dc45b07e5 0x91c0c7486b92a6) (w 0x258e1838a4a92a7 0x102a22cc45907e5 0x270c42d4a4b8632 0x115c21f49c38336))) (q (q (w 0xa7c40982c1137e 0x149c3444ab584d2 0x14b434e46898a4a 0x177429285de956f) (w 0x1a6c2c286969573 0xb044d98a748d37 0x2af625d859a9577 0x1a263448ab70d15)) (q (w 0x1a624dcc25f1371 0x66c503469b8d36 0x149434c4a07857a 0x19a255fc697156f) (w 0x91c18546678cce 0x2b0e29686869583 0xcc41f84ac58d2e 0x2b1e54d86908663)))) (q (q (q (w 0x102a499c9331001 0x2b261f783f3069a 0x213a457c50f115d 0x147a4f0c29d13c2) (w 0x2a28fc7c3135a 0x67c2da82bd13c6 0x23e424e82611052 0x9a41718045099e)) (q (w 0x7fc4e242618d8a 0x147c4f58566935b 0x2ace1238ab2938b 0xa7c15081cb11e9) (w 0x281c55d4acb8616 0x20a44d682e2959b 0xce24d6c2690d8a 0x94219cc01b07ce))) (q (q (w 0x20ac34f4acf8406 0x20ae23689668d3f 0x6ea568ca99119d 0x274c2c04ad3803a) (w 0x23524e9c6970d1e 0x1c8448688af153e 0x1c2448048af857e 0xafc50d88af08de)) (q (w 0x67a425c2bf1096 0x9a426187271372 0x2aa2457c8c9035e 0x10dc53a4a1b8b36) (w 0x2a7e4fc871694eb 0xc2c25e824914e9 0x259c0858aca95ab 0x19ca56bc2bf061a))))) (q (q (q (q (w 0x180256cc6870a66 0x133a300c6050a66 0x2b4449b46058412 0x2b76034813a95b7) (w 0x2b7e00581b5073d 0x1392570c0e91129 0xc544fc8ae38972 0x242423a870d0812)) (q (w 0xb0455d89b30de6 0x264c2e180ed01b2 0x12ec4dc888f156a 0x2b32572c269097a) (w 0x4e44224acd897a 0xd60ed803495cf 0x26aa102c2050705 0x8242e5438381da))) (q (q (w 0x1f7e14387de8b97 0x1e9a35cca9d0d71 0x287428e44318862 0x49e0be81268f4f) (w 0x28b20bec0a51369 0x14a43b849ab8a6e 0x26d60cd8a0e8ee3 0x1eba507c58f0d8d)) (q (w 0xbd4355458b8b16 0x1ebe50e8a068d57 0x1f023b5c52b0ed5 0xbe43e247c184da) (w 0x281e0b88a3e8f8b 0x7da516c2f914dd 0x10d42c14195832a 0x10d617c829083ef)))) (q (q (q (w 0xb9249bc2c1126d 0x149c4e94a3f8822 0x1bae0c186ea93a7 0x275a4d5c2fb1355) (w 0xbf40fb49d7856e 0x274e52a89d283ef 0xec2537c0430379 0x55c17143b1862e)) (q (w 0x2ad254ec269053e 0x266447c82e302ae 0x1a1a54ec269153a 0x23124e9c69913a6) (w 0x20641e283cb0632 0xe7c024841c8633 0x72c0ea854d0f9a 0xb8c530819f04ce))) (q (q (w 0x231609e830b05ca 0x18c4574c1ff033d 0x2bb654c8a0095d7 0x20b2577ca99132d) (w 0x1e0c20c4af184d2 0x2bd60fd81f295e7 0xc324bdc97b12dd 0x4f45304af7856e)) (q (w 0x2bee0768acb15f3 0x58401f88bf13fd 0x19ea4ffc0ed02ba 0x1abc29d4afd894a) (w 0x1a9454b453b8d02 0x19ec2648a978412 0x1a0c283853b0986 0x19fc0c2853b8d02)))))) (q (q (q (q (q (w 0x60c388866d12d2 0x197a57fca9d0cfa 0x30c33684bf107e 0x29be0048a6e907f) (w 0x58c1ee83b31032 0x12fc32f831f027a 0x19e425d883f0cda 0x60c4b48711097a)) (q (w 0x2bfc5728aff0cda 0x55c172483f8412 0x2bb410184931596 0x61457787c90616) (w 0x2b9415e8aea95cb 0x8240c28aef0f92 0x26e44dd819e95cb 0x82457284bb0a3a))) (q (q (w 0x269c231483f907e 0x20fe578883e88c7 0x1d3e341874f0cfd 0x20fc572c9c70cea) (w 0x23e44cc8aac95d7 0x160c34185570cf6 0x2bac41f8711138e 0x19f4352875e95d7)) (q (w 0x19ec14e84bb0342 0x17c2c1855712ca 0x2bac15f818d0baa 0x82438886150d06) (w 0x185a575c83f138e 0x155c2ec4a0b9416 0x20fc30a4aed8bc2 0x7fc54787ce95e3)))) (q (q (q (w 0x1f3e3e482e515d2 0x225e41f89c7112d 0x2a6433e87b10f91 0xafc1858ad50446) (w 0x2bac41f8209072e 0x214418f85788f63 0x1ec40c6896f0be2 0x225c57884c30cf2)) (q (w 0x130c33c47b18cda 0xafc407483f8cf6 0x7cc2828727054a 0x1b1417180450fe6) (w 0x1ec4104868104d2 0x21442f847b195d6 0x21ba407c66d12de 0x203c0c685d5134e))) (q (q (w 0x20fc33e865f063e 0x1ec424184bb098a 0x1c463888af10cda 0x2b6c25286a50f59) (w 0x1a0c1608acd0cfa 0x1c440c2867b0412 0x19fc34185551552 0x269c35289388f5b)) (q (w 0x12ec262867d15b6 0x15e23d8c2c10412 0x1ec40c2861503ee 0x1c4434185550f5a) (w 0xb0446247ad8cfe 0x19fc33d85591552 0x1c443d68a1d15de 0x18c21847b18412))))) (q (q (q (q (w 0x20fc32f89a7101f 0x17543d88483098a 0x1eb450e867d0cda 0x91c54147b18e22) (w 0x156433d84c30616 0x6140c689c70b06 0x19fc3d68a1d0f62 0x1eb638882c10412)) (q (w 0x1c340858a9d1559 0x9a4464829f0e4e 0x1c3638887ad0582 0x1eb4386884b155d) (w 0x22ba386c7110582 0x19fc33c82c10412 0x19b4386852f0a66 0xecc219470d8e22))) (q (q (w 0x162e252858a8e23 0x19f4340897b10d9 0x1a0433f86830a0e 0x14ee29d867c8f5b) (w 0x14ea3d8c8bf15bd 0x4e43d8453b92de 0x14ec06c82bf02ba 0x1eb433c867f0cea)) (q (w 0x1a4005453b8e1a 0x2b840af89270ceb 0x49e093800a8f5b 0x1eb657087030f59) (w 0x1bc43a58af7033d 0x1ec651e86828de3 0x1c343d686f10a75 0x5b60b685c68a77)))) (q (q (q (w 0x179229dc53b15c9 0x59c30445c7906a 0x59c0b647ad8c42 0x75449b416d8b8e) (w 0x221429d48358336 0x1c34186453b8e1a 0x12b457489ce907f 0xc3c425c7c91402)) (q (w 0x1c3457b883f057a 0x221438686f10a76 0x7ec4cc453b8e1a 0x1c34187830d0d8a) (w 0xfe42fa453b8a76 0x118c33e470d8ce2 0xc2c11b862a88c7 0x2a41fc2bd0a76))) (q (q (w 0x7b41cf486f84ce 0x225e0c78631042a 0x8cc44b813314ed 0x37414d4897847a) (w 0xb844eb813f0e5e 0x8cc0cf88f505c6 0x20fc44b862b0616 0x20fe29d862b0616)) (q (w 0x141c2c286af0fc1 0xa94341867f0cfa 0x2c037818e8b0b 0x26c417281410266) (w 0x1be0f38a150c62 0x132c41f85850d01 0x19822c2c53b0c56 0x130431547e1898a)))))))) (q (q (q (q (q (q (q (w 0x225e09982de907f 0x161629d883f0b09 0x18ac18789a90619 0x18522c2c53b0b0a) (w 0x23220b4c5d502d2 0x26fc457c99313ae 0x14ec134862b1016 0x270c42745858b0a)) (q (w 0x10fc13489bf0982 0x27242c148bf8976 0x1a0c2c5867a918b 0x162e33e86790d02) (w 0x1a9433e49278446 0x1a2450d4937830a 0x1a0a2c5c58b126e 0x3044e3478d8f1a))) (q (q (w 0x249c2c5830e8183 0x2be40cf458b8c56 0x3b454c82a10396 0x271c3a74939830a) (w 0x161434489390e9f 0x25ee0b386029273 0x118a49cc9390619 0x1d3a231c185126e)) (q (w 0x24e418884630d12 0x1102231c58b098a 0x1e34340458b827a 0xa94344867f0cfa) (w 0x118e31584630f1b 0x9a421f89b91325 0x281448b800a926f 0x24dc47c899913c6)))) (q (q (q (w 0x118e2c2846304d2 0xa8412f81a9033d 0x1e3449bc977053e 0x1e36231858501da) (w 0x23d414e8215112d 0x25dc11b823d031e 0xc34231878d0616 0x1be037819e8f1b)) (q (w 0x26a415e82b7061e 0x22ba3c6c4630f1a 0x10fc3c689bf04d2 0xc2a231c463098e) (w 0x1e3623182bf124e 0x54375874f0c55 0x38415081cb0376 0x1e34263830b057e))) (q (q (w 0xafc4de82690d12 0x1d3a231c58508c6 0x14942648a97030a 0x118c261867b0cfe) (w 0x132c33e86830c56 0x1f6c00546eb88c6 0x26e407780e7033e 0x9a42658ab51386)) (q (w 0xef420a474f8986 0x118c3a786ea8f1b 0x149455446eb8b0a 0x166c37589ff0cfe) (w 0x18ac2c284630986 0x199c1ce86908fb7 0x88c54885251572 0x166c34d869f061e))))) (q (q (q (q (w 0x13243ed862b0182 0x161423186eb0986 0xe744ae819e873b 0x1f6c15e82b70dd6) (w 0x132c23185850e9e 0x12fc1cec68108c6 0x3b43c0892c88c7 0x19e425d867b0876)) (q (w 0x199c06085828ccf 0x2af433f850708c6 0x18ac2c2839d0d12 0x95432b40c18d06) (w 0x26f433c867f0cf6 0x1a0c060818f057e 0x161425d8689157a 0x5fc46240c1873a))) (q (q (w 0xe743448abd0182 0x3040c288c48183 0x1bc41ce8689157a 0xe7425e8681073a) (w 0x30445f839c8183 0xe74260839d097a 0xe7629d862a8183 0xb8414a87ff1389)) (q (w 0x66418584b515d2 0x1f3c4f987c91402 0x22ec00544639372 0x3bc0738ab3031e) (w 0xc1c57d8acb01c2 0x3041ce84630d92 0xc2c4cb8a168a0f 0xe7423186c90a0e)))) (q (q (q (w 0xaf442545078182 0x141c1878af7061a 0x26b40f945078182 0x114262843f0a77) (w 0x9a4362826105c6 0x29d2130c0c10a0e 0x26ec28e819f056e 0xb8c022853a8a0f)) (q (w 0x12ec13486c5087e 0x30413085078a0e 0x280410b876284c3 0x2ba40ac89b08a3b) (w 0x265c15e87c90f9e 0x55c14d453b8616 0x280447a82e313ae 0x14ec1838233046e))) (q (q (w 0xe5e11e83968a77 0x14ec1cb80dd0015 0xa6c051876303da 0x2804171830713ae) (w 0x98411b823311ea 0xaf4037429b8182 0xa6c1858997057e 0x1ffc284406f84c2)) (q (w 0x2ba417089b1052a 0x265c15e87c90f9e 0x131c266851d0616 0xc3c57b8a008537) (w 0x984263829b00de 0x216c0cf406f8182 0x10fc453821d03ce 0x1bc26382690d8a)))))) (q (q (q (q (q (w 0x1be06082610982 0x1722130c883109d 0x5b42e385fd02e6 0x130c231839c82db) (w 0xfca14dc06f0182 0x26b422a888109ea 0x1140f987f3073a 0xa6c13486c505c6)) (q (w 0x132c060806f0986 0x1be03784bd00de 0xb82060c2671409 0x239a10ac29d042a) (w 0x874419429b856a 0x1edc4df89931192 0x204a15fc2691016 0x4ea1cbc2690d76))) (q (q (w 0x7c4172413b80ee 0x99c0738806873b 0x58c020863088c7 0x14260c0871e89eb) (w 0x23b2039c0731071 0x29da28ec2670d76 0xc6a29dc2e503d2 0xb8a2c1c3270dee)) (q (w 0x61c08c458590de 0xedc28045c78166 0x195e07388ec876f 0x199e0f7826705d1) (w 0x6f2348c42b082d 0x18c42c280490012 0x1a7e4a185848d37 0x1aee004836d0379)))) (q (q (q (w 0x217227ac0ed09e9 0x9fc2b346eb815a 0xd341a8811e8de3 0x2aa3a7c33d069b) (w 0x13d434d40ab8152 0x1d8e0738a2489eb 0x23aa3c0c9bf13c5 0xba2257c1eb095e)) (q (w 0x14541db47cf83da 0x240a081bc876f 0x1f6e1b38414837b 0x1f2a41cc3671301) (w 0x1f6c02347cb877e 0x112621d84488fb7 0x7e2425c36b0379 0x3ac44a41f98fbe))) (q (q (w 0x216e1e480468fbf 0x1e8a42ec1e302c5 0x80402d47a381ae 0xc12441c091012e) (w 0x10441cc48959292 0x1d563aa86a2912f 0x58a050c0a10179 0x22ee07588af80fe)) (q (w 0x46c0908281017d 0x1e6e3cd8636817f 0x22fe00b801307e1 0x17be2f885ef0c29) (w 0x17fc2f581670c1d 0x178e0b785e282cf 0x17522ffc5351445 0x23ba462c5f102f2))))) (q (q (q (q (w 0x8b43e2492788ea 0x198429a8638925b 0x152c22984fc9273 0x1a1c29a864288a7) (w 0x178e0b585e29303 0x1a1a4cccafd0cf9 0x218c31e49a98a4e 0xc037873c90c7)) (q (w 0x1b2e19686ca935b 0x193c301816b0c29 0x26a64d486989363 0x26ee05980d50235) (w 0x193a466c0ef1199 0x14d431e48c5918a 0x12cc12184e4937b 0x17940ba85fc937f))) (q (q (w 0x196a0b3c1670bc6 0x25322f1c60902d6 0x11d455d45fd85ea 0x161c2ae460992ce) (w 0x6942e6455d894a 0x1b44171494d8bae 0x13c02a81f29387 0x221c022887a938b)) (q (w 0x1f1431b487b8d8a 0x1dea4e4c4d90ca2 0x26f433c477b8252 0x273e4cc8682937b) (w 0x190a408c2af1021 0x1a0a4ffc687034a 0x218c33c4a0594ca 0x24cc4c848638006)))) (q (q (q (w 0xeac0494a159002 0x24360e8890c8757 0x285e44380450d89 0x1a7629585310d39) (w 0x1a7432285250c8d 0x2104073800a8c8b 0xc1ee469d8546 0xf8600183e087bb)) (q (w 0xe1a1f1c00307c5 0xc1c443878006 0xe2e001838a8713 0x20ba420c00310fd) (w 0xc037482f8006 0x1be23a892e8007 0x31e06381f90c19 0xf820fcc3b307b9))) (q (q (w 0x69421a43dd8192 0x21fe1d983e2886b 0x197431c8a5d0c21 0x185c52e863e925f) (w 0x29742f4466f8cde 0xd7c1c345e98bca 0x3ca532c4151437 0xa7c37989e502fa)) (q (w 0xb044d987af11ea 0x29de2ba820e94eb 0x2a0e18582cb11d1 0x1e3a218c0610861) (w 0xc2c4918a830596 0x8ac14488e68f1f 0x2a3e265862a8513 0x1c5a548c28305a9))))))) (q (q (q (q (q (q (w 0x5e43554a9786f6 0x25060778940953b 0xe22554c191011d 0x15c444c438980ce) (w 0x50429d48998afe 0x2abe246847e955b 0x2ace002800901e5 0x219a456c1c91159)) (q (w 0xb1c1f88551069e 0x1a9c09148678806 0x2dc0a44ab58296 0x46c3538098816f) (w 0x252e09c894a8133 0x29f255cc37b11d5 0x127c1744abd80d6 0x15bc3d98770959b))) (q (q (w 0x131c3154771856a 0x20be17a882e8f67 0xf5413e81110179 0xb8c01e8151029e) (w 0x2f6097800905ca 0x28aa088c1a50db5 0x60c0ae415180ce 0x5544e387b887ab)) (q (w 0x1ee606183e08db7 0xf8256ac80b1051 0xb7418c43e187f2 0x4fc48e4adb84ce) (w 0x2b860a0869e923b 0x28c4148667087d 0x232400581b3127e 0x1d9400540a393c6)))) (q (q (q (w 0x1a6a333c2a10362 0x3ac3a04765827a 0x2b960fd87848e83 0x2bae2b8856f09d9) (w 0x67a578c2110c55 0x193a57bc54b146e 0x12fc57dc67d0b1e 0x2bfe2b2854895fb)) (q (w 0x2baa580c6ef11d1 0x2bf432f4aeb8876 0x6f602481bc9607 0x15844634b0583e6) (w 0xb140cf48c78a1e 0x6f60de87f2960f 0x6f43778b0711d1 0x2bec25d88c70966))) (q (q (w 0x6f62a48afd0e92 0x15340de81f909f9 0x2bf42a48571118e 0x223c25d874907ea) (w 0x12f433c866d063e 0xa820decb0315f6 0x72c58288e90f72 0x130425d85710332)) (q (w 0x12f433c866d063e 0x67a3dccb0315f6 0x19fc21d87b915ca 0x2bfc282850f0a8e) (w 0x15242b8856f123e 0x12f433c874907ea 0x6f457d84bb0cf6 0xd5c1ff81bd09ca))))) (q (q (q (q (w 0x2bec3a48315062e 0x2bec2588716837b 0x152428c831b0a92 0x216a38bc1bd0e92) (w 0x2bfc258831b07a2 0x2bf42a481bd0e2e 0x11a0decafb0976 0x251c1d383c90976)) (q (w 0x6f43538afb15fa 0xecc28288888793 0x12ec20a85630cf6 0xdec01d85710ade) (w 0xec440b867f075a 0x1d242a48afb15fa 0x2bec1e484bd0cf2 0xee0de83530d4e))) (q (q (w 0x6f62f580c90c6d 0x10fa1d6c9490f35 0x25d42a543b188a2 0x11a1e8c85f0793) (w 0x154a023c4b10952 0xec2a48a3714a2 0x1240f58818882b 0x1c5e09e841d0c62)) (q (w 0x1e6e00480491125 0x249c3cd84bb1031 0x4f420e8717033e 0x11cc3a18afd082a) (w 0x1d2401d879d0e12 0x24a42a48afb0766 0x1d243ce870908e6 0x2bec01d85490766)))) (q (q (q (w 0x205e25d8afa8f73 0x1c5c3cd8927033d 0x1c24239874315fa 0x1e7420885490076) (w 0x1c2423984150e92 0x1e74213881706de 0x2bf42a48afb0e92 0x1c242398929129e)) (q (w 0x2bec01d85490f3a 0x141457544158e92 0x19ec25e854b0cf2 0x1d2401d87430cfe) (w 0x19b238bc5490952 0xed433f843b10e6 0x11b418d89070cf2 0x19ec38b845f08e6))) (q (q (w 0x2bec2b884b10952 0x10542a487490f72 0x1414444867a8e2f 0x19e446884bb0cfe) (w 0x11b444e8709120e 0x1d242b8856f08e6 0x15a42a4479b8a92 0x233400548178e2e)) (q (w 0x230435a89270a76 0x108c3a185510b7a 0x1e6c09e88170e12 0xec2a484150e2e) (w 0x10563a487b915f6 0x2bda38bc92909c9 0x11cc38b82450496 0x1d2421384230636)))))) (q (q (q (q (q (w 0x1e6e2a4803b15f6 0xc6c239824f0e2d 0x2bec3a484270846 0x93e3cd85490076) (w 0x7ec48285050f09 0x12f433c843b049e 0x19ec33f85710ade 0x11cc38b87430976)) (q (w 0x1d2421384230636 0x13042a4803b15f6 0x24c4336424f95f6 0x19ec33c843b0862) (w 0x15c42b784bb097a 0x1d0c33f84150c2a 0x152c282834b0a92 0x11cc1cd83a90baa))) (q (q (w 0x93c01d874915f6 0x152421384230636 0x10ec25d867a8077 0x15bc27684bd0cf2) (w 0x1522127cafb0ae2 0xecc127434b8ace 0x143c33f8569008e 0x2bec57e834b0a0a)) (q (w 0x2c0c2a4803b0e92 0x11e09c853a8077 0x288a127c5591445 0x290c327434b8a66) (w 0x10c62ac867a882b 0x2a742e844ed8cfe 0x174625f865e8a93 0x26aa38bc16f10f1)))) (q (q (q (w 0x10545114749855e 0x5942c547858076 0x1ee601f87008f37 0xbda40bc2cf1061) (w 0x208442e42f78ae2 0x2a442a8482183e6 0xb2c185485b8a96 0x1c842028a6890bf)) (q (w 0x121c36d47218a1e 0x8b61168a2309ae 0x226a243c015037d 0x2b413744238846) (w 0x21ce0c1858a8db7 0x7ec101861d1601 0x14360ce850c9113 0x119a449c8330ac9))) (q (q (w 0x10142a941c5838a 0x154e41989a288cf 0x226e4d1893514d5 0x1bbc3c484a90b65) (w 0x103c28045b394a2 0x145c463c2e30ace 0x103c281490584ca 0x12ec4db492985c6)) (q (w 0x9ba498c265033a 0x2a2249ac3bf077a 0x2526187830d03a2 0x6c434f896112d5) (w 0x25d40f68a7892eb 0x288a4bac1b10d3e 0x27544fe49a3958a 0x27f64ba82a093ab))))) (q (q (q (q (w 0x1a3a51bc2c10005 0x132c2638ac5049e 0x290e4ba88130d2e 0xec3de89cd05c9) (w 0x25d4151825f1486 0x10524e6c9fd03da 0x27342ba8733146e 0x200c00549cd93fa)) (q (w 0xa8c4e6826705ba 0x27364ba84150c62 0x97c3de88cf0005 0x25d42ba89cd0546) (w 0x27f63a38002939b 0x274a430c97510c2 0x132c4d149d39402 0x204c34b868f0ab2))) (q (q (w 0x25d4430803b139a 0xb0c0cf4861898e 0x210c4f949a38572 0x2c38187ce9087) (w 0x1f3e43080e301d2 0x19ca15ec2bd0f09 0x140c19d83b30eb2 0x26a415e85590d2e)) (q (w 0x1a3c34c84cb1016 0xa543e7861b098e 0x268c0cf85f710c2 0x1d660f686ee857b) (w 0x1a5c388c71115a9 0x10541fc87850ab2 0x1db43398aa70c36 0x131c34787590d3a)))) (q (q (q (w 0x1a6415e82b70076 0x17dc4308295052e 0xaec58342bd9346 0x79c17042bd857a) (w 0xaf64308295057a 0x4e411087bd0f09 0x8823acc2e5007e 0x1d6413b801313a6)) (q (w 0x132c263868f0ab2 0x97c14c8697157e 0x218417086c504aa 0x24fc21f88288f9f) (w 0x7b40f788c90366 0xb7407783189347 0x87414e826704ee 0x7bc0f689a3099a))) (q (q (w 0x87615e88610f9e 0x28e15e80a310c1 0x1a3c051824f0d2d 0x14bc263803b082a) (w 0x1a5c43088810ce6 0x275414e40a38146 0xaf443082770016 0xa742d388f48f9f)) (q (w 0x21844bb87cf0032 0x28a00cc21d057a 0xaf44308019134a 0x28e2ac85808033) (w 0x15640f68ac50eb1 0x131c26586970d1e 0xa7412f88c90032 0x194a00cc975057a)))))))))) (q (q (q (q (w 0x183a0b5c60702d6 0x87620a803b060a 0x288a15ec3bd1441 0x297430a45818e7a) (w 0xa94185870e8d2f 0xf761fc83dc8eb3 0x24b21fcc52d0cfd 0x33c1f147cf80be)) (q (w 0x24b617d861490c3 0x2409f85bd1031 0x2bd4467826e92eb 0x276a4d2c2e505c6) (w 0x61c45a49a98856 0x1b2e18a86ca916b 0x5fc4d087891291 0x34a4d0c12905ca))) (q (q (w 0x4f452440d381ba 0x274e15687c6939b 0x46408e83590fdd 0x1fbe2bd8944823b) (w 0x1fba4a2c12d0291 0x12ac23347ef8456 0x119e166891f0a36 0x1e5e20c87970839)) (q (w 0xfe01f80130d3d 0x11fc18b835713f5 0x11fe12f8269141a 0x1dca3d7c7af1575) (w 0xc2c4d2888513be 0x1dce12f826704d2 0x17c430a816f0c9d 0x1d5e3ab8678934b)))) (q (q (q (w 0x10643e684910ac5 0x127c20e47cd882e 0x27dc1e282e513ab 0x104447547cd8f9a) (w 0x158653485610823 0x15842b488bd0acd 0x19fa2b0c7cd05ba 0xe943f447cd8a5e)) (q (w 0x14bc4e387b0874b 0x3bc33682690cfe 0x1ec643780e90076 0x1ec42b0824f0cf5) (w 0x271c14a82670076 0x19fc29780dd01d2 0x21bc077866d04d2 0x9a42b08772849f))) (q (q (w 0x281451e456184ce 0x93c53a85610d06 0x271c33f866d0a5e 0x3a414a82690412) (w 0x93e43780ef01ba 0x1ef42668adb0441 0x18ac12f8269098e 0x3bc14a899d0532)) (w 0x2b0c24f10de 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,136352395354240),(12,131953677688944),(26,128103306305670),(28,90068884550283068271067174),(29,1572993),(31,824254949210841227),(35,100616589533323),(40,6383294111765882896523),(55,1121528812863496361),(57,788217356233130129),(60,1139544310079357082),(61,136354878374007),(64,12215124031),(76,4482848325663525781442146834940040),(79,116560246309013),(80,954879131560116373),(81,4353954082181329248306),(85,133605830647955),(87,64383048328715367900954771),(90,75264635151414528129769580),(91,6678442016945235763340),(94,120960842965131),(95,534854175943384603354314457224),(96,118209849516179),(99,963870386419859479),(102,1751930493697449994),(105,100615582834826),(122,963870386419859607),(124,16980467917),(136,36574359983907315428810799),(142,66800678634040638034854036),(146,720663362091032723),(147,716158662213771398),(154,12215107647),(155,1053955573241077907),(157,96218006151307),(163,121508115734677),(168,355825057190502431),(173,126447528566823),(179,864778000343957537),(180,86871888756769),(181,8633941003393546067999),(182,711654513233231905),(190,1237139),(202,108808046672293579905802285),(203,222104838832168),(209,1040449725516693654),(211,118208171499662),(219,963884131992985751),(222,7084369463005371957271),(226,33853797224871843798065196),(231,1080992019110232231),(236,131957033476281),(241,963870386017198219),(242,1925259),(251,4722915986900672438303),(252,950324398467506246),(258,130302598029450),(261,968361341193699466),(266,828762948696940719),(270,7084261323835139424286),(278,2596440617272787531677230591893521),(284,788223404620783751),(295,9187302805855590760495),(297,105563720646689),(300,824246153319137418),(304,8486331036855090684078),(315,98416425255046),(324,294663884419202946561789394975),(333,4464621008332886638617),(350,1035946125956661367),(351,1135043461848162479),(363,1116998273120780461),(364,9150454355355659141272),(375,9187577560622870315190),(376,4575067278447493840924),(379,294653608033182348305372545055),(385,4722659249833994739744),(393,216059672625224),(396,73148646126795141430788234),(400,114912522731674),(408,1040450275608486038),(412,119310837670039),(413,133605831139506),(416,4353949574183386660902),(421,576527829425643582),(422,7416487435122425118868),(429,1049431081818857606),(443,139102986543307),(449,968374537145278527),(451,43985767317518),(452,360331405596942367),(453,43435675926542),(454,133605831139509),(455,5132029055787925652156235765596296),(456,1257660439829003136790697930276870),(457,932332544174735503),(458,12282388594),(459,8966153548354129412230),(462,15771844747),(463,828762947891486858),(464,118208238706835),(465,968361891486318726),(466,517521502944648995982147067951),(469,4868288397835182769109429019312264),(470,1116998272919207993),(471,131955422773392),(472,15705383139),(475,1139544310817661106),(483,7545373322689643506665528953864244),(484,75264635318065312367788238),(488,75264635367604908268863694),(490,869282149592932502),(494,4464643538427195088921),(495,396364601467789343),(496,4464643538427194843158),(497,531472590289027094),(508,16241320039),(514,136903761952921),(520,8929287110394931134619),(522,12886196287),(529,16980582613),(530,14832697501),(536,15704481907),(537,316948316615754797159429693465),(538,4353895502396998934550),(539,132504104665261),(542,1139547611231772903),(544,10738720922),(548,517972787999858758),(551,891353100413998297987756130342),(553,75264635376620353927921863),(556,8523418197380820164758),(557,1040449725516800150),(560,65289927304997658451706002),(561,8486470648443270488198),(562,1695856),(563,9335174026812435374233),(564,1089998668676251814),(565,136902151151776),(575,623997044287575753677516202152),(576,16913465473),(579,1035927981531652239),(581,38688024583653881232490513),(582,128107534688406),(595,164380478373928),(599,1090000316198895789),(620,7600923336362504347663),(630,16242262139),(632,1049465171377447046),(633,8006751720834031911056),(634,8929048377828742094982),(643,76473708761179822224761006),(644,87421443268753),(646,1139547611030438069),(649,136905506963637),(654,8486326528305781694598),(655,9150688575523980214422),(656,9298262528113656627335),(669,100616589492363),(676,510074822237800599287195099161),(681,9187564043223495516330),(686,4612235521361185693788),(687,563012083009683516),(688,9187347844052766875786),(693,9335169523761758757043),(697,1089992620221554834),(700,1925198),(702,1035947225669755014),(704,1116992771736944702),(705,9335020891779043483802),(706,100615649837190),(708,4611978786491785805853),(709,1310879),(712,6825826762268489277462),(713,6604465837232600956950),(714,213308745809960),(715,224853617901608),(716,216057524879400),(717,138554707361915),(718,4169256924873861890073),(719,3318087),(720,6494042137350181625991),(721,136355885244595),(722,3186995),(723,136902151102633),(724,569500175105554534359414202398),(725,8486470663288824971398),(727,7896026202252887867535),(728,1139547611231699127),(729,9335137970524203106476),(730,1035943925054292115),(734,1728659),(736,133605831188693),(737,133605831123122),(739,55616380669045303061651592),(741,1080969473349263407),(744,1974350),(753,9298023790048297885727),(755,864786796167815192),(756,55011954648187895542071320),(759,86871620321313),(766,4722875425365692899360),(767,576527829425438775),(768,1035945572509343772),(770,1080992568866095151),(772,75264524637600868633862318),(773,100067236364351),(782,139104933011692),(786,968383331963191431),(792,1392799),(797,126458199982199),(802,136355683680375),(811,118209782268051),(819,828762948495392906),(823,69521130654046725679284274),(826,716152614832693382),(827,8634098644228005576842),(836,136355684073591),(840,139102315061402),(843,711616573638893618),(845,8929188002611665780870),(846,7932924208295196278922),(847,100617059254406),(849,133605160050886),(850,95667176218673),(851,14832836817),(852,2287612463763440263185),(853,4722659247634904252433),(854,3800470679781707800623),(855,136354877808745),(856,38689795484596856347164689),(857,1117012018828288152),(858,1089972826864304274),(859,119311441690777),(860,100067236323391),(861,1090000316802482315),(862,4464503914743112024095),(863,119311240405195),(864,116562259992721),(865,3800308532600855978026),(866,16308953258),(867,38689795484596856347287584),(868,1139547061408850093),(869,118210990121095),(870,136354878636151),(871,136353804632183),(872,133602676392070),(873,968374535870169230),(874,9298276039463032791218),(875,4169256928722152669222),(876,118211527385238),(877,1089987120515678387),(878,1139547611231772898),(879,1040450275608158358),(880,139104596893867),(881,1121523864993988761),(882,1139547611231568050),(883,4169256920475211390990),(884,106115288629401),(885,116010826260627),(886,932341340871843994),(887,12416622762),(888,139102986346675),(889,1121502422369714342),(890,1139531664957218976),(891,139102114128026),(892,716152614698401870),(893,508963937799643153),(894,126456051392551),(895,105558351282222),(896,10335936651),(897,10671579270),(898,1117005969500332110),(899,106114617548960),(900,16980353224),(901,1121530462063755417),(902,8634040080387332194393),(903,136352328237113),(904,40379012486241991625079452146864480281),(905,1121496924475826326),(906,113810192195723),(907,4722659247085215539225),(908,1116992773750186014),(909,788217906391629963),(910,16309256339),(911,87971601784979),(912,76473745663670222505738424),(913,84672194404486),(914,1392779),(915,106115221569709),(916,101167352135826),(917,10671538318),(918,96218744242310),(919,94018043166766),(920,968361891486474387),(921,96217938968715),(922,134156727894231),(923,12886392895),(924,1116998272918937664),(925,16643973175),(926,16644489335),(927,1139547611231699122),(928,118208171532426),(929,1139547611231748312),(930,9150404799260976144438),(931,16644964481),(932,4464503914743111925791),(933,132504104575136),(934,120960373612683),(935,569517102945257196904988704902),(936,9298212941231439749181),(937,4722659247634971361311),(938,8966158070098450612428),(939,128658296430691),(940,136351657099321),(941,100616656593031),(942,7563885732483294199948),(943,216198623187427342),(944,133056343752823),(945,1094492919233200275),(946,1089988769850056838),(947,101167351931027),(948,927828394320977935),(949,4464503913093844484121),(950,100615985488010),(951,1116994424628682904),(952,76472675212027007961931801),(954,6494024117452704669832),(955,11677458487),(956,716158662750707862),(957,118208171581593),(958,972895731307823254),(959,1035929631336022183),(960,9298276039463032774791),(961,113813077770374),(962,105563720466550),(963,65289669010057027776749704),(964,12416622746),(965,10738720910),(966,133605428486346),(967,9187568525932267700399),(968,797171222059466766),(969,9150639008432972570679),(970,14161633450),(971,1135019269840666778),(972,6604465837232668205078),(973,1302561),(974,14765670559),(975,38690090871222504912248857),(976,3800308532600788828174),(977,932333094467477639),(978,11409768499),(979,1139543762806513837),(980,35667111987164711735410735),(981,7600923311624432263215),(982,9297870667660967288857),(983,75264561580636308535435438),(985,1925166),(986,7084261359569871495198),(987,134156727500975),(988,1171595),(989,139102315430088),(990,106114953126063),(991,14430060691),(992,16376553619),(993,1117027414004408500),(994,463901001410535438),(995,4353683833214512390169),(996,1139547061408858292),(997,14765711507),(998,16241320023),(999,4169428061659701960721),(1000,11946770591),(1001,87421443252359),(1002,73450730012249808406995078),(1003,9039481123398356762680),(1004,129206710821018),(1005,1053963273178300555),(1006,14429839519),(1007,968361891486376071),(1008,129208052138062),(1009,972895730905194646),(1010,14765605023),(1011,133605092835482),(1012,563012083009585200),(1013,4464643554372999766072),(1014,118211594215559),(1015,6567594895121536376846),(1016,65289410570967669760229511),(1017,1139544861848199306),(1018,118211594494102),(1019,134704738697353),(1020,968389382498336903),(1021,1116998273120706712),(1022,14094540954),(1023,1139547059328016539),(1024,1139544862251368620),(1025,788217356300238983),(1026,9335174029561080512725),(1027,8486326530506415587462),(1028,601702334265841999153923293240),(1029,1859759),(1030,106114617442449),(1031,3800421136337515962385),(1032,4928942482911772913744474685235238),(1033,133602945056918),(1034,133602945089690),(1035,106114214764697),(1036,1053957775351300234),(1037,435806883542358030672054009992),(1038,133605160050838),(1039,139103993176218),(1040,4746613740603850056077746822660248),(1041,136905573990569),(1042,8154384215269987958920),(1043,463919145969901590),(1044,133605831098551),(1045,9187564043225643098295),(1046,1458335),(1047,549504033309073455),(1048,106115221397657),(1049,16443154602),(1050,76171514204247570341306537),(1051,11745312911),(1052,14765629579),(1053,134156727894199),(1054,1094503914349478027),(1055,1974318),(1056,576527828351696951),(1057,76473708765688922161750188),(1058,932332544376094859),(1059,11611095179),(1060,118761685926023),(1061,133055269953675),(1062,8486475169637500305608),(1063,8486331036855090659496),(1064,4353827965996116467737),(1065,1080994218402005164),(1066,87420973490319),(1067,510085402036187522577743298694),(1068,824256049930616982),(1069,75264192533143952200892568),(1070,64684246680382504472526987),(1071,136902151151792),(1072,4353823459647710224415),(1073,1035927978444275774),(1074,623997044361407791257462669479),(1075,75264487744112170787610774),(1076,129207381934285),(1077,9298276039463033053394),(1078,544999334170386520),(1079,100617327558790),(1080,14094516363),(1081,12953313433),(1082,1094473127419191359),(1083,1040450275608510671),(1084,4722659247085215547417),(1085,133602944983174),(1086,4353683833214512390166),(1087,950324398400258070),(1088,118209782145162),(1089,515044717463179285298995609736),(1090,136902151168160),(1091,16308953242),(1092,9335173999321289203885),(1093,136902151184556),(1094,770151273629868046),(1095,1974499),(1096,12215238719),(1097,139104060088490),(1098,614073271218727776875710906400),(1099,8154397743114857177230),(1100,833231356367863840),(1101,76171514204273961841655988),(1102,1139547610761756872),(1103,118211594018951),(1104,132504104468625),(1105,968386083359547545),(1106,1139544311555875029),(1107,1139544311555596466),(1108,130305953980587),(1109,1040449725516685447),(1110,36271648864101102483046444),(1111,932332544376094855),(1112,1458333),(1113,1040450275608289415),(1114,65289410557456870878118033),(1115,139104530219189),(1116,11745337483),(1117,968387730009702535),(1119,118761685377159),(1120,133055269994707),(1121,15772000410),(1122,105563317993505),(1123,139104597467314),(1124,133603012305062),(1125,1040450275608092807),(1126,972895730502393991),(1127,136902151168176),(1128,1139544862318362829),(1129,136903762043084),(1130,1121502421899804825),(1131,9335047885335972479120),(1132,9298280542513911234761),(1133,1121523865061171353),(1134,616564265785070719723181252782),(1135,139102986543277),(1136,1139547610493149365),(1137,139103993299117),(1138,139104932823221),(1139,508942495779250208),(1140,133053122248874),(1141,1090000867967975594),(1142,100616455241875),(1143,1121523865061089449),(1144,1121523315305275561),(1145,65288746528717261354746001),(1146,100617327837352),(1147,1040432681274671254),(1148,133606434857133),(1149,133605830877331),(1150,1139547611231625431),(1151,53199119357155448965939336),(1152,139104933011676),(1153,9335151511559252312235),(1154,16980533429),(1155,9335174031211086110920),(1156,8966153548904489427118),(1157,6715326495144419672203),(1158,76473745663680668939722921),(1159,9187564044322335940742),(1160,139104597401773),(1161,1139547609688015048),(1162,106115221397649),(1163,133606434857099),(1164,1121529913046376658),(1165,16309108883),(1166,1053955572636999818),(1167,139104932954293),(1168,1040450275608486035),(1169,136902151110825),(1170,1080994218402029740),(1171,1121528812863414441),(1172,133605831188658),(1173,1139547609419415733),(1174,10603716663),(1175,64685132227683028017020978),(1176,133606837493934),(1177,1139544862251368625),(1178,968389930576674995),(1179,869295895434616982),(1180,1035941176207663182),(1181,614076294640081488661305000040),(1182,116008611299462),(1183,116009685147786),(1184,972895730905047175),(1185,11745312907),(1186,720662261975376012),(1187,132505379938449),(1188,106114953076896),(1189,129204562944139),(1190,8486322008206566809616),(1191,14094516383),(1192,1392797),(1193,58337201705004809176973464),(1194,87421443268750),(1195,16308936874),(1196,106114214731921),(1197,106115020095641),(1198,106114483224721),(1199,16308715667),(1200,1392787),(1201,58337496888945382551404692),(1202,100617327452283),(1203,1121523865061171383),(1204,136349643120727),(1205,10403070086),(1206,1269894),(1207,136353804386393),(1208,139102315413658),(1209,106115221545127),(1210,15705161875),(1211,106115221545133),(1212,115462278144147),(1213,85764121813017),(1214,1103514961828012178),(1215,132504104632497),(1216,1080990366620901488),(1217,12147966099),(1218,136902150955161),(1219,106114953126033),(1220,932325396946477190),(1221,7600878300365559554063),(1222,106115020071065),(1223,1080994218401956011),(1224,9150454355355390812312),(1225,9298276039463032750258),(1226,100067302817846),(1227,106115154485424),(1228,131957099831405),(1229,9298194954321929101383),(1230,101167351849095),(1231,75264635363083714307678375),(1232,12953313437),(1233,8965946382771337650327),(1234,105563720712225),(1235,113259362263121),(1236,16980197533),(1237,391843957598109727),(1238,136352394903671),(1239,8154186046991450177680),(1240,105563720744993),(1241,1121528811319910573),(1242,9298280542513239957673),(1243,128654807253164),(1244,128655142854830),(1245,65289927079803932852248712),(1246,15436529783),(1247,9335137996364538454189),(1248,139104395952301),(1249,133600998670470),(1250,8633859946850014077069),(1251,10603716655),(1252,569514684835354546158457716783),(1253,4722929494952654995504),(1254,96218006151313),(1255,138554573144173),(1256,824254950620332199),(1257,4353724365611158724633),(1258,129206710526106),(1259,869295345544585383),(1260,133605160050823),(1261,14765605021),(1262,15772303499),(1263,869295345410384017),(1264,8486371569801828384942),(1265,133603012305031),(1266,828762948294205575),(1267,1121496924073296038),(1268,1094498966681591986),(1269,995413729243398294),(1270,1392691),(1271,1139544862452629659),(1272,133605092352135),(1273,76473708765688922161709228),(1274,1139544862250885292),(1276,136903225057464),(1278,136355549552823),(1279,8855473083357954695207),(1281,85222285721734),(1282,16913399937),(1283,4722659247634904244241),(1284,968375087236694151),(1285,8486430102296889712670),(1286,9298280542513306992820),(1287,4169256928722756689952),(1288,130307631440010),(1289,133605092581515),(1290,626472622282310626644432699544),(1291,16308953227),(1292,8486430115490425069607),(1293,111605799575566),(1294,139104932995265),(1295,9150620988537844391975),(1297,70376932425790),(1298,133605092442262),(1299,133606300901577),(1300,133605092892873),(1301,355825057190371342),(1302,4464621008333423632416),(1303,106114483216529),(1304,299617156619161784526542594073),(1305,83022188568679),(1306,118207768879242),(1307,106115288719488),(1308,113252852031503),(1309,355810761995763743),(1311,14832722090),(1312,79170139185167),(1314,124806113878154),(1315,10738720925),(1317,1117012018358452376),(1318,2914864812664348262431),(1319,623997044361407791257462661287),(1320,139104060121269),(1321,626472924366146514227314466984),(1322,1135039063197180016),(1323,8117346609186519335060),(1324,139104865337501),(1325,9187573052623585460403),(1326,391843957598208031),(1327,626472924366146531820909822121),(1328,106115221528730),(1329,1135007169910759478),(1330,990907372111781902),(1331,126456051982423),(1332,9187577548526832779416),(1334,132503232192657),(1335,1089988767903768715),(1336,9150404794861318774800),(1337,5829526945750862651430),(1339,580990743364321294),(1340,10403004550),(1341,10537361542),(1342,62870046285209169762017416),(1343,66800826302568819349110920),(1344,16308936858),(1345,9187568525932267700394),(1346,1121524414548639913),(1347,6272424443905829027862),(1348,98967926169768),(1349,126456051982451),(1350,1085473625149415596),(1351,1892398),(1353,1139544862251368629),(1354,1135035759562022942),(1355,139102248345800),(1356,1080963428250927248),(1357,1053968764628787306),(1359,1139547610761797816),(1360,9335174031759029764248),(1361,1035927980054863896),(1362,869295894964707473),(1363,1117024663345487984),(1364,3894658446553275118810354003574920),(1365,869295894763405457),(1366,12282298507),(1367,8855486620552029077654),(1368,1094475325906215047),(1369,963857191877664907),(1370,4239479217460481894408915371786376),(1371,1117024656970113136),(1372,8929282592500579123370),(1374,62871780292669494613074056),(1376,106115221495953),(1377,1080990362393010288),(1378,1090003066655006832),(1379,1089999768120123498),(1380,9150553451042148909206),(1381,869295895434592406),(1382,129206240821402),(1383,8855504605810728960144),(1384,75264487577461392254812304),(1385,1035937327380496551),(1387,9187523489936061071513),(1388,1080990368768385136),(1390,87971601719435),(1391,8523224525001234464906),(1392,100617059131526),(1393,623994626214584615929455706284),(1395,113810125013131),(1396,130304208887976),(1398,1135035758622498832),(1399,8855306450726129352848),(1400,783660423244464142),(1401,990905727810945158),(1402,1053939631262097546),(1404,106115221528735),(1408,133053323591850),(1410,8929278091647650201771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d843b9c4ed1445 0xec07782690996 0x158420a862b098e 0x93e437824f01d2) (w 0x7ca2b0c7cd1445 0x2ae23d8c09303fa 0x8ac307437386e6 0x66455648bd8c36)) (q (w 0x27ee1fc867893ef 0x280610781df0e49 0x17642ee80a30bad 0x88c1258a0100be) (w 0x1392051ca1d082a 0x1fdc01884b1074e 0xc60ee8359021e 0x8ec31589fb0145))) (q (q (w 0x249c2a685050062 0x9544fb819f08ea 0x1414c825f04d2 0x12f430a8295049e) (w 0x101407940318976 0x27ec3c240a391a6 0x226c25d859b0f5e 0x1304134825f0062)) (q (w 0xbd43274031852a 0x3b40028764821f 0xc6134824f0062 0x8ee01d810f1445) (w 0x9a407681390d35 0x2b821acc24f000a 0xe9e315824f000a 0x132c11081d508fd)))) (q (q (q (w 0x97c1348a0d007e 0x7b40188299052a 0x10b405e403f849e 0x12ac23484ce817b) (w 0x109c2b385690a86 0x10b600280a30672 0x12d40cf88f1099d 0xc41d3820904be)) (q (w 0x12d44c78724896b 0xd641d38209085a 0x99c14c824f0062 0x2a140cf44b584d2) (w 0x15a425a88e30956 0x10b42a785190aa2 0xd641d3820904be 0x99c14c824f0062))) (q (q (w 0x93a25ac29504d2 0x11e438445198e4a 0x12d428c82dd0a76 0x99c134842d0aa2) (w 0x82414a824f0532 0x10b601883a706b2 0xe9c1048471099d 0x97c14a8a0d0062)) (q (w 0x1c921d3c269085a 0x97c1d3819f03d2 0xe9e12781e5049e 0x19f2216c7ab0cc9) (w 0x4bc4d844b5934e 0x132423f451985ca 0x9a4506830b03aa 0x97c14a83a70062))))) (q (q (q (q (w 0x28c05e818e8a87 0x6640ea896715ae 0xc341858005155a 0x99c2a1830b13be) (w 0x2f614a8359049e 0x11e41a788970a75 0xd3e2a8870913f2 0x11e6002814115e5)) (q (w 0x93c1d38295069e 0xf9c19e434f84ce 0x14ec54b83988a77 0xd3c051831506c6) (w 0xd641d380050992 0x93c3dc8267049e 0x1a3411589ca8147 0xfe45628ac70ca2))) (q (q (w 0x117c01d8a230076 0x18ac12f8295141a 0x166c1ac80bd082a 0xfc1d384c504d2) (w 0xe9c26480310146 0xb1423a8a0c8063 0x93e0b786c68147 0x28c15088f7149d)) (q (w 0x97c134819f058a 0x29640c740a38062 0xd3e3ab84ee852b 0x22b21acc7690ebd) (w 0xd142694347868e 0x133432f43438686 0x18521b1c777068b 0x139c42543a7827a)))) (q (q (q (w 0x188c3b680ed09a7 0x13bc443863289df 0x1fc2c244ef8c46 0x188c277884502c6) (w 0xd8c30a8627074e 0xc05e82e280ff 0x1be205ec13d0aea 0x58c14f899d04ce)) (q (w 0xc160813d017a 0x1854448810f0aea 0x2a03fc4cd00fe 0x1fc32f40bd91da) (w 0xa5c0be872880ff 0x1bcc00142978532 0x1fc0aa84150aea 0x15d4018800286c7))) (q (q (w 0xe9e03f8155082a 0xa5e1d3829706c5 0xbec14b89950c45 0x188a14bc07f05fa) (w 0x18e417d82fd099a 0x24da1b1c07f05f6 0x10541b18297146e 0x18ac2ba807f02aa)) (q (w 0x185203fc07f05fa 0xa5e33e86a50ebe 0x233a1b1c50f1265 0x120400143a78482) (w 0x26e4261826089df 0x14ee4cb825f056e 0x9542828559069d 0x19ec49983f90cfe)))))) (q (q (q (q (q (w 0x131448482610cf2 0xb04467865f0992 0x225a1a7c3450006 0x29844ce8569153e) (w 0x72c56981bb0406 0x98401882a11596 0x233c160865f0992 0xd161a2834f0e8e)) (q (w 0x2784484883508fd 0x13bc26482c1119e 0x27421a7c3450cbe 0x28c2a1c29d0352) (w 0x13bc160834f12ee 0xc42a14345868a 0xd3e1608977126e 0x1bcc2a1c0310541))) (q (q (w 0x17441a245598582 0x16164948568868b 0x15222cdc2690966 0x7fc54484e5128e) (w 0x192c315803b0d8a 0x151415285c3068a 0x264c16385ed09fe 0x213c498888f0b36)) (q (w 0x12f426082690332 0x12ec26089b7097e 0x6c409454984d2 0x54558401d803a) (w 0x17663f486528b37 0xe5a2eec17d0015 0x221c055880b08ae 0x9a4003817d0546)))) (q (q (q (w 0x10fc24e86c48c47 0x115e13482a308ae 0x59c2ea805f0439 0xb1c2e5820f0b96) (w 0x15a41cc87810d82 0x103c0998413027a 0x9a441485c3054a 0x1b140ef859b003a)) (q (w 0x1b1447c8ae9099e 0x73444381b5033e 0xa7c27f82830546 0x1fc4b5862b04d2) (w 0x221c3118549068a 0x6c44b6421d88ae 0x9a41518887043a 0x1d4c2ec8654843b))) (q (q (w 0xa8e0b386150076 0xa8c32d87530c41 0xe641cd86c10b96 0xec00e859b0826) (w 0x10fc41482690b86 0x10cc32642a382ce 0x19a2209c60f0bd6 0xb1451182bf0ee2)) (q (w 0x24a41418533033e 0x1bfc33085ed0cba 0x79c266880b0f6e 0xec03f82090996) (w 0x278c3628269068a 0x285c2ee80ef01ba 0x124c2c24457843a 0xb144db8a451326))))) (q (q (q (q (w 0x285c134819b0332 0x29144f4449d8d8a 0xa8a27fc7fb05b6 0x3a406e84c90266) (w 0x17b2151c9e3054a 0x19943258611049e 0x23e40ff861d0546 0x127427f82bb033e)) (q (w 0x3a415284570c56 0x1b142ee89e301ba 0x152410e8887142e 0xd1401d807f04d2) (w 0x91c419819e843b 0x934499824115ea 0x9a60ce88e8849f 0x1fba151c4cd0c55))) (q (q (w 0x150c14e445780ce 0x11e623c800a853b 0x127618b83b512e1 0x58a0fcc31f03f1) (w 0x4f42a1c07d01d2 0xc6c46988cc8a93 0x6b4162829c8b0b 0x176646f85848b87)) (q (w 0x25404980210321 0xaec15c84fe812b 0x1b1450b819b056e 0x268c14f42b789da) (w 0x1b144db82b70c43 0x186215bc19d09da 0x1db4338870d0e22 0x204c34e86930bea)))) (q (q (q (w 0x67c0d482c50586 0x15ec2b781e70c42 0x1b1450b82b70aee 0x162430342c389da) (w 0x5bc30e86950266 0x13b42bd865305b6 0x37451b85f5054a 0x15bc3b685dd0c32)) (q (w 0x181e2768a17110e 0x77c2bd8a4d0689 0x19c25f86628c43 0x15ec36b82130d1e) (w 0x6840ef86210ca6 0x1b140ff86071026 0xb0c31589b70332 0x186215bc4ed056e))) (q (q (w 0x13b444382b7027a 0x278c2ee829e856f 0xade2768a17056e 0xa7c161ca170bb9) (w 0x13b2303c4ed13c6 0xb1415f46198d8a 0xafe00281f3033e 0x18ac5038aa90bc1)) (q (w 0x88c15f81fd03ce 0x15ec2b7865b060a 0x2a54276859b054a 0x13fa0fec5fb0f5a) (w 0x28dc0fe819b0576 0xadc2ab856f0266 0x13b400286190c0e 0x7f6074800f01ba))))))) (q (q (q (q (q (q (w 0x674453880b03e5 0x104a15fc4ed000a 0x104e2bb857b0ade 0x17242e984330b89) (w 0x1ac42bb857b0ade 0xdec04a896f0826 0x15a40b38205096e 0xecc20781330032)) (q (w 0x202c41484c10006 0x15ec2b781f3042e 0x166c0028607054a 0x7f407480dd09da) (w 0x1fea001c61901de 0x181c2b78003146e 0x2ba430e400381ba 0x7f415f80030b86))) (q (q (w 0x13b4443861909da 0xf0c1de80f28007 0x13b400182c2812b 0x59e2ab86828007) (w 0x239c30d41fd856e 0x1b145748568840b 0x19dc41488b7081e 0x7344438141027e)) (q (w 0x181c27680031026 0xecc404400383fa 0xef422c843e83fb 0xfd43eb42b78676) (w 0x93c18742bf8a02 0x4f40b489b1101a 0x22c40b282e30282 0x26dc406816c849f)))) (q (q (q (w 0x7ec099813d0592 0xc3c17182e11292 0x19ea0b6c165061a 0x143c27e416782ce) (w 0xf0e26089308593 0x26b2209c00708c5 0x163c2fe44338ae2 0x4960bd812488b3)) (q (w 0x1472231c2f90d85 0x1d343ed44fd800e 0x147609e86ba89ff 0x27322c7c0091239) (w 0xbd436b459b8302 0x174e29b886085eb 0x83a2f0c13d0829 0xbf410945fd85fa))) (q (q (w 0x182641586088c0f 0x1aa217dc2fb051d 0x6742d942fd85fa 0x13d609c84f48b67) (w 0x288a30cc58d1021 0x1c24532458d8b1a 0x117419c88ee8c43 0x6bc26482c50542)) (q (w 0xbe43d0433988e2 0x11c615d8a5285f3 0x219a313c14114dd 0x14d430c463381c2) (w 0x178c2ab816a8c33 0x20b454a82e30266 0x27620b5c24f02da 0xafc4ec416d8806))))) (q (q (q (q (w 0x298c320424f877a 0x8a611482fc857f 0x178e2bb856f0f3d 0x1a82320c0d71005) (w 0x1de232ec6930aae 0x8fc54946698256 0x7ec4a489b70a2e 0x59c27682e1061e)) (q (w 0xebc1ae87088ce3 0x1dbc0c68117022a 0x26dc264845108aa 0x19c4001830b0996) (w 0x231c447843f0a1e 0x291208ac16709da 0x28442b443af83f6 0x11421f83af022a))) (q (q (w 0x4560b382e105c6 0x75c19b80f5003d 0x12dc18583150dd2 0x13343de821f0356) (w 0x2ba450889b70982 0x2ac2b4800b03fe 0x20b400181151252 0x145c17082e3008a)) (q (w 0x13b40b383db118e 0xdfc4c782e6822b 0x11b42b3861d081e 0x1cfc2878743087e) (w 0xb8a0d5c16709da 0xebe2b382e7881e 0x6ae1fa81ab0d01 0xc30f83df0c8d)))) (q (q (q (w 0x6ae0d583b3105a 0x13b40b3850f075d 0x1b9434041ab8356 0x114627683af82ce) (w 0x6ae27681ab075d 0x7121d7c7b50c19 0x14fc180834904ea 0x2974112822b0a7a)) (q (w 0x14e438741c58ea6 0x18f40e2864e8693 0x132c31583490c2a 0x1414281843f088a) (w 0x15dc2bd856f0a02 0x20b40b5800309da 0xb9c1a4c1ab022a 0x11b6001863c85cf))) (q (q (w 0xd2429fc3b30ba5 0x714547467188da 0x14e4327867d0d5e 0x1414338853d063e) (w 0x15dc2bd856f0ace 0x6ac08a816702d6 0x19e20e2c46d05ce 0x174c18f82e7897a)) (q (w 0x11b41a483b3038a 0xc387882d0c2a 0x7160d58539022a 0xc8a1a4c1150c9d) (w 0x26c1f14323888e 0xf1c12e809b8646 0x16542cf85bf0b4a 0xbac0e081970b2e)))))) (q (q (q (q (q (w 0x34180830504ea 0x297417d800b0c06 0x33c17181410266 0x15ec2b7863d0e1e) (w 0x5ac27380030aee 0x14e408a81670ab6 0x6ac1fb8349038a 0xf7a191c4ed0e3a)) (q (w 0x13b42bb856f03fa 0xabc19181ab03fb 0xc31e83490356 0x11b415781fc8647) (w 0x26a0fec1ab0692 0x16941e3825d0002 0x165c2ca859f0b7e 0x70413a82eb032e))) (q (q (w 0x26ac52e8301060a 0xfdc30182af019e 0x15dc2bd856f03fa 0x156c0b584ed09ce) (w 0x59c191842b038a 0x60d5834908da 0x133425f82050c55 0x430783af0c22)) (q (w 0x20b40b58003038a 0x280a000c1ab022a 0x1d544b887bb06ce 0x1a8c1f7843f0656) (w 0xedc1de833b13b2 0x13b4000866d02ce 0x456455800a8137 0x5ae4c681891291)))) (q (q (q (w 0x42c0d5c76f0e4d 0x11544db894907e6 0x10fc04d84cb05c2 0xef428085170676) (w 0x13b400180010cda 0xeb4127409b82ce 0x2c19a83f3146a 0x15bc1718141027e)) (q (w 0xcec21f83bd0aee 0x26c27680010cda 0x1142001c0030a72 0x13b4000866d077a) (w 0x130428340038006 0x26e4fe84ef097a 0x70610881a10539 0x9420e2c5870d05))) (q (q (w 0xa7418581cb0432 0x2b040fec09b0582 0x81604d82c1033e 0x102426189250ad9) (w 0x26c160818d14d2 0x93c2658aee849f 0x2384495847108de 0xb04102819b0a36)) (q (w 0x71444283db0136 0xb040e041c58136 0x18ac11185750136 0xb040e289770616) (w 0x2140c741c18136 0x8f429d819e838b 0x175418583a7048e 0x71604d82c1038a))))) (q (q (q (q (w 0x100c0e586df155d 0x19b418580e10dc6 0x81604d82c1053a 0x7140c28af903f9) (w 0x70404d82c1040a 0x70604d88850286 0x25dc1d38a410c55 0x71604d82c1068a)) (q (w 0x23d40cf82150a75 0xa7418581c50396 0x70604d82c10382 0x14ec4c380630bb5) (w 0xd1400c830b0c56 0x18aa0e2c09b0582 0x6418581a10f22 0x26c16081c5053a))) (q (q (w 0x2bc20e0c1c10aea 0x7162ba82230466 0x2bba0fec8850135 0x26c160851b133e) (w 0x72c0e2819e840b 0x175430a830b00c2 0x180c48a820502fe 0x26c1608345140a)) (q (w 0x15640fe81a10382 0x233c04d417f8136 0x14ec54487248383 0xb0414e81cb0432) (w 0x6d4005809b0382 0x86429d8a8912c2 0x26c160829d0396 0x104426741c58382)))) (q (q (q (w 0x1b141018569038a 0x14ec544819f05ca 0x70414e81cb0432 0x26c1608345070a) (w 0x10fc24d8978838b 0x9ac37588fb053e 0x66c0d688650016 0x7f604d82c1038a)) (q (w 0xb040fe847f109d 0x7da0fec1c50136 0x259413b86151466 0x7f437982a1073e) (w 0x26c16083450cf2 0x7140bf862b0d06 0x8162ac809a83fb 0x185451d82230381))) (q (q (w 0x2c133829f01c6 0x7f410281a1036a 0x26c16083450c56 0x26c160820512e6) (w 0x18ac3b4829683fb 0xa740d08345070a 0x67a10ac09b0582 0x8544bb81a913ae)) (q (w 0x85604d82c1053a 0x1ccc0f6803f05bd 0x7f409c809b038a 0x219441e84ce807f) (w 0x85409c803f15a2 0xb041a28385053a 0xfe0fe81c50136 0x66c4328917099d)))))))) (q (q (q (q (q (q (q (w 0x7141a283850376 0xb0414e81fd000a 0x8f40e041bb8136 0x135a01fc03f0376) (w 0xd141c28185134e 0x1a0c4cc88850cfa 0x88c0bf81c50986 0x5fe04d803f0382)) (q (w 0x88c0bf89c714e5 0x6840d9862b0382 0xfe1a2803f040a 0x12f425c826109c9) (w 0x2874160831513f2 0x233a0bfc09b007e 0x3b430a8a3b0446 0x15341e9817f0812))) (q (q (w 0x824304890f0216 0x68425d89e5068a 0x28c14f8885053a 0xb0401f8a1d1366) (w 0xd3c04d403f8136 0x26c01f862a8137 0x26e2888452807f 0x67a0bfc97b0be1)) (q (w 0x62438341b38de2 0x70603386068377 0x7161e0826d0a05 0xbea0fec1cb10b1) (w 0x8560d28205818a 0x86618582410969 0x93e0b2814f1361 0x19f434086af1275)))) (q (q (q (w 0x187a12ec07b0e8e 0xabc34c4261875e 0x4d2135c6430caa 0xe1a09ac415007e) (w 0x3542e34275934e 0xb7e35b89ba8583 0x1852175c1df0bf9 0x19c33243019472)) (q (w 0x15cc20e43238c36 0x26340b4432b8832 0xd2626284ec868b 0x180c32781770ba9) (w 0xd3e2bb844c82ef 0xd9e50b81f30d89 0xb621cfc9e3072d 0x2cc4a243a7807e))) (q (q (w 0xede01088fe875f 0xf0609082810235 0x31c2f283e10c25 0xf4e2878822878f) (w 0xf7e52e82550005 0x1f521e9c3d3033d 0x139c46c43f7800e 0xb9413289488813)) (q (w 0x994001441185c6 0x70c225444789da 0x5d430141c38392 0x72634b863c82eb) (w 0x19b4152844b84aa 0xbe424486ac889b 0x248a17cc31f0716 0xe2e4ab819f121a))))) (q (q (q (q (w 0x1dca0edc1db06b5 0xe1410e435b898a 0xfc01d877288a3 0x13141c2807f043a) (w 0x11b657a87b088a7 0x874264876108a5 0xa9414e4471870a 0xa6e14d85f088ff)) (q (w 0x81e1828223040d 0xe1403f83f906b5 0x1fe41de803f0076 0x11c4264867901de) (w 0xfe601f864e86b7 0x21221a4c4510691 0x4f4512445190d6 0xf5606d83d488e3))) (q (q (w 0x234c18d809b07d5 0x17c43b586808137 0x1f6427644898c7a 0x13be23589488973) (w 0x1072283c1a505f5 0x5ec52345119436 0x14ee454856882f7 0x104a29ec03f1429)) (q (w 0x22fc00580831242 0x15663f3867e8a9b 0x19fa2adc2ff0475 0xcec33f456d8dba) (w 0xf1e1e3861e8677 0x209a2b7c66d063e 0x24bc2b787c70e8a 0x95406385e90cde)))) (q (q (q (w 0x87c41b82e102b2 0x132c31d84cd0cda 0x12dc18a833682b3 0x24a40058569003e) (w 0x2142055c2dd0156 0x19b42f487c70e8a 0xc741e3803f0c76 0xb8c12a86d1003e)) (q (w 0x18ec15280f50156 0x200428786e9007e 0x22dc0cf81d7039a 0x2ac0b1421f8616) (w 0xb8c2d188188157 0x7b410f80ab02ae 0x7340eb81590442 0x1ba4400819f0a1e))) (q (q (w 0x131c187830b054a 0x202c45b84c1099a 0xb22055c03f0996 0x159a0acc901081e) (w 0x11320e6c40f09f2 0xb840ac876f0306 0x202c05581e705ca 0x2ae187830b007e)) (q (w 0x67c4ab85171205 0x2ac11f82370466 0x56611f89f48157 0x67c0ac82171065) (w 0x13044214159846e 0xc2c3c78b0103de 0x566055803f02b2 0x2ac0ac81e704d1)))))) (q (q (q (q (q (w 0xa3431e40ab807e 0xb8c12a866d0f9a 0xfc06380ab0c16 0x6740ff87c905a6) (w 0x9a40fd830b054a 0xe3c0b14159807e 0x5f40ac8a2f005e 0x7a40cc86b5000e)) (q (w 0x1f2416985470a8a 0x23040fd830b033a 0x1b840ff856907ae 0xbe01f826903d6) (w 0xcbc0054159827a 0x68409f870908d2 0x77c18086150c0e 0x7a426781590c56))) (q (q (w 0x15a40f580ab0f4e 0x7fc3e486e10a8a 0xbc0fd830b033a 0x1bf20acc03f04d2) (w 0x18f430a82fb0992 0xfc33687cd018e 0xbc0ac862b027a 0x7fc3e482d30156)) (q (w 0x7ec18582a5033a 0x2642017c03f04d2 0xfc37081fb0a1e 0xc3c44482d882b3) (w 0x7be0ce803f061a 0x15a44808acf1321 0x104210bc199007e 0x87e0178183027a)))) (q (q (q (w 0x2524152844b05c1 0xfc0ce866d061a 0x223c3a34233843e 0x15a420785031446) (w 0xb840f581ff0006 0x19b40e4825505c6 0x87c05586b9005e 0xfc16986cf054a)) (q (w 0x1bf42648218846f 0x19f40678291045a 0xfc31e85d50cf6 0x128430a862b0e8e) (w 0x187451f84f70d9e 0x7ec10185690aca 0x1c9c185843704aa 0x87c119818d046e))) (q (q (w 0x2ac01f866d0d72 0x18c40c74203805e 0x10dc1208217028a 0xb940f780ab0616) (w 0x7be017820302b2 0x7bc15286310391 0x80c0ac82e104aa 0xbe01f866d005e)) (q (w 0x10f436e84970715 0xbc287861d1002 0x91c46b4159943a 0x2524017819f1246) (w 0x7be0ac803f11d2 0x9ec53442038a36 0x2ea0f7c20303de 0xa1204ec3d9013a))))) (q (q (q (q (w 0x254c49140bb8596 0x51404e80bb033e 0x7bc17182e109de 0x253a04ec02f0406) (w 0xfc47486db0932 0x2ee50e88010aca 0xc2c1868185159d 0x20b405d819b04f6)) (q (w 0x215a05dca1d0aca 0x1c00481f30fb2 0x20b44be86db05ba 0x146c4748949030a) (w 0x2ac01f809d0176 0x26da04ec159005e 0x15a4055802f0926 0xfc04e88e511d2))) (q (q (w 0x203c32f40bb82b2 0x12d431586790baa 0x7cc24c841a83df 0x25f436d82dd0012) (w 0x15a447288e90176 0xfc0ac809d0ace 0x2a1a04ec02f0156 0x2ee0d2860703be)) (q (w 0x294437784931001 0xc3416c85b30506 0x27401780ab007e 0x85e37e84888407) (w 0x8662fb80c90c85 0xfc33682170c55 0xfc44880ab013a 0x9fc400421f8156)))) (q (q (q (w 0x18f2119c9b713e6 0x1e644db4237807e 0x91c18584c3054a 0x8ca11fc03f0c16) (w 0x8fc0cf89050986 0x87c11b8185018e 0x2ac017809d0d9e 0x16cc1854233807e)) (q (w 0x8fc0cf8233049a 0xbc0558185018e 0x87c01f809d0d9e 0x130c4104233846e) (w 0x2ac30a813d0c62 0x8fe10f803f005e 0x8cc11f81550529 0x276101809d0156))) (q (q (w 0x72c0dc84bd04a1 0xc340c6830b007e 0x274055802f0dd2 0x130c26281ee8397) (w 0x8ce33688530407 0x30c31e86fd0521 0x17437e8210847f 0x8fc08f86a7112e)) (q (w 0x13dc22e84a1099e 0x15a42b28147147e 0x88c35c862b0466 0x9440e981d50396) (w 0x1b3c17081cd04aa 0x2a6401f88e902b2 0xc340c6830b0156 0x56604e802f0dd2))))))) (q (q (q (q (q (q (w 0x1bf42ea805f052d 0xfc0e6c6150397 0xe2432f41d38c56 0x74c2648615096a) (w 0x60c3158159063a 0x1ba4055830d031a 0x2bd20acc02f013a 0x19b40ac80450406)) (q (w 0xc340c6830b0156 0x11604e802f0dd2 0x67c4db82dd1125 0x56612484bb09be) (w 0xbc374830b008a 0xa42022c09d0156 0x17f43b484c9129a 0xbf42e68537019e))) (q (q (w 0x88c3158615007e 0xb8c12a82e503be 0xc340c68183008a 0x27435c86e90616) (w 0xfc33680ab005e 0x1163cc82e0805f 0xc3c37781d1033d 0x27601d874b061a)) (q (w 0x1434187836311d1 0xfc04e8a050e8e 0x1d0a04ec1df0076 0xdfc46989ef0762) (w 0x23a4287861d1202 0x1d1c01782e50a1a 0x2ae01d803f140a 0x27b43e341d383be)))) (q (q (q (w 0x264a101c1df0ae2 0x10fc50f829104aa 0xfc2b88957097a 0xec0e9857503be) (w 0x1a2c21d844e8467 0xec01f8571143e 0x1344119867f097a 0x165c2dd81d30566)) (q (w 0xac433d81e10552 0x26bc0d942338406 0xb84172830b0492 0x55404e81df0466) (w 0xa9421b80fd010a 0x216101803b03a6 0x67c0d285530cf1 0xc2c11182490ebe))) (q (q (w 0x80c1528437010a 0x17c01d81d303be 0xa3c25e86fc810b 0xec01f85750ae2) (w 0x140c0fc866c81fb 0x1bc12a86e307ea 0x67c32f829108ea 0x12fc21f86790dfa)) (q (w 0x15d42b884bd12ae 0xb4c21b81df007e 0x1662037c03b03a6 0x113c14885b704e6) (w 0x19e43ab86fd0386 0x3f4037867f097a 0xfc2ba85710be2 0x14e4268867b03c2))))) (q (q (q (q (w 0xc2a037c03b03a6 0x21f4152843702b2 0x120417082e504aa 0x8242b8808500de) (w 0x1be01d81d303be 0x216185824d0ba9 0xea07ec1a505cd 0x197a042c1d3010a)) (q (w 0x1bc04241599476 0x1bc152804480df 0x1160ef85750ae2 0x19fa037c2370075) (w 0x67c18e85130892 0x11d41f8843f0cf2 0x100c21b84bd08be 0x12042f882d30dc6))) (q (q (w 0x4401940858076 0x1adc1f6811f069a 0x9f40a284b1031e 0x67c0d987ff1126) (w 0x10dc1858249049a 0xec50e82e505c2 0x12f43d486788067 0x95401982a5023f)) (q (w 0x15d42b8808505c2 0x19b406280c302aa 0x74c0378045019e 0xce0ef867b013a) (w 0xcc0ef86310c29 0x88c2ba820c8067 0xfc019863d01fa 0x88c53b40458076)))) (q (q (q (w 0x2760228a04810b 0x23a44be800915e9 0xec01f89330a1a 0x114104874706c6) (w 0x15c408f4045813a 0xec01f863d0aea 0xec18582a504aa 0x2ba4055409d808a)) (q (w 0x1d1c168827b0c3a 0x151c1f7411f8076 0x2a0c0cf817d0dc2 0x47c13786db005e) (w 0xfc04e874705a2 0x11401d830b04f6 0x1bc2b887c6813b 0x281403185d0823f))) (q (q (w 0x47c30a81850baa 0xa9424082d30be2 0xec022830f0616 0x84a022c255013a) (w 0x1bc02280fd0aea 0x11604e8033140a 0x27630a80670ba1 0x17c207ec0451059)) (q (w 0x274303411f840a 0xcc25e8679034a 0x1be07e861500de 0x19fa04ec6d50cfd) (w 0xcc04241458a06 0x55c0be80f08067 0x151c20783ef1092 0x26dc0ff86e10ad2)))))) (q (q (q (q (q (w 0xb4c01782e105c6 0xfc185830f0e8e 0x1bc02282090076 0xce0378a050066) (w 0xecc21c84eb0289 0x2160378746808b 0x51630a805f0ba9 0x47a0aac9870075)) (q (w 0xc3c185818d054a 0xec01f863d0ae2 0xfc18084c90dfa 0xcc0a281550c2a) (w 0xec0428a050a1a 0x118c33c403380de 0xce07e803280df 0xca042c27b0615))) (q (q (w 0x1b9433f40fd8976 0x516445803a823f 0x24ac2a881d5033d 0x12ac0a288d302af) (w 0x3f45028033095a 0x5140ab8a048367 0xfc0f58a8282af 0xc2c0a289110a1e)) (q (w 0xec07e8033140a 0x70e4698a5e828b 0x2c0d383590c29 0x10341b688490106) (w 0xffc0ab81fb11d6 0x187428d870902aa 0x88c0d985650ad2 0x131433c81a5028a)))) (q (q (q (w 0xfc31e82090986 0xcc07e8a050076 0xec07e8a05005e 0x3f425d874681fb) (w 0x13043a340338066 0x20fa07ec0330c56 0x79c05541458066 0x14340cf80330c56)) (q (w 0x2874019862b0b4e 0x24aa01dc03b01fa 0x131c01d40ab91a6 0x51450280330c56) (w 0xee2c980028067 0x13b207ec0331445 0x2400380030da2 0x5561fb867e828b))) (q (q (w 0x55e2fa85570bf5 0x69e33585570cc5 0x266c0d9c5570d09 0x21020e9c1a7063e) (w 0xcc1a541d58066 0x17240b785c483f3 0x5e40b885e482df 0xcc0fb416f82de)) (q (w 0x5e629b863c82e3 0x12ac05541f78cda 0xb2c286891f005e 0x7ee520865e8157) (w 0x7ee0fd81850601 0x19fa0ffc3bd0cfd 0x145c33f420384ca 0x8ce280867e841b))))) (q (q (q (q (w 0x110a11bc6d10cfd 0x13dc33f423f89ce 0x93627d867e8493 0x9ba132c0330609) (w 0x143c33f426f89ce 0x9f628a867e84e7 0x19fa142c0330a81 0x139c1e242958776)) (q (w 0xaa627c867e852f 0x1352158c03309ad 0x9b433f42cb8066 0xb46019875284db) (w 0x19fa16cc4e70f85 0x204c33f42e790ea 0xc16452867e85fb 0x19fa197c5c10cfd))) (q (q (w 0x23f433f43378d46 0xd36483867e8697 0x19fa1acc91b0cfd 0x16c433f4363871a) (w 0xbbe177867e86db 0x19fa1bfc03310f1 0x1e433f438b8a26 0xe364af867e80f3)) (q (w 0x1b221c7c4e70d69 0x1cfc33f43b189ce 0xeee4ec867e8767 0x19fa1dec7350cfd) (w 0x20ec33f43c593c6 0xf5e362867e878f 0x19fa1ecc8c90cfd 0x139c29043ed8c3a)))) (q (q (q (w 0x106e27389b487ef 0x19fa21cca130cfd 0x28a433f443b91f2 0x1126512867e8887) (w 0x23aa225c7c10cfd 0x289c33f444d89ce 0x11d6480867e889f 0x65221ec43d0cfd)) (q (w 0xcc35541958066 0xc0e01983028903 0x1d82244c4e711d1 0x139c344449389ce) (w 0x1286273851e8933 0x189a255c4e70f4d 0xe5c33f44b189ce 0x12de3b1867e872f))) (q (q (w 0x12ba267c4e709e9 0x139c32244af89ce 0x1356019889489a3 0x19fa26bc78d0cfd) (w 0x21ec33f44df942e 0x13b63aa867e89d7 0x19fa277c6190cfd 0x270c33f44f594b6)) (q (w 0x13e6273851c89ef 0x19fa234c4e708d1 0x139c58244fb902a 0xc6627383188a03) (w 0x19fa281c0330e2d 0x1d0c33f42c98592 0x144e273897c8a1f 0x19fa116c0330459))))))))) (q (q (q (q (q (q (q (q (w 0xf0c33f4515910e 0x2d601980b48787 0x145e27380330ac1 0xd0a10ec21d0cfd) (w 0xb0c33f43438066 0xdce27383728587 0x19fa15bc2b70cfd 0x188c33f416d82da)) (q (w 0x25604a867e8a3b 0x19fa245c0330915 0x139c134401d803a 0x147e48c867e84d3) (w 0x19fa195c4e70655 0x104433f43d387a6 0xd9e1b3867e8823 0x218a290c0330b01))) (q (q (w 0x71433f45418066 0xe7e1cf867e838b 0x19fa2a2c7210cfd 0x255c33f45539502) (w 0x11c6238867e8ac3 0x19fa2b7c0330bfd 0x245c33f409b8136 0x15ce40e867e8ae3)) (q (w 0x1b6a019c033040d 0x114433f420789ce 0x12e627384b888a3 0x173a273c9f10cfd) (w 0x1abc37d457594e2 0xbce179864e8af7 0x16061c6872d05c9 0x3f22c3c53101f9)))) (q (q (q (w 0x7fc40c45939516 0xac41a382ca8b2f 0x49e3ef8126868f 0x292a2ccc4c70861) (w 0x10c407e45a3862a 0x1c7c56e800a8b4b 0x1fc07e45a78fa6 0x132431d45b1870a)) (q (w 0x10460c584108b67 0xef413984bd00f5 0xa1c29b866d0a62 0x1c3c01945b7911e) (w 0x5dc17982870c9e 0x9141218a890402 0x10ac2598199033a 0x17541d484e48067))) (q (q (w 0xbe4277806308be 0x19ec32f86fd0cf2 0xbc31582870c9e 0x12fc26084bd0d02) (w 0x12cc33680330976 0x1b2c26a40338e12 0x18c40a089c90016 0x91454482e502ee)) (q (w 0x1304179862b0446 0x2944df84e5097e 0x113c221833b097a 0x223c01981ff13d6) (w 0x6640ce82870e12 0x2704213842b0966 0xbcc2db80fc8067 0x12cc1f680328403))))) (q (q (q (q (w 0xcc25582008067 0x90e25d84308403 0xba019c0330402 0xa040cf42018fba) (w 0x916187830d03a2 0x5d62f881750c9d 0xa063ef8add0745 0x10c2143c43905c9)) (q (w 0x151c16c42f3898a 0x96012811885b3 0x4e40f181830e35 0x140417241198e66) (w 0x4e626184cb027a 0x3f217cc1df08c5 0x29c1c943a38aae 0xea61ad800a8727))) (q (q (w 0xfb61c284d30439 0xb2a1d4cab30751 0x25043c142cb8456 0xe62227c0a707ca) (w 0x193a035c06b0d82 0x1a0c33d867d074a 0x18ac1e683cb0ace 0x13341cd86c1098a)) (q (w 0xe9601f84bf0732 0xf3607e852d0439 0x250405389890749 0x38404a43a587ca) (w 0xb4204ac3e51282 0x132424c865108fe 0x1d7c07e81a10a5a 0xd2401f838500fe)))) (q (q (q (w 0x18ac2e5809504a6 0xe9401f84bf099a 0x11e204ac05d0c2a 0x134025840f1282) (w 0x17c11481df0116 0x2c01f85cb0736 0xa72025c16f1282 0x177c4fc8551039e)) (q (w 0xa9402585c5056a 0x1fc0b782650992 0xf9430a80a7070a 0x12e01f85cb01c2) (w 0x18ac02583cd0ca1 0x12fc1cc84c9099a 0xe1403f83a5012a 0x12e2278349007e))) (q (q (w 0x34c02580a70751 0xfb2025c04b07da 0x6c005804b07d2 0xa52025c0a70096) (w 0x674137404d8b4a 0x17e17282e303e6 0x3f2045ca9501f9 0x40c41840958006)) (q (w 0x1fc02686c08207 0x11b43ca404d870a 0x133426280050732 0x6c262800f009a) (w 0x18ec05380fb0026 0x72a026c04b0992 0x12fc266862b0992 0x69401d80fc82df)))))) (q (q (q (q (q (w 0x1340b7860d0c2e 0x1334264862b0c76 0x30c1c2807f098a 0x13242c9403b8096) (w 0x10c4025838500fe 0xee01d84c503fe 0x132454584310b61 0xec07681b68097)) (q (w 0x1fc50782a2809b 0x193c1568465070a 0x5be2f8804d0c7a 0xdac01d80eb1279) (w 0x72e02685b2836f 0x192432d837f0bf5 0x55c2ce8652839f 0x8a652a82bf0aae))) (q (q (w 0x132407e821f02cd 0xe1403f83690396 0x1e0a0b7c1b702de 0xec053816f01ae) (w 0x6de15e863a82df 0x1a9c1aa854b042d 0x6c06b83990642 0x7fc27b82a90cda)) (q (w 0x1064053805f05c6 0x133431584c50076 0x5bc264838500fe 0x1204327401b809a) (w 0xaa42a785d50e1e 0x60c0c0810b0212 0x29c07b832b105a 0x1334315803b02be)))) (q (q (q (w 0x6c002804d02de 0x6c2d281fe8037 0x6dc1c2807f098a 0xec1c9804d0992) (w 0x6c09e803a8037 0x1e2c1c9803a8037 0x6e00d81650076 0x1d7201dc16b05c9)) (q (w 0x4c435b80530312 0x1407880fb020a 0x434418404d807e 0x14e01f800501e2) (w 0x14c09180510dd1 0xfc00280f10312 0x140788103009a 0x3f2026c131007e))) (q (q (w 0x1f40058081028a 0x4f40af803f00ee 0xfc26589bc80a3 0x4f443f881880a7) (w 0x19b418f811900a6 0x19e432f803f0fba 0x132c3ee866d0192 0x60c2f8803f0c7a)) (q (w 0x146266805300a2 0x222a029c4cb0a81 0x148202fc30d0e0e 0x18f4496827b0006) (w 0x17e02f803f00a2 0x17e02f8707033d 0xc3402f81d1061d 0x10c4099859680bf))))) (q (q (q (q (w 0x26f40c780fd1172 0x18f4496805f0996 0x1de2668051007e 0xc2c200810907dd) (w 0x111c0ff87bd0c42 0x18425a843102ce 0x17c03b86150baa 0x14426084cd0cbe)) (q (w 0x14431e892d01fa 0x17e01f84cb137a 0x18f4028892d00a5 0x1fac3404053807e) (w 0xef416485050eb2 0x14c218816703fe 0x19e4405805f047a 0x130433e84cb137a))) (q (q (w 0x59c0fc4053807e 0x19e4029866d005e 0x18f4028892d0996 0xab41024053807e) (w 0xaec4f2829c80bf 0x6c1984061833a 0x4f428a407790ee 0x1a0c017864e8103)) (q (w 0x1842e1819e81ef 0x40e11a85a081f7 0x58a082c5550d05 0x48e075811980da) (w 0x1743954131827a 0x5be20689ea82d7 0x22741f8832d0015 0x224c2b184a111a6)))) (q (q (q (w 0x5bc24f84910f96 0x5be2188365020a 0x1da444181fb0321 0xed43dd418980ba) (w 0x8c0c441cb8636 0x72c3b486d90d96 0x18ac0b584c501f2 0x5bc4d48431098e)) (q (w 0x5bc3df800b020a 0x9dc56687be8047 0x8c218800b12da 0x131c180862a82d7) (w 0x8c0b584c501d6 0x8e21881e50862 0x2ba0b5c3230c0d 0x130c00140af8772))) (q (q (w 0x5be295828d04aa 0xfcc054833512d5 0x2a600181ff0892 0x224426380510269) (w 0x11c56f4051807e 0x105409c819904ce 0x7a43e8413580a2 0x4e409a829f0eda)) (q (w 0xa7a09ac051082a 0x4e61ca83c50586 0x6d42674135826a 0x30415082e715be) (w 0x4d407683830fba 0x4d6028864f082a 0x1b4c00a84cf0015 0x304150839f027a))))))) (q (q (q (q (q (q (w 0x14420a80ed0fba 0x12c43954189826a 0x72e0c48051082a 0xa644a583410c5d) (w 0xc7c20a857f0396 0x43c31681890c52 0x68403f813500a2 0x14439584148397)) (q (w 0x72c3b6800b133a 0x179a0e5c051082a 0x18d406180d907c2 0x15fc0e5829d0542) (w 0x624314831f082a 0x4d4028810f0c5a 0xb0c1cf407f80fe 0x1fe03f8135078a))) (q (q (w 0x105403f80e309f9 0x199a03fc13500a2 0x14420a807f0e66 0x1443b68414826b) (w 0x3a43814189826a 0x4d60288415026a 0x1fc09a89430311 0x4d602885e080ff)) (q (w 0x4d402885430829 0x10543b680bc8313 0x2f60f6818900a2 0x2f4028810f0c55) (w 0x20b205ec13505ca 0x105403f80bd0526 0x14439b407f80a2 0x1fe07e805180fe)))) (q (q (q (w 0xe8a05ec05103a9 0x14414640fd80a2 0x10c41ca8002821f 0x6261048806826b) (w 0x68a0e5c4030ae5 0x68e33983bf1102 0x2b644c08ac3096d 0x68c32141d5827e)) (q (w 0x4fc00485310a5e 0x2400384f703aa 0x1c27b41a3827e 0x7e6004813f03ab) (w 0x2520fdc0510a2d 0x14405681a3098a 0x68c25c807e812b 0x25609f809503f2))) (q (q (w 0x20620d1c0d513d5 0x2404a813f13aa 0xb8c09f82e5015a 0x1445184095827e) (w 0x7e605e8642815b 0x84210fc0d507dd 0x144107421180a2 0x84e0288212841f)) (q (w 0xa3a11ac05104c9 0x144145423d80a2 0xa2e028829084cb 0x1daa146c0510b11) (w 0x14401c428f80a2 0xa4602883908073 0x1352149c0510b19 0x144116429980a2))))) (q (q (q (q (w 0xaee028848a845b 0x85a15ec0510add 0x14405d421780a2 0x22e028808a8177) (w 0x5ba161c0510b0d 0x260403f405180a2 0xb9e09984fa82df 0x29fa190c0950015)) (q (w 0x954087433186f2 0xd562c0862a8683 0x13216cc28305b1 0x5fc30a404d8012) (w 0xdfe29387ea82ff 0x137a1c1c52907b9 0x149c0564391899e 0x6ae01f81aa815b))) (q (q (w 0x19ca13ac38504e9 0xe1410e439383f6 0xe8e249807e873f 0x28c1d2c49900fd) (w 0x201c1a482e503d2 0x21c4264801b000a 0x13341cf814106d6 0xfc446983a48147)) (q (w 0x127400d85830992 0x134c0a088710dee 0x28c1cf834906d6 0xe7e0fd866c8147) (w 0x1fa1d4c2bf00fd 0x2fc10b43b98862 0x15f427883510a1e 0x1064215841d0796)))) (q (q (q (w 0x1fa05fc32b0cda 0x13141dc43cb9516 0x28c26481b7079b 0xe621eec36b083a) (w 0x18aa1f0c57d0d4e 0x12fc26681cd839a 0x6c57380a30992 0x18f21f4c36b083a)) (q (w 0x2af43cb43ed8586 0xcf41a883150d82 0x1ac2648559000a 0xfa41ee841d052a) (w 0x8a40e7440d86d6 0x61c049822300fe 0x19b4533804f0316 0x18ac206842f02ca))) (q (q (w 0x28c26684c5097e 0xd4418a86c10832 0x13242ac8005067a 0xf7420e829500d6) (w 0x20020c3c36b07d2 0xaa404f874f05ae 0x27c000807e813f 0x27e3368a670322)) (q (w 0x2fc04f818d042d 0xcf4336841d052a 0x143c20c842b0ab2 0x2b9c03584f1030e) (w 0x132400d829507c2 0xf742ac841d0832 0x1426283e9097e 0x18ac051836b0012)))))) (q (q (q (q (q (w 0x1ae0a08701099a 0x105a04fc25b0515 0x1b3403f40a383fe 0x61e1528234817f) (w 0xa2a0c5c0c30515 0x155403f4191819e 0x85e31d807e839f 0x842114c4d100fd)) (q (w 0x841e0425b8342 0x4cc20842d781be 0xa0c13d8232867b 0x49e39881268467) (w 0x1d0213dc9bd00fd 0x4ac0ae815f0e02 0xa042ea412b82ca 0x594095860302e6))) (q (q (w 0x1cec03f412b8be2 0xa0e263805282e7 0x5221a8c165061d 0x2a0a4c04f048a) (w 0x67c53d81491306 0x24520a4c241048e 0x1c01f8133071e 0x7cc261806e848b)) (q (w 0x14122856103be 0x18ac0cf82230292 0x5941a88241048e 0x5fc141803f0c7a) (w 0x1be09585ef0256 0x37c026c04d0015 0x526082807e8257 0x25640cf816512b9)))) (q (q (q (w 0x1bc0b2895b00de 0x91603783450483 0x37c3748025033d 0x1bc06a804c804b) (w 0x5a2026c24102d2 0x1df418d428394f6 0x1adc08d80270022 0xa0c06f802500b2)) (q (w 0x1bc0b2814d02a6 0x96122824102d2 0x9e20080df0fe1 0x47418789630dd1) (w 0x10a4013804d0506 0x5a40378165084a 0xd42012c0250482 0x76a013c24512fe))) (q (q (w 0x4ac09083f10022 0x59420182d311b6 0x5a403780250166 0x37c02640118482) (w 0x20c40b4404d80de 0x1fa02cc06f0482 0x19e435786fd069e 0x1a943f4867b0986)) (q (w 0x1a0429581bb0c56 0x19f401f863d0022 0xb3c0cf83f1063a 0x9040b48027048a) (w 0x1bc01280590226 0x1f141514011809a 0x21c04480770cf2 0x175401f863d096a))))) (q (q (q (q (w 0x1640898241004e 0x46008806f004a 0x67c01d81470de9 0x940088683102e) (w 0x5940378169048a 0x4f41ea40118482 0x19a2008c01100de 0x44036817701d6)) (q (w 0x25c1be808e804b 0xee26180a8804f 0x3ac0b2802502c1 0x1360b28160804b) (w 0x44026806d1189 0x1092012c0eb004a 0x444d289b10d96 0x4cc4d8404d804a))) (q (q (w 0x53c012801100b3 0x1340b286b700ae 0x944d282531362 0xcb43c3404d8022) (w 0x15c02a831b033e 0x1bc45f809080df 0xb5c08d81210172 0x94c06f8021009a)) (q (w 0x440b289a51362 0x44129404d804a 0x844d2406f804a 0x1be012801100de) (w 0x1fa433d83730775 0xdec1cd85690d06 0x4840e88a890446 0x1b2c18d802705ae)))) (q (q (q (w 0x2e44a3867d117e 0x269403780df0236 0x44129804d1362 0xc6c214802502ca) (w 0x37c08d80b90d96 0x26c44d2806f02ca 0x26c2013c011004a 0xff435f86a713b6)) (q (w 0x9402689a5004e 0x1fd418d40258022 0x136110862a804f 0xfaa037c07b00fd) (w 0x3540aa40878036 0x110c0218a7c8113 0x68c212800b0056 0x7fc05185590ffa))) (q (q (w 0x269401281650266 0x23e00882531362 0xebc005812f108d 0x2694012816500aa) (w 0x15600882531362 0x146204bc0e111e5 0x25c1f640a38022 0x94c4d2816506a6)) (q (w 0x93a04bc08f0022 0x2e404b831b06f2 0x10c404881d1156a 0x28c0f880410eea) (w 0x4bc05b819f0052 0x94c4d889a502ca 0x23e02a808f0022 0xa416081d10131)))))))) (q (q (q (q (q (q (q (w 0x2cc05b814b033e 0x23c005812d01aa 0x26c44d2802502ca 0x23e02a801104a6) (w 0xc6c0cf8263015d 0x35405988b50052 0x2c35b82df025a 0x154047804f00ae)) (q (w 0x5944d289b104a6 0x5da012c0250022 0x9400881650502 0x1dec09388c48053) (w 0x59400880250052 0x96156823c8023 0xd42a881d710b5 0xd606f87f88053))) (q (q (w 0xfba027c4390e49 0xa02ac3bf01ca 0x10c40fd40578682 0x15e1598056811f) (w 0x1fa04bc4310585 0x79c3154099834e 0x143c23787088147 0x95402240a988ea)) (q (w 0x1160d286ad0516 0x55a057c8e70c85 0xa5428f40b7805e 0x8d411885d48173) (w 0x2f605e866c81ab 0xee2075c2310469 0x30c08741138986 0x47625d83b88237)))) (q (q (q (w 0xc6a093c4ff0015 0x8d2095c6b70fc6 0x2372096c2ab045e 0xd2c054412f87fe) (w 0xc5c1ff84ec828f 0xfec426414b862a 0xd2c1e8414f876a 0xf220a9c1ff04e6)) (q (w 0x5560ff82730696 0x4aa029c0530c55 0xc6c19386b7010e 0x4ae1df821e810f) (w 0xcda0b0c3830be1 0x32402b416988aa 0x68e0d4862a80af 0x6fa0d4c2090371))) (q (q (w 0x6c431541b98412 0x1f603e862a8363 0x7ca041c2090105 0x7b431541bb8412) (w 0x74610d862a837f 0x1dfa0edc20904a1 0x8242da41e78412 0x7c63de862a83db)) (q (w 0x2a620f9c2390c55 0x8241cb41fb8412 0x87e10484128437 0x18aa110c69f0c55) (w 0x8244e2422f8e66 0x8e6333862a8463 0x18aa120c59b0c55 0x8244db42458dda))))) (q (q (q (q (w 0x6600c862a84a3 0x2bd2140c209090d 0x152431542838412 0x1ce039862a852b) (w 0xd9a159c6410c55 0x82423642c18412 0x7be10481ee8587 0x18aa167c2090a99)) (q (w 0x80431542d78fba 0x40e081862a8403 0x73216fc5990c55 0x82409741cd8412) (w 0x4ee09d862a825f 0x57a104c0110cd9 0x440b2815d0b5e 0x5860b0866c861f))) (q (q (w 0xc6a18ac2bd0c2d 0x53e4698409029e 0x4aa0f1c18103c5 0xbb41a3412b8806) (w 0x1bdc48942ed894a 0x2cc14b43178e12 0x10ac348814d079e 0x1de20180768167)) (q (w 0xbb20a6c29b0cf9 0x11bc097427984f2 0x1ce06c8072825f 0x25a42f882b50509) (w 0x15ec35785d500e6 0x2adc03f40738d02 0xa1616f807e81b3 0xa5e06e81b10541)))) (q (q (q (w 0x7b620e81ed0655 0x10ac34888a90ad5 0xa6e09989a91162 0x14ea142ca8b0509) (w 0x196a150c9a90856 0x165a15ac557055e 0x200216fc33b05ba 0xc16e88190552)) (q (w 0x6fc15180a300de 0x1ba176c7b3050a 0xbb63d982ed02ce 0x85a193c2731001) (w 0xd1621f81bf05be 0x74c16e853f1031 0xd1415f8a950006 0xb7c33682ed064e))) (q (q (w 0x10fc05181bf0546 0x2a0e9c2850f66 0xb760ff81c508a2 0x554282805304b9) (w 0x1ecc10b843f077a 0x13212ec2a3050a 0x50411b84e70fda 0x1360ff82e503e2)) (q (w 0x9c38483770f75 0x1c3c08d80278fea 0x7fc1828155009a 0x74c142843f0c7a) (w 0x95422385770546 0x1363d9825d0006 0xc12a870f0391 0x103c23a41c98cda)))))) (q (q (q (q (q (w 0x72416482e503e3 0x10fc12e804d005e 0x1360e982850f66 0xb74291832f09fd) (w 0x7261b183bd03fe 0x1343d9816704f5 0x74e09a83a4809b 0x74c1ca833b017d)) (q (w 0x1ecc0268135087e 0xb140d1829c817f 0x1cbc09f82208347 0x13405f80a301f6) (w 0x1fa110c2e103a7 0x1343d9825d826a 0xa9407585d6850b 0x21bc11c81b10206))) (q (q (w 0x14b432882e50282 0x88401888f5050a 0x74c0d18019007e 0x74c1eb804d017e) (w 0xa5c39740eb809a 0x2fc16389510ece 0xfc07589a51362 0x1832026c83f009a)) (q (w 0x7444f340bf862a 0x582075c1a30146 0x20fc33e80d50482 0x193c387865f063e) (w 0x18f433c80530d02 0x1ecc16b866d0546 0x1f40054053809a 0x4ec122815f026e)))) (q (q (q (w 0x4f43d9805302ca 0x1b340394053809a 0xfc32782d70cda 0xa8c41f80190cbe) (w 0x85a00cc053009a 0xd52029c04d05ae 0x13409e80530862 0xa844a840538f66)) (q (w 0x20fc051832680e7 0x40c0f9819e8147 0x80403981930146 0x206449f815f0566) (w 0xc641c5807d0e56 0x4f400282d7000e 0x10fc029807f02ce 0x18ec00c82a30f66))) (q (q (w 0x1caa029c04d05ae 0x1f60df80eb0eda 0x1f44018822f10dd 0x64029829500fa) (w 0x55c03f4019809a 0x136042826e8063 0x1e4a029c5570cb5 0x7c4164407d856a)) (q (w 0x665478018810b 0x1fa051c0c310f9 0xe1c32f40d582f2 0x18dc0de828a81d7) (w 0x1fcc16c830a8207 0xfbc2d584c50506 0x81c05280070012 0x64171802f04de))))) (q (q (q (q (w 0x4ee5458148826f 0x4ea0b0c26f05c5 0x8ea09bc2e5026e 0x28b400c41a39516) (w 0x6409b81a28363 0x7d425380388347 0xbcc26c86068073 0x19440d2860f03be)) (q (w 0x4de00c81370c6e 0xb920dec7a50515 0x8ac0ac4137826e 0x10c426286fd0032) (w 0x56600c81a3026e 0x68c09b822b05f1 0x640ac860d0c2e 0x13140b5413785ca))) (q (q (w 0x644ff861b03be 0x2a2c1dc82e5026e 0x95c1538264826f 0x26c405989a482b3) (w 0xc42059c01102ca 0xf2a0b5c437151a 0x119a09bc1370486 0x68e16585f308be)) (q (w 0x674128827f1525 0x27e065809e837f 0x194425185030345 0x1a1c00c80ab123e) (w 0x6417582e48157 0x6403387e08197 0xc2a065c6170196 0x8ac32881a38f12)))) (q (q (q (w 0x32c11184bb0d0e 0x1f1400c40cb8032 0x744033857883a3 0x32c30a80190862) (w 0x74609b83cb0862 0x13140ef81c10cd5 0x7062aa843105ca 0x74e11181a30c9d)) (q (w 0x1c2c33680cf0175 0x146c02f85f7059a 0xd720f9c019034a 0x2c196801f011a) (w 0x100401583c1006e 0xbec2fb80c3019a 0x19b424e831b00be 0x11f434c826b0e92))) (q (q (w 0x89404a859503e6 0x9c40e9822b044e 0x32c0d2819b0352 0x88c0d185cb103e) (w 0x1314216402b8032 0x7040d1802b00ce 0x32c0d28a8b0486 0x6409b83cb0862)) (q (w 0x22f2015c1d10446 0x88c01581a30976 0x10c409b801903a2 0xf8a015c63d0796) (w 0x1341704037808a 0x844109822303be 0xbc011815b008b 0xa42026c13f0032))))))) (q (q (q (w 0x8ac0968159013e 0xc8c26c8a1908b2 0x1a2a032c06700ca 0x8ac0d8826f0156) (w 0x1a1c330865108ae 0x134262813f0032 0xac09d83cb0976 0x10b427486ac811b)) (q (w 0x2340d282110516 0x1342628a8b0032 0x33c09d83cb0976 0x2a2c00c80650056) (w 0xf2c25d804d098a 0xeaa032c02b0276 0x1adc01086cb117e 0x1954005805f0bee))) (q (w 0x17e00c85cb0446 0x16c02f822b0c9d 0x84410981df04d2 0x19b4011808d034a) (w 0x13425d80f900ca 0x4cc09f8141098a 0xac54580190796 0x4d8276))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,128654806835287),(1,15704932475),(8,1761313),(12,46),(13,14161666199),(14,109413688991858),(17,118205755318287),(18,4353724365610353369110),(19,1139528917453521046),(20,75263602129241702866690182),(21,1035927980457803891),(23,16980295873),(24,1135035759159328792),(25,139104395567159),(26,968389382498361479),(27,292184982321294113260064595990),(28,262461726365927323662845018150),(29,1040449721489907826),(31,1581239),(34,58337386068837458625478670),(35,100616589533323),(37,128656753475699),(38,581901338414083045177145163807),(39,14429544562),(40,8522949771332191445014),(41,1135012667468898368),(42,118761685508243),(43,70726698891498371206799385),(44,105563720736801),(48,136901480063111),(53,1695883),(55,136354878374010),(57,16980230301),(59,1121523315238363289),(60,1139522869333803122),(61,136354878374007),(62,623996741834588750810601431095),(63,999542),(64,12282224754),(65,7600707155339020124207),(66,1139547610090266738),(67,968390482010407065),(68,8486470661086244921458),(69,1135035759561981982),(71,15704416343),(74,16107331696),(75,15704416311),(76,1135035762783207502),(77,75264155635162102235725938),(78,9298276030114432434290),(80,954879131560116373),(81,5571448165806331281439),(84,1139547610426310770),(86,4464575984431777832985),(87,72542264084485346488082464),(89,9334917279297242554401),(90,9187577533131656142956),(91,8634040102929401077784),(92,136904366006386),(93,35667111955634564930650126),(94,14362296375),(95,1035927980457541662),(96,118209849516179),(99,963870386419859479),(105,100615582834826),(106,12214812759),(108,1117024657171439728),(117,113255066976270),(122,963870386419859607),(123,14362312768),(124,16980467917),(125,136901479989383),(126,8389574763),(129,475423986818720162185497428006),(130,16912441459),(135,531455546046693398),(136,36574359983907315428810799),(137,15503114355),(138,8523364151432687272074),(140,716157013214765191),(141,680108418677530674),(142,16174202995),(143,1139547609016713330),(145,968361341395017863),(146,87421711753363),(147,1053963273177809030),(149,136903627317395),(150,508942495712092192),(151,9187519004480523280431),(152,118208171483271),(154,15704973435),(156,12349530226),(157,138553901629555),(162,15704678523),(163,1139547610426302578),(164,16912400499),(165,1121523315238314098),(166,8855121769048761032736),(167,623997044324469258868909244531),(168,355825057190502431),(169,9335174030109829611634),(170,9335174024062515658866),(171,1135035759159369752),(172,4353949551090421112870),(176,819754098563891315),(179,16913350779),(180,1040456322989613170),(181,1085473625417875616),(182,1121514514984001650),(183,1080990366620926064),(184,549504031027224607),(185,16643997751),(186,105563586494497),(187,105563586428961),(188,12214788183),(189,10671595673),(190,1237139),(191,86871888822305),(195,101709188038688),(196,8486326530504804843567),(197,680108418610380838),(200,4353823444802960932895),(202,13282196227155414196269),(203,222104838832168),(211,1135035762783248462),(213,1116998822406758552),(217,1053968765031506022),(219,126457998655607),(220,1035927981061619759),(221,1053936882281431087),(222,6272586604278739943446),(223,1139542662825025583),(225,626472924366146531271154008233),(226,124259243548786),(228,9298276034515230711922),(229,1121514514984124530),(230,8855473083361042497583),(231,8389574771),(234,84672261472370),(236,131957033476281),(237,8855234387083904811055),(241,64684246689392452439253131),(242,1925259),(243,1035929631335964719),(246,69521130744132465612185647),(247,8855473096554242039855),(248,1139547609083633778),(251,14362787959),(252,1080963974315245655),(253,1080963428250681391),(254,100617193595030),(255,14430134386),(257,12148170866),(258,4353683833213707083801),(259,950359589014364275),(260,704545),(261,968361341193699466),(262,139104664068210),(263,26391433527310),(264,26391433494542),(265,25841342136334),(266,35667111960142563678347289),(267,126458199982202),(268,8855256894083166822423),(269,8486326515110568149039),(270,12281856078),(271,1035946124077326383),(276,136351656657011),(278,35667481124721362760622097),(280,8633846428353745231919),(281,115461137539186),(282,35737886392352),(283,98415552807026),(285,105561304514607),(286,531455546046595094),(287,15705333875),(292,134705409581170),(294,124808731189362),(295,8117432170432412352545),(296,128654807236655),(297,105563720646689),(300,824246153319137418),(301,91812442529806),(302,15704973430),(304,9150449851754554531870),(309,9150666030035837517881),(310,12013690994),(311,819754100241612915),(313,139104933027954),(314,648580474050527246),(315,98416425255046),(316,2535598340221989761007330443862064),(317,15436529786),(318,139104664330354),(320,1035927981061693487),(321,1053939631060500527),(323,118207835889778),(324,294663884419202946561789394975),(325,531454995955236886),(326,562985691307573277),(327,544983387358937113),(329,67078330433601),(332,9150404799259365212192),(333,1139547058992406685),(334,136901547188390),(340,134704335839346),(344,62129655382064),(347,8634044598283698094194),(349,292766964282294289),(350,8188125239),(351,1135035761172635702),(352,1053942929662296111),(353,579418808837617502599097942063),(356,1139547610090717298),(359,65289927183379576785027119),(360,292764765326147615),(371,100616723734642),(375,9187577556224219463794),(376,4575067278447493840924),(378,508942495175229478),(379,294653608033182348305372545055),(381,4353683833213707083798),(382,100616455241842),(384,113260301246479),(385,292766964349526048),(386,1139534964968824946),(391,6715330999843625779233),(393,216059672625224),(395,1139547608815567002),(396,70730056581745549841088627),(400,131950657454192),(405,963881381267652723),(408,8154384206473894936712),(411,118761685827698),(412,1121523315976364201),(413,124259243802738),(414,106113409359986),(416,806209208243904534),(417,62129655324743),(420,13893034107),(421,1139547609486778482),(422,9335174030109561127026),(428,13557194866),(429,13893034119),(438,1139547610090496114),(447,544999334170386488),(452,360331405596942367),(453,136904365744242),(454,10335969394),(455,833265996957630579),(456,100615985389702),(457,1080981566501314672),(458,12282388594),(462,15771844747),(463,14362296435),(464,118208238706835),(465,126458199490675),(467,1116998822540869784),(468,1135035761172594742),(470,1116998272919207993),(472,1139547060938580083),(473,1139547610090455154),(475,435807185773817442327222927495),(476,15704440947),(478,134155586953330),(481,16174719090),(482,101167351783538),(483,134155586691186),(485,126456052007027),(486,13892501619),(489,9335174016363585175666),(492,101167352037490),(495,8633630217082751082527),(507,9298262513267900473459),(508,1499200),(514,136903761952921),(525,9298280536463375671411),(529,16980582613),(536,15704481907),(537,16644579447),(538,4353895502396998934550),(539,132504104665261),(541,129204898603122),(542,1139547610694869106),(544,10738720922),(547,15704957051),(548,118207835979890),(549,16375767154),(550,1062978718233084019),(553,13893034102),(555,53801737380843323788746783),(556,508942496047685664),(557,1040449725516800150),(560,65289927304997658451706002),(561,463901001410535466),(564,1044962120431878259),(565,136902151151776),(568,118208171524210),(570,139104932823154),(580,100067639115891),(582,128107534688406),(585,126458199466099),(588,136354877857907),(599,1058458625931321459),(600,117657341878387),(602,131955220938833),(616,136351656632435),(619,120960709116018),(623,12282060914),(627,118207097659506),(629,100615851130994),(633,8006751720834031911056),(634,9187537010630480781426),(635,84671657459826),(636,1058463570847686771),(637,100616723710066),(641,292764215570325529),(643,35667111960142563678347286),(644,87421443268753),(646,1139547611030438069),(647,1139547610493419634),(648,945840589512499214),(649,1103481976277581939),(650,12282183794),(654,12282126450),(670,76473708774696121416556696),(674,76473745564587181741637746),(681,12147966066),(684,118211057238130),(685,67078128672815),(686,4612235521361185693788),(687,563012083009683516),(688,12148097138),(694,1139547610694828146),(696,129204898324594),(697,118761685434482),(698,9150449851753615007760),(706,9187446939189165613191),(709,1310879),(711,128656686112915),(712,6825826762268489277462),(715,8634044613675988369522),(718,4169256924873861890073),(719,3318087),(721,136354006147224),(723,87971601784977),(724,569500175105554534359414202398),(734,1728659),(737,136901479964807),(741,1080969473349263407),(748,626472923628209212677684568199),(750,10134569094),(753,4538444041465041969177),(759,86871620321313),(766,216198623455862798),(768,1035945572509343772),(770,1080992568866095151),(771,211692274780987406),(786,968383331963191431),(792,1392799),(793,9187559539076192723097),(797,126458199982199),(811,118209782268051),(814,1135043461243691128),(826,716152614832693382),(851,14832836817),(857,1117012018828288152),(859,119311441690777),(862,4464503914743112024095),(870,136354878636151),(871,136353804632183),(873,968374535870169230),(883,4169256920475211390990),(884,106115288629401),(891,139102114128026),(894,126456051392551),(897,10671579270),(898,1117005969500332110),(900,16980353224),(903,136352328237113),(905,1121496924475826326),(906,113810192195723),(908,1116992773750186014),(911,87971601784979),(913,84672194404486),(917,10671538318),(924,1116998272918937664),(925,16643973175),(926,16644489335),(936,9298212941231439749181),(941,100616656593031),(948,927828394320977935),(954,6494024117452704669832),(973,1302561),(974,14765670559),(977,932333094467477639),(991,14430060691),(999,4169428061659701960721),(1000,11946770591),(1001,87421443252359),(1010,14765605023),(1014,118211594215559),(1015,6567594895121536376846),(1017,1139544861848199306),(1019,134704738697353),(1020,968389382498336903),(1021,1116998273120706712),(1022,14094540954),(1024,1139544862251368620),(1026,9335174029561080512725),(1036,1053957775351300234),(1037,435806883542358030672054009992),(1039,139103993176218),(1042,8154384215269987958920),(1046,1458335),(1047,549504033309073455),(1052,14765629579),(1058,932332544376094859),(1059,11611095179),(1066,87420973490319),(1069,75264192533143952200892568),(1070,64684246680382504472526987),(1071,136902151151792),(1076,129207381934285),(1078,544999334170386520),(1079,100617327558790),(1080,14094516363),(1081,12953313433),(1086,4353683833214512390166),(1088,118209782145162),(1094,770151273629868046),(1095,1974499),(1100,833231356367863840),(1103,118211594018951),(1104,132504104468625),(1105,968386083359547545),(1108,130305953980587),(1109,1040449725516685447),(1111,932332544376094855),(1113,1040450275608289415),(1117,968387730009702535),(1119,118761685377159),(1121,15772000410),(1122,105563317993505),(1125,1040450275608092807),(1128,1139544862318362829),(1129,136903762043084),(1130,1121502421899804825),(1137,139103993299117),(1139,508942495779250208),(1146,100617327837352),(1157,6715326495144419672203),(1167,139104932954293),(1178,968389930576674995),(1180,1035941176207663182),(1187,132505379938449),(1189,129204562944139),(1191,14094516383),(1192,1392797),(1194,87421443268750),(1196,106114214731921),(1198,106114483224721),(1206,1269894),(1210,15705161875),(1218,136902150955161),(1219,106114953126033),(1221,7600878300365559554063),(1230,101167351849095),(1232,12953313437),(1234,105563720712225),(1235,113259362263121),(1240,105563720744993),(1246,15436529783),(1248,139104395952301),(1255,138554573144173),(1257,4353724365611158724633),(1262,15772303499),(1279,8855473083357954695207),(1284,968375087236694151),(1285,8486430102296889712670),(1292,8486430115490425069607),(1294,139104932995265),(1295,9150620988537844391975),(1301,355825057190371342),(1306,118207768879242),(1309,355810761995763743),(1311,14832722090),(1315,10738720925),(1322,1135039063197180016),(1323,8117346609186519335060),(1326,391843957598208031),(1332,9187577548526832779416),(1334,132503232192657),(1340,10403004550),(1349,126456051982451),(1350,1085473625149415596),(1354,1135035759562022942),(1357,1053968764628787306),(1360,9335174031759029764248),(1361,1035927980054863896),(1362,869295894964707473),(1363,1117024663345487984),(1365,869295894763405457),(1366,12282298507),(1367,8855486620552029077654),(1380,9150553451042148909206),(1382,129206240821402),(1391,8523224525001234464906),(1393,623994626214584615929455706284),(1398,1135035758622498832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf2c011813f0089 0x69409d802b005e 0x11600c804d0c2e 0x4b417a803908b1) (w 0x12ec30d40398456 0x183c24181590072 0x13430b81a5008a 0xee431e8a8b0032)) (q (w 0x6540cb40459516 0x25c31e404d8b72 0x196a022c0450986 0xa6c4a8405f839e) (w 0xa9412d829c80cb 0x6bc14e408d91ce 0x22640604097858a 0x2ae2968170813f))) (q (q (w 0x2c55682c50385 0x3e446988050b0a 0x1142618019043e 0x1944055864a8183) (w 0x234c1b284ae8157 0x3bc1fb8aaf0a96 0x2c2e1806101f6 0x30400c821f03ca)) (q (w 0x2822030c0450986 0x87c00581ad030e 0x1fbc47a80190456 0x79401183b107f2) (w 0x130c02280610032 0x130c030849900fe 0x18424c81490cfa 0x28fc22640618986)))) (q (q (q (w 0x3060f584ad11c6 0x62402280fb0bb9 0x79406080fb10de 0x1a0c26180450032) (w 0x18426183a30aaa 0x1d6c0a686808183 0x115c12f886f033e 0x197c00c81e50762)) (q (w 0x11433e803f0c9e 0x184249807f0182 0x18424981490986 0x2a030c6150986) (w 0x2ab421187090bb2 0x4bc19c850d033e 0x1fc04f8605047e 0x27e00c822b0862))) (q (q (w 0x39c2de845b0cad 0x11404f83f88183 0x184218839f00c2 0x1fc2928680813f) (w 0x27c066c4310197 0x1764190409f80c2 0x67c55684230e12 0x181419c812f0a1a)) (q (w 0x1141c9823f0032 0x36404f80610862 0x27e0308431013e 0x23611580670119) (w 0x8ac181827911cd 0x23604683f881b3 0x39e0da833508d1 0xfc32580d90cc5))))) (q (q (q (q (w 0x6429c84450cd6 0x18400c8045011a 0x364346408d813e 0x10c403f8a9b0a5a) (w 0xfc29c808d0156 0x1842188019008a 0x19f403080cd013e 0x23625e80618c2a)) (q (w 0x23408e852d0cf1 0x114229806180c2 0x27e2648060811b 0x87c005806b00c1) (w 0x184022835b0032 0x116046809f0926 0x18602280590165 0x824046c52f0225))) (q (q (w 0x14bc0a4409f808a 0x114008802f0412 0xac02c80448157 0x17a015c0ab013e) (w 0x18402282090a5e 0x254202cc02b007e 0xc04115820f03be 0x16401f89b10cfa)) (q (w 0xae00c802b008a 0xaa02cc2c70539 0x114104852f023a 0x82429783cc8057) (w 0x2a015c02b008a 0x19b409888d300aa 0x4c04140458056 0x20a02ac15f02ba)))) (q (q (q (w 0x36c45181630c4a 0x1540c9866d0032 0x1cc40f81e5008a 0xac00c8431027a) (w 0x2c02487e4808b 0x25d4098870905ca 0x57a02fc02b027a 0x4bc02f40618cea)) (q (w 0x19b42618019047e 0x17c02283ca80bf 0x3b442a872a813f 0x17c04f866d043e) (w 0xc6a02fc02b0032 0x108c384800b1072 0x6411f812f12ea 0x58204fc66d0986))) (q (q (w 0x130c286809f000e 0x2b7a04fc02b027a 0x2c07388b303b2 0x25c023866d0182) (w 0x64a023c02b013e 0x3b4319815d00e6 0xf2c336813d0056 0xac022805f008e)) (q (w 0x604034885c808b 0x58a023c0610016 0x17e00c808304ee 0x112030c05d041d) (w 0x22343e8408d811a 0x253c24f8488812f 0x98c1158097040e 0x5f40b1805d012e)))))) (q (q (q (q (q (w 0x2c04a864f0456 0x27e015839d0032 0xcac454891f02c1 0xf6c04f800705ca) (w 0x23c022409f808a 0x23c09e809e811f 0x21bc566408f8056 0x181400c81e503da)) (q (w 0x230c07d409f8032 0x23c302813d013e 0x6402283db011a 0x18f2022c1490056) (w 0x57a046c0450a62 0x1a6034816303c6 0xb94137819d0375 0x3940b1408f85c6))) (q (q (w 0xe7400c80830016 0x17c171409f8056 0x1c8c369405f8056 0xfe2055c52f0cda) (w 0x38c14f82a511ce 0x2ae0558267012a 0x11a40ec88cb0cd9 0x6d456f8259002e)) (q (w 0x640558005000e 0x114297808d0056 0x4f4022852d0cf2 0x11626480178056) (w 0x11454583cd002d 0x2c264821e808b 0xd6c00c80ed108a 0xd2426483a2811b)))) (q (q (q (w 0xac00b8045011a 0x253a00bc02b027a 0x29c4ba87d1093e 0x44258800b04ee) (w 0x5940ae815f0026 0x2a022c0170056 0x1c5403a88c501a2 0x5740af8013008a)) (q (w 0x4f400b81650056 0xe741dc40178056 0x5c022c4d10016 0x29e1158298811b) (w 0x24284808312a9 0x5c053864e8157 0x6401580ab012a 0x1840b1408d811a))) (q (q (w 0x193c11580a701ae 0x29e38788e680c3 0x77c00b80610031 0x19f4015808d05ca) (w 0x18426883cc80c3 0x239c0b74061802e 0xac09e8060811b 0x25a055c3f900c3)) (q (w 0x6401181e510de 0x962011c4310056 0x13e4437809700ba 0x10c401580190046) (w 0x2540f2800a8047 0x6421880230456 0x8c00b80ca8047 0x13ca011c0610156))))) (q (q (q (q (w 0x41445f8a0900ca 0xd7c0754015802a 0x22bc00380150656 0x58c02e811902ba) (w 0x46425a80cb01d2 0xac01180e9115e 0xac09e8061002e 0x216a00ac02b0f36)) (q (w 0x5e049824b09c2 0x12f40398429029d 0x64c4a380168047 0xed406d80290046) (w 0x1f940b1815f07ca 0xf4020832b083a 0xac172800b0092 0x942f64017802a))) (q (q (w 0x12ec4ba40299432 0x5e00b803d802a 0x112030c39d0015 0x5200bc03d002e) (w 0x64047803d8976 0x5e00b8007000a 0x1164ba83910015 0x45c4ce40958056)) (q (w 0x58c0ae82cf0326 0x1407481190632 0x25d400b8073012a 0x1ce0158019007a) (w 0x3ec0118a5712a1 0x12340fe8ae28047 0x1acc20582db0ff6 0x64c05080230b46)))) (q (q (q (w 0xed412f899d022e 0xb8c0b1815d059e 0x3a408c88190632 0x25d40398045000a) (w 0x5c00a802b0032 0x9dc1714017807a 0x5c25f80148047 0x5e18f8036802b)) (q (w 0x56015813d0029 0x5dc46281250015 0x5740af801300ea 0xe8201bc1650e2a) (w 0x184015809f030a 0x7bc0c28440807b 0x6400a866d0056 0x5401e84c30976))) (q (q (w 0xfc0df8160807b 0x76c42f819e808b 0x21540af40618836 0x7a40304073830a) (w 0x1cc02f822905ca 0x64218803f008a 0x12f400a802b007a 0xf4218803f0796)) (q (w 0x6140414045802a 0x2407283a102c6 0x540158019008a 0x2601e8431073e) (w 0xe3c18581fb04dd 0x1c091803f05c6 0x5401580090032 0xb8c2898564807b))))))) (q (q (q (q (q (q (w 0xf40a4803f0952 0x6404784c31516 0x1c0028015007e 0x1b40af403d8012) (w 0x130c0f74045830a 0x11401e84bb0cda 0xac00a80190012 0x240028007011e)) (q (w 0x4f400a803f0032 0xda43df40078056 0x12c26280068013 0x1e0038015007e) (w 0x125c20e824d05d1 0x1c1398565092a 0xae43e863c802b 0x18541398aa1054a))) (q (q (w 0x47c12a863b018e 0x1c21e8155000e 0xf40f88014807b 0x86a00ac0070ada) (w 0x14740aa80fb01e6 0x1c00c84c30876 0x239c3274015802a 0x541d6867d007b)) (q (w 0x5625d8019134a 0x183c31b82150ca1 0x239c00c404b8bd6 0x17c152813880bf) (w 0x26941fc867d000e 0x18e200ac0150976 0x190a02fc5ed055a 0xb44115869900a2)))) (q (q (q (w 0x12a028c01902e2 0x239c31b86510a6a 0x19f44d280190986 0x6437e8a3a8097) (w 0x17c33e80190456 0x1794156860c80c3 0x130c025864f00c2 0x26f437e82fa8097)) (q (w 0x12ec02540618c7a 0xab400b85f28097 0x180a036c63d0032 0x1c14685150266) (w 0x1d6003813880e7 0x1a0c03a82a500e5 0x5402589a50c9e 0x11841a583ac802b))) (q (q (w 0x51412a8935021e 0x640b88003088e 0x140c31e404b800e 0x54c33e822b0be2) (w 0x18f2039c019000e 0xc01d82550146 0x1cc1d6807f0077 0x29740574083800e)) (q (w 0x9cc5348474811f 0xa9425e808e812b 0x19b40038019012a 0xeb425e8050811f) (w 0x5c40008255011e 0x1992028c66d0032 0x14402f88e7097a 0x6400a8083018e))))) (q (q (q (q (w 0x1cf2028c64f134a 0x1c0a3408380e6 0x14404181f6811f 0xab401d40518c9e) (w 0x1c03f82bf02ae 0x19f4144863c8077 0xee01d84bd0032 0x11242cb858f1215)) (q (w 0x642ce867c8107 0x18e42f6864f134a 0x269400a803b097a 0x274a01dc0510c9e) (w 0xafc000815704aa 0x69c2ad409782e2 0x19b40bc8019012e 0x193c00a80510076))) (q (q (w 0x30c0ff8ac88077 0xec21f83050096 0x193c0398007002a 0x17c102404b8c7a) (w 0x12c2f686391432 0x12e01d864f0032 0x193c025807300f5 0xab40ab404b8076)) (q (w 0xc2028c06102e2 0xea400c8051018a 0xab4062806080a3 0x640288aa30c7a) (w 0x17e49c809880a3 0x193c00a804b00a2 0x954015404b8076 0x640b8806d0002)))) (q (q (q (w 0x631d80c70cda 0x18ec00080290c71 0x6401d804b018e 0x630a864f002a) (w 0xa632980fd0cb5 0xae00a825d0001 0x84415281a107b1 0x1c00c822b11ce)) (q (w 0x19f4447833a8077 0x19f2025c007072a 0x2a9a028c36d111e 0x1443668061897a) (w 0x19c327803b0096 0x1c000821d0032 0x186a025c02b134a 0x1852028c8e7097a))) (q (q (w 0x741f8404b8096 0x151c26f800b1102 0x14744478075078e 0x12f433e401d800e) (w 0x87400c80670076 0x1d2036c9a5000e 0x74036843f013a 0x54327803b0cfa)) (q (w 0x64033804b072a 0x44d28007043a 0x760998514802b 0x19c327803b0cf9) (w 0x44d28007043a 0x74300406d8032 0x12f403a82a5051a 0x12c341802b00da)))))) (q (q (q (q (q (w 0x5400089a5000e 0xea000c6150c9e 0x1c10e801900ce 0x112412a818a802b) (w 0xc3a00ec13d0676 0x2314094806903aa 0x202015c00702ea 0x82a01dc001000e)) (q (w 0x7fc1c6844913ba 0x1c000804b827a 0x1b6416800080d3 0x1ce2f8859d0c79) (w 0x193c03680a5061e 0x1b6000813d0032 0x17dc03ac9ff0049 0x64061806d0c86))) (q (q (w 0x62036c63b0c9e 0x5740b2807380e6 0x86403a4097827a 0x1b404b86430bee) (w 0x4336864f0032 0x1a603484c30c76 0x193c33e801100e5 0x165c024863080db)) (q (w 0x2002024c13d0ab2 0x143404a82d50332 0x1a4036800704e6 0x59c29b882e80e7) (w 0x29540fc40758c7a 0x193c034807300ea 0x1a6036866d0032 0x1b401588e70cf9)))) (q (q (q (w 0x400c8069075a 0x12ec024402b8c9e 0x3240124069800e 0x18ec2f8863d0dfa) (w 0x6425e80690cda 0x6015864f0002 0x17c434080ad0cf1 0xec00040258032)) (q (w 0xa3a015c4c50003 0x190c2fb869913fe 0x194405686588077 0x239c034c5eb0c6e) (w 0x2036c66d075a 0xaf432840738992 0xe1410e80958c6e 0xef204bc0070002))) (q (q (w 0xac039843f04e6 0xf400c409d800e 0x41c2821d075a 0x12fc33e809d000e) (w 0x2bc00c403d8002 0x7c03881cc813b 0x15140f382d503ae 0x1bdc18b83290ace)) (q (w 0xecc0358085046e 0x3d400c850d04e6 0x874039802b087e 0xf40038001070a) (w 0x7c036803a803f 0xf4336801900e6 0x1c0008385043a 0xee25f8000803f))))) (q (q (q (q (w 0x156a00fc9a5003e 0x6415688e714aa 0xc629b80310a6e 0xd841cc86a709ad) (w 0x8dc469833309ce 0x7fc0e2833b08c2 0x1ac0038385043a 0x194c0298096807b)) (q (w 0xafc417406d803e 0x18ec03680310c86 0xac21f803d0cda 0x41c2821d0032) (w 0x12fc039801f000e 0x141c32840318002 0x18dc39c80c500e6 0xeb400c860f0bd6))) (q (q (w 0x41c2821d0062 0x1c64045406d800e 0xac21f81c880e3 0x1c0188073003e) (w 0x641ef855a8117 0x1c1c2821d00f6 0x22c336802b0752 0x1ec03683ad003e)) (q (w 0xe1410e803100e6 0x2a036c0070002 0x1ac0ff80090ff2 0x30c063807f152a) (w 0x183430b81a5047a 0xeb4039807b00da 0xe1410e80190062 0x269400f80070002)))) (q (q (q (w 0x19b412a81028013 0x2409e801d05c6 0x41c2821d0c6e 0x194429a81a5000e) (w 0x641c2821d0c6e 0x4039802b087e 0x22bc005401d800e 0x6c00fc13d00d6)) (q (w 0x10fc13982c90896 0x167452a401b800e 0x18ec03f82bf02ae 0x4f403584f71176) (w 0x12fc00c8385043a 0xac00e801b000e 0x6e000800900e6 0x4f403588bb046d))) (q (q (w 0x1fc00ec0070006 0x1ec00480690cda 0x1c0008385043a 0xac00c80730036) (w 0x95408d801e8063 0x640468003028a 0x6c03d83ad0012 0x41c2821d00e6)) (q (w 0xec0158031000e 0xc41d6809c803f 0xe1410e801b003e 0x425f80070002) (w 0x20b4136830e8037 0xe1410e801f827a 0x6c00480070002 0xe9c119830c8003)))))))) (q (q (q (q (q (q (q (w 0x6e102861e8013 0xbc2b2848f0779 0xdfc00d85f88057 0x261c185401b834a) (w 0x1414106801b054a 0x240c786790056 0x19f400c806503fe 0xbc0aa807b0976)) (q (w 0x401f80070986 0x26000803f0c7a 0xb0c22e824905c1 0xd5c07884e70fda) (w 0x102c35983e70fee 0x11840c78ac90b46 0x25d403281ff0282 0x6fc1d3803f0106))) (q (q (w 0x23c29e827d0032 0x1c00084bd005e 0x139c049401b8012 0x251c2d187f700b6) (w 0x11840198a6d046e 0xef419d8141031e 0x20c03281ff0c7a 0xbc18281c5007e)) (q (w 0x41e18a1d074e 0x6c302843f000e 0x2ea004c0090032 0x6429a80c50602) (w 0x130c33c86150be2 0x6e000803f0c7a 0x2d200bc0170031 0x157404883070a0a)))) (q (q (q (w 0x135c20f8381104a 0x28ac1c4835f0736 0xae00c8067000e 0x40428581c70099) (w 0x2c42ae855f01fe 0x16b42cf83130842 0x269a018c343064a 0x3c01883890056)) (q (w 0x3419a889f07e6 0xdc434189cf07ea 0x26c23086030016 0x52c0ff81330282) (w 0x14e401f808312ea 0x59c1ed867b088a 0x6c00c84bd0cfa 0x31400380010012))) (q (q (w 0x3e0b38170801b 0x64006866d0a6e 0x17c432f801b0012 0x401f86150c7a) (w 0x10dc546830a801b 0x7fc1de84610a8e 0x18140e283c3007e 0x64006843f000e)) (q (w 0x3a015c0010036 0x401f802b0c76 0x64006801b0012 0xae0d9868c801f) (w 0x401f800f00bd 0x3e006801b0012 0x2a54000803f017d 0x6c004800d001e))))) (q (q (q (q (w 0x59c2198170801b 0x6c00480190002 0x1c1404c400f801a 0x24000803f001e) (w 0xfc038800d0036 0x3400d80090002 0xf2006c4c90013 0x401784c5087e)) (q (w 0x6450f828a801f 0xc601f801b80f6 0xc42f1886d0be5 0x7fc01380c304aa) (w 0x4017843f060a 0x11841fa8003000e 0x10fc0e2867d03fe 0x14f4282803f005e))) (q (q (w 0x131425f800d001e 0xc60008009000e 0x3c018803f00dd 0xc600680010012) (w 0x400c81ab04a1 0x18fc43686468077 0xaa423083f50062 0x3c29e85050076)) (q (w 0x12fc33e843f038a 0xfc003802f098a 0x3e00680090002 0x95415485910a9d) (w 0x95421a802a8063 0x2a540018157018a 0x3c00680190aee 0x1fc01dc009098a)))) (q (q (q (w 0xf601e863a809b 0x131421f803f009a 0xea400680010012 0x400484c5007e) (w 0x131421f803d001e 0x340048001007e 0xfc006806f007b 0xafa01dc03b0002)) (q (w 0x3c01d8009098a 0x1ec03f8001007e 0x401f800d007a 0x7fc3fe809a8013) (w 0x3dc006c0070296 0x130c33d813d0aae 0x3e000800905fe 0xee003804b0011))) (q (q (w 0x10bc3e882a90f39 0xd9424f80b905de 0x1140f7403d8936 0xd6427a894b0016) (w 0x6409e803d129e 0x12ec26280091342 0xfc336802f000e 0xf6007803b0002)) (q (w 0x1c00ec01d0091 0xac0648434808b 0x114017866d016e 0x3c01e800304aa) (w 0x15dc00080090032 0xf6003804a801f 0x92022c2550515 0x3c01d866d0986)))))) (q (q (q (q (q (w 0x2dc02b865c804b 0x742bb802f0cda 0x1c004800f004a 0x4f4006400f8002) (w 0x260078009017a 0x3c004803f04f5 0x18f400781730002 0xcf2004c001007e)) (q (w 0x240bf85ef000e 0x80c128400d8002 0xfc003801e801f 0x600680090002) (w 0x1bf418086e70cf9 0x130c00c86150c9e 0x15ca004c4bb098a 0x7fc4ee8001146a))) (q (q (w 0x10ec0cf400d800e 0x2c1e2875b0572 0x1c00485710a3a 0x109c43440098002) (w 0x1c0ff800d0d6e 0x33c00b401d8002 0x7e1578a1e802f 0x11d2012c0d30001)) (q (w 0x1c0548405084e 0x101c018403b8002 0xf4c203834c8063 0xe2c00080330592) (w 0x11243364033800e 0x197a025c0c3019e 0x1d417b866d00ee 0x59c33e882f0456)))) (q (q (q (w 0x12f400080190076 0x15e3028018809b 0x1c0008031062d 0x2140db804b00ae) (w 0x10fc00383b30592 0x21c41ba842e8063 0x7fc005804b824e 0x1c05c800102da)) (q (w 0x6443364057828a 0xac12a81a500ae 0x6421f85770006 0x8da02bc04d0062) (w 0x7fc095833b0096 0x1c05c800102da 0x10fc02b82170097 0x197a02bc04d0062))) (q (q (w 0xc741af808702a2 0x7fc19b85590ffa 0x2e400c80010806 0xbc202dc007087e) (w 0xe422c81e10aae 0x239c15582a708c6 0xac52a81a50456 0x16c31d807f0032)) (q (w 0xc402b81430266 0xa1c11b4031809a 0x5b419d804b0266 0xe6003843f0002) (w 0x1fc0158017034d 0xe4336863b097e 0x13421f80310066 0x143a00bc0090c9e))))) (q (q (q (q (w 0xb241a6840708e6 0x18f2018c001000e 0x19f200bc615002e 0x5c3278019014e) (w 0x1f432e4033897a 0x13606180268073 0x95400381ff0516 0x15e00c8651034a)) (q (w 0x1ec145801f10f9 0x1c19d82550032 0x7fc0268009087e 0x2421f8007060a) (w 0x1c182833b00ae 0x2400b807b087e 0x114001401f8066 0x64328807f034a))) (q (q (w 0x33c00d4045819e 0x95435e800304aa 0x11403d807f0006 0x1ec004801f0cda) (w 0x6e31e80170066 0x33c00180390681 0xea400c80290ab6 0x1c00d81c90cda)) (q (w 0xcc03d8009087e 0x14400c401b802e 0x6400182550b52 0x183c00482930c1a) (w 0x187c130860d0e76 0x13ea00bc0170036 0x181c00581df0282 0x1c4c02c80dd0342)))) (q (q (q (w 0x6403383950002 0xbf200dc007043a 0xe5400080e1056e 0x14a4326401f800e) (w 0x5403040298cb2 0x6c00f86cd0052 0x4d411d838512ea 0x2400c8007043a)) (q (w 0x254200ac615002e 0x4cc215824f0462 0x244d8801902ce 0x6411d801504a6) (w 0x54104863d0a6e 0x4343ba8024802f 0x68411182fd07b2 0x1c00c8213041e))) (q (q (w 0xeda00dc1df0002 0x137c16084eb0506 0x1c17380010032 0x5c173801b00ba) (w 0x540b289b104a6 0x194a004c009000e 0x35c457401580a6 0x6e035800b002f)) (q (w 0x7e261803b02cd 0x400380db08e1 0x9d424282b0804b 0x8d2014c22b0cf6) (w 0x8ac01480630aea 0x162c0c084b50cbe 0x130c32780010032 0x8d2014c009003e))))))) (q (q (q (q (q (q (w 0x30c0ae81810b96 0xa4321826b021e 0x9542bb80010032 0x7c261864f0006) (w 0x4f400d8009027a 0x130c0a280090002 0x1d4336401b897a 0x5c27b401f8032)) (q (w 0x7c0fc401780d6 0x6c012866d0c9e 0x7e00484c30076 0x1f4c014c703008d) (w 0x94367823a8067 0x6400f801b0012 0x1c09e80168037 0x12f400d40178002))) (q (q (w 0xdc3d187028037 0xcc0bb401f82ca 0x59438f8011148e 0x4600480010036) (w 0xa400dc03d0011 0x2400087d30a12 0xa60f7866c804b 0x4401280190036)) (q (w 0x6042d3401b898a 0xa2012c0090002 0x4400480070092 0x5c00c801b004a) (w 0x6e25d80178012 0x1c00080db0395 0x5404a40298012 0x2bb43a882ba802b)))) (q (q (q (w 0x6400a807f0aae 0xc401486830c76 0x4400b801b087e 0x24000817b004a) (w 0x6c0038048802b 0x42c1ae40298012 0x10c19f815f02c6 0x1e41b7802d000a)) (q (w 0x158c46884dd09b6 0x1f944e082a9033e 0xc00080070f3a 0xd72016c13d088e) (w 0x67c23b81dd09c6 0x42c083810903d2 0x6e419f858b0c62 0x400c80d70046))) (q (q (w 0xb4384813d088e 0x1fcc15488188047 0x8c39586310082 0x2409e8003000e) (w 0x6c0088029002e 0x4400a807b00fe 0x8e0b3807e8007 0x6c00a807b0006)) (q (w 0xe00b84bf0022 0x57c06180410379 0x4a40d2815d00aa 0x82431e801f0a66) (w 0xc33c817702ca 0x400c8011004a 0x1c00480810012 0xbc003804e8007))))) (q (q (q (q (w 0x7fc08a80098006 0x1c261800112ea 0xba008c003005e 0x8da00ac003003a) (w 0x2419d802701be 0x1c182800103fe 0x2621f8003005e 0x22008c011002a)) (q (w 0x2600884c50992 0x261420181690095 0x240018001000e 0x2574007819e8023) (w 0x634003801912b2 0x2352007c0010006 0xc0c6846b130e 0x154c0cf40158002))) (q (q (w 0x211c4ac80070282 0x4001800b0282 0x6e261800e802f 0x2a5452a822d15d9) (w 0x35400ec0190aee 0x19b425a867b0012 0x130c0088003007e 0x1c12008c4bd0036)) (q (w 0x50400e807f0a22 0x40ff88ab0016 0x25d433d8009007e 0x12d400c87690986) (w 0x1c00184bd0036 0x24011401b8022 0xc01f86cf003b 0x4626180110036)))) (q (q (q (w 0x8435b833110d1 0x2774005800d09ce 0x4400381ff0112 0x360008003031a) (w 0x11ea00dc0070719 0x4c0ee812106ae 0xfc00080190502 0x2a9440d40138006)) (q (w 0x1ba40cf82470026 0xc0c680050042 0x6c00b40058002 0x1c4618553000a) (w 0x95452e863c8027 0x2aac0f582e1054a 0xfc3368001031a 0x118c33040178006))) (q (q (w 0x88c2fe80671316 0x142b0830903be 0x63400c80070dd2 0x25b4001803f0002) (w 0x540068013002e 0x282c08840058022 0x183430b861f0c36 0xfc008807b0032)) (q (w 0x19b400a80050006 0x40c688a1001a 0x5ac30240058006 0x400c82d308d6) (w 0x1ec00e400d8006 0x40c6800d0027 0xc01f80050022 0xfc25d81cc800b)))))) (q (q (q (w 0x6400280110006 0x1a0c31d80fc800b 0xfc00089850096 0x19ec008843f0012) (w 0x440098003000a 0x16001803f000a 0x57406b871f0015 0x40018183027a)) (q (w 0x443980028017 0x13140074005800a 0x29e427b400d800a 0x1c0ff8035000e) (w 0xafa003c06b0002 0x2a540158a550f9e 0xc01f801915da 0x1314264863b00fe))) (q (w 0x14003800d0012 0x12003c003007e 0x2a003c007097e 0x1400381830e2a) (w 0x30002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  intro h48 h93 h94 h95 h109 h111 h112 h123 h125 h128 h143
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u55 := (R u119 Z2806 119)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u82 Z1114 82),Z2258,Z3950⟩,⟨Z346,(R u82 Z1328 82),(R Z2699 u114 114),(R (R Z4139 u48 48) u112 112)⟩,⟨(R Z588 u140 140),(R Z1629 u160 160),(R (R Z2961 u123 123) u125 125),(R Z588 u140 140)⟩,⟨Z808,(R u98 Z1949 98),(R u63 Z3246 63),Z808⟩⟩,⟨⟨Z172,(R Z1176 u95 95),Z2348,Z3980⟩,⟨(R u65 Z441 65),(R (R Z1392 u95 95) u123 123),(R Z2751 u125 125),Z4167⟩,⟨Z616,(R Z1768 u33 33),(R Z3016 u114 114),Z616⟩,⟨Z917,Z2043,Z3496,Z917⟩⟩,⟨⟨(R u65 Z232 65),Z1222,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4045⟩,⟨(R Z511 u66 66),Z1427,(R u127 (R u119 Z2841 119) 127),(R Z511 u66 66)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1799,(R Z3096 u188 188),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u18 Z971 18),Z2106,Z3866,(R u18 Z971 18)⟩⟩,⟨⟨Z309,Z1265,Z2652,Z4108⟩,⟨Z548,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R u119 Z2892 119),Z548⟩,⟨(R (R Z775 u95 95) u111 111),(R u109 Z1880 109),Z3220,(R (R Z775 u95 95) u111 111)⟩,⟨Z1027,(R Z2195 u171 171),Z3917,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1129,(R Z2271 u112 112),Z3960⟩,⟨Z373,Z1350,Z2719,Z4155⟩,⟨Z597,(R (R Z1653 u94 94) u95 95),Z2971,Z597⟩,⟨Z815,(R (R Z1983 u55 55) u167 167),(R u63 Z3268 63),Z815⟩⟩,⟨⟨Z184,Z1190,(R u109 Z2364 109),Z4023⟩,⟨(R u65 Z449 65),Z1397,Z2781,(R u65 Z449 65)⟩,⟨(R u93 Z647 93),Z1779,(R u63 Z3024 63),(R u93 Z647 93)⟩,⟨Z948,Z2056,Z3633,Z948⟩⟩,⟨⟨(R u65 Z239 65),Z1226,(R (R Z2615 u55 55) u179 179),Z4049⟩,⟨Z522,Z1432,(R u127 (R u119 Z2849 119) 127),Z522⟩,⟨(R Z718 u94 94),(R u34 Z1813 34),Z3117,(R Z718 u94 94)⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3897,(R u18 Z985 18)⟩⟩,⟨⟨Z328,(R u93 Z1274 93),(R Z2671 u50 50),Z4112⟩,⟨Z555,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2930,Z555⟩,⟨Z779,(R u109 Z1892 109),(R (R (R Z3227 u94 94) u125 125) u128 128),Z779⟩,⟨(R u93 Z1057 93),Z2211,Z3923,(R u93 Z1057 93)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1154 u55 55) u151 151),(R u109 Z2311 109),Z3969⟩,⟨Z401,(R Z1367 u155 155),(R u119 Z2729 119),Z4159⟩,⟨Z604,(R (R Z1657 u95 95) u128 128),Z2994,Z604⟩,⟨(R Z826 u112 112),(R u119 Z1990 119),Z3317,(R Z826 u112 112)⟩⟩,⟨⟨(R Z189 u66 66),Z1202,(R u63 Z2399 63),Z4030⟩,⟨Z472,Z1402,Z2793,Z472⟩,⟨(R u109 Z653 109),Z1789,(R u63 Z3031 63),(R u109 Z653 109)⟩,⟨Z960,(R Z2062 u112 112),Z3651,Z960⟩⟩,⟨⟨Z281,Z1231,(R u119 Z2621 119),Z4073⟩,⟨Z539,Z1438,Z2859,Z539⟩,⟨(R Z722 u94 94),(R u98 Z1829 98),(R (R Z3122 u123 123) u128 128),(R Z722 u94 94)⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3906,(R u82 Z1007 82)⟩⟩,⟨⟨Z333,Z1288,Z2682,Z4119⟩,⟨Z559,(R Z1525 u29 29),(R Z2935 u185 185),Z559⟩,⟨Z785,Z1905,(R u63 Z3233 63),Z785⟩,⟨(R u93 Z1069 93),(R (R Z2221 u111 111) u123 123),(R (R Z3931 u48 48) u112 112),(R u93 Z1069 93)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u119 Z1162 119),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3976⟩,⟨Z405,Z1381,Z2736,Z4163⟩,⟨Z612,(R u98 Z1739 98),Z3003,Z612⟩,⟨(R u82 Z906 82),(R Z2006 u111 111),Z3488,(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1214,Z2488,Z4038⟩,⟨Z498,Z1423,(R Z2804 u114 114),Z498⟩,⟨(R u93 Z658 93),(R Z1794 u97 97),Z3071,(R u93 Z658 93)⟩,⟨(R Z965 u81 81),Z2094,Z3799,(R Z965 u81 81)⟩⟩,⟨⟨Z293,Z1245,Z2636,Z4077⟩,⟨Z544,Z1444,(R (R Z2884 u55 55) u184 184),Z544⟩,⟨Z752,(R u98 Z1840 98),(R u63 Z3135 63),Z752⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3913,(R u82 Z1011 82)⟩⟩,⟨⟨Z341,(R u18 Z1299 18),Z2693,(R (R Z4135 u48 48) u112 112)⟩,⟨Z563,(R u63 Z1571 63),Z2948,Z563⟩,⟨Z794,(R u98 Z1942 98),(R u63 Z3239 63),Z794⟩,⟨(R u18 Z1094 18),Z2233,Z3938,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1115 82),Z2259,(R (R Z3952 u48 48) u112 112)⟩,⟨Z349,(R u82 Z1329 82),Z2700,(R (R Z4140 u48 48) u112 112)⟩,⟨Z594,(R Z1630 u160 160),(R (R Z2964 u123 123) u125 125),Z594⟩,⟨Z809,(R u98 Z1950 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z809⟩⟩,⟨⟨Z174,Z1182,(R u109 Z2361 109),Z4017⟩,⟨(R u65 Z443 65),(R (R Z1393 u95 95) u123 123),Z2753,(R u65 Z443 65)⟩,⟨Z617,(R Z1769 u33 33),(R Z3017 u114 114),Z617⟩,⟨Z924,Z2044,Z3517,Z924⟩⟩,⟨⟨(R u65 Z233 65),Z1223,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4046⟩,⟨Z512,Z1428,(R u127 (R u119 Z2843 119) 127),Z512⟩,⟨Z671,(R u34 Z1800 34),Z3111,Z671⟩,⟨(R u18 Z972 18),(R u109 Z2109 109),Z3868,(R u18 Z972 18)⟩⟩,⟨⟨Z310,(R u93 Z1267 93),Z2653,Z4109⟩,⟨Z550,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u119 Z2895 119),Z550⟩,⟨(R (R Z776 u95 95) u111 111),Z1882,(R (R Z3224 u125 125) u128 128),(R (R Z776 u95 95) u111 111)⟩,⟨Z1039,(R Z2196 u171 171),Z3918,Z1039⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1130,(R Z2275 u112 112),Z3963⟩,⟨(R Z377 u136 136),(R Z1363 u155 155),(R (R Z2721 u55 55) u181 181),Z4156⟩,⟨Z598,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2984,Z598⟩,⟨Z817,(R (R Z1984 u55 55) u167 167),(R u63 Z3269 63),Z817⟩⟩,⟨⟨Z185,Z1191,(R u109 Z2365 109),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u65 Z450 65),Z1399,Z2787,(R u65 Z450 65)⟩,⟨(R u109 Z648 109),Z1780,(R u63 Z3025 63),(R u109 Z648 109)⟩,⟨Z949,(R Z2058 u112 112),Z3641,Z949⟩⟩,⟨⟨Z244,Z1227,(R (R Z2616 u55 55) u179 179),Z4067⟩,⟨Z524,Z1433,(R u127 (R u119 Z2850 119) 127),Z524⟩,⟨Z719,(R u98 Z1826 98),(R (R Z3118 u123 123) u128 128),Z719⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3900,(R u82 Z997 82)⟩⟩,⟨⟨Z330,Z1277,(R Z2673 u50 50),Z4113⟩,⟨Z556,Z1514,Z2932,Z556⟩,⟨Z780,(R u109 Z1893 109),(R (R Z3228 u94 94) u125 125),Z780⟩,⟨(R u93 Z1058 93),(R (R Z2217 u111 111) u123 123),Z3925,(R u93 Z1058 93)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1155 u55 55) u151 151),(R u109 Z2320 109),Z3970⟩,⟨Z402,Z1369,(R u119 Z2730 119),Z4160⟩,⟨Z607,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2995,Z607⟩,⟨(R Z829 u112 112),(R u119 Z1996 119),Z3318,(R Z829 u112 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1210,(R u63 Z2401 63),Z4031⟩,⟨Z486,Z1404,Z2794,Z486⟩,⟨(R u109 (R u93 Z654 93) 109),Z1790,(R u63 Z3035 63),(R u109 (R u93 Z654 93) 109)⟩,⟨Z961,Z2064,Z3756,Z961⟩⟩,⟨⟨Z282,Z1233,Z2623,Z4074⟩,⟨Z541,Z1439,(R (R Z2880 u55 55) u184 184),Z541⟩,⟨(R Z723 u94 94),(R u98 Z1836 98),(R Z3123 u128 128),(R Z723 u94 94)⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3907,(R u82 Z1008 82)⟩⟩,⟨⟨Z334,(R u18 Z1290 18),Z2690,Z4120⟩,⟨Z560,(R u63 Z1560 63),(R Z2938 u185 185),Z560⟩,⟨Z788,(R u98 Z1932 98),(R u63 Z3235 63),Z788⟩,⟨(R Z1072 u81 81),(R (R Z2222 u111 111) u123 123),Z3934,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1167,(R (R u109 Z2327 109) u125 125),Z3977⟩,⟨(R u1 Z426 1),(R Z1388 u95 95),(R u119 Z2738 119),Z4164⟩,⟨Z613,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3004,Z613⟩,⟨(R u82 Z907 82),Z2011,Z3489,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1215,Z2499,Z4039⟩,⟨(R Z507 u66 66),Z1424,(R u127 (R u119 Z2834 119) 127),(R Z507 u66 66)⟩,⟨(R u109 Z659 109),(R Z1795 u97 97),(R Z3092 u188 188),(R u109 Z659 109)⟩,⟨(R Z966 u81 81),(R u109 Z2096 109),Z3800,(R Z966 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1251,(R u119 Z2639 119),Z4078⟩,⟨Z545,Z1446,(R u119 Z2886 119),Z545⟩,⟨Z755,(R u98 Z1841 98),Z3177,Z755⟩,⟨(R u82 Z1012 82),Z2170,Z3914,(R u82 Z1012 82)⟩⟩,⟨⟨Z342,(R u82 Z1316 82),(R Z2694 u114 114),(R (R Z4136 u48 48) u112 112)⟩,⟨Z564,(R u63 Z1572 63),Z2958,Z564⟩,⟨Z804,(R u98 Z1943 98),(R u63 Z3240 63),Z804⟩,⟨(R u82 Z1103 82),Z2252,Z3939,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1121 82),Z2265,Z3955⟩,⟨Z353,(R Z1337 u94 94),Z2708,Z4153⟩,⟨Z595,(R Z1631 u160 160),Z2965,Z595⟩,⟨Z811,Z1958,(R u63 Z3265 63),Z811⟩⟩,⟨⟨Z175,Z1184,(R u109 Z2362 109),Z4019⟩,⟨(R u65 Z446 65),Z1394,Z2755,(R u65 Z446 65)⟩,⟨Z645,(R Z1770 u33 33),(R u63 Z3019 63),Z645⟩,⟨Z935,Z2047,Z3553,Z935⟩⟩,⟨⟨(R u65 Z237 65),Z1224,Z2594,Z4047⟩,⟨Z518,Z1429,(R u127 (R u119 Z2846 119) 127),Z518⟩,⟨Z701,(R u34 Z1802 34),Z3112,Z701⟩,⟨(R u18 Z983 18),(R Z2114 u97 97),Z3895,(R u18 Z983 18)⟩⟩,⟨⟨Z317,(R u93 Z1268 93),Z2654,Z4110⟩,⟨Z551,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R Z2911 u128 128),Z551⟩,⟨Z777,(R u109 Z1886 109),(R (R (R Z3225 u94 94) u125 125) u128 128),Z777⟩,⟨(R (R Z1048 u17 17) u29 29),Z2200,Z3919,(R (R Z1048 u17 17) u29 29)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1151 u55 55) u151 151),(R u109 Z2307 109),Z3964⟩,⟨Z388,(R Z1364 u155 155),(R (R Z2722 u55 55) u181 181),Z4157⟩,⟨Z599,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2990 u50 50),Z599⟩,⟨Z820,(R u119 Z1987 119),(R u63 Z3271 63),Z820⟩⟩,⟨⟨Z187,Z1192,Z2375,Z4028⟩,⟨(R u65 Z452 65),Z1400,Z2788,(R u65 Z452 65)⟩,⟨(R u93 Z650 93),Z1781,(R u63 Z3029 63),(R u93 Z650 93)⟩,⟨Z951,(R Z2059 u112 112),Z3644,Z951⟩⟩,⟨⟨Z247,Z1228,(R (R Z2619 u55 55) u179 179),Z4068⟩,⟨Z529,Z1436,(R u127 (R u119 Z2852 119) 127),Z529⟩,⟨(R Z720 u94 94),(R u98 Z1827 98),(R (R Z3119 u123 123) u128 128),(R Z720 u94 94)⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3901,(R u82 Z998 82)⟩⟩,⟨⟨Z331,(R u93 Z1280 93),Z2678,(R (R Z4115 u48 48) u112 112)⟩,⟨Z557,Z1515,(R Z2933 u185 185),Z557⟩,⟨Z782,(R u109 Z1898 109),(R (R Z3229 u94 94) u128 128),Z782⟩,⟨(R u93 Z1063 93),(R Z2218 u111 111),Z3928,(R u93 Z1063 93)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1156,(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z3972 u48 48) u112 112)⟩,⟨Z403,Z1370,Z2732,Z4161⟩,⟨Z608,(R u98 Z1735 98),Z2997,Z608⟩,⟨(R u18 Z890 18),Z1997,Z3319,(R u18 Z890 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1211,(R u63 Z2402 63),Z4032⟩,⟨Z489,Z1413,Z2799,Z489⟩,⟨(R u93 Z656 93),Z1792,(R u63 Z3036 63),(R u93 Z656 93)⟩,⟨Z963,(R u109 Z2091 109),Z3757,Z963⟩⟩,⟨⟨Z287,Z1235,(R u119 Z2632 119),Z4075⟩,⟨Z542,Z1441,(R (R Z2881 u55 55) u184 184),Z542⟩,⟨Z724,(R u98 Z1837 98),(R u63 Z3125 63),Z724⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),(R (R Z3909 u48 48) u112 112),(R u82 Z1009 82)⟩⟩,⟨⟨Z335,(R u18 Z1293 18),Z2691,Z4121⟩,⟨Z561,(R u63 Z1562 63),Z2946,Z561⟩,⟨Z789,(R u98 Z1936 98),(R u63 Z3236 63),Z789⟩,⟨(R u18 Z1081 18),Z2223,Z3935,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u119 Z1168 119),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3978⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),(R u119 Z2739 119),Z4165⟩,⟨Z614,Z1746,(R Z3013 u114 114),Z614⟩,⟨(R u82 Z910 82),Z2021,Z3493,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1216,Z2525,(R (R Z4041 u48 48) u112 112)⟩,⟨(R Z509 u66 66),Z1425,(R u127 (R u119 Z2837 119) 127),(R Z509 u66 66)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z1796 u97 97),(R Z3093 u188 188),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z967 u81 81),(R u109 Z2102 109),Z3823,(R Z967 u81 81)⟩⟩,⟨⟨Z300,(R (R Z1260 u17 17) u29 29),(R Z2644 u123 123),Z4103⟩,⟨Z546,(R u93 Z1490 93),(R u119 Z2888 119),Z546⟩,⟨(R (R Z773 u95 95) u111 111),Z1850,(R Z3198 u190 190),(R (R Z773 u95 95) u111 111)⟩,⟨Z1021,(R Z2191 u171 171),Z3915,Z1021⟩⟩,⟨⟨Z343,(R u82 Z1322 82),(R Z2695 u114 114),(R (R Z4137 u48 48) u112 112)⟩,⟨Z565,(R u63 Z1573 63),(R (R Z2959 u123 123) u125 125),Z565⟩,⟨Z805,(R u98 Z1944 98),(R u63 Z3242 63),Z805⟩,⟨(R u82 Z1108 82),Z2253,Z3940,(R u82 Z1108 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1126 u94 94),Z2269,Z3956⟩,⟨Z362,Z1341,Z2709,Z4154⟩,⟨Z596,Z1649,Z2966,Z596⟩,⟨Z814,(R (R Z1982 u55 55) u167 167),(R u63 Z3266 63),Z814⟩⟩,⟨⟨Z176,Z1187,(R u109 Z2363 109),Z4022⟩,⟨(R u65 Z447 65),Z1395,Z2768,(R u65 Z447 65)⟩,⟨Z646,Z1777,(R u63 Z3023 63),Z646⟩,⟨Z936,Z2053,Z3602,Z936⟩⟩,⟨⟨(R u65 Z238 65),Z1225,Z2604,Z4048⟩,⟨Z519,Z1430,(R u127 (R u119 Z2847 119) 127),Z519⟩,⟨Z704,(R u34 Z1811 34),Z3113,Z704⟩,⟨(R u18 Z984 18),(R u34 Z2131 34),Z3896,(R u18 Z984 18)⟩⟩,⟨⟨Z320,(R u93 Z1273 93),(R Z2670 u50 50),Z4111⟩,⟨Z554,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2912,Z554⟩,⟨Z778,(R u109 Z1887 109),(R (R (R Z3226 u94 94) u125 125) u128 128),Z778⟩,⟨(R u93 Z1051 93),Z2205,Z3922,(R u93 Z1051 93)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1153 u55 55) u151 151),(R u109 Z2309 109),Z3966⟩,⟨Z400,(R Z1366 u155 155),(R u119 Z2727 119),Z4158⟩,⟨Z600,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2992,Z600⟩,⟨(R Z825 u112 112),Z1988,(R u63 Z3273 63),(R Z825 u112 112)⟩⟩,⟨⟨(R Z188 u66 66),Z1200,(R Z2381 u112 112),Z4029⟩,⟨Z455,Z1401,Z2789,Z455⟩,⟨(R u93 Z652 93),Z1782,(R u63 Z3030 63),(R u93 Z652 93)⟩,⟨Z952,(R Z2061 u112 112),Z3649,Z952⟩⟩,⟨⟨Z275,Z1229,(R (R Z2620 u55 55) u179 179),(R (R Z4070 u48 48) u112 112)⟩,⟨Z531,Z1437,(R u119 Z2855 119),Z531⟩,⟨(R Z721 u94 94),(R u98 Z1828 98),(R (R Z3120 u123 123) u128 128),(R Z721 u94 94)⟩,⟨(R u82 Z1000 82),(R u98 Z2152 98),Z3903,(R u82 Z1000 82)⟩⟩,⟨⟨Z332,(R Z1285 u81 81),Z2681,Z4118⟩,⟨Z558,Z1516,(R Z2934 u185 185),Z558⟩,⟨Z783,(R Z1901 u97 97),(R u63 Z3232 63),Z783⟩,⟨(R u93 Z1064 93),(R (R Z2219 u111 111) u123 123),Z3929,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u119 Z1159 119),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3975⟩,⟨Z404,Z1375,Z2733,Z4162⟩,⟨Z610,(R u98 Z1736 98),Z2998,Z610⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u119 Z2000 119),Z3328,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z194,Z1213,(R (R Z2404 u45 45) u48 48),Z4035⟩,⟨Z497,Z1421,(R Z2802 u114 114),Z497⟩,⟨(R u109 Z657 109),(R Z1793 u97 97),(R u63 Z3037 63),(R u109 Z657 109)⟩,⟨(R Z964 u81 81),Z2093,Z3794,(R Z964 u81 81)⟩⟩,⟨⟨Z288,Z1239,(R u119 Z2633 119),Z4076⟩,⟨Z543,Z1442,(R (R Z2883 u55 55) u184 184),Z543⟩,⟨Z751,(R u98 Z1839 98),(R u63 Z3126 63),Z751⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3912,(R u82 Z1010 82)⟩⟩,⟨⟨Z340,(R u18 Z1297 18),Z2692,Z4122⟩,⟨Z562,(R u63 Z1563 63),Z2947,Z562⟩,⟨Z791,(R u98 Z1937 98),(R u63 Z3237 63),Z791⟩,⟨(R u18 Z1087 18),Z2231,Z3936,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z139,(R u119 Z1171 119),Z2329,Z3979⟩,⟨(R u65 Z440 65),(R (R Z1390 u95 95) u123 123),(R u119 Z2742 119),Z4166⟩,⟨Z615,Z1763,(R Z3015 u114 114),Z615⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2041,Z3495,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z231 65),Z1217,(R (R (R Z2537 u81 81) u97 97) u114 114),Z4044⟩,⟨(R Z510 u66 66),Z1426,(R u127 (R u119 Z2840 119) 127),(R Z510 u66 66)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z1798 u97 97),(R Z3094 u188 188),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z969 u81 81),(R u109 Z2103 109),Z3849,(R Z969 u81 81)⟩⟩,⟨⟨Z308,(R u93 Z1262 93),Z2647,(R (R Z4105 u48 48) u112 112)⟩,⟨Z547,(R (R (R u93 Z1494 93) u94 94) u95 95),(R u119 Z2889 119),Z547⟩,⟨(R (R Z774 u95 95) u111 111),Z1852,(R Z3201 u190 190),(R (R Z774 u95 95) u111 111)⟩,⟨Z1023,(R Z2193 u171 171),Z3916,Z1023⟩⟩,⟨⟨Z344,(R u82 Z1323 82),(R Z2696 u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨(R Z587 u140 140),Z1606,(R (R Z2960 u123 123) u125 125),(R Z587 u140 140)⟩,⟨Z806,(R u98 Z1948 98),(R u63 Z3243 63),Z806⟩,⟨(R u82 Z1109 82),Z2257,Z3946,(R u82 Z1109 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
