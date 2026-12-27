import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362165334) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322024707362447522) (lf 44535523106831) (lf 2072701)) (node (lf 112711552966797) (lf 97318524493969) (lf 119311441649815) (lf 3350935)) (node (lf 17044108140551) (lf 35737953443865) (lf 63229100089443) (lf 13087506460)) (node (lf 3468267126628559306774) (lf 1728707) (lf 62129722695761) (lf 131953073193006))) (node (node (node (lf 9597689991) (lf 1876074) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 53331750412305) (lf 1056891)) (node (lf 113809185431687) (lf 63225610018867) (lf 53332287234073) (lf 3285391)) (node (lf 963870386017198226) (lf 68723839311925) (lf 531481387455791142) (lf 548894)) (node (lf 53328528777241) (lf 118211393167559) (lf 134706483585203) (lf 136351656640566))) (node (node (node (lf 92919001325703) (lf 16643981418) (lf 92919001325703) (lf 92919001325703)) (lf 15906250925) (lf 12470512450370236071954) (lf 8658034785)) (node (lf 6493974569610265067656) (lf 7852171315) (lf 14765670602) (lf 9664462864)) (node (lf 972865490711134344) (lf 106115557138589) (lf 136905372803303) (lf 12886237248)) (node (lf 352291) (lf 15638012103) (lf 139104664576181) (lf 13826023502))) (node (node (lf 10403029131) (lf 792729753094504590) (lf 14295916693) (lf 3244301)) (node (lf 10403111059) (lf 100617327796375) (lf 139103053717661) (lf 13087473688)) (node (lf 103914654638235) (lf 4722659250934311747616) (lf 139104396091597) (lf 16241680498)) (node (lf 1026919682631073954) (lf 1679437) (lf 7986667575) (lf 16912449603)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 2751782921) (lf 423381800648753166) (lf 4722929499901061201980)) (node (lf 17043571204103) (lf 132503030849681) (lf 118761685926038) (lf 3293509)) (node (lf 30238650327059) (lf 12685041835) (lf 827491) (lf 15369207836)) (node (lf 1318945) (lf 1646787) (lf 16175145169) (lf 105565330604086))) (node (node (node (lf 10134610055) (lf 16242221170) (lf 10134610055) (lf 10134610055)) (lf 11745452171) (lf 62128917192777) (lf 1007735)) (node (lf 927820697673220230) (lf 12282405043) (lf 136903762043081) (lf 3219847)) (node (lf 48929945346057) (lf 68723570810909) (lf 15638257831) (lf 786462)) (node (lf 35736342700049) (lf 127008023109831) (lf 1099011914909499570) (lf 113262583201856))) (node (node (node (lf 110512261177481) (lf 138554572243056) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 16309199059) (lf 8657838145)) (node (lf 7674638256168252850312) (lf 12685058227) (lf 14094516378) (lf 131951059927056)) (node (lf 17044376608779) (lf 139101174472861) (lf 136905372803241) (lf 14362001443)) (node (lf 1400995) (lf 14027399305) (lf 9150688575524852891828) (lf 1597536))) (node (node (lf 11476787339) (lf 35737416622121) (lf 16443482325) (lf 3227941)) (node (lf 14161240211) (lf 100617260679318) (lf 6510338127) (lf 15369175064)) (node (lf 103914654638221) (lf 106115557105825) (lf 1135039063399366860) (lf 16912769148)) (node (lf 30239724199943) (lf 14027432139) (lf 4722911483303528562744) (lf 13825253454)))) (node (node (node (node (lf 1335443) (lf 868448) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 14027448463) (lf 139104664395965)) (node (lf 25840603750411) (lf 106114751733905) (lf 53332287348821) (lf 3244363)) (node (lf 118207768879251) (lf 103366039781530) (lf 1908965) (lf 133051376877596)) (node (lf 53328528793629) (lf 1876169) (lf 1085497268139327664) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 16913309820) (lf 13355901063) (lf 13355901063)) (lf 4094042157) (lf 114912858284177) (lf 974911)) (node (lf 2951695242168969052168) (lf 16308936883) (lf 136903761928345) (lf 10939924496)) (node (lf 119307280507029) (lf 12953559213) (lf 127008828350631) (lf 868382)) (node (lf 88521223381137) (lf 8486430125394151096454) (lf 68727329415253) (lf 15369502784))) (node (node (lf 900812294652502150) (lf 279249568330465294) (lf 133605092909203) (lf 3227907)) (node (lf 3422740499) (lf 16443220149) (lf 68725987057741) (lf 85772107743256)) (node (lf 10537361547) (lf 4362592311) (lf 58830516477995) (lf 1876131)) (node (lf 1384611) (lf 8560262142083443769480) (lf 8121147495) (lf 868419))) (node (node (lf 13624500363) (lf 62126769446957) (lf 48934106488855) (lf 3162407)) (node (lf 86321931657363) (lf 31339772813337) (lf 6375989279) (lf 133051108442136)) (node (lf 121508719730829) (lf 106115489988768) (lf 1974503) (lf 13087653934)) (node (lf 100617059377319) (lf 14832771277) (lf 136905574121688) (lf 131955220676686)))) (node (node (node (node (lf 2617319431) (lf 16912449632) (lf 2617319431) (lf 2617319431)) (lf 15637749897) (lf 1712209) (lf 139104597278908)) (node (lf 43433863667727) (lf 8855234388183685070992) (lf 66526426882073) (lf 3318163)) (node (lf 118209782145171) (lf 103366039781530) (lf 65427854876711) (lf 1335326)) (node (lf 35736342749201) (lf 1630279) (lf 4501537042520553046098) (lf 126456051843126))) (node (node (node (lf 9740205152083657170950) (lf 136354877866086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 11611234445) (lf 941365585509941392) (lf 8658067569)) (node (lf 114910844559503) (lf 16308920467) (lf 14832787659) (lf 9664225296)) (node (lf 720660063086346376) (lf 16980091061) (lf 66528037642343) (lf 16912449566)) (node (lf 88521156264080) (lf 5973352521) (lf 139104933028083) (lf 133053792796736))) (node (node (lf 2885804043) (lf 11879702695) (lf 7852466261) (lf 3350935)) (node (lf 10134659219) (lf 4353710855362368127014) (lf 14832803997) (lf 95667712540696)) (node (lf 1269899) (lf 4228309023) (lf 1941613) (lf 1335402)) (node (lf 1876137) (lf 113813212455051) (lf 7986896983) (lf 16241279043))) (node (node (lf 112709673787531) (lf 106114751783085) (lf 4353854988144777674774) (lf 3277107)) (node (lf 954862087250813074) (lf 31339772715033) (lf 4722803383716721328160) (lf 10940022812)) (node (lf 8117414157133615939724) (lf 680003) (lf 1892527) (lf 11677769774)) (node (lf 127004935774343) (lf 14832738445) (lf 136905574121688) (lf 14362083414))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 423382350740144198) (lf 68727329366109)) (node (lf 918828892453707914) (lf 132503030849705) (lf 118211661586583) (lf 3178821)) (node (lf 30238650343447) (lf 66524816023593) (lf 106994141352965631956762658) (lf 113260167282716)) (node (lf 3468267126628559306766) (lf 1859779) (lf 16175177961) (lf 133052584837166))) (node (node (node (lf 10134560903) (lf 16107044965) (lf 10134560903) (lf 10134560903)) (lf 10994466657705893576714) (lf 62127843434513) (lf 1056887)) (node (lf 113811198713999) (lf 63225475784723) (lf 66526963769369) (lf 3309941)) (node (lf 963870386017198214) (lf 35738221912093) (lf 15638257891) (lf 1597470)) (node (lf 35736342732817) (lf 113812943986823) (lf 134156727894226) (lf 138550679928886))) (node (node (node (lf 110511187370119) (lf 16912449642) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 14430150867) (lf 8658034753)) (node (lf 7674566190327676371080) (lf 4094107701) (lf 14765670554) (lf 15369109520)) (node (lf 972865490711117960) (lf 139101174472885) (lf 136904835915977) (lf 1597603)) (node (lf 417827) (lf 13490512009) (lf 139104933028053) (lf 14362001475))) (node (node (lf 11476770955) (lf 1450033) (lf 14832836821) (lf 3244315)) (node (lf 12013723795) (lf 100617260679318) (lf 139103053652125) (lf 113259898847256)) (node (lf 121506840682651) (lf 4722659250934311682080) (lf 139104396091565) (lf 16643981347)) (node (lf 1368103) (lf 6241755211) (lf 2039929) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 827488) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 114912858300615) (lf 4722929499900524331068)) (node (lf 25840603766799) (lf 106114751766673) (lf 118761685827734) (lf 3342661)) (node (lf 47830836371475) (lf 12685041819) (lf 860261) (lf 126454307012636)) (node (lf 18144022470681) (lf 1745091) (lf 16175145137) (lf 12214362166))) (node (node (node (lf 11208351879) (lf 16643981413) (lf 11208351879) (lf 11208351879)) (lf 783720904639398026) (lf 62128917192721) (lf 1007711)) (node (lf 927837190347636870) (lf 100617462112403) (lf 119311441666201) (lf 83572547584016)) (node (lf 3246771085906328846344) (lf 68723570745373) (lf 128108608413863) (lf 827422)) (node (lf 53328528744465) (lf 118211393151111) (lf 133605831098546) (lf 117660629778496))) (node (node (node (lf 110512261243017) (lf 136355683172466) (lf 110512261243017) (lf 110512261243017)) (lf 26941189316623) (lf 14295916691) (lf 3162371)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 1810525) (lf 133050571571216)) (node (lf 1270030489893355530) (lf 139100905971869) (lf 136904835670185) (lf 14362632278)) (node (lf 1466531) (lf 15638143177) (lf 9298262528114529304756) (lf 1876163))) (node (node (lf 13624270987) (lf 35737416622097) (lf 14832803989) (lf 3260709)) (node (lf 14161436819) (lf 12282282134) (lf 6510338079) (lf 126454038577176)) (node (lf 121508719763613) (lf 106115489988768) (lf 1135039063399366828) (lf 100067235512366)) (node (lf 56628540203047) (lf 14832738507) (lf 4722911483303528431672) (lf 15369617486)))) (node (node (node (node (lf 1597587) (lf 16107044960) (lf 1597587) (lf 1597587)) (lf 15637749927) (lf 13893198023) (lf 139104127525053)) (node (lf 43432789794827) (lf 132504104607913) (lf 53332287348809) (lf 3277139)) (node (lf 100615582834823) (lf 12617924778) (lf 1941733) (lf 136349911810076)) (node (lf 18144022437905) (lf 1745101) (lf 1990771) (lf 12214599734))) (node (node (node (lf 13356032135) (lf 15435907174) (lf 13356032135) (lf 13356032135)) (lf 4094009357) (lf 132505178579089) (lf 778303)) (node (lf 79724190736521) (lf 12282388627) (lf 1117012018962530504) (lf 95667175669776)) (node (lf 119307817394327) (lf 12953559197) (lf 15503777959) (lf 16107044894)) (node (lf 106113677893785) (lf 8486466154191170060422) (lf 68727329415221) (lf 126456722931776))) (node (node (lf 900812294652559497) (lf 279249018239107086) (lf 16309182611) (lf 3285391)) (node (lf 3422773267) (lf 16443154581) (lf 68725987057693) (lf 10200793112)) (node (lf 10537361547) (lf 4362592303) (lf 549498535348551754) (lf 15435874339)) (node (lf 1417379) (lf 1663051) (lf 8121147479) (lf 1597546))) (node (node (lf 7453250302387237781643) (lf 62126769446953) (lf 65426915254295) (lf 3326247)) (node (lf 117108257235091) (lf 35737953558569) (lf 4722803383716721393744) (lf 136349643374616)) (node (lf 6936696433977169445004) (lf 12953452704) (lf 1974479) (lf 113261375242286)) (node (lf 96218610196615) (lf 15906513101) (lf 16712106216) (lf 133054732320846)))) (node (node (node (node (lf 2617368583) (lf 15435874405) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 53331750412365) (lf 139104060407996)) (node (lf 96216999387275) (lf 8855301943827497320592) (lf 66526963769429) (lf 3162467)) (node (lf 118209782145159) (lf 11946770586) (lf 531481937547378758) (lf 11677319198)) (node (lf 53328528793617) (lf 47834058006599) (lf 4501537042520553046066) (lf 12214681654))) (node (node (node (lf 84122371432583) (lf 138553901154406) (lf 84122371432583) (lf 84122371432583)) (lf 15906218155) (lf 1080978823225868432) (lf 8658067553)) (node (lf 97316510998665) (lf 8929043885775664726162) (lf 14832787611) (lf 13087408144)) (node (lf 7969714099905612644488) (lf 12684992669) (lf 62129454243913) (lf 11678277678)) (node (lf 105563922071704) (lf 5973286921) (lf 136905641320661) (lf 136352327729216))) (node (node (lf 2885902347) (lf 11879702671) (lf 14564368595) (lf 3211529)) (node (lf 10403094675) (lf 4353710855362368126998) (lf 16980353229) (lf 100065759117336)) (node (lf 1286173) (lf 4228243487) (lf 68727060930667) (lf 16107044899)) (node (lf 1482925) (lf 13758980235) (lf 7986896951) (lf 16241942642))) (node (node (lf 112711552835723) (lf 97318524526737) (lf 4353854987594686316566) (lf 3309875)) (node (lf 954862087519248530) (lf 66524279136281) (lf 4722803383716452892704) (lf 95667980976156)) (node (lf 8117414155484147122316) (lf 811075) (lf 1695919) (lf 15369355310)) (node (lf 100617059360903) (lf 15906480269) (lf 8389615731) (lf 14362124374))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 423382350740144142) (lf 4722929499901061333084)) (node (lf 918828892453732493) (lf 106114751783057) (lf 118761685926086) (lf 3227973)) (node (lf 47830836387863) (lf 66524816023577) (lf 1035953273856082082) (lf 117658213859356)) (node (lf 3468267126628559273998) (lf 630851) (lf 16175177937) (lf 136351119769646))) (node (node (node (lf 11208302727) (lf 16108003440) (lf 11208302727) (lf 11208302727)) (lf 11745468587) (lf 62128917192781) (lf 1056863)) (node (lf 113811198697611) (lf 63225610002451) (lf 136903762043093) (lf 3252619)) (node (lf 963870385950048390) (lf 68723839311917) (lf 128108608643271) (lf 13825064990)) (node (lf 53328528777233) (lf 127008023060679) (lf 134156727894194) (lf 12885450816))) (node (node (node (lf 92919001391241) (lf 133057014022256) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 133605092925651) (lf 8657969249)) (node (lf 7674638247921714299016) (lf 7852204085) (lf 14765605018) (lf 126453501706256)) (node (lf 1269787) (lf 106115557073053) (lf 136904835915945) (lf 13825064995)) (node (lf 811043) (lf 14564335817) (lf 139104933028021) (lf 14362894422))) (node (node (lf 13624254603) (lf 35737416622125) (lf 16443449557) (lf 3178789)) (node (lf 14161207443) (lf 12282380454) (lf 1135028616360984732) (lf 117657945423896)) (node (lf 121506572230805) (lf 4722659250934043246624) (lf 132507057627309) (lf 16644333688)) (node (lf 30239724216359) (lf 6241787981) (lf 66528440164409) (lf 117661569302606)))) (node (node (node (node (lf 1335435) (lf 1876064) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 14027448523) (lf 139104664527069)) (node (lf 43432789811215) (lf 132504104607917) (lf 118211594469526) (lf 3211591)) (node (lf 47832447049751) (lf 12684976283) (lf 958565) (lf 10469851164)) (node (lf 18144022470673) (lf 1679561) (lf 132507057856721) (lf 13087719478))) (node (node (node (lf 13355835527) (lf 16644874360) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 114912858316945) (lf 1007679)) (node (lf 1187857) (lf 133602945179827) (lf 136903762043033) (lf 85771570872336)) (node (lf 88520954929301) (lf 11658630518499183001628) (lf 15504007367) (lf 1875998)) (node (lf 53330676293657) (lf 127008023044231) (lf 2007157) (lf 12885688384))) (node (node (node (lf 900803498022609030) (lf 138554706460786) (lf 900803498022609030) (lf 900803498022609030)) (lf 279249568330498086) (lf 16309215443) (lf 3187075)) (node (lf 1204243) (lf 16443154611) (lf 68725987057749) (lf 136349106503696)) (node (lf 10537361555) (lf 139100905906333) (lf 9150666052579048063144) (lf 786467)) (node (lf 1859747) (lf 14564270217) (lf 9298276040562678857908) (lf 15435874371))) (node (node (lf 11476885643) (lf 62126769446959) (lf 16443416725) (lf 3309861)) (node (lf 7748434236364146507923) (lf 100617260679318) (lf 6376054863) (lf 10201415704)) (node (lf 103914386137229) (lf 12953551024) (lf 1080994217999302828) (lf 105564793733166)) (node (lf 56628003266567) (lf 15906480331) (lf 4722911483302723125304) (lf 126457662455886)))) (node (node (node (node (lf 873787397950750854) (lf 16241279072) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879653513) (lf 13893197967) (lf 139104597410012)) (node (lf 25840603750407) (lf 132503030800529) (lf 66526963769431) (lf 3342675)) (node (lf 118207768879239) (lf 12617924762) (lf 2007269) (lf 138548935098396)) (node (lf 35736342749209) (lf 1876181) (lf 67627817787491) (lf 12214640694))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879686315) (lf 132505178546321) (lf 576527830432333886)) (node (lf 97316511015053) (lf 16308953267) (lf 977398781112287384) (lf 100065222246416)) (node (lf 119307280507017) (lf 16980123837) (lf 1044962122311188646) (lf 16241279006)) (node (lf 106113677893777) (lf 1646665) (lf 112434528969722038816768052) (lf 12885770304))) (node (node (lf 1138699) (lf 97318524510375) (lf 8929188018558074372242) (lf 3293443)) (node (lf 5570256915) (lf 1499191) (lf 12839492372788570325020) (lf 10200834072)) (node (lf 1286299) (lf 4362592287) (lf 549498535348551722) (lf 15436374118)) (node (lf 1417385) (lf 12175202411205714526218) (lf 8121147447) (lf 16107044931))) (node (node (lf 9887797121271134789642) (lf 62126769446929) (lf 4353854988144777773126) (lf 3162411)) (node (lf 99516339658901) (lf 35737953558553) (lf 3579091739248066953248) (lf 138548666662936)) (node (lf 8117288054694580748428) (lf 581699) (lf 1974447) (lf 117659421818926)) (node (lf 100616656707719) (lf 14027432077) (lf 16712106200) (lf 136353267253326)))) (node (node (node (node (lf 2617434119) (lf 15436914790) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 53331750412361) (lf 1139544861982818492)) (node (lf 113809185431691) (lf 8855301943827497287824) (lf 53332287332377) (lf 3211625)) (node (lf 819738705199775878) (lf 1548349) (lf 531481937547378726) (lf 12214255646)) (node (lf 53330676293663) (lf 56630687948871) (lf 4501537041969656250418) (lf 131953610063926))) (node (node (node (lf 92918464454791) (lf 16107044970) (lf 92918464454791) (lf 92918464454791)) (lf 12685025453) (lf 1728595) (lf 8658067521)) (node (lf 114910844559501) (lf 1482805) (lf 14832722075) (lf 113259361976336)) (node (lf 972865490711134356) (lf 16980091053) (lf 62129454243881) (lf 12214255651)) (node (lf 105563922071696) (lf 14027399367) (lf 136905641320629) (lf 138551351017536))) (node (node (lf 5033385995) (lf 11745452199) (lf 14832804051) (lf 3227913)) (node (lf 12013707411) (lf 4353710855362368028694) (lf 14832738461) (lf 105563317338136)) (node (lf 51129237069837) (lf 1581121) (lf 62129722712141) (lf 16107462768)) (node (lf 1876141) (lf 13893197963) (lf 7986798679) (lf 16643981379))) (node (node (lf 95118293082253) (lf 132503030849709) (lf 119311441748167) (lf 3211577)) (node (lf 1237015) (lf 35737953542169) (lf 4722803382616941264928) (lf 100066027552796)) (node (lf 8117414157133615890572) (lf 1630403) (lf 131956832059566) (lf 126455514972206)) (node (lf 127005875364007) (lf 1695823) (lf 8389615723) (lf 15369683030))))) (node (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 423382350740111374) (lf 4722929499901061333052)) (node (lf 1171471) (lf 132504104607919) (lf 972895731106496662) (lf 3260741)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 1089996469384528034) (lf 10469769244)) (node (lf 3468267126078467915790) (lf 11953940565911115726914) (lf 16175177905) (lf 138550143057966))) (node (node (node (lf 13355786375) (lf 16241279077) (lf 13355786375) (lf 13355786375)) (lf 11611234443) (lf 53331750395921) (lf 1056831)) (node (lf 783705509597364358) (lf 11289920812058490978322) (lf 119311441764505) (lf 3187075)) (node (lf 1253401) (lf 68723839311901) (lf 15638257863) (lf 14362001438)) (node (lf 53330676293661) (lf 118210990497927) (lf 134156727763122) (lf 13087801408))) (node (node (node (lf 110511187435657) (lf 136355548954736) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486540) (lf 118211795902611) (lf 8657969217)) (node (lf 7674638256168252850316) (lf 7852236853) (lf 120960373571738) (lf 9664544784)) (node (lf 17044376608787) (lf 139101174472877) (lf 136905372803273) (lf 13825761358)) (node (lf 1368227) (lf 15638077641) (lf 9298276040563618513076) (lf 786499))) (node (node (lf 10403045515) (lf 62125695688749) (lf 14564368533) (lf 3195173)) (node (lf 12013756563) (lf 12282380438) (lf 6510338135) (lf 10201333784)) (node (lf 121506572230797) (lf 4722659249834531618848) (lf 139104127393965) (lf 16912449571)) (node (lf 56628003282983) (lf 6241755149) (lf 4722911483303528562776) (lf 13825212494)))) (node (node (node (node (lf 1597579) (lf 15435874400) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 14027448519) (lf 139104664527037)) (node (lf 43433863553039) (lf 132503030833297) (lf 1777753) (lf 3342663)) (node (lf 100615582834835) (lf 12013887643) (lf 1876195) (lf 131951865233436)) (node (lf 35736342749213) (lf 1745097) (lf 132507057660081) (lf 113261912113206))) (node (node (node (lf 11208417415) (lf 16912449637) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 132505178595529) (lf 974943)) (node (lf 2951695242168969052172) (lf 12148170899) (lf 136903762026649) (lf 9663922192)) (node (lf 84122774184073) (lf 12953559221) (lf 15504007335) (lf 15435874334)) (node (lf 53330676293649) (lf 7896134315035445444742) (lf 68727597867123) (lf 12885729344))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 279249568330498062) (lf 14430134419) (lf 3195139)) (node (lf 1812127763) (lf 12685058197) (lf 53332555767837) (lf 138548129792016)) (node (lf 10537361555) (lf 9298023808193998979228) (lf 8855486620552901755048) (lf 1335392)) (node (lf 10773348927599370633250) (lf 15638012041) (lf 8121147507) (lf 15436636262))) (node (node (lf 13624369291) (lf 62125695688721) (lf 1761367) (lf 3326245)) (node (lf 46730922074131) (lf 35737953558581) (lf 6376054815) (lf 131951596797976)) (node (lf 121508719730837) (lf 12953551008) (lf 1135037413527748780) (lf 11677491246)) (node (lf 88859811120682653817520134) (lf 13758980237) (lf 136905641238745) (lf 13825294414)))) (node (node (node (node (lf 1105927) (lf 16643981408) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 936862535504150670) (lf 139104597409980)) (node (lf 43432789794823) (lf 132504104607889) (lf 53332287348761) (lf 3244381)) (node (lf 118209782161559) (lf 12617859226) (lf 1892455) (lf 286750)) (node (lf 53328528793625) (lf 1026937276964864194) (lf 67627817787443) (lf 15369420854))) (node (node (node (lf 9740205152083120300038) (lf 133056342933606) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12684992683) (lf 1080978823360118984) (lf 8658067577)) (node (lf 114908697059469) (lf 133602945163411) (lf 1117012018828214424) (lf 105562780467216)) (node (lf 119307817394325) (lf 12685058205) (lf 1908841) (lf 16643981342)) (node (lf 106113677861009) (lf 7047028807) (lf 112434676543674628493180980) (lf 131954281152576))) (node (node (lf 1812062219) (lf 11879702699) (lf 5973385299) (lf 3326211)) (node (lf 5570453523) (lf 65424767508519) (lf 16980353237) (lf 10939990040)) (node (lf 1269907) (lf 4228309039) (lf 549497984988561450) (lf 868387)) (node (lf 1482921) (lf 13893214411) (lf 7986896999) (lf 16107724912))) (node (node (lf 86321394720907) (lf 91882494649641645356941328) (lf 4353854988144777773078) (lf 3244337)) (node (lf 117108525703317) (lf 66524816023607) (lf 4722803383716721393696) (lf 10469228572)) (node (lf 8117414157133615939732) (lf 614467) (lf 1892559) (lf 11677728814)) (node (lf 127005875314855) (lf 15906611405) (lf 16712007896) (lf 138552290541646)))) (node (node (node (node (lf 4765048839) (lf 868453) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 62128917192783) (lf 1139544861982818492)) (node (lf 96216999387271) (lf 1466419) (lf 66526963769417) (lf 3309929)) (node (lf 963853893275631750) (lf 35738221977629) (lf 531481937547149350) (lf 12885426206)) (node (lf 35736342732825) (lf 98530627489893313900199942) (lf 134706483716275) (lf 133053121708086))) (node (node (node (lf 110510650499207) (lf 16241279082) (lf 110510650499207) (lf 110510650499207)) (lf 11879686285) (lf 12470386349580669698066) (lf 8658034801)) (node (lf 114910844690577) (lf 3825639475) (lf 14161633435) (lf 117657408552976)) (node (lf 972861642219094152) (lf 16980091037) (lf 108807751488355205353373736) (lf 12215148598)) (node (lf 319523) (lf 14564270279) (lf 139104664576213) (lf 13825065027))) (node (node (lf 9597722763) (lf 11745452175) (lf 16443416787) (lf 3293449)) (node (lf 14161191059) (lf 4353710854812276670486) (lf 16980353181) (lf 10201096216)) (node (lf 51131384569883) (lf 35738356260897) (lf 62129722712109) (lf 16241279011)) (node (lf 1876149) (lf 927853687049044106) (lf 7986798647) (lf 16644595832))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 119311441748119) (lf 3309885)) (node (lf 17044108140563) (lf 66524816023605) (lf 1859683) (lf 105563585773596)) (node (lf 2287540397372235497486) (lf 1663171) (lf 1974385) (lf 11677810734)) (node (lf 127005875298439) (lf 44535523139655) (lf 8255332459) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dda428c44d0909 0x1db2429c6c104de 0x1ada42ac26f04ea 0x215642a86b304da) (w 0x215e20f84e90805 0x146a42cc3c5072d 0x22c127485b8ba2 0x217e0f5852090bb)) (q (w 0x21864078539102d 0x211c40984a30ddd 0x219603480a690c7 0xe5a433c3c5096d) (w 0x17442f348698956 0xd443b5486b8a72 0x13ac27d486d86a6 0xd540c2486f833a))) (q (q (w 0x21ce0ce84eb10e3 0x21d6399842b0d5d 0xb6243bc5d10c69 0x216243cc35105ee) (w 0x10c41cb487b87d2 0xe6423a487d885a 0x22060f5824c90ff 0x220e08981fb05d5)) (q (w 0x13ea442c26d06c9 0x1c7a443c42b0356 0x122a444c78906b2 0x174c3ff488b822a) (w 0x1774403488d8ba2 0x1dd2447c88d1072 0x1e82448c7850ba6 0x1e42449c5d30bc2)))) (q (q (q (w 0x224e44988070baa 0x22562e885d50f31 0x22543d085df1071 0x6740cc86c0912b) (w 0x72c15c8014912f 0x226e136824c9133 0x22761de83c50915 0x122a44fc5390bd9)) (q (w 0x40c0c248a18a66 0x185a451c359032e 0x17da452c2370476 0x16e42d348a7895a) (w 0x22ae1aa83629153 0x22b619f83330f79 0xc52457c5470be1 0x1d2c00a48b1867e))) (q (q (w 0xa4c1b948b38f8a 0x22de2588142916b 0x22e639486490e3d 0x5245dc63d1031) (w 0x5245ec7690fc6 0x523a0c7a70e82 0xdc245fc74f0f92 0x23061a3861b0482)) (q (w 0x230e26d83d70989 0x1ca253c4a710d1 0x15ec3b6486987ba 0x1d4400a48c58f52) (w 0xdfc1c084c08ea3 0x144c28a8614918f 0x1fd42ea878e9193 0x1eac2f087889197))))) (q (q (q (q (w 0x1c742f08726919b 0x1e3439f8014919f 0x1e4417b880691a3 0x136c1cb48d38f56) (w 0x1e4424a87a091ab 0x12b42fa48d78f26 0x236e10981e091b3 0x1e4c3d682f7102d)) (q (w 0x1fe42e9881691bb 0xcbc13f81e091bf 0x8f43cb873f0ed6 0x1e1c13c81e08e7f) (w 0x1822470c8310ed2 0x194c33c48e38bf6 0x1e1a329c66b054e 0x782335c8e104fe))) (q (q (w 0x185a33cc7fd0e96 0x7823a5c5130a2a 0x1cda3b4c8310ed2 0x1cda470c7270ba6) (w 0x196433748e58baa 0xd4438e4659839e 0x239e2dc85f48cdf 0x23a627784e70e51)) (q (w 0xc4a475c159062d 0x23b6198836d046a 0x17dc28a85bd11b5 0x169246dc1c70bea) (w 0xc52477c50f0a2a 0x1b418948f1866a 0x1ddc11488be91e7 0x71c0e582ec91eb)))) (q (q (q (w 0xdf41c0848c91ef 0x23ee1ab876c91f3 0x23f63c485d50f75 0x23fe3c985d5102d) (w 0x1692480c28706d9 0x150442449038b72 0x16e42f849059076 0x18ec31b8816920f)) (q (w 0x1ca432087369213 0x18fc32288169217 0x1eb432087ba921b 0x19243218816921f) (w 0x19043d0490f921e 0xa341b849118f26 0x5bc07d4913868e 0xeca167c2cf08d6))) (q (q (w 0xb2417243b386fa 0x245e1ee84c0922b 0x1ce42fd82b50e69 0x246e2fd86349233) (w 0x247638f83530e35 0x24741aa835b0ed9 0x1cec3b88014923b 0x23e447b80148e77)) (q (w 0x11ac0b280fa91ef 0x11e43d5416581b6 0x1f043a3801488d7 0x1fe427587268e8f) (w 0x13ac397491f91d2 0x14043984921901e 0x140440849238e6a 0x248c2758815124b)))))) (q (q (q (q (q (w 0x24a616580fa924f 0x24ae39684eb1019 0x1d3e3a784eb0e31 0x24b640786411071) (w 0x24be28785150b45 0x80a498c35b04a1 0x175c4024203838e 0x190442349338bba)) (q (w 0xc4a486c90d1026 0x17ca49ac32f0552 0xb9a49bc5110a2a 0x24ee08789398566) (w 0x24f63ba84950f09 0x24fe1c783930875 0x3024a0c1550371 0x15524a1c06300d2))) (q (q (w 0xeac01a49458ab6 0x25262538486928f 0x17aa4a5c43d0b31 0x156c302494d8946) (w 0x25462218396929f 0x15ba4a9c29f0b35 0x189444f49558a26 0x255e10e8252913f)) (q (w 0xc5418d82370455 0x1994353864a92b3 0x8844adc1cf0002 0x13ac398495d843e) (w 0x16bc39b495f9022 0x258e131825092c3 0x259642082f70f69 0x24b0c9610e71)))) (q (q (q (w 0xb7a325c64d0c96 0xbec4a6464d853e 0x259e2ad860a929b 0xb724b4c5ad0c0d) (w 0x1174272496b85f6 0x25be131836292db 0x1bca4b8c31d06c1 0x8024b9c2f505ee)) (q (w 0xf240294201838e 0x1db2029c201128e 0x17aa4bac76b05ee 0x7ac129497785f6) (w 0x25ee269860492f3 0x1ca24bec5590c0d 0x9424bfc7e709e2 0x13ac392498183d6))) (q (q (w 0x18524bfc97f09d2 0x13ac37349838b5a 0xbdc38f49858da6 0x1e4c275871c930f) (w 0x1e9c17b87de9313 0x2636429824e9317 0x130446ac4d711a9 0x18cc4c68776931f)) (q (w 0x22fc2758722931b 0x17223a7c74f002a 0x15644c1499188ca 0x13ac38d49838b32) (w 0x55c26149938eee 0x265e1d088d4932b 0x266630d82d10c29 0x16724cdc5590aa5))))) (q (q (q (q (w 0x117c22a499d887a 0x163e2c7856c933f 0xd8a4d0c29f05b1 0x11a430d49a3863a) (w 0xdfc1c084c8934b 0x26a64b88314934f 0xc6c4acc1c912b1 0x26b619a86189357)) (q (w 0x9b43c0826b0d91 0x18bc44f49af8492 0x26c62d685e8913f 0xbec3dd49b38c32) (w 0x26de275871e936b 0x1eb24dcc3a10915 0x113426449b7936e 0xbc019848c9377))) (q (q (w 0x26fe2318396937b 0x27061f8889d0912 0x270e0158033082d 0x271623283cd072d) (w 0x25aa4e3c3ab0919 0xbb24e4c6330c5e 0xfac26149cb853e 0xa740ea829a939b)) (q (w 0xa760f5851c8537 0x105a4e7c29f0635 0x260c2a949d187ae 0x27260f589c89307) (w 0x105a4e9c2170bed 0x1b5c00a49d58062 0x103c24246d78dc2 0x169c2d685ea93af)))) (q (q (q (w 0x276e2bc850493b3 0x17324eec5390539 0x27724efc61105a2 0x74400a49dd8c5e) (w 0x27861e3839683a3 0xbb24f1c4ff0b49 0x9bc12849e5856a 0xc6a4f4c6bf13cf)) (q (w 0xcc418b49eb856a 0xdcc11e836e93db 0x27c6131859093df 0xa624f9c4650c29) (w 0xdcc2f989ef042e 0x27de2dc861493eb 0xd3a4fcc54b0be1 0x14124fdc61105a2))) (q (q (w 0x1241cb45058a1e 0x19243de49fd83b2 0xefc1d749ff8c76 0x280e21584fa9403) (w 0x222a502c44d0911 0x11a42d1488b894e 0x282622484c3140f 0x282e24683bf0911)) (q (w 0x28363b5808b0d69 0xb042cb8653039d 0xfc41fc80c48b2f 0x283e31581808ca7) (w 0x26ec508c1450301 0x27364e684c89427 0x6024a6c5d51299 0x16aa50ac4ef020a))))))) (q (q (q (q (q (q (w 0x173c31a4a17856a 0x286e31d86349433 0x130c260806f07bd 0xb342d085c8943b) (w 0x28863218360943f 0x18d22b7c3f70add 0x107c2024a238c8e 0x17f42ad8552944b)) (q (w 0x28a60d9836e944f 0x28ae16682d10625 0x17b2516c08d0305 0x142517c5390946) (w 0x8606580c70042 0x1692028c3a90919 0x41c23c4a31856a 0x28d604681849467))) (q (q (w 0x11e251bc31d062d 0x4340c04a39821a 0x107427d4a3b86b2 0x28fe25184f6947b) (w 0x146a520c29106e5 0x132c27b4a438a6e 0x291e1078202948b 0x181a524c34906dd)) (q (w 0x134c27b4a4b863a 0x293e0fa82ea949b 0xe1a528c3331451 0xd643b5468b8d16) (w 0x2956435878094a7 0x61252bc53910b5 0x14e428d4a59810e 0x29762ee863494b7)))) (q (q (q (w 0x122252aca550ef9 0x31252fc4850062 0xa4c1b64a61807a 0x299624785f694c7) (w 0x299e52f83b10909 0x13ca534c5ad0c09 0xbc1014a6b891e 0x29be17282e714db)) (q (w 0x29c61ac82b50ed5 0xb9417381d714d9 0x29ce52185f694db 0x29d61fb83ed0981) (w 0x11d253bc41f09e5 0x66c38d4a79873a 0x1a0a53ec6b314f7 0x1a0e1c3869b0d4e))) (q (q (w 0x100a34dc3351239 0x3941734a7f87a6 0x16f415685a49503 0x1a1634283869507) (w 0x1c6a542c5410be1 0x40c0c04a878302 0x2a2e109854e9513 0x45c25b4a8d8bee)) (q (w 0xe1a547c485091a 0xb342e646898d12 0x216a548c5a30b56 0x67c1b0485b873a) (w 0x174431f85e69527 0x82c29f4a958a72 0x1c6a105c51b0a42 0x44436c4a97833a))))) (q (q (q (q (w 0x2a6624784a30912 0x13da54dc08d0809 0x5642644a9d891e 0x2a861ce851a953f) (w 0x1c6a551c4990bcd 0x14e442d4a7194e2 0x2a9626b861490b7 0x1dda529ca530e35)) (q (w 0xb944ba4aa78c82 0x2aa626584f892eb 0x28e638d839d1471 0x1212555c3330629) (w 0x18e431a4aad8752 0x2ac62ee8a78955f 0x1e12559c3051441 0xe642034a5594aa))) (q (q (w 0x2ade17a8364956b 0x1412494c0dd1251 0x14542e44505839a 0x172e28a85ca8b93) (w 0xeba283c1cd0a0d 0x72c15d43af86fa 0x8ae0e4822a8577 0xec222ac38108a9)) (q (w 0x14542e343b186fa 0x173628a85cc8b8f 0xf7a2b6c5130ad9 0xdfc43d43df86fe) (w 0x1536288854c90f7 0x15a22a7c5110a9d 0x144c2b545698a26 0x271628a89c48ad7)))) (q (q (q (w 0x26424cfc381133d 0x7344ed49918a2a 0x28061be8a0093b7 0x277a50fc515143d) (w 0x14342db49df88d2 0x21be324886e8b6f 0x14fa1eac37707a9 0x14342da453f8a16)) (q (w 0xa9e0e182a68b6b 0x10fa220c3790881 0x704111437986f2 0x7be0df81ee8447) (w 0x140a1cfc375073d 0x13ac45141c5838a 0x140e320894c887f 0x293a2c7c5130b1d))) (q (q (w 0x191444348a38226 0x25363228a02910f 0x2702435c64310d5 0x14342cb49c191f2) (w 0x25760e0895c8b2f 0x11e255cc35905b5 0x192427b4abb89ce 0x2afe27484fa957b)) (q (w 0x602516c4f11459 0x19142794ac189d6 0x18f631e891a9587 0x28ca517c641145d) (w 0x178431a4a33892e 0x11ae4db846a958b 0x232ac6550001 0x193c00046578cae)))))) (q (q (q (q (q (w 0x632880008c9f 0x73a328c665039d 0x19a40e746658cce 0x73e33681ce8ccf) (w 0x19c21c3c687070d 0x1a9c33a46698d4e 0x193e354864e8cdb 0x1972332c6a90cc9)) (q (w 0x1a94000465d8d4a 0x199e35286668003 0xe1a338c6a50d09 0x1a6432f43878d42) (w 0x195634c86548cbf 0x19ca33ac6990d11 0x1a0432b46738d02 0x71e0e380148caf))) (q (q (w 0x520e6c1cd0029 0x72c00a41c98392 0x74e0e980148397 0x52340c7190029) (w 0x1d8400a46858eaa 0x1a263ae80148d0f 0x5234cc6f90029 0x1d6400a46a18eca)) (q (w 0x5635880148d4b 0x782003c00703c1 0x440f0400d801a 0x7863a181e08023) (w 0x716284837b0389 0x1412284c7cb0ea1 0x143c28346a78706 0x1aa628789da8a0f)))) (q (q (q (w 0x277a358c45f143d 0xe0c0e646f98a2a 0x7863e581e0839b 0x1a022c7c3f30b1d) (w 0x1f3c34246818e46 0x1a1e3ed86868d0b 0x1a62344c7d70d11 0x1f7c35046998e02)) (q (w 0x1a963e986a48d43 0x21e200ac6bb0029 0x13bc51d46bb8baa 0x1c662748a248e03) (w 0x28b22cbc1c30b2d 0x174451747438336 0x1d562f08a328ea3 0x80a3acc4ed1561))) (q (q (w 0x1c0e5475d804a 0x1b41154761801a 0x2c07489aa8ecb 0x1dac2ef86348f97) (w 0x19ee32a867a90f3 0x11da4edc3db0989 0x11da4efc71b021a 0x17f431a4a1f820e)) (q (w 0x281e22e8a06944b 0x28be2d2845f0b55 0x1dca519c10d1571 0x224431a4a3b8aee) (w 0x2b1e18283609563 0x2b2630c82430ad9 0x1e02565c3250cb1 0x108c54d4acd8ae2))))) (q (q (q (q (w 0x2b3e0ff82ea9537 0x1a52568c0690455 0x1c39d46958cae 0x1d92569c00d0022) (w 0x2b5618a83130ace 0x175431a4ad78c36 0x2b6e211840495b3 0x1cea4f1c29f13c5)) (q (w 0x186a56ec2e503fe 0x4340c24adf866a 0x2b8e03380a695c3 0x2b9608c811b0e75) (w 0x1684573c20f05c9 0xdcc4f789f50532 0x2ba621e84c293eb 0x2854575c477028a))) (q (q (w 0x25644f54aed820a 0xeb42464959856a 0x2bc6280859895df 0x2bce24c810508ed) (w 0x122a57ac45f0c31 0x16b42cc4af781fa 0x2bee2d78a9495f3 0x11d257ec5770ef9)) (q (w 0x15cc3b94aff887a 0x2c0e2ff86349603 0x38439d4b058efe 0x2a1a583c48914be) (w 0x1bc5834a8781fa 0x110c584c4c10986 0x2c362ad86069617 0xdcc1b7823d0531)))) (q (q (q (w 0x2c46280851a961f 0x2c4e146833106e1 0x61258ac5c30be9 0x176431a4b17820a) (w 0x175c31a4b198eea 0x185258ec77d1637 0x2c862e18b1f9592 0x1312591c1450985)) (q (w 0x170c30a4b25828a 0x2ca61e984c0964f 0x17d2595c1450e01 0x3ac5404b2d8b5a) (w 0x2cc616885c8965f 0x186a599c02d0919 0x1db2598c6151662 0x2b4a524c19d1492))) (q (q (w 0x69c55e4ad38ef6 0x13d621084f4966b 0xe5a53bca770f01 0x27ca270c4e109c6) (w 0xdc24f9cb3108c6 0x1acc37d8349052e 0x6b40d581a10eda 0x292437d4b378312)) (q (w 0x16da524c1890322 0x168a162c5ed058a 0x179a2dbc5bf088a 0x10644f842c5858a) (w 0x122a4f8c4fb06c6 0x17042d24b39822e 0x2cf61f683de9677 0x2cfe1a1829115a5)))))))) (q (q (q (q (q (q (q (w 0x1acc460836f06e6 0x6240d381a50eda 0x19c434b84d49183 0x166406b837889ab) (w 0x45424640d78b36 0xfbc0614379875a 0x1a5e08d8aee8ce3 0x16ac246853105d1)) (q (w 0x1a5c39d80e70232 0x113426084c300de 0x173c3be876b0f06 0x1e1431a85d10baa) (w 0x122a174cab10996 0x113458446978732 0x2bbe0a984e49563 0x29dc2e885710ef9))) (q (q (w 0xba63c2863505d2 0x1bea584c5af129d 0x45c50248c19182 0x17542e7876b0f06) (w 0x24f425186d90c6a 0xba63c282e9091e 0x1dfa5a0c1ff05d9 0xba43c18b438bfe)) (q (w 0x2d1e494813e968b 0x13ea5a4c41f1585 0x25d45104b4b883e 0xc2c569876d03f2) (w 0x170418e833d066a 0x1c6c0c886150c36 0x55c1f6873b0df6 0x130450e815902aa)))) (q (q (q (w 0x1e1c1fe87710986 0x8aa4bac77f0bfa 0x1e125a6c31b067a 0x25d61748b4512ea) (w 0x185430d85a11699 0x2d3e1ef84bf07da 0x4343b582b51681 0x1c6c0c88a0f01fa)) (q (w 0x13140a281550df6 0x17f43c3873b169e 0xc5a5a0c4530efe 0x277c3b54b4f866a) (w 0x564262807113d6 0x24f43ba86291682 0x25d417483fd087a 0x15c453b4975968a))) (q (q (w 0x25d45a0c4cb13bf 0x141450b4975927a 0x29b653685cc96a3 0x1dfa5a9c1550629) (w 0x2d425aac7870bfa 0x28e43b54b518ee2 0x24f44ba877d16a2 0xba45a286290eea)) (q (w 0x25d43be839d15fe 0x24f43ba82e90c52 0x230646084fa92eb 0xaea51cc3ad0915) (w 0xc6c18b8b518592 0x2d661d3848a96af 0x186a5adcac10e35 0xeb428285ab0616))))) (q (q (q (q (w 0x1e1c25b8115091a 0x17f41c6839307da 0x55c39d877f143a 0x2ac426184c100de) (w 0xff43b88b45089a 0x13da5aec97505d2 0x121425586d9166e 0x1c418b4b378996)) (q (w 0x226430881591376 0xe9428285ab0b46 0x2cda5afc44d074e 0x23545af8485091e) (w 0x11343bd877116aa 0x132c5358484966f 0x29fc4dd4a6b883e 0x29dc54c873b02b2))) (q (q (w 0x23545358399074e 0x2cdc3c0841f16aa 0x2d742658b45089a 0xba43c2877b0ee2) (w 0x1a8c16242e992ea 0x54418b42c58cea 0x29ae508831492eb 0x29de26280e908a9)) (q (w 0x11543e5c0eb0f95 0x2a661e984c494ff 0x3a459bc3df0989 0x2d1650e84550016) (w 0x3ea5aac2b505c9 0x3660a0814301b2 0x13e2174c2e90eed 0x13641cb4b5d89a6)))) (q (q (q (w 0xa5c1b94b5f89ba 0x2d8e20f84f896c3 0x1852301c6030aa5 0xf4c4c14b658ac2) (w 0x260e26184c5087a 0x17d25b3c41f1599 0x151c2fb4b69891e 0x12a4252839696d7)) (q (w 0x2dbe08d8a3896db 0x2dc6266849109e5 0x2dce25884af072d 0x10f4591cb230e01) (w 0x118c1f8885896eb 0x2dde0b7814290b3 0x1bec5af85430bed 0x13e43bd87710322))) (q (q (w 0x172c2fa4b798996 0x29de53b84c096f7 0x2df605881290309 0x17dc245852b05d5) (w 0x123c55f4b7f822e 0x1b642568b189703 0x107c27d82e9032e 0x2c6624785710f02)) (q (w 0xe741ff860301ad 0xf6c58340d78416 0x1312105c4c10986 0x180e1ed83ff82b2) (w 0xe5c105844f0e76 0x2c2c3bd87710a86 0x1dac2fb82e916de 0x175c2ed87750efa)))))) (q (q (q (q (q (w 0xba43c186350bb2 0x2c1e2e285f28417 0x1e0c1058b191639 0x2de2105c71b0eee) (w 0x1e0c58e82e916ce 0x2c742478b409617 0x1ddc10587831616 0xce430c420b8e36)) (q (w 0x39c15d4b0b8b8a 0x2aea58cc313062e 0x2d0c1054b1d820a 0xf1c2fb420b8f06) (w 0x194433682229683 0x19b615982ec8447 0x17da5a1c2d10b95 0x1140a04b678a8a))) (q (q (w 0x153c0eb85ca96f3 0xd2c1a68ad29707 0xd362de85f48697 0x2af25c2c4530b55) (w 0xa3c2c84b87835a 0x15042824b898aca 0x17bc5a485a30f02 0x14125c5c48f0ee2)) (q (w 0x2b4a5c6c5a30ae2 0x164435982951712 0x13cc5c7c4190842 0x2d243c08b8d0b7a) (w 0x2db453a848f1716 0x11343b8877b05d2 0x136c4fb4b8b8416 0x2b342478b489723)))) (q (q (q (w 0x2e2c3ba85dd0efa 0x3f45604b498eee 0x1414292848d1717 0x65c3b885ef0b46) (w 0x2e3a5c9c4ad0db2 0x107c3c08b8d0b7a 0x1c6c0cb8b931702 0x130c53a86d9028a)) (q (w 0x1dc42268b6d095a 0x2ca45134b818ef6 0x13fe2f785a309fe 0x289c1cd86830389) (w 0x44c56741c58806 0x54c341c73b0737 0x12d40e283d3098a 0xf2c27f845b08a6))) (q (q (w 0x13342c9876f0ef2 0x1df42f0876b09a2 0x1bec5c087750bba 0x82c5a484cb09a6) (w 0x1dfc3bb841f05d2 0x2ca62f982e889ff 0x54c0a786830969 0x1dc450e84c3071a)) (q (w 0x1dac1fe8b290b76 0x1dd42ee877d0bc2 0x132c26986fb1702 0x1ddc174820b1692) (w 0x12c408f468389fe 0x54c26283db072e 0xb9c17281ff0e76 0x116c22985f30b42))))) (q (q (q (q (w 0x1dac3bd87710d06 0x1dd42ee877d0bc2 0x132c26986fb1702 0x1ddc174820b1692) (w 0x17743be8acd09fe 0x82c3c38b810eea 0x2d24265877705d2 0x113453a8b6c89ff)) (q (w 0xd2c20f88c08d07 0x123c2a085450f02 0x17743be834b8be6 0x27dc30c86830eea) (w 0x2d2426584ff0b72 0x1ddc174877b0ee2 0x156c53444ff8416 0x150429287810b46))) (q (q (w 0xff43b883c114ce 0x121426587870efe 0x29a61f883969183 0x2ac422688c10bed) (w 0x2cb430248c18c52 0x2b362a087810ab6 0x7141e984cb0981 0x1dbc3bc8acd09a2)) (q (w 0x107c5b8820b0b26 0x1df417485410f02 0x2b760a98adc838b 0x5e407c812d05cd) (w 0x181c18e8add02f6 0x2042fa85ad0b42 0x2b4c26584d30df6 0x114c2a2834d159a)))) (q (q (q (w 0x1dec2a18449072e 0x15043c0855b0ee2 0x4b62658b248103 0x82c17480810389) (w 0xad418a40818efa 0x1dac04085f6838b 0x23043ba85dd0bc2 0x1dfc3c382e90416)) (q (w 0x82c27f88e70c52 0x1dfa040c77705d2 0x2bfc2d144ff944a 0x23063be8505073a) (w 0x204566c4ff0f0d 0x2db43418b9095bb 0x123c4ef87768d07 0x132c1a5861893bf))) (q (q (w 0x2b742dc877713be 0x1dd446082e90416 0x123c56e85b90d06 0xba4105877b0ee2) (w 0x1f406040818102 0x23062b186168697 0x23541cb856113ed 0x239c56e49df8892)) (q (w 0x206174820b0102 0x29ba105c33106d9 0x29743be42e9856a 0x2b76001811c94bb) (w 0x1c6a57fc2170a9d 0xf5c53b4b29832e 0x2dc622f83969693 0x2e06050809d0e75))))))) (q (q (q (q (q (q (w 0x2e362a485410405 0x2bf25c7c5c3072d 0x2e4604087730bae 0x28ea50fc497143d) (w 0x2c841cb4b938102 0x2d261c98b489643 0x2c9e46a8b27072d 0x2e5621581a509f1)) (q (w 0x2c163c18b911609 0x4fa5c8c2d10629 0x2e5e1d98031004e 0x18725cccb5f0989) (w 0x3cc0764b9b8d62 0x3ce2d788e281db 0x2b4a471c40b0981 0xa2c59f4b9d8686))) (q (q (w 0x2e7259fc37306de 0x6dc59f4b9d868e 0x2e7e19a8312967f 0x16d25d0c1b506dd) (w 0x80a2dac6750d46 0xbac0a083ab008a 0x12b40c481170916 0x21e4351cb290db2)) (q (w 0x2043b985770efa 0x297243cc77f0bfa 0x1acc43c87750aee 0x17f427b84f30856) (w 0x2043b987870efe 0x21e63c287810eee 0x13dc59488d90db1 0x2c143c288790b72)))) (q (q (q (w 0xfac4df4a5d8eee 0x12e456489f69747 0x105a564c5b907ae 0x3ac5c08ac910fe) (w 0x17742d185a5087a 0x1acc5c9877d0a0a 0x1dd427984190856 0x1e1443c85b914ba)) (q (w 0x1ddc04087730ee2 0x284a43cc781160a 0x1b641ee871b1652 0x2043b9811715ca) (w 0x2b643b5487f81fa 0x1443bf85fd10fe 0x21e45828777089a 0x21fe04087730f0e))) (q (q (w 0x178c43f889109fd 0x13fa43fc8790f0e 0x1e1c43f877d0ba2 0xcd41b7487990f2) (w 0x13dc524871a90ff 0x16d243cc77710f2 0x1222163c2c708b2 0x168a448c4510232)) (q (w 0x27d424445bb8b76 0x1a8c36c876d022e 0x27d60c48b29152e 0x109430582c70c09) (w 0x156c4fa84f90772 0x17743b587750efe 0x1dbc3bc86290bbe 0x1e1424787810b26))))) (q (q (q (q (w 0x1e1c5c984ff0efa 0x2c143bb80810ee6 0x2c143c288e710f2 0x2ce2163c879091e) (w 0x17543be876b0752 0x128c36c8acd0ba2 0x1dcc24785e3127a 0xb1c3bb88790102)) (q (w 0x21444cb8ab08ef3 0x24f43bc877b0ee2 0x21e424782c70bc6 0x2c143bb80810ee6) (w 0xb1c0408b00858f 0x1de615c831a858f 0x18642d4830b0985 0x16722d4c5bf0892))) (q (q (w 0x17ec58d4879853e 0x2043b98afd132f 0x271a4fac7870f06 0x53c38d873b1716) (w 0x113448b84c3028a 0x1dcc26986fb0996 0xb1c3c389f50102 0x177427f414f8eee)) (q (w 0x53c3ba8b930efa 0x1584598414f8f0e 0x15142f944ff8726 0x16b42dc8a5493eb) (w 0x29261c9856c9427 0x51402880fd16b5 0xe84543848c94ab 0x295428285b7096e)))) (q (q (q (w 0x130c1eb8145094e 0x2ac422686830982 0x132c3bb877b0ee2 0x1dcc0a78b05058e) (w 0x25343594a558102 0x123c473893c94bb 0x15b418588c2927b 0x185430c85a50486)) (q (w 0x15cc50980810ee6 0x29545c9893d0a0a 0x1dcc3b8814f160a 0xb1c26587770102) (w 0x1dac3518784829f 0x17742ef85d10eea 0x17f42bb86350efa 0x1e1c53d86b30efe))) (q (q (w 0x1ddc0a780810ee6 0x67459f876c8103 0x20459486d90e36 0x1ddc53e8777029e) (w 0xe842424081829e 0xa7c172414f889a 0x1a8e2e285f4858f 0xe5c5ce83f70c2d)) (q (w 0x1dc41e585490bde 0x2e3a49ec4630ef6 0x2e7430d86190ac2 0x1dec3b885470a92) (w 0x185c23483969427 0x15245098b9d07e2 0x1dec3b883c70b1a 0x2956307836c8b1b)))))) (q (q (q (q (q (w 0x15242c58b9d06d9 0xa4c5838ad294f7 0x29542f94a7d851a 0x21642f84a5594fa) (w 0x29542c84a878c2a 0x284e5098a5594fa 0x1db4509893d14a9 0x1e0432087850c92)) (q (w 0x24f631d87870c8a 0x15841cb845b1439 0x1dfc21e8af09427 0x1e0c2d684c10efa) (w 0x27dc30a83e90ae2 0xf1442c8a13164e 0x1e143c08787127a 0x1dc432086450c76))) (q (q (w 0x20431186210ef6 0x284e0758454927b 0x1e0249ec93d0eed 0x2043bb86450ae6) (w 0x29ec52a493d927a 0x1db43c287810f0e 0x192432086450c76 0x1dda52ac0810eee)) (q (w 0x29ee04087870c76 0x19243b6858d0bed 0x1e0452a8a7b127a 0x16363bb80810c8a) (w 0x2042c68aa70f09 0x163612086168103 0x1bea3b6c42b16b9 0x29c43c1493d949a)))) (q (q (q (w 0x29c623285ca94ab 0x134c3044a7b8be6 0x18b4313860694fb 0x6240da8a5c8c0f) (w 0x6240408627127a 0x123c3bb836f127b 0x134c19986fa94bb 0x1bec269860a952f)) (q (w 0x189c3bf855b0666 0x297418e80810c5a 0x83c14c4a5d8eee 0x1e1c52e8780954f) (w 0x3e4255845494bb 0x10ac27c4ab1872e 0x644566c6b31593 0xccc56986fb0522))) (q (q (w 0x8f4313871b065e 0x2041b78a9706e6 0x189c27b4a978f02 0x2a5c0c4808115b3) (w 0x80a57ec7870eee 0xb9c172811b0aee 0x2b4c24b82a90eea 0x1acc0db828b0db2)) (q (w 0x13e420f842b0ee6 0xd643b585f7042e 0x62404086270e36 0x1b640db8acc8d67) (w 0x1acc566c7850946 0x624040862706da 0x189c59686088d67 0x1acc18e80810c5a))))) (q (q (q (q (w 0x2043138afd159a 0x297454b81890f02 0x24f2359c7870eee 0x85c2fb87850946) (w 0x55418b82350532 0x6cc19986d906da 0x1acc26986fb036a 0x1ddc3c38781152e)) (q (w 0x6ac27c46b394ba 0x3940e346d98856 0xeac245493d805e 0x2a5e52284c494bb) (w 0x93a566c229062d 0x134c55e4afd843a 0x2c1618287a09603 0x72255acab50915))) (q (q (w 0x17f44b34b1b80da 0x2ca6136836292cf 0x2cb617f832106c1 0x2ce61328269039d) (w 0x2cfe18b82c90635 0x1e5c008800d11a1 0x2e060aa831696b7 0x168a5adc00716b5)) (q (w 0x18625c5c46508b6 0x1e5c5ad4b8f8592 0x2e4e0ce871c96b7 0xc525cec34106dd) (w 0x5340bb4ba58572 0xd045ad4ba7867e 0xf3c0104ba9868a 0x2342010c0cb0432)))) (q (q (q (w 0x2e125d5c0a1013a 0x2e163c688d11132 0x2eb615885bd0b49 0x2b0e20f84e91585) (w 0x2ebe18b80e70625 0x140a5d8c0670e9d 0x27ca5d9c73712c2 0x164c2808bb31336)) (q (w 0x257c25e83d30c56 0xf5c253898516da 0x1c8c495891f12fe 0x16b4281499b89d6) (w 0x14144cd87350b46 0x2db439b84bf0a2e 0x25fc1eb84a7130a 0x13ac391892b123e))) (q (q (w 0x266e2bb872e8a07 0x140e275897f0a06 0x26da4e5c9cb1311 0xaec1b983131346) (w 0x6e402981d7042a 0x93439b821d095a 0xbac4c481eb13ba 0x251c0aa86f7034a)) (q (w 0x1439486330c4a 0x113449383ab0916 0x15dc490891f138e 0x264c357826f0822) (w 0x25fc2b987330af6 0xcd41b189b680a7 0x17cc18985cb063a 0x27740eb87370576))))))))) (q (q (q (q (q (q (q (q (w 0x18cc31289890402 0x15ec4c985730e66 0x25fc2bb8921124e 0x18ac3178878842b) (w 0x1bdc0d2821505ce 0x2a2c126821d02aa 0x1ca4319805303c6 0x1cd4221843d000a)) (q (w 0x24844e3844d124e 0x9bc495891f0aee 0x1ccc2bd89930d5e 0x10b4262897f0ae6) (w 0x122c391892b10b2 0xe344bf891f0756 0x8560d286f680a7 0x272a208c2ed1311))) (q (q (w 0x18cc128859d03d6 0x9bc43cc62b0c5e 0x270c04380a10d5e 0xeac0298947882e) (w 0x15cc3998735087a 0x1134493857b1326 0x15dc490891f138e 0x219c4a3405392fe)) (q (w 0x249c0298b6d094e 0x15ec39989211326 0x1c8c49585730aee 0x110c21e83ab0916) (w 0x25fc4e3844d0e6a 0x27044714053923e 0x118c4eb48e3891a 0x1c8c1cb84430982)))) (q (q (q (w 0x251e495891f12fe 0x140c3a7811b1311 0x121442c84c301c2 0x238c4a383dd0816) (w 0xe5c221872912fe 0x10c448f87231256 0x2c42205c97f085a 0x238e39b85390c5e)) (q (w 0xeac4e38029082d 0x26de0ac874e928f 0x251c4e0c4c902ae 0x272e48f897f0816) (w 0x230c10e89450e71 0x249c03c815900e6 0x105c1d0839712be 0x1c8c495862b013a))) (q (q (w 0x102c4bf85771242 0x272c22684430e66 0x28420b4945923e 0x113c4e549d78756) (w 0x15cc4a249cb923e 0x247c4eb89cb0e9e 0x25fa205c40b12fe 0x235426149458ae6)) (q (w 0x2ece0f182509397 0x25fc2bb889f1241 0x25143998bb585f6 0x12145b68737091e) (w 0x25fc20583d7123e 0x1d3a5dbc7231256 0x2ee648f81190236 0x26145dc8bb71311))))) (q (q (q (q (w 0xf74242848d0956 0x247c4bf83a10816 0x18ac3178982976f 0x2eee5dc89889307) (w 0x15dc49089271305 0x12fc22684b90e6a 0x257c4bf891f176e 0x140c5dd4bb78816)) (q (w 0xf7448f8485091a 0x249c52d450392fe 0x18bc28b85050b6e 0xea43974a5b923e) (w 0x1224252873714b6 0xe641d5874f01c2 0x235422184c30a06 0x247c4958bb7072e))) (q (q (w 0xf741eb87290e46 0x2514399897f0816 0x2db44718734894b 0x38407384890b56) (w 0x289a471c44f0e46 0x238c5048a27924e 0x2484282874f072e 0xe641d483ab0742)) (q (w 0xf4c391891f1256 0x1ce44bf83dd07ae 0x257c4a28733094a 0x16ac39a48e38816) (w 0x2db4071873715f6 0x113c242848d091e 0x28245484bb78e46 0x128c57d8735089a)))) (q (q (q (w 0x289a5ddc7390e6e 0x26145dd8b6d10a2 0x14145db874f1116 0x1c8c48f892b0a2e) (w 0xf741eb83d30e52 0x1ccc205895f12fe 0x238c2528739128a 0x14162bb897e894b)) (q (w 0x248425284bf0a05 0x1ca420588e30a0a 0x227c2b987328817 0x25fc5dc898905f6) (w 0x2db439b848d091e 0x247c24284a7130a 0x2bba252c7231256 0xf7426084c908c6))) (q (q (w 0x247c242897f094a 0x105c4a38ae2894b 0x15ec26084c910b2 0x24ac25283d7090a) (w 0x102c391897f123e 0x13f624784fc894b 0x25fc25283ab1381 0x25fc2528413123e)) (q (w 0x17dc5c185f4894b 0x18bc4b08598913f 0x2db45a048e38c56 0x14c4db4a27872e) (w 0xfc4262889f08fe 0x24ac513838d07ae 0x110c227872312fe 0x21e2513c91f089a)))))) (q (q (q (q (q (w 0x264c23f826f1766 0x105c2bd8087113e 0x25fc319838d07ae 0x110c226843d0a2e) (w 0x87c32c4ae3923e 0x1a3c2bd899303ce 0x166400f85b3073e 0x18bc28d851d0aaa)) (q (w 0x25fc1fe88e90c56 0x7e2ad872b0e2e 0xed400f85370bed 0x289c571839716da) (w 0x110c28b87231256 0x1ce420586af11c6 0x249c4a2873312be 0x10f448f844d0e6a))) (q (q (w 0x11f444f401f894a 0x2514471801f0742 0x11342218735124e 0x25fc48f84a5087a) (w 0xb3415d401f8a2e 0xb043338690894b 0x79c2ae855f07aa 0x15542ab85990b3a)) (q (w 0x18ac3178633049a 0x8744e7859c87ab 0x18ac31783d50abb 0x9bc39a872b0e2e) (w 0x113421e83fd0976 0x17c21eac05507fe 0x14dc28e43ff95f2 0x7ac4e4873707fe)))) (q (q (q (w 0x3f423f89851312 0x1d3c02981150236 0x15ec399899307aa 0x25fc315862f0ae6) (w 0x10f44af840b0d5e 0x11344938735089e 0x12e44c14053923e 0x1cd44938053097e)) (q (w 0x7c4af891f089a 0xe5c52d873680a7 0x140c1cc83a11642 0x24ac26084c307ae) (w 0x7c394897f123e 0xf5639980530e46 0x1bdc24281a509f9 0x132c46a84df0742))) (q (q (w 0x2514399842b07aa 0x25fc48f892b0c4a 0x102c35787290e46 0x25fc4cd8053003e) (w 0x121449e848a803f 0xf5623184c280a7 0x12344e384131381 0x297a205c97f123e)) (q (w 0x5643a7894710b2 0x247c49584bd01c2 0x7c27587c912fe 0x2ed44c244fd8816) (w 0x2db42538503902e 0x2ee42428989091e 0x273426483dd0826 0x204c3e4891f1256))))) (q (q (q (q (w 0x7c275897f0ae6 0x2743a744138816 0x13f627e84128b67 0x4542478b6d0a05) (w 0x1d3c1eb898914be 0x13f448b84c11772 0x204c205841301c2 0x25fc48f892b0ae6)) (q (w 0x102e00f84eb0f92 0x15642ad89f31031 0x21c42988788827 0xfcc20b89c313ae) (w 0x1864121856d09fb 0x16b42d788191662 0x110c21e8817152a 0x123c00f84eb102a))) (q (q (w 0x12fc2bf847f08fa 0x1134493857b1326 0x15dc490891f0816 0x13f430a450392fe) (w 0x11fc23e8815087a 0x249c2bd8993097e 0x15dc490840b089a 0x1f244958b6d12fe)) (q (w 0x247c281801f09d6 0x10f4315862f15f2 0x102c2268927102a 0x13ac4bf85771242) (w 0x104227ec91f003e 0x15dc49081e303d6 0x14744bf857b1326 0x18ac317859d053e)))) (q (q (q (w 0x7c2758815087a 0x247c205844d124e 0x10464bf85771242 0x1a2c32c821f0aa9) (w 0x16742cc82c10b62 0x156c208853d0a76 0x2db41f084fd1032 0x24ac315862f0a06)) (q (w 0x1d3440587c90f8e 0x7c2758815087a 0x257c2bd899308fe 0x247c205844d124e) (w 0x26dc4bf85771242 0xb06205891f089e 0xf5c5b684130aa5 0x248449384c507a6))) (q (q (w 0x18ac160895f0a0a 0x13ac3e4897f1256 0x102c48f844d003e 0x10462b988128583) (w 0x7c275897f0582 0x27741ff88168583 0xf1c0ac8bb91312 0x205421e862b0c5e)) (q (w 0x7c275840b089a 0x25fc1d0848b1326 0xa45d843ff923e 0x122c1ff8413882e) (w 0x102c227897f0742 0x120c20943ff923e 0x247c205844f12fe 0x122c1d589b68827))))))) (q (q (q (q (q (q (w 0x25fc262844f0826 0x104e48f840b0582 0x554383818d02fd 0x122c36080fd0116) (w 0xe5c209840f085a 0x264c0a2892707fe 0x15ec26288131242 0x24ac31985730aee)) (q (w 0x7c27587c912fe 0x247c2058443089a 0x25fc206817f8582 0x264c493829c87ff) (w 0x15dc2bd85371242 0x8c4c483ff07a2 0x1d3c1d0848b1772 0x5fc1eb83dd072e))) (q (q (w 0x25fc495862f0582 0x1134221844f0f92 0x7c275891f0816 0x21845b685f682ff) (w 0x102c25d88c30a6e 0x25fc0bf87c91256 0x7c2758813123e 0x249c317851c8583)) (q (w 0x248448f840b089a 0x193c151859c87ff 0x18bc10f82210cb2 0x1d3440587c70c56) (w 0x249c4af8815087a 0x13ac48f840b089a 0x24840f681e7003e 0x25fc05085b283cf)))) (q (q (q (w 0xa8e48f840b089e 0x1a3434781e7131a 0xffc0f6851b073e 0x21c40989930582) (w 0xe8420b85730af6 0x24ac31788d5076a 0x1f2449383fd11d2 0x2484226801f09d6)) (q (w 0x5fc25c897f0aee 0x26320f3c91f0816 0x10f4315862f0aba 0x249c0bf84bb102a) (w 0x102c226801f09d6 0xa8c0438921123e 0x25fc208897f0aee 0x205a151c01f09d6))) (q (q (w 0x15cc44f88131612 0xa8c20b83a108fa 0x2054221862b0c4a 0x15dc226895f0996) (w 0x102c0bf84b912fe 0x13ac0f38819123e 0x79e4bf857b003e 0x2484493855d049d)) (q (w 0x264c429808b0aee 0x10f4315862f0c66 0x204c25d844d102a 0xe5c21886c1085e) (w 0x102c221817f07e2 0x79c3e4892b123e 0x15ec00f84eb12fe 0xfa421c401f92fe))))) (q (q (q (q (w 0x79e1ea839682ff 0xa8e26283f900e5 0x8f4160c2c9069d 0xed6170831a873f) (w 0x29a21eac0e30395 0xffe26484c508ba 0x123424483bf0761 0x103e22685aa8817)) (q (w 0x11342d182cd0b55 0x104e117895a8823 0x79a217c22916ad 0x7f417541e7939a) (w 0x271c22d848a89d7 0x234c1b244fd8756 0x14161d283968a07 0x20b229dc9690be9))) (q (q (w 0x9b455b453d926e 0xaec16686168ab3 0x16c60f5851e8abb 0x14722d9c28d0415) (w 0xf0424546258a02 0x18445a1462b8796 0x12241d281e68c5f 0xc520f3c8f9091a)) (q (w 0x15dc353468d969a 0x115422e84c48d1f 0x78c1264691953e 0x218626584c48e9f) (w 0x169243cc45d08a9 0x7ac40748e38d4e 0xe5c22489ca91d3 0x135c57a89ca923f)))) (q (q (q (w 0x25aa490c9a7071e 0x159c30d4927820e 0x25161e083b29257 0x166a4a3c3bf0765) (w 0x16e4518495b8a02 0x23c04c86ae92bf 0x1c9404586bc92d3 0x23ec3c4496b92d2)) (q (w 0x19145a5486d90da 0xd6c1ab871c91f7 0x260e04c818492ff 0x11da474c8e90f25) (w 0x1ada4c2c10d0bc2 0x26263d6871f0336 0x1c0a4c6c5e1143d 0x168a4c9c7f7149a))) (q (q (w 0x9b43d449b7889a 0x1ea404c871e9383 0x273e1ad8a549393 0x275e36582850f71) (w 0x20a400680070d0d 0x287e2658ade93bb 0x289e13f8279000d 0x295613f827913b9)) (q (w 0x296e13f82790ec1 0x42534c3590f25 0x1c3404ae38e5a 0x2b8e571872d001a) (w 0x2872577cb5b06b2 0x25fc5294af58af6 0x22241aa866e92ff 0x185c23485c88cdf)))))) (q (q (q (q (q (w 0x55c18d48898c36 0x2be6550872694a7 0x1c598c0110e81 0x2d063d882250452) (w 0x1ec4003800d1661 0x2d3608982ec9663 0x3ac2644b8383f6 0x1ecc1ce87aa9763)) (q (w 0x2ede19e8b18976b 0x15b24d2c9a50b91 0x185c11583f70aea 0x8aa5dcc8a50c32) (w 0x186c11d856d0aea 0x2eee5dc839308d2 0x1fc22e3c9a50b8d 0x25324d2c4210856))) (q (q (w 0x1aa42d24bbd8c66 0x2f062518886977f 0x102a5e1c5790815 0x27341ef4bc588a2) (w 0x2f260758bc78992 0x28fa5e5c1fb05d9 0x1a418b4a3f89a6 0x2f3e2b886a6979b)) (q (w 0x2f463c883570ee9 0x1e3a5e9c5b90c2d 0x18cc56c4bd5873a 0x2f5e280879895b3) (w 0x15b25ecc32f06dd 0x2f6e30c861707ee 0xdca5eec3390625 0x19ba39fc36f0e7e)))) (q (q (q (w 0x2f645714bdf86e6 0x2f7c13f827917c3 0x1cfa5efc66f12fe 0x9243378bdf06b2) (w 0x3945e3473f92fe 0x2b6624b8ad897bf 0x1cca534ca690e51 0x181a5f1c79d06b2)) (q (w 0x189c51f46078ab6 0x297c08e4a3f8c66 0xd3c18b4be58912 0x844060807700c2) (w 0x7540eb809b04c2 0x27c1304be78502 0x2fae14081f317d3 0xa04340837317cd))) (q (q (w 0x9f45714be797d6 0x235430d4bed8506 0x17d41e58a8a97df 0xe3c5464bf18be6) (w 0x2a365f885cb08ca 0x661dd80190071 0x1cc201cc3930871 0xa5457143bb944a)) (q (w 0x11c09d4a25851e 0x2fd619f8b8097e7 0x6e25fbc33506d9 0xce430b4bf989be) (w 0x192431a4bfb8b8a 0x17cc2a388d497fb 0x2c2c2e2872d0e46 0x30062a485f697ff))))) (q (q (q (q (w 0x6bc210864909f5 0xa4c39286af0e3e 0x18342c88573144a 0x300424788590be6) (w 0x7c2a4872d0e46 0x15242f94a258e52 0x1bdc0d389f09807 0x7c30d831d067e)) (q (w 0x15cc5a249f18c92 0x248c2cd4c058e46 0x15845b68c04980f 0x27c4512872d0e46) (w 0x300c2dc85c3091e 0x24724f8c549144a 0xd744f88a258aea 0x300e1498bf693e3))) (q (q (w 0x17dc39489f10e3e 0x27c65ff8ae30a92 0x2ffe154890112fd 0x130a602c435072d) (w 0x175c28d4c0982aa 0x12542fb87368a37 0x19044274c0b891e 0x1eb2484c9091032)) (q (w 0x153a45dc9ff1176 0x14f24ffc5730aee 0x1b9a606c80d092a 0x205a607c4950932) (w 0x303e60786f3092e 0x30463fc84a30dc9 0x201a609c27f06e5 0x1f92608cc0f1822)))) (q (q (q (w 0xb9260ac6e3092e 0x23dc4594c17859a 0x306612c836c91ef 0x306e24283c114cd) (w 0x307640884970dd9 0x307e37884971029 0x308613c834706d9 0x1ccc1428ac90d5d)) (q (w 0x1bda611c90106da 0x6dc0d986af0eda 0x45c3934c258312 0x85c1078c0b05d6) (w 0xdcc1a2834115c6 0xd045714c2786de 0xa345714c29868a 0xd643984c2b8526))) (q (q (w 0x2a260c58a88985b 0x30be24283c10bed 0xf52618c39d1575 0x30ce18a83170452) (w 0x30d63c883510f55 0xdba61bc4cb0985 0x6bc3944c398666 0x1e3a44bc8970d5e)) (q (w 0x20a61dc79d083e 0xa445ad4c3d80ca 0x3d40a14c3f8516 0x310e04c878e9883) (w 0x141a622cb731881 0xe0c35445078706 0x163e120858e8d53 0x18ba49ec3811279)))))))) (q (q (q (q (q (q (q (w 0x144c2b7462f88d2 0x2a2e2888a8a8adf 0x2e7244bc8971311 0x6dc52049898366) (w 0x2e8e1bf8ba2988f 0x2a9200cc2090031 0x10cc5c442098b7e 0x1d860088760954b)) (q (w 0x259a079c63701e5 0x13bc4c249678c72 0x2e2608d8bca930b 0x2cb2359c01f0d65) (w 0x13bc5704b2d8c6e 0x23ee27488fa95c3 0x30ba5b1c64516c5 0x18b45074bcb8952))) (q (q (w 0x222e004888a941f 0x2a4250ec8c71439 0x139c3aa4a91925e 0x2c262ff8b088eab) (w 0x2c722dac50d0b69 0xe044ef4b1d892e 0xffe4d383fe93bf 0x24822acc3510ab1)) (q (w 0x24dc5f84921872a 0x2c060d38b0097e3 0x2862617c1df1889 0x18e43024c458c6e) (w 0x2a6e2788a9a9893 0x2b1a579c4ef15e5 0x135c2d44ac78c82 0x312e1a9824e8b53)))) (q (q (q (w 0x2c5a55bc351156d 0x13b423a44ef89de 0x313632084fa962f 0x22125a2c8c71689) (w 0x19146124c4f86a6 0x14ee31c853a984b 0x48609080050245 0x2632091c1e10ec1)) (q (w 0xd64570476189ce 0x2f0e2bd8bc2931b 0x2c225b1c4e916c5 0x2c2174b098c7e) (w 0x15663238558885f 0x3112164c2c917fd 0x174c5794bff8bf6 0x2d7631d8b5c95e7))) (q (q (w 0x2aba563c1ad158d 0x175c5814aaf8bfa 0x313e3238c4e988b 0x15b2628c5d91605) (w 0xcbc2e64c538476 0x64438a4c55866a 0x17342d24c579032 0xa45994c59945e)) (q (w 0x2c5e1ce8b169667 0x316e3fb839d1075 0x29f262ec02905d5 0x2fc253ec62d0c4e) (w 0x11fc08f4c5f83fa 0x340f081c698c3 0x319662f82ea98c7 0x101a633c41f157d))))) (q (q (q (q (w 0x18c46184c69883e 0x31ae47d87289863 0x276a636c41f0e51 0x247e007891f11aa) (w 0x3ca4edc52f0b49 0x17dc3dd4c6f8996 0x1b0421187e698e3 0x17cc16682e698e7)) (q (w 0x31de0c4836e98eb 0x31e641b85391095 0x1c00680110d41 0xfe40424c7b905a) (w 0x20142d7880898fb 0x320622f848898ff 0x1ca439a896114f9 0x32160b181b89907))) (q (q (w 0x20a643c8d50c31 0x19c18b43fb87f6 0x17cc2328b429913 0x2fdc2a4836d0bee) (w 0xad40918c8b8526 0x25fc2d989370592 0x1f2c6304c8d8aea 0x4cc2e58bcf142e)) (q (w 0xdcc2fb85f308ca 0x31861b6832f17ee 0x323e615835b15a5 0x80a648c0e10629) (w 0x2e3463082930ae2 0x323417382e5005e 0x1a02630c57512fe 0x1d9418a4c8d86b6)))) (q (q (q (w 0xcbc0ed89350ecb 0x3236646873a9927 0x15d41648c9312fd 0x325608b82e68593) (w 0x15d41468293191d 0x320c37b4c8f8592 0xd6c5714c838e72 0x32662b1861a992f)) (q (w 0x1a9a64bcc9715a5 0x326e5aa8c5903ee 0xb1c2cd4c9d856a 0x248c163c6310c5a) (w 0x25fc39a872f12c2 0x15d46478bf718c2 0x14041638782993f 0x1e1c3c1877d0b5e))) (q (q (w 0x327c1ad87850efe 0x323c5fb8c6112fe 0x25f2163c5710aea 0x130a4bec62d0c4e) (w 0x2b94242815910b2 0xa7c21e877505ce 0x166c2cc8399073a 0x1dc4318862d0a42)) (q (w 0x16bc280897d0b22 0x1e1c3c1877d0ee6 0x1dc62b987850efe 0x7dc3b8835b1905) (w 0x25fc16381e30426 0xccc18e8bf718c2 0x7642ba8c8f06da 0x1dc653e8728858f)))))) (q (q (q (q (q (w 0xb1a3bec4950e51 0xb24630897f193a 0x325c2ba8c8f17ee 0x323c16485750416) (w 0x158c2e388c0858f 0xba41078b548593 0x20a42d788308b8f 0x16bc4ee477f905a)) (q (w 0x3400886a1117a 0x18924bec77f000e 0x440e646258a72 0x29f62878007001a) (w 0x71a572c2a90245 0x7840068c618022 0x325e13c820a991f 0x211264fc45f0b95))) (q (q (w 0xdb2650c8490b5e 0xcbc49a8ca384aa 0x30b6616879a994b 0x329e318862d12b5) (w 0x32a637b83590df9 0x17d457782cd16a5 0x1cdc247836d04fe 0x1b4c3578bc1129a)) (q (w 0x2f8c0c4897f0c66 0x29a40d981b5058e 0x1e3a5e0c73f0cde 0x2bc0468cab8af6) (w 0x2f041ac86b50856 0x8cc65481b514d2 0x25fc11682310656 0xb1c5f1873f0312)))) (q (q (q (w 0xaea118c31d0cde 0x3ac226832d057a 0x554604867f062a 0x132c26887910cea) (w 0x13e424b84a1093a 0x6243198627110e 0x1e543c5831d0e7e 0xd7435a86db0856)) (q (w 0x6d411882c717c6 0x19bc6548a690366 0x8945e042318e7e 0x8c41ac8155062e) (w 0x8c618e897f1952 0x29a2119c5790f31 0x8c611882bd89a6 0xdb2195c0eb0629))) (q (q (w 0xd64392432d84fe 0x11a444f467f8f1e 0x32b62ad8c2c913f 0x1c9c39789231541) (w 0x89458c4aa18c62 0xc52657c97f15de 0x26da5d8c1571762 0x6245b14cb18d52)) (q (w 0x19bc1638be30e7e 0x19fa118ca690462 0x8c64bf82310af6 0x19bc1638cad17c5) (w 0x123c29d87a08cff 0x1ad436d894d0946 0x6cc5e08a6906b2 0x2f8c0c486330c5a))))) (q (q (q (q (w 0xa1433f8231058e 0x1cfc1b4897f04f2 0x8c44b3453b8cde 0x19bc1638be3185a) (w 0x19fe1998b808463 0x195a5c0c44d14bd 0x2d8a0a4c149028e 0x40432b4bc189a6)) (q (w 0x32b60aa84c4985b 0x19bc199853b06d9 0x32a415e82308a77 0x2b9464942318a76) (w 0xa14148828b15c6 0x189c5ca42bd8e5a 0xa2c5f0453b8c66 0x2b8a5cac3730522))) (q (q (w 0x30945ca4be18522 0xc9c4b34c258c66 0x1abc612871f1953 0x56418d4c258a76) (w 0x1b4c61287309967 0x2e543574c258e52 0x69c38f8189034a 0x32de0fa82e2996b)) (q (w 0x18cc3138cb509ed 0x28961638a24996b 0x220e49d88830d01 0x309465cca250e65) (w 0x15ec5b18724984b 0xcec18b4cbb8e66 0x15d465d4cbd95ca 0x32fe4b387309977)))) (q (q (q (w 0x1c7c1af85750e66 0x8c465d8189184e 0x309437b86d30e52 0x24740d98c2686bf) (w 0x1b4c394823106be 0x25321afcc250dee 0x1ca431986af112e 0x32f418d4c278e66)) (q (w 0x2c3968be71977 0x309a5f3c22902a2 0x2f9a613c91d0aea 0x294448e8c270362) (w 0x1b4c118860106be 0x8c21afcc250dee 0xd7e1af86d31106 0x1bdc1af8a511239))) (q (q (w 0x1b621afc6d3184a 0xb1c39986330c4e 0xa4457246d9923a 0x6d41b588838516) (w 0x1cb419986d90d5e 0x1c9a5f3c231123a 0xbac08d8ad995b2 0xdb41988ae503ea)) (q (w 0x684118872d1106 0x30961af87290dee 0x309429dc53b0d5d 0xd7c3948be70dee) (w 0x2f9e48e82c70e66 0xcc400381f505c9 0x1cb41188313065e 0x24743408be70d02))))))) (q (q (q (q (q (q (w 0x220c36c86ae97cf 0x8c419981510622 0x14ea36cc91d0e5a 0x1ccc39682311106) (w 0x5641884c25858e 0x1b6437b891d184a 0x30961af872917ce 0x30941b48b950a75)) (q (w 0xd7c39486d90dee 0x2f9c48e82c70e66 0x1ccc2ad87308a77 0xc74305891d058e) (w 0xc4a36cc62d0c4e 0x1b641b64be7856a 0xc4229dc53b123a 0x2b62188c333029a))) (q (q (w 0x1bdc0d082e70232 0x8c429d82b30622 0xc4648e835f0e52 0x6240d08c390ded) (w 0xc744b3453b923a 0x2b8c107836d0db3 0x8c41728c9311da 0x1cc448e82c70e66)) (q (w 0x85c5328bbc95b3 0xaf439b8ae50d5e 0x1cd41b68b09046a 0x1cb411882b50612) (w 0x2b6416387330e62 0xd7c188853b123a 0xbc17342bd8e52 0xb9a188c2b516aa)))) (q (q (q (w 0xbc0fa835f95ca 0xf4c54f86808a77 0x2a842a9811b08fe 0x2b941724ad98c5a) (w 0x23b45714b098e5a 0xb1c2948bf0984b 0x25343944c278be6 0x6242478633197b)) (q (w 0xb1c5f6891c9983 0x330e240811e97db 0x220c1b78cc10d5d 0x1ccc2a78579123a) (w 0x85c584823d17da 0x17d41e582a90e5a 0x2474198836d05ca 0x330604f86809613))) (q (q (w 0x33162a783cb0be9 0x2c260ea8b090af2 0x16b430b89610be6 0x1cbc14f85010b36) (w 0x18b42bc83130e62 0x76c5f682410c62 0x9e43378be70e6a 0x1552663c23d044a)) (q (w 0x1cc42ad862d1246 0x1ac425d86189993 0x23e41df89be9997 0x2f9a4dfc489091a) (w 0x156c31686271496 0x292e2ba87330e62 0x333630c84bb0b45 0x1722599c44d1665))))) (q (q (q (q (w 0x333e5ed88891492 0x1ce4668c25717ed 0x334e4bf866f0462 0x18642658c2314d1) (w 0x18cc3138cd31456 0x2bbc19a873f0312 0x1ce45fb827f1842 0x29a64bf866f0462)) (q (w 0x308e004800f0d01 0x2352669cc070e5d 0x33565d78c230e5a 0x1bda65ac4cb1969) (w 0x335e2478cb509be 0x91c48e81fb198d 0x58c0b3868106de 0x4fa0b3ca6902a2))) (q (q (w 0x1c9c24b86d30226 0x32d40ac8681090a 0x183457281670dee 0x17d42a583c1079e) (w 0x2ebc3968cd70bee 0xc4c15481650976 0x1ca466a8a69062e 0x18c43168c0682cb)) (q (w 0x32d65f381678e6a 0x16b4189829f14d2 0x331e39781650c32 0x17da62ec02b18b9) (w 0x1aba66ac3c7078a 0x1ccc0c48883177a 0x2474163836f06da 0x17dc24787290af2)))) (q (q (q (w 0x29a439683970a86 0xc424083ae977b 0x2d9c0fb82eb0a6a 0x159c57285070a8a) (w 0x331c2bb8bbd071a 0x59430c861b0b86 0x2f9c1898baf1846 0x1a6a0b2ca690e5a)) (q (w 0x13121d7c1650af2 0x984014868100d6 0x17dc2fa82170c22 0xb9417580e30616) (w 0xcf4571869b03e2 0x2ef653481650672 0x26c35781a31979 0x85c13080290d02))) (q (q (w 0x1bdc19a871f0c66 0x38c4f88733067e 0x1a6c0f882e505d6 0x59419c833d15c6) (w 0x2ef65de848f14d2 0xb9414f8b5502cd 0xcf4571869b03e2 0x16b41d7872f0672)) (q (w 0x5945348bbd0be6 0x1bdc199897482cb 0x247439482bd09a6 0x1a040b2873902cf) (w 0xad415485ca875f 0x1ce45258a70977b 0x28ac53481650b5a 0xb921d7c3af0be6)))))) (q (q (q (q (q (w 0x29c45de81db0a76 0xebc18885f308ca 0xebe0b28a690e5a 0x7fc5f882c71239) (w 0x134c15e4cbd83f6 0xdb419986f70e52 0xb1c5848ae3042e 0x32f417282a9123a)) (q (w 0x2bfa15eca690bde 0xaf42bc826117da 0x317465e82e50552 0x17bc0b2873914d2) (w 0x2b6215ec3af0796 0x1cbc39889230ab6 0x1ccc5348b550a6e 0x2b642a28ae295b3))) (q (q (w 0x15ec39285751612 0xebc2f781650e72 0x29a417282a905d6 0x1a040b2873902ce) (w 0x309c48e4167857a 0xaf61d781670bde 0x317a56cca4d0ded 0xebc15e85ef0aea)) (q (w 0x172a0b3c16714d2 0x16b4515838f1496 0x15e42fb85f50a9e 0x15d40b2873914d2) (w 0x16b460342bd82ce 0xa7c2bc85f50e5e 0x7c45aa82e50e6a 0x29a4318862d057a)))) (q (q (q (w 0x117c26142bd82ce 0xdb42e5830b0c5e 0x85c5aa83af85ca 0x17d40b281d70426) (w 0x29a415e891d0bee 0x5643404a4b82ce 0x117c4ff8a1c95ff 0x2ef41c7839308d2)) (q (w 0x292c49a8ae311da 0xaf448e85f50bee 0x5960b28a6902ce 0xcbc54681f715c5) (w 0x29a439682c70662 0xaf6070831a82cf 0x594525c2b305ce 0x292c534416594d2))) (q (q (w 0x2c2615983129497 0x2bfa5f6c0f30e71 0x29a417282e7005e 0x1aba603c31b1496) (w 0x98c13a82610136 0x26c56d86ae984f 0x88a56dc633010e 0x155c2a982ff0abe)) (q (w 0xa0435781a306ce 0x1cac38b8adb04c2 0x59439b862d0c4e 0x1c9402a82050492) (w 0x29a40f88c270af6 0x21426d84c48447 0x21613080730502 0x2a8418281170da5))))) (q (q (q (q (w 0x26c35781a306ce 0x248c11183d3010a 0x15ec3928c270e62 0x2d3c38f86f70c4e) (w 0x1cbc29c8a6903e2 0x216a042c1650e6e 0x15ec39387251246 0x1cbc04286810236)) (q (w 0xbac52581650e6e 0x1ccc2bc8a6903e2 0xcfc19e8ae50aea 0x29a415a831d0e5a) (w 0x1a02042cc070616 0x329c398422398ba 0x258414f85790e5e 0x301c15a8735010a))) (q (q (w 0x320a042c16514d2 0x247434d833302ca 0x29a460382b5010a 0x181c3994085863a) (w 0xd9e2d7831d058e 0x22222a9c5af0c0d 0x32d22afcccf0482 0x301c14f8a69010a)) (q (w 0xe6463684068c0f 0x1aba42dc72512d6 0x19c1114aa184de 0x14dc551422394d2) (w 0x44c39385350da6 0x7fc175811b0062 0x59439b86310c4e 0x2bfc53486070e5e)))) (w 0x2f9c2838a4b062e 0x303ca69010a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(15,95),(16,70427603630808318149271692),(28,959381633421082768),(40,1040449725517127830),(41,7969961822627082592394),(64,95663820357678),(66,103915257847838),(107,148112384208340102012529485600803426861523084094229770030329487432),(108,65289816489413132611166344),(118,64383048328715367900954771),(121,563016481593065532),(144,117659959230615),(145,1026919683100868776),(150,13556752411),(164,123615100178952994481725446),(167,1094493471136932041),(178,136900606681118),(179,623997044361196099533846077470),(191,941365585442832528),(226,133603280740506),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(231,14905419600110310195234),(232,873791246241448070),(233,873793445264703622),(240,107214464712872),(243,8523422700980447428758),(247,10847144912192706764806),(256,1035927981531660455),(257,1035923583082487942),(260,139104530301141),(261,12953452717),(266,702614870398582801),(273,698138216188338206),(277,95669055742090),(280,12214837311),(281,100067303014454),(333,1080969475564880016),(334,4353900032388126662703),(337,7564074890814469292171),(339,1378164161628233746),(349,1089971177462849682),(350,97867944616083),(352,9298023808193931870364),(354,1427416492866919709398011996156749585058431042),(355,16174817343),(356,76473708765689468830515373),(359,121508719665298),(372,1094501165570572456),(392,16308953223),(405,116011094458515),(406,106115489980585),(421,53199119357155448965939336),(422,136905506881717),(431,1026921331898515606),(435,477901981521364594550966312990),(444,1040449725516685447),(451,14794739153262386675778),(461,127005875183751),(463,9298023808193931911324),(471,623995835435376481607009829030),(472,1035941177416278150),(473,1035945575462789254),(474,824252201505603735),(477,4722929497700561305630),(490,873796744135131270),(495,113263389532298),(509,1067447680156934282),(511,1026935627563204762),(517,8486470663288824971398),(519,133605831139506),(520,133605831139509),(521,16616688737389691836617105506075492358),(535,1089971177127100555),(543,436879402505281550),(544,1522279351851835410),(554,1089988771796639890),(565,64684615430580104554086422),(594,1103514961828012178),(595,8412692696941886718105),(618,307039356319737415769300418588),(624,9335079443521531822237),(629,127005875363990),(631,3210012709596625575950),(634,29319919527920164413898769),(638,968391031765778567),(639,9335169527061703000269),(641,41210408780411559450621062945066844192),(642,69823878766432928203858114),(643,1982691),(644,125903880405126),(653,517971138665267270),(669,1026921331898507399),(670,1876088),(671,13282196226605859799080),(678,1117024664621465768),(679,1080992019110232232),(681,37783396492999086156800060),(684,4169256924873861890073),(686,76473487377709849090875538),(687,76473708765688919074701489),(692,138554573168844),(693,138554573168812),(694,131957301805228),(695,138554371711148),(710,1139544858761240749),(711,15906513073),(715,4538425991329451671570),(724,139104530219221),(728,4353900032386247614511),(729,16174817453),(730,297140974714950986839901093940),(731,1139544311555875029),(733,1121529913046376658),(739,1094501165570597038),(740,1117027414004367540),(741,1135041812513849524),(742,1135043461982617780),(769,14765629579),(771,93466273505310),(786,36574359992920014725111846),(789,128107534688406),(791,134706416558269),(798,4612217506411644985406),(805,14351864145614343323654),(806,6604465837232600956950),(807,14499438098204019736582),(808,14315123789751604543522),(809,8154384215269987958920),(810,14942159955973048975366),(811,15089733908562725388294),(812,15089887040847405711394),(814,3252489),(815,3318025),(818,14499591230488700059682),(819,14647165183078376472610),(820,3186983),(821,9298028306845622304814),(822,100616455241875),(823,12886392895),(824,62871706699349633019265160),(825,3350823),(826,14942313105852063088706),(828,963869287847886934),(829,11326598117525976858630),(831,12953403549),(832,80273610948638),(833,76473745663674070997852354),(834,1035908187906162790),(835,1089951383434608754),(836,1080944184179867760),(837,15052993570294320398402),(838,1139508573937811594),(839,1859791),(840,8929188013056690634891),(842,12507189738243388162054),(843,118761685434439),(844,702641815480746012),(845,139100905914431),(848,1116972981198831736),(849,139104932790453),(850,80273610948714),(851,1884387),(852,1859759),(856,136355885244595),(857,1135039060446134318),(861,544971292731129894),(875,684627416971264024),(876,851249056633938012),(892,136355885326525),(896,391843406298734618),(908,508960089509019662),(925,783706608773414958),(927,12215124031),(928,864771402066083904),(929,3579024168757156331537),(931,927821796849270862),(933,16980418748),(935,752135225852944426),(936,4464621029226963206169),(938,436896997308817433),(940,463919145969926223),(942,1035923583082487945),(944,436896998114123801),(946,846774598158876843),(948,1135006073687965820),(950,316950433158321369037293199377),(952,4612208470622805934109),(956,133602072543379),(958,66526426882078),(959,1135043461781430389),(997,14161395859),(1064,133605160050886),(1065,783705507583754289),(1066,864786795631353905),(1067,508960089509019718),(1068,1026942225639678146),(1069,62267022162875213955850270),(1070,2287612463763440263185),(1071,4353895526037841174575),(1072,13557252189),(1073,1117024659184681049),(1074,783720353071489158),(1075,1117012018828288152),(1076,7637717743124333297803),(1077,4464634545523806371905),(1078,105565331505215),(1079,436897547735801887),(1080,3468280637427441385486),(1081,436884900063395854),(1082,1080943081916342302),(1083,4722915988551550877758),(1084,1089992620221554834),(1085,1026940026280878283),(1086,8412670175645416308881),(1087,16980123808),(1088,3800308532600855978026),(1089,8412584592956965920913),(1090,38689795484596856347287584),(1091,4169401061505165893649),(1092,9335169527061367193780),(1093,8412683683694915035271),(1094,126458199482487),(1095,136354878636151),(1096,1094493471136735379),(1097,136353804632183),(1098,136354878374007),(1099,12886081569),(1100,1094481374092542086),(1101,4169256928722152669222),(1102,118211527385238),(1103,5111783788315420822729688700616904),(1104,1040450275608158358),(1105,100616656593031),(1106,139104596893867),(1107,136904768675993),(1108,1139547611231568050),(1109,4722659249833994616863),(1110,103914385932352),(1111,1121530463808848073),(1112,139100167577754),(1113,963850593868234838),(1114,132504104542368),(1115,9187383860203657265288),(1116,12885958686),(1117,16913006721),(1118,1134987379708313724),(1119,80273610948704),(1120,1139544862318100653),(1121,139102114128026),(1122,105558351282222),(1123,1802435),(1124,16980418780),(1125,1117005969500332110),(1126,963875885588340800),(1127,117659958960158),(1128,819735405792378934),(1129,9150548936445525671993),(1130,1139536064882999490),(1131,1117010367546597430),(1132,136905573982361),(1133,1121529912374952103),(1134,1116998272918749241),(1135,136353804116064),(1136,136353804115998),(1137,134156727926962),(1138,136347428249630),(1139,139104933011672),(1140,1035927976296177703),(1141,12617859211),(1142,12953469101),(1143,16309330098),(1144,139101174382746),(1145,103366039658635),(1146,770195809622556718),(1147,6752183951195412414550),(1148,14430003350),(1149,508960090113040416),(1150,1116998272918937664),(1151,136351656632416),(1152,132504104698031),(1153,1139547611231699122),(1154,9298280537558256320614),(1155,1139547611231748312),(1156,16913465473),(1157,16644055070),(1158,16644964481),(1159,16644571265),(1160,136351656714294),(1161,1139543209829310624),(1162,103916131229862),(1163,120960373612683),(1164,1135007723424800798),(1165,4722929497701970853950),(1166,12886327359),(1167,9335147001364232749195),(1168,139102516641946),(1169,133047819984926),(1170,63228831621216),(1171,36574359866791184122036249),(1172,116560246309013),(1173,1139531665762648237),(1174,136354877939814),(1175,16309330130),(1176,216198623187427342),(1177,133055269232743),(1178,106115154485418),(1179,2040037),(1180,12282151059),(1181,12282175635),(1182,116009685147786),(1183,131955691233424),(1184,88521089155216),(1185,6494024117452704669832),(1186,1049465171377447046),(1187,1035947225669755014),(1188,564565645425489045818807885974),(1189,7785075503138941591650),(1190,4169401061505165950993),(1191,38690238463189494776291420),(1192,8412683687543608770754),(1193,6604483882421530288226),(1194,138554371571884),(1195,770149624295243790),(1196,1094475326443176074),(1197,36876591452328371157786674),(1198,2170465435547780508135207559380998),(1199,1139547611231699127),(1200,1135043453391888414),(1201,797171222059466766),(1202,1116998267818156087),(1203,563012083009683516),(1204,79170139185167),(1205,113259361722383),(1206,1135028616293875868),(1207,6530723898583773839392),(1208,6973445756352803045408),(1209,1116976274834137143),(1210,103365502804107),(1211,38690090871222504912248857),(1212,3800308532600788828174),(1213,38690238463189494440665117),(1214,76171477310752275358351477),(1215,12215238719),(1216,3800308532600855977998),(1217,28412671625756449282711574),(1218,396364601467789343),(1219,864757652734271518),(1220,106115020071065),(1221,1116999922856960055),(1222,391843406298734606),(1223,9335079437474352136386),(1224,1117027414004408500),(1225,5111677298569236291862220029673504),(1226,14765670547),(1227,4722929496051898105918),(1228,139104060407989),(1229,13892370462),(1230,7785075503138874343474),(1231,1103514963975757970),(1232,6604465837232668205094),(1233,6973445756352802979872),(1234,1080977166776803345),(1235,1597594),(1236,53802881146522191408857120),(1237,97868213076106),(1238,139104597278913),(1239,1080943079768596527),(1240,9039481123398356893752),(1241,626464157735033522699033706552),(1242,9150449786876590481433),(1243,134156727894231),(1244,972895730905194646),(1245,133605092835482),(1246,118211594215559),(1247,8412710711340798935190),(1248,7600923311624432263215),(1249,936862535503896711),(1250,1103501219409182857),(1251,968389382498336903),(1252,927847080649941007),(1253,9335079437474217869466),(1254,14094540954),(1255,806239998461861919),(1256,936862535705477262),(1257,136903694622889),(1258,7674777890846848172167),(1259,8929021365024385925136),(1260,601702334265841999153923293240),(1261,1099011915244781735),(1262,8929034874177625145458),(1263,76473745663681218561597640),(1264,8597209675625951494338),(1265,134156726853683),(1266,133602945056918),(1267,4169243409676329164814),(1268,529881862313000388621442007054),(1269,133602945089690),(1270,106114483306650),(1271,12953428128),(1272,1139547611097038878),(1273,9335169527061367455961),(1274,136905574113449),(1275,1139547611231781084),(1276,1121530462131003561),(1277,9039899997201130422428),(1278,7822338328240803946633),(1279,128106997809320),(1280,977398780709625990),(1281,38689795628729638756548625),(1282,133605160050838),(1283,133605831188693),(1284,133605831123098),(1285,118211594494102),(1286,6715398548333900587023),(1287,553960348433203222),(1288,5718914035301942026262),(1289,1089988771796639923),(1290,3210012709596625584153),(1291,133605831098551),(1292,4722915988552356184126),(1293,4612235522459623473214),(1294,120960373604556),(1295,139104060186717),(1296,4464404833902378024992),(1297,4501537040869876047934),(1298,1974335),(1299,8412584591307564245127),(1300,106115489833113),(1301,16443154602),(1302,2914864804417272758289),(1303,133605831123122),(1304,134156727894199),(1305,4353823445353052389407),(1306,28412671625748202878320657),(1307,11409768509),(1308,1040450275608019079),(1309,127005270589486),(1310,38689205319405182030258208),(1311,37783396411906800039993369),(1312,106114214789265),(1313,1049403591276380230),(1314,8154037394664548139040),(1315,1035925232752582790),(1316,131957301878956),(1317,93468353880094),(1318,38690238350587407785787421),(1319,100616656568455),(1320,12953297049),(1321,11946770579),(1322,73147133340642768407642226),(1323,544997684231815238),(1324,5276192177532912787478),(1325,564559297937638673671957897362),(1326,972895730904776839),(1327,118761685926023),(1328,62870636635062723996123271),(1329,132504104698025),(1330,16712007769),(1331,69521204589670402503540930),(1332,12214329374),(1333,56826080986150263792590870),(1334,623996742240588306150480822446),(1335,1035928531555958952),(1336,1135041812513890484),(1337,9187451391104967786566),(1338,15906521293),(1339,1089992070465749194),(1340,35667112131297494145056847),(1341,9298280542513307263156),(1342,124806650757288),(1343,1089988771796639918),(1344,116010759110803),(1345,1121529913046130869),(1346,1121530463808970968),(1347,626472924513747514806054297794),(1348,28412044404923949471973401),(1349,1080992019110232231),(1350,623997044361407791260415459495),(1351,74961333870937287085834423),(1352,9298276039463033012434),(1353,38688024583653881836445721),(1354,544999334170386520),(1355,61056436064227560790884384),(1356,14765211723),(1357,508950193568473105),(1358,8006463442074871758880),(1359,14094516363),(1360,648580472037040158),(1362,1085495067303846033),(1363,8855234388183685062800),(1364,8154037394664548073504),(1365,106114818744474),(1366,1040450275608510671),(1367,4612217505313006010430),(1368,40213771799213395639936278293376049298),(1369,4464404833902377828377),(1370,65289927034733297062764558),(1371,4722659247085215547417),(1372,4353683833214512390166),(1373,4353868498943659786262),(1374,3579091739248066830368),(1375,4722803380417381130272),(1376,3578947591070816616470),(1377,508960090381549647),(1378,4722915973707069898807),(1379,4464548950739855573017),(1380,38689795628729639024984081),(1381,1012672734756945604285477224482),(1382,103365838323851),(1383,127005875159175),(1384,95669055742095),(1385,810743601982406702),(1386,9335119967121279697070),(1387,9335043405927614398638),(1388,386275982495389233176312545310),(1390,819738705199775883),(1391,139104060408001),(1392,3210012722241076453390),(1393,98967590600734),(1394,1026921332368310440),(1395,100617260769449),(1396,14765211731),(1397,66495273933792749386162198),(1398,4462422295065642622761284552351769),(1399,819754099772031039),(1400,36876591452328371157786706),(1401,544983389170819097),(1402,990907380434223279),(1403,118761685827607),(1404,64681885249415048973639710),(1405,4612231017211802476632),(1406,770149624362426382),(1407,85221950144542),(1408,4612122919274195460125),(1409,4722897970854774947902),(1410,9150404751430072582169),(1411,139104932921525),(1412,103366375325843),(1413,139104932823221),(1414,38690238463189494776291388),(1415,8855306445777454497936),(1416,4353949574183454040134),(1417,132504104575136),(1418,139104932790485),(1419,4353895520541424107599),(1420,1089974476131958954),(1421,873792346357121158),(1422,4353868498392762802201),(1423,1139544862251253964),(1424,626472924366137526820678467778),(1425,8117513196186397573151),(1426,14765604891),(1427,76473745632148872733720770),(1428,38689795484596856615723040),(1429,698105774689484831),(1430,4612230989720588820512),(1431,14161469587),(1432,864790096045736000),(1433,133605092352135),(1434,3579091739248066830365),(1435,990905181410640010),(1436,122105197422654854925770786),(1437,1139544311555596466),(1438,130305953980554),(1439,12148097178),(1440,7084360468456138932288),(1441,1135041812513849533),(1442,8929215041255417430220),(1443,65289816484907333759189128),(1444,1089992070465708237),(1445,38689795628729638756933664),(1446,824256599484997767),(1447,139101174317210),(1448,1089975025887764626),(1449,12617924765),(1450,16308953254),(1451,1089971176791556242),(1452,972895730502123655),(1453,819754099772031030),(1454,4612122919273658318877),(1455,1026942224498704541),(1456,132504104468625),(1457,508960090381475872),(1458,1139544862318362829),(1459,136904701575337),(1460,16712106073),(1461,136905372664009),(1462,9187505488733838868674),(1463,1040450275608289415),(1464,9039931532844889342146),(1465,9187505488733100589209),(1466,8116959251233207746591),(1467,66801121378416405469405320),(1468,7969754636150751019153),(1469,9298280542512233480372),(1470,15620234283016632912183898308027228174),(1471,9187518998982964994201),(1472,133605160050823),(1473,824256600088977543),(1474,8966135533403448066102),(1475,3579091739248066830361),(1476,968374537145409671),(1477,133605831155925),(1478,9187564044322335940742),(1479,1139544860908757171),(1480,134702322565274),(1481,819708462857895969),(1482,106113610686494),(1483,69521204585161304847884436),(1484,8412625134700467560602),(1485,76473708738656327737770163),(1486,106115020095645),(1487,139101174382762),(1488,106115489833105),(1489,1026942225639629000),(1490,133603280502931),(1491,9335043381186522153107),(1492,7121294492848293650486),(1493,7637771781922016583734),(1494,136905506963637),(1495,12617859219),(1496,13557530771),(1497,752135225852944398),(1498,8486466149785069477952),(1499,9335142472474495918250),(1500,1139544858761191562),(1501,1139527816330961034),(1502,1135041810500346035),(1503,1099011912761753775),(1504,4612194978516896579613),(1505,968389380350853254),(1506,73450730012249808406995078),(1507,115462546604170),(1508,927839939864977546),(1509,136903627784393),(1510,103364428947595),(1511,1974499),(1512,963870387493060671),(1513,1139547611231781052),(1514,7600878270131204579382),(1515,8486321992267675230262),(1516,12953493664),(1517,1139544862250991788),(1518,139100369076394),(1519,927826195768303754),(1520,7121253957703136583710),(1521,131953610063935),(1522,7969961829223346929810),(1523,133603280740522),(1524,6494042137350181625991),(1525,788223404620783751),(1526,9297704011932618948638),(1527,9335115476166841483452),(1528,1121530463741853863),(1529,65289410570967669760229521),(1530,16979935389),(1531,16980123824),(1532,1139532212565377168),(1533,139104932954293),(1534,4501537032073783025726),(1535,563016481593081918),(1536,136905372663977),(1537,139104395731113),(1538,72846193301957052991029393),(1540,14765670557),(1541,1044888445837303838),(1542,15368659031),(1543,136349643120727),(1544,136353804386393),(1545,106114617516192),(1546,7896134288640320413774),(1547,134702456807590),(1548,106115489980583),(1549,70428415467721786926940354),(1550,83569997979735),(1551,1089954680358510679),(1552,139101174358189),(1553,13087424542),(1554,869293696075759646),(1556,869298643206905886),(1557,1085473625149415454),(1558,1012654900665982928595003260938),(1559,616555801939071663091001532552),(1560,31133418919791602168225814),(1561,7158183473546855112838),(1562,963875885588070463),(1563,14094123101),(1564,12953321629),(1565,8855364996965891448886),(1566,918845935957803149),(1567,7121262966551994310710),(1568,7969808679346547925128),(1569,7600878243190485016591),(1570,4722884455657577889854),(1571,106114214731921),(1572,4612235521361185701980),(1573,292760367212609550),(1574,4464548966684519170080),(1575,508942495779250208),(1576,4722884455656973852734),(1577,131957301805227),(1578,1117027411990945981),(1579,1134992876326101023),(1580,9298276039463032750258),(1581,9298194954321929101383),(1582,12282093703),(1583,9187577558970112794791),(1584,564559297457987292910505246854),(1585,68915413320611904489668742),(1586,9187577558970112794774),(1587,4722875442959758254112),(1588,4169401061504562282510),(1589,508955141706350622),(1591,995364245246730300),(1592,1044953873691639872),(1593,927820695659610193),(1594,1121523862846480534),(1595,12953550881),(1596,9150675058121249792105),(1597,1116991675178483832),(1598,995390086119030925),(1599,9298249001915302977622),(1600,1103500670391722134),(1602,995384038738034832),(1603,9335151504963860447420),(1604,103365502689419),(1605,1121529364297031849),(1606,783706608773414975),(1607,8412526040113757872262),(1608,103366039625875),(1609,869295345544609966),(1610,118209782366361),(1611,12953444525),(1612,1139543211641372845),(1613,76171477315257524790116521),(1614,9298276039460147069097),(1615,1135041812513841332),(1616,9298249016208954138736),(1617,869298093920968871),(1618,869295345544585383),(1619,4280162597888548397106),(1620,4612194984015327404061),(1621,100067302817846),(1622,14765605021),(1623,8929070908473007734847),(1624,134156727804079),(1625,11946770571),(1627,824256599686299783),(1628,7516708894),(1629,8412539549813128274074),(1631,563012082002788382),(1632,6457018031068129869854),(1633,8006783227888810475654),(1634,9187577558973468688552),(1636,73144624281666879427526686),(1637,9335169510015715664027),(1638,9335151513211942437019),(1639,76473708765688919074701484),(1640,139101174358187),(1641,599232496750288936749274382366),(1642,16711819465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa4551c55f17ed 0x1cd430389610626 0x29a4042816517ce 0x102c57c4adb8afe) (w 0x1c9413081fb05c2 0x15ec111855f1996 0x15fc1548a4b0c62 0xc4c49187370a72)) (q (w 0x2b6c48e85790e5e 0x1cd43038961062e 0x2140b28a6917ce 0x38434040859972) (w 0xc3c17282e7005e 0x5960428a6900da 0x1cd40b383670e6d 0x16b43b841678e72))) (q (q (w 0x1cc435381670b4a 0x1bdc34d8739063a 0xcbc57181f70666 0xc5411b825d123a) (w 0x29a4172808502ca 0x88e005822a82cf 0xdb411a8883154d 0xc2412e891d058e)) (q (w 0x15dc42d853486cf 0x18cc39c8cc90e5e 0x1c6c3998367043a 0xaa452d8299042e) (w 0xb1c11a82b31846 0xc241b6872d1106 0x59c15a8507010a 0xaa415a8ccf14d2)))) (q (q (q (w 0xdb411a82c714d2 0x181e04281670612 0x2db40dc84e302f5 0x4cc0018063023e) (w 0x4cc53880f90456 0x181c2fb85f308ca 0x296c4418299042e 0xb1c1b6836f046a)) (q (w 0xc2415482b502ca 0xd9c17582b31846 0x29a4396808502ce 0x86c1ce8a428c0f) (w 0x46c01189230e4e 0x30cc572872f0e4a 0x89412b85790af6 0xd9c1758607123a))) (q (q (w 0xad415983091846 0x18c4396816502ce 0xb9a042c08514d2 0x10f461b41658232) (w 0xbac0fb8ae482cf 0xc241b6436785ce 0x18ce0db8b948c0f 0x285a34dc2a9199d)) (q (w 0x47c353877188fe 0x4cc538822b0016 0x7d419a85f70be6 0xb9c0fb821303e2) (w 0xcbc571820f06e6 0x252c54f485b8662 0x17f439a892312c2 0x1ce40388731193a))))) (q (q (q (q (w 0x7dc39787370ba2 0x216c57181f10456 0x216e198832f066a 0x216c18d80e115fd) (w 0xcbc57181f505ce 0x18d242dc2e50662 0x29ec2fb494b810a 0x2d9a521c54912c3)) (q (w 0x1cbc525c54514f6 0x3cc39b8a1b0bae 0xc7439a8739010a 0x2464198832f15c6) (w 0xcd439c84d3056a 0x7c39483330dee 0xe74392485b90b6 0x1cbc2ef83ba9437))) (q (q (w 0x216c38e80850ae2 0x1ce4394863b003e 0x18ec4a543bb866a 0x216c2fe873090b7) (w 0x216e39c8729003e 0xeec39984d3197d 0xccc37b831d0e52 0x8aa1ddc3350e72)) (q (w 0xc524a5c23b0af2 0x2e445184a7b8672 0x1b403889ba954f 0x3400886d695b7) (w 0x2be637480070dd2 0x4400680070d49 0x8945d74aff9042 0x4400381c89723)))) (q (q (q (w 0x340038746980f 0x1e3a611c7eb0022 0xa72613c7ed03d6 0xb9214ec5010bbe) (w 0x13dc40a42ab8556 0x30ce00f86210bfe 0x308c00a84f5117d 0x7c008800d000e)) (q (w 0x132c0c485c5091e 0x14f41b785f30bee 0x162c2b985870c36 0x298c1b68297051a) (w 0x24c227ac3350bc6 0x16e42f94c6d8116 0x327622d8a1c9907 0x185a65ac5731439))) (q (q (w 0x177c41b4cb9866a 0x43408186e4997b 0x331e32084f8997f 0x340088007117d) (w 0x1b6c08287909993 0x65c3604cbf997e 0x3400a4cd78326 0x33264068cc899b3)) (q (w 0x3400880070d09 0x444ee4cdb903a 0x1e840f5883893bb 0x27344df84c299bb) (w 0xf2c4284cdf889a 0xf144284ce18782 0xf7460d4ce3877a 0x169c29280e30396)))))) (q (q (q (q (q (w 0x11a45038b8110a2 0x26ec67083971746 0x130c4e689a719be 0x13c42044525889a) (w 0x339608682dc9747 0x94412680590825 0x16562ca851c80b3 0x1aec28e85ad13c5)) (q (w 0xac459d49e38bd2 0x33a60f5892699cf 0xbaa675c2631155 0x2644984ced8a76) (w 0x206448d881499df 0x33ce045887099e3 0x21267ac3550109 0x17844024cf786b6))) (q (q (w 0x16b45b44cf98bb6 0x33ee00f863496d3 0x33f628a85110be1 0x26be4d788550f6d) (w 0x33fe37581950e5d 0x2a42680c28506e1 0x340e1c183810716 0x8aa682c2b50b4d)) (q (w 0xa2c1b84d078d52 0x342e1ce84069a13 0x34361228241018d 0x19d2687c08b0e4d) (w 0xc845654675899a 0x3446212868a9597 0x344e26884cd0d15 0x19d251ec49f1479)))) (q (q (q (w 0x6c0f7467589a2 0xc5268ac24d049e 0x5344594d17855e 0x346e0a683149a33) (w 0x345268ec0fd13c9 0x16aa334c6510cd2 0x1c12540c2b71502 0xc74199896709a6)) (q (w 0x347e2a085f29a2b 0x1fe2690c19d0ff1 0x200a691c48f11f6 0x10fc3724d258aea) (w 0x34a60d983729a4f 0x262413f82790cf1 0x78c1304d2b9a52 0x7c3b687f89a5b))) (q (q (w 0x23421f476d8c72 0x34c62a485f89a5f 0x17c2699c5b90c31 0xedc29f4d358c1a) (w 0x1aea1dbc51d0a42 0x6dc064451d83d6 0x25404886548a43 0x1aee65f87268a7f)) (q (w 0x301269bc5070a69 0xa3c33c4c058866 0xb345464d39852a 0x173c4024d3b97e2) (w 0x34fe08788b29a7b 0x331658385c51989 0x19e26a0c5c517b5 0x12c42fb4d438b82))))) (q (q (q (q (w 0x2643934d458a86 0x123c47d4d47849e 0x352e2658b629a93 0x312a6a6c99f0c29) (w 0x34843934d4f811e 0xbdc1b04d218f56 0x354e17b86fc9aa3 0x35562e985d91095)) (q (w 0x4fa153c67b054d 0x8a44ba467b804a 0x355e0a88cba92eb 0xd3a6acc1551975) (w 0x356e18a831b046e 0x600086630295 0xa9a0a5c23b062d 0x22aa069c1c301a6))) (q (q (w 0x11cc0c241c384d6 0x17ec41f42a789f6 0xc9c38146638bfa 0x357e5b1883c9abb) (w 0x4fa6b0c39d10bd 0x17845194d63808a 0x26326b2c29f1467 0x16c1294d678132)) (q (w 0x22c0c24d6983c6 0x2044e481849ad7 0x21c4c64d6d8e3e 0x35c624a86cc9adf) (w 0x269435e841f0d91 0x29a41ac87a2934b 0x8d44f642318462 0x2b243994a698416)))) (q (q (q (w 0x10ac24a88469593 0x20426b9c4f909ee 0x17f43d14d758bfa 0x35c60458d709aef) (w 0x204a234c4691779 0x17743cc4d798c72 0xf2c25a4d7b8bc2 0x35f62fa85f308c6)) (q (w 0x8aa6bfc8fb0f39 0x310c38e4d81801e 0x360e47d87a89887 0x2c164b98b050db5) (w 0x25ce4b989b50db9 0x11bc65f81070da5 0x36160828982936b 0x301e0f0800d180d))) (q (q (w 0x13841cb85610c35 0xcf419c8cc89b0f 0xbfc19181ce9b13 0x9b444283630606) (w 0xa3c14a81228607 0x363624a894c9b17 0x20a2442c2f71109 0x17fc3f9492f925e)) (q (w 0x1d941894d8f8fde 0x277641489dc8ecb 0x52a6c8cd670f25 0x269427d414b867a) (w 0x2a762658a9c9b27 0x32626a7c26b1a9d 0x1c41154c99867a 0x186c358814b098e))))))) (q (q (q (q (q (q (w 0xcfc0aa8619062a 0x21ba0a5cbf509be 0x1c459e44c78832 0x36562ff8844967b) (w 0x20826cbc1c705c9 0x17fc4204d998bfe 0x11b407d4d9b9096 0x11b449440db81b6)) (q (w 0x3676115831688db 0x1eaa33dc67b0405 0xbaa6cfc7f90c92 0xe742d84bb39766) (w 0x61407e8bb28b63 0x368e2ec87109b43 0x142e286850b0bcd 0xbaa286c65d0cc1))) (q (q (w 0x15042fb465d83c6 0x3696103824c8cc3 0x2d52625c21d1895 0x89c65d4da783ee) (w 0x36ae11383169b53 0x34626d6cae514dd 0x2b9453d4d1982a2 0x55c3a34daf801a)) (q (w 0x4466c4db182b2 0xd544b84cd9800e 0x48a6d9c19d0c92 0x2c0c3524db5859a) (w 0x36e618e82469b6f 0x36ee26c80f702e9 0xbaa6dec1cb1b2d 0x35a432a4dbf8422)))) (q (q (q (w 0xb5c677465585d6 0x35a62e787f285af 0x346a442c6431109 0x1dc0614d1b8566) (w 0x2ef65de85f49b83 0x1cd26e1c51d0e5d 0xfe40614dc58bfe 0x37260ff81d29b8f)) (q (w 0x34f66aa8d3d100d 0x1a023a7c74f05d5 0x156c6244d55821e 0x21242fe883c9893) (w 0x35862f08d609b97 0x1a126e6c2b10629 0x2b8a6e7c00f0026 0x1fc26e8c33b066e))) (q (q (w 0x5d26e9c7ef0ab6 0xcdc33c4dd590b2 0x354e6a987129baf 0x37663c782f70fe9) (w 0x35ec3ff85df0f21 0x1c00886989bb7 0x176441b4ddd801a 0x1c12499c9330ffe)) (q (w 0xd4c1b14da39b46 0x378626f861a9bbf 0x3400380110d11 0x37960d387029bc7) (w 0x3023aec2110eb9 0x1e609a8b7300f2 0x5026f3c5491905 0x16f42f94dbf9b7e))))) (q (q (q (q (w 0x37ae2e88b029bd3 0x1bfa6f6c59f0be5 0x5443a04def8322 0x37ce11a8c069be3) (w 0x3400885db0d0d 0x1c726facb5b000e 0x1e626fbc7350bb6 0x1e7a6fcc5db0bae)) (q (w 0x200265ecdf9197a 0xb226fdc8050bfe 0x17fc4214dfd868e 0x93c10e8b189bff) (w 0x20f427a88409c03 0x66c3564e039086 0xd0c5ed4e058322 0x48c3b24e0783b6))) (q (q (w 0x2aa65548ade9c13 0x1692550caa10e65 0x18ec4244e0b85a2 0x315c39c4e0d8c8a) (w 0x1cc42fe873898af 0x45c5a38c949c1f 0x75c0ed8298968f 0x2d860db8b609c23)) (q (w 0x85670282150d5d 0x1c14702cbc10fc9 0x384e08b88031012 0x2d3a70ac5d71065) (w 0x1c9a57ec14515fa 0x1ccc39b86af1b1a 0x385e0c687069b1b 0x1fd270cc09904a1)))) (q (q (q (w 0x38643944e1b8ba6 0x38762e08bda9c33 0x1ca270fc3311a11 0xa341b64e218e02) (w 0x6740cb86dc9c47 0x6740d686d29c4b 0x1e742ea88469c4f 0x1b6c2ef86ea9c53)) (q (w 0x65c0c886d09c57 0x1b4c0d086f69c5b 0xa5c0dc4e2f9c5a 0x378a718c36f06da) (w 0x260c3f84de3904a 0x13be04c84ee9c67 0x38d63f28b4b1005 0x38de37184a30fe9))) (q (q (w 0x201a6e2cdc50e61 0x1cca71cc6f31b0a 0x2e7a71dc6af129a 0x1b0c66c4e3d980e) (w 0x1bd4251884e8d87 0x38fe4b5818499b3 0x1fda720c4d30e25 0x2022721c70309a6)) (q (w 0x378a722c6f5092e 0x213a723c28b052e 0x6d41b94e419c82 0x2d544b04e498522) (w 0x392e0eb820f042e 0x393669e8da7111d 0x6ae0cd81ab0da5 0x6ac35781970d55)))))) (q (q (q (q (q (w 0x386e70d87e48357 0x1cda6e9cdd30fed 0x47a71cccf71c72 0x29bc17282e703fe) (w 0x394629e81229c9f 0x602729c1b51a11 0x15dc4474aeb95d6 0x15c43994e5588de)) (q (w 0x18142c085e69caf 0x29140cb8aec8b03 0x2bb61a48ba08bcf 0x2e860cb8d850fe5) (w 0x1fb270dce391c35 0x2e8464185451b0a 0x36162ee85d9032e 0x393c2978a830021))) (q (q (w 0xad45aa82e911da 0x9245d08e39926e 0x1764237812719ee 0x11bc0cb81271c36) (w 0x15dc4994ba18ba6 0x49c1248e391c37 0x2e8472a8ba108de 0x2c07089589743)) (q (w 0xc441738959823e 0x15dc6c24e4f856a 0x393472789331496 0x33dc1248ba103ae) (w 0x179a5d0c46f024e 0x2e8467b8497032e 0x2e860cb84ee8bcf 0xa2c1208de10371)))) (q (q (q (w 0x37f26c2c36f06da 0xa44f24de183b6 0x198c6ff884c9bfb 0x1d2c6c28dac8cc7) (w 0x324c6674dff866a 0x393619a874b15ca 0x2b941898c93180d 0xcd43a584f51bc2)) (q (w 0xc544908a129cab 0x284e0aa84df1812 0xbac24680330815 0xb9429785aa8817) (w 0x37b62918dec9cb3 0x396e2fb852710a1 0x14d2299c5330919 0x17bc1708e5d8902))) (q (q (w 0x39646f689b71cb6 0x2e2c5484ded889a 0x394e1a28e529cb7 0x86a298c5310919) (w 0xe4c25b4e5f8a92 0x326e0eb8c9a9cc3 0xad471c8ded14dd 0x29f41988a6a9bdb)) (q (w 0x324c07e8ded18b2 0xad41734a6b856a 0x393a535ca6b1bdb 0x7dc3538a17089a) (w 0x92415a8a6b05ca 0x29ae0cb812719ee 0x38e62e785d1106d 0x212a731c9830fd5))))) (q (q (q (q (w 0x31d44b04e658bae 0x1fcc21086ca98eb 0x21245ff88449ccf 0x13ec20f8e429cd3) (w 0x2ffc3fb4e6b89ee 0x2646344e6d8fe6 0xfb42624c699c6e 0x39c62d98dac9cdf)) (q (w 0x398c5724e73926e 0x3f41248a6f0b66 0x12dc0294e63832e 0xe441ca80030066) (w 0x2b940f086790406 0x29bc2d982eb0552 0x49c67b8e631ce6 0x14e12485710bce))) (q (q (w 0x398e71c8e651071 0x324a029c57300a5 0x220c1054c938552 0x14a44b04e6595ca) (w 0x39941728e759926 0x15dc49b82491b26 0xb944768c629cef 0x2d8c4224c639cca)) (q (w 0x39b673687f49cf3 0x39b45a58e69108d 0x29ac0298e7719ee 0xb92734c577032e) (w 0x2dea736c9371cca 0x25842a7838f0796 0x18d25bdca6f0552 0x198c5bd8e779cc6)))) (q (q (q (w 0x198c31a4e7b8492 0x14c7348e7a9cfb 0x290a734ca6b19ee 0xf6c4aa4e7b83ae) (w 0x84c15981d10b22 0xbac17384c503ea 0x231c0c180fd028a 0x132c72180991306)) (q (w 0x75427d84f70832 0x15cc149836d0666 0x173c4234e7f99ee 0x1fd2741c8451d03) (w 0x260c4c94d699ad2 0x364c148836d0666 0xd9c07e857719ee 0x20d24c9c1d903aa))) (q (q (w 0x3a1e4228e858bae 0x3a263f685d70fe5 0x39ae07e8e6b1c65 0x13141f783dd0105) (w 0x21c20c84cb018a 0x39ac0c284fb09ee 0xccc18580fd0372 0xdcc10c82eb05ca)) (q (w 0x392c4b08a8d06da 0x7640ea81d719ee 0x39f2735ce7f1326 0x264c7358e8b9cc6) (w 0x29ac7348e7f19ee 0x38fa4c9c127032e 0x33dc1248e751cda 0x39d41754e3f81fa)))))))) (q (q (q (q (q (q (q (w 0x2ad271fc2491c7e 0x26420f898301fa 0x38fc60888471c6e 0x29ac0cb812719ee) (w 0x14c4c984a3091e 0x39a61d4848a956b 0x246a55ac5771569 0x336448dc84b1cc6)) (q (w 0x14c55a8b7b19b3 0x29ac0938cf70492 0x39da029c9930946 0x33dc33185711cf6) (w 0x1fd255ac05314d6 0x3f44c18e6b8aee 0x7542478b6706ce 0x385441f4e7583b2))) (q (q (w 0x3a362eb883a9cff 0x392c2fa8a8d075d 0x33640ec81d7091e 0x128c0298ab51cea) (w 0x49c67b8a6b1326 0xd1c7114053832e 0x264e09182e6875f 0x158c535c4bb15bd)) (q (w 0x2e7c18a806d0456 0x2f3c15a8335142e 0x1c6304ab58492 0x3952630c00d03c2) (w 0x92455a8cd99806 0x16345ed4ab580a6 0x12341df84b68b1b 0x83c1b64e238912)))) (q (q (q (w 0x172272ac2e514de 0x2b7a640c9911902 0xc54036894b148a 0x39d619a8be7056a) (w 0x30444488b6f0d41 0x39d45e9848f0946 0x49c124857d1296 0xad418a806d032e)) (q (w 0x29aa4a5c33517ce 0x8ac50b8a6b8476 0x1b44a585770d4e 0x92415a8be7062a) (w 0x252e0298335156a 0x4646c9829118c5 0x39d61248c930236 0x38d473a8d8506cd))) (q (q (w 0x38d619a874b06da 0x2b7a73ac9bf0c31 0x8d41208cbb02c6 0x39b4747cae50372) (w 0x2d9c2fb852905ca 0xcd43a5836d06de 0x38d42478aa30a53 0x38d619a82491926)) (q (w 0x364e17388831b25 0xb9c175820f15c9 0x39b619a874b17ee 0x49c1248e350af9) (w 0x14c55a85e7032e 0xa445374e919296 0x10ac2cd86bf053e 0x37ec40084fb0a02))))) (q (q (q (q (w 0x201449987ff1006 0x29bc6318e8e9d27 0xcd41b7836d0e96 0x13846c08b4e98c7) (w 0x138619a874b02c6 0x163c1f68a59082d 0x12042708adf0ada 0x85c0dc85f70952)) (q (w 0x46463181d50522 0x324c2bb80fd0236 0x138619a836d06de 0x3a4c2708d851cd9) (w 0xcd41b6858d0b5a 0xcd46498aa30aee 0x37fa270c24919ee 0xcd41b685f7042e))) (q (q (w 0x138424782490aee 0x49c0cb8ab51296 0x2a8c0298e910bce 0x2ad419a894b1926) (w 0x30a2029c24900a6 0x13860da836f1c92 0x2b622c7c94d0d5d 0x160427944e189c2)) (q (w 0xb9c0708b1a8b03 0xc441dd83150626 0x38ea2f3c723056a 0x14c39c857109c2) (w 0x324c22185ca89c3 0x25ec26586f71812 0x1ce439a85fb0c0a 0x1504399855b0b5a)))) (q (q (q (w 0x1c9c39b85f70bea 0x138424784970946 0x179c39c82490e62 0x30e471744e180a6) (w 0x49c270894b8312 0x30ac215873289c3 0xc540da82a90d5e 0xeec0aa836f06da)) (q (w 0x13dc27d84d30dee 0x2ad673d8e7294b3 0x2dec10b83bb06d9 0x128c39b85f7156a) (w 0x252c52c4ad9891e 0x9242f384e115b2 0x13860298739024e 0x14d417081f71849))) (q (q (w 0x17bc3938d930902 0x18d429485d9091e 0x163428385ff0abe 0x33dc2bb87311926) (w 0x62439a8bf70e5a 0x179c66c833506de 0x14c124812709c2 0x1abc1208be0824f)) (q (w 0x132c2158adf1616 0x6245fb84f709f6 0x3364399833506de 0xa4472645298bce) (w 0x14a44a686af0516 0xcd41b7818917ee 0x13842f38cd90e66 0x2f2a294c0530492)))))) (q (q (q (q (q (w 0x17fc2cc89ff087a 0x248c2be82170b5a 0x1cdc2fb85f50e62 0x123c24b84a30e4e) (w 0x49c39785d70a52 0x2fdc2f3873519b2 0x14e27080530492 0x2f9c50b8a6b0629)) (q (w 0x365a093c335056a 0x48c00384e18022 0x26241a2800d03c2 0xc42408a008a53) (w 0x167c2bb85350bcf 0x151417582e50be6 0x1aaa491c1f716ce 0x2d8436349ff9ad6))) (q (q (w 0x29ae120829894b3 0x31d4168813306dd 0x150468f85f712c2 0x211c4a686cc8a83) (w 0x3a0c4a686ca95b3 0x80a58dcad90b9e 0x122c17580338066 0x2f8667b86349797)) (q (w 0x211441e8ca112b5 0x30a62d78b0c984b 0x1aaa5bfc4ad16fd 0xdb4576826310ba) (w 0x174467d4c638692 0x32861488ddc98eb 0x1fcc04c841f054d 0x2be2153c5d9108a)))) (q (q (q (w 0xad44918c9311da 0x1b9422f8aac9247 0x17d42ec85cb1c7e 0x1aac4a6848f0c6a) (w 0xdb40da8e111c96 0x17f467b833306de 0x248c2b886ef0de2 0x14c37a86ed0492)) (q (w 0x13dc5b486048b97 0x156c2e586d109a6 0x1bb42fe85710dde 0x236a2e5c0530dea) (w 0xb9c72786a70ee2 0x1dc615a8b5511da 0x1bac3b889970de1 0x92437a86f30b96))) (q (q (w 0x24f22e5c05319ee 0x23b46498e59001a 0x7dc15a82e70a7a 0x3f46b5477196aa) (w 0x15045b083670d9a 0x9243b8853d0b66 0x202470288028a83 0x29446d18cf7054e)) (q (w 0x33dc31a857716fe 0x123c45042a78cc6 0xbac0ea8e6515b2 0x34f408b8c9506ce) (w 0x150415386350a7a 0x172c3b88cf70cc6 0x17dc64d42a78492 0xb9c10983730266))))) (q (q (q (q (w 0xad45aa82e90b8e 0x15062e582a70492 0x17d44cf84690985 0xbac1858133022e) (w 0x2a341b6837305ca 0x24ec5bd81d71c96 0x248e1248937156a 0x1504491891b109d)) (q (w 0xa9e15385cb19ee 0x15060c48c391c59 0xcbc1988e4b1bb9 0x294449b836f06e6) (w 0x172c52887128b97 0xa9c0c481910a82 0x1aac0458da0854f 0xdbc1b681b504c6))) (q (q (w 0x326c57c45cb8666 0x246e15a8c9311da 0x253c18e8e310ddd 0x246c37885af01e6) (w 0x17f42e586d109a6 0x178c67b82490dda 0x150402986f5054e 0x324c2978c5881e7)) (q (w 0x2c6a2a0c2b516aa 0x7544508e65091e 0x384c64a836705d6 0x173c2e98d3d1052) (w 0x9242f1854114a2 0x33dc31a85770ae2 0x178c07985410cc6 0xba22e5c249054e)))) (q (q (q (w 0x92415a891b9936 0x248e2e582a70bc6 0x248c7318cf71cf9 0xa9e15385e30b96) (w 0x172e4ee85fb0ed1 0x1322491c7091bb9 0x8524a7c4c512da 0x25b607982a714a2)) (q (w 0xdcc19783311941 0x265e528870906de 0xa9c0c4896d0322 0x23b460340f381e6) (w 0x2f9c2e3852f1676 0xcd43a582b516aa 0x58c5a742a797ee 0xa64535823515be))) (q (q (w 0x6e45fb82a719b2 0x38d2153c33506de 0x33dc2bb86ed18a2 0x3cc19a836f0312) (w 0x24b6c0530de2 0x6140f6805b019e 0x1bac1288c630306 0x83c1498b5512da)) (q (w 0x1aac0ad808b054e 0x92436a86df0372 0x2fdc131805319ee 0x3cc19a836f0312) (w 0x29ac4d28aa88003 0x2fdc12485710aee 0x3cc19a836f0312 0xcd43a58e7083db))))))) (q (q (q (q (q (q (w 0x3f433d82ea854f 0x19ee27b8181091e 0x19ea36accd517dd 0x11b45a784cb028a) (w 0x23b411a8adf1972 0x7b4153829914d6 0x6245fb8cf70492 0x4528833506de)) (q (w 0x17dc2af41ed81e6 0xcd41b78e6d0266 0x2d5410b81d503ae 0x7b41498001041e) (w 0x2be2000c0f317ee 0x6dc14582911926 0x9245fb836f0002 0x6079833500a6))) (q (q (w 0x15c41b682931b59 0x16cc39682490776 0x1bdc2698ac90002 0x1b4c39c8a51042a) (w 0x3ce00086af00a6 0x2fdc2b88293054d 0x11b62ec872683db 0x10ac10a8a6b1551)) (q (w 0x39b233dc6af0e66 0xcd41b785f70266 0x363408b8e6c8dbf 0x19ec0ea82170dbe) (w 0x2fdc528821503da 0x4369863301e6 0x36f2000c24900a6 0x200a029c37f07ba)))) (q (q (q (w 0x1c3a079c6ef092e 0x20020f6c6ad0856 0x17744014633983a 0x9242be467b906a) (w 0x13ec52681ec92db 0x1b3c501884883db 0x125c38241ed83da 0x125c35f4a038da2)) (q (w 0xfcc6864aa98d56 0x1fd22b5c56b0ad2 0xfea55ac6cd011e 0xb4c06d4245848a) (w 0xfee12489ae81b7 0x26d2292c5110a49 0xa4472349af85aa 0x13b62768d0a936b))) (q (q (w 0x3242564c4f51bc1 0xd645444ad981c6 0x2c6e2f08ce49513 0x2a9a525c1d71495) (w 0x13a451e4aa78552 0x25ee31d897a89d3 0x249a164c1db0591 0xd5c4c049278baa)) (q (w 0x70e0cc81c29303 0x221251ec19919e5 0x6dc4cb488586ae 0x2cee4d38b98932f) (w 0x260a5b0c6410bd5 0x139c6b944f189e2 0x2da61ab82de89cf 0xc5a509c33f1425))))) (q (q (q (q (w 0x24dc5464b7b897a 0x2dfe49b8d3a951b 0x1e25bec19316f9 0x17446124079801e) (w 0xc0e32383029733 0x2c6a162c50b0589 0x1904274450b86b2 0x2c6e1ad84ee89d3)) (q (w 0x13c22d8c5dd0b61 0x4cc03c4c1d86b6 0x2e666e58b9880f3 0x13b2181c3530605) (w 0x1ac3484c258842 0xe61c780389873 0x20d24bdc55b12f5 0x2cda5ccc8471732))) (q (q (w 0x2f1c22a845d0726 0x318e11d8c06966f 0x1a12648c1231c79 0x38441b64c9b8a02) (w 0x14c2624ca18686 0x339611a822a99b3 0x3322679c4bb137d 0xcd41648c931806)) (q (w 0x343629b85909a17 0x467b8d3d19e1 0x341437c83149a77 0x11dc575843d056a) (w 0x1b9c0828181028a 0x1fe467b81891822 0x469d872911be 0x61407e8dec91bf)))) (q (q (q (w 0x237c0db86c10116 0x33dc0c480010e52 0x286c39748df9a76 0x34162fe86c69437) (w 0x324c5514d6b8d9e 0x92419a8d0b1547 0x8aa685c8df0002 0x2f9c18a806d11da)) (q (w 0x92419a8d73856a 0x2f8246fc8df1a16 0x440a88110bfe 0x236c0998e4e97c3) (w 0xad45aa82e711da 0x2f8646f8be10492 0x203c2f182490ee1 0x2f842ec85dd102a))) (q (q (w 0x1dc646f80010ff2 0x31ea46fc3810b45 0x31ea5f0c341068a 0x2772685c331065e) (w 0x13826c0c331065e 0x7847288007001a 0x178c1978e4b03c3 0x2582270c23d126e)) (q (w 0xdca6c2c1d7042e 0x34ec270c36f09c2 0x34ee3b8887f0ee2 0x171a6c6c42309d9) (w 0xdcc1248d3b0a82 0x1dc63b8887f0ee2 0x2a269dc27f0d65 0x317408f81b71872)))))) (q (q (q (q (q (w 0xc24185857b04c2 0x7c417282eb0566 0x1dc469d836d0d66 0x34ee15981ca8153) (w 0x205c40384e70d99 0x20a4653881c89cf 0x208414f8ae50efe 0x55418a877f95ca)) (q (w 0x198c69e81b90c6a 0x7b2653c28504f2 0x7b6514836d050a 0x200c400897b0e09) (w 0x7b424a8c7f1012 0x23d20f6ca290cc6 0xc4c6528157169a 0x20346648ae5062a))) (q (q (w 0x1acc1b6827903da 0xdb40548189194e 0x303a0f6c7710d66 0x139c720894d0366) (w 0x205c40388470d9a 0x6241b6828503da 0x1acc2bc87710d66 0x95c18941ed8ee2)) (q (w 0x12542c044e78efe 0x25f43b48de309a6 0xcc466489230cf2 0x198c69e8333065e) (w 0x205c720860a8b03 0x21042ad8be1109e 0x198c2c0884f108e 0x2a60f680a9063a)))) (q (q (q (w 0x25f43b48b0d1bc5 0xc74197833115fe 0xcc456941ed8cc6 0x15d40404581865e) (w 0x2a63b880a9058e 0xdcc13f81ed06dd 0x7b63b880a90d66 0x8543608e170e51)) (q (w 0xc745868afe8c17 0xcbc13f8de30b96 0xdba2e5c97d047a 0x7b445a85750b02) (w 0x2d52054c7710152 0x1aa40f6cc59194a 0x20222c0c2b50d66 0x160247ac819092a))) (q (q (w 0x246a2c0c0a90ee2 0x16043b8c2b50aea 0x2a62c085710152 0x204c40c8c291021) (w 0x1c1a2c0c663102a 0x398c678491b8316 0x25ee359800119ee 0xad43538c9318b1)) (q (w 0xe2c547497b92f6 0x9fc273497d86fa 0x1b5a1b4cc9706d2 0x26c34c88bd147e) (w 0xc240f8826117d6 0x248a273c2b30efe 0x7c43b48af9147e 0xc742c084e705ca))))) (q (q (q (q (w 0x259a273c333065e 0x213c42388411c82 0xccc0dc84e7102e 0x325c1b4836d063a) (w 0x259a1b4c18912f6 0x267454f44e790c2 0x9fc2e5866a8b03 0xda41b78373065e)) (q (w 0xda64bd8249192e 0x18d22e5c09b04c1 0xda6731866306d2 0x7b2335c39915ed) (w 0x25ec3538369056a 0x2b94312881c83db 0x31ec57f89dd1bc6 0xaa44bd8c9703e2))) (q (q (w 0x398c08b82eb03c6 0x2a40f68c95056a 0x7b600088168153 0x43318a191029) (w 0x2a42bc86b319ee 0x15062bc854086d3 0x2172312c44d0981 0x15041b4477f84de)) (q (w 0x7b43c243698152 0x2a6054857906d2 0x2a433182c71ced 0xda607e8c1c83db) (w 0x7b6054857103d9 0x15c40f687710151 0xcd455140a98152 0x49c11541ed8152)))) (q (q (q (w 0x2f9c18a806d0d4e 0x2a419a81ed056a 0xcd453182a6824f 0x24d2093c0a9024e) (w 0x2fdc19a855f04ae 0xb92153c0a9024e 0xa9c15a8be704ba 0x2a419a81270aea)) (q (w 0xa9e5738a6e824f 0x204a2a0c58f0e51 0x163e4238803092a 0x1fd23b8c43d15e5) (w 0x35cc0f6485d8af6 0x3422054c0a9066a 0x15e405441ed868e 0x2a60938571024e))) (q (q (w 0xc4a430c2b302c9 0x25f249ac2e504aa 0x5924bdc3890702 0x11947114165856e) (w 0x224415b81190b4e 0x223c73e489188a2 0x26761828c4e92fb 0x28663a086890dae)) (q (w 0x28fe7128e270e3d 0x1ee2547ca451329 0x2472551c7bd15f6 0x5a40624ad38152) (w 0x39454741698192 0x1ecc55187b6951f 0x2a8e054808506aa 0x28aa4bec97d1822))))))))) (q (q (q (q (q (q (q (q (w 0x2efc62c8b5504ba 0x2b9e68182b50d52 0xad43538aa718b1 0x2b9c4ac8dec95e7) (w 0x1a9c2d5495992fa 0x2bea15bc2b708a6 0x1edc3de87b90946 0x2141aa86dd0f66)) (q (w 0x2bca4bece8b0152 0x20450c8af782b2 0x28fc5738891123a 0x22464ac80a912fa) (w 0x146a4acccf50f6d 0x122c29c85010732 0x1ecc3dc87b5022e 0x256404283550f56))) (q (q (w 0x2a4551848f092a 0x1cca4bece8b1122 0x268c18a4aa3833a 0x2bcc0a886fe95cf) (w 0x2be638f87410322 0x1a0437b815115e5 0x2be657c81a7033a 0x24ec57b8d031b79)) (q (w 0x2af2448c89112fa 0x21dc3d9497d8996 0x2bee5a587a895ef 0x28c4586c6110989) (w 0xc5418d86a700e2 0x2f862bd8d829697 0x30a618b833d1b5d 0x28fc5f04c7f82b2)))) (q (q (q (w 0x29ec5a04be18152 0x2312653c1570636 0x3f408b87ab1862 0x31fa618c7b30492) (w 0xbac11487b103e2 0xb8c0f88ca698ff 0x30c463f87410566 0x25d468d87409863)) (q (w 0x30c45f04c7f867e 0xcf46654be18152 0x7c45a0800d1852 0xbac49d82a90396) (w 0x1b7408b848905ce 0x123c24a84a30f56 0x2a45f087a70f62 0x2f861148cb29683))) (q (q (w 0x22445698cf51681 0x2bea4acc0a912b2 0x2d2a569c69107ba 0x2d2e5698b41856a) (w 0x105a618c071152d 0x131424188d50862 0x329e04e83dd0992 0x3f43d387b11ada)) (q (w 0x47c0ac894d0d6e 0x33c636e84a30e82 0x2c15980e10d19 0x17fc3da4cf199e2) (w 0x33c46f687b915ee 0xacc0ab868c95ef 0x2bda681c00b19e3 0x5645a54af7947e))))) (q (q (q (q (w 0x2d2e08b810f0e82 0x131425382cf027d 0x11457d83dd1186 0x2b4c61883171852) (w 0x2d2c3d387b10e82 0x37b449d894d0d6e 0x55c3a04ad39696 0x1352569cad302b2)) (q (w 0x2bc27c83e702ba 0x1adc045842b0306 0x1ebc3d2808110aa 0x30a41138dae87cf) (w 0x2de40d88b4689ab 0xf9c22184d5008a 0x45c244874102b2 0x126c24f87ab1276))) (q (q (w 0x1c7c569848f092a 0x333a1f3c7b10c02 0xaa415a81cb044e 0xcfc18b83150566) (w 0x1c7c0c886ff093f 0x5346f848558f4e 0x2b4e38f81910dfe 0x2a457b83e710aa)) (q (w 0x1aaa1f3c9591122 0x2156627894d060a 0x1b8c57bc00f194d 0xc1437486d31306) (w 0x47c42a80fd189e 0x17fc37648558016 0x313c18286f11446 0x20442a8ded1cc6)))) (q (q (q (w 0x21561f3889112b2 0x215450c82b315cd 0x2041f3826d0152 0x55c50c485592b2) (w 0x204054885502b2 0x128c4ff485592b2 0x38dc3748af693ff 0x304436989ff1306)) (q (w 0x1b4c50880fd0946 0xe5a4ffc4a301fa 0x31a4508c3a11186 0x1ba437086d30886) (w 0x122c1cc84890946 0x27fc0ac848f1822 0x128c60888610dae 0x2564040889110aa))) (q (q (w 0xc6a370c0a9147e 0x89c34d46e99896 0x363a34dc317062a 0xf74511885598ce) (w 0x2c1f389590d22 0x1b8408b8b41111e 0x268c34d49ff9122 0x27fc6f6808104da)) (q (w 0x1a6e448895907ce 0xc5c18a82b30391 0x269c4d1c9a313ff 0x2041f3826d0d36) (w 0x28660ac869b92b2 0x3f46f68db70d0d 0x1a1434085d10302 0x1a6c0a28a1902ae)))))) (q (q (q (q (q (w 0xf743f2469b92b2 0x2d0439386911306 0x260e00580fd022e 0x2d1a50ccd991051) (w 0x135446a8afb8096 0x110c26f86351432 0x1c43488a9f098a 0x6f25a3c00b001e)) (q (w 0x13525a5cdbf1ac6 0x110c4948b4b1432 0x2fd45118dfb0912 0x37b47318b470636) (w 0x256404080a91306 0x123c37083e71122 0x34fa4c1c69b092a 0x4c4d14b47822e))) (q (q (w 0x9b44c18b4711ee 0x1b844ac808107ce 0x23da4c1c69b092a 0x260c0ac8b4702ae) (w 0x1a6e370869b092a 0x224437b8723093d 0xf9c34d819d034e 0x1b860a886f6893f)) (q (w 0x1b8437b814d0d01 0x1a6c0d3819d093e 0x132c5c343e787ce 0xc5a24fc071098a) (w 0xc14399849f1b66 0x2a43db88630dde 0xf74719449f87ce 0x45c5a087330d22)))) (q (q (q (w 0x1a6e005808101fa 0x1b864228deb1079 0x1b82431c5ff1079 0x256424f869b1bda) (w 0x127e1f388351122 0xc74563893b0ddd 0x127c344801313fe 0xf9c05487b712b2)) (q (w 0x1a6e0ab8688893f 0xf9c24f86e182b2 0x2a41f387b71546 0x18d42f28c4e87cf) (w 0x3c40d88138893f 0x23de6f7871e8bcb 0x260e07380e105cd 0x331c2658ae90b39))) (q (q (w 0x1ed420f85ff0a02 0x1ecc3dc857b0f52 0x8a418d82b5053e 0xbac08b86aa9347) (w 0x9d4130809b1872 0x2c563836304c6 0xc6c15a8317063a 0x286426a81f10452)) (q (w 0xad473189a30c6a 0x224405482290636 0x268e0ac83e712b2 0x19b2563c4450b4d) (w 0x18d44468ae98232 0x29ec19e8c0703e2 0x4c15989ff0636 0x223643b881d0d0a))))) (q (q (q (q (w 0x22425c3c1b102e5 0x268c1f38959111a 0x72c0e4831a911b 0x25ec6de4c29934e) (w 0x19b40f88c0692f7 0x285c51880e50a2a 0x1ed42ff87b89863 0xacc54782e29897)) (q (w 0x286460381f1092a 0x1a9c19e8c311bf6 0xacc4ff831b14f6 0x30c450c42e38026) (w 0x1a9c19e81f1180e 0x27fc336831b14f6 0xb8c08c80130566 0xf9c448888d1852))) (q (q (w 0x21dc34242e39346 0x1ecc4478bfc8cdb 0x2f0c054895910ee 0x256433680e101d2) (w 0x19b617189a307ce 0xe040e38d1d141d 0x1a92446c1cd142e 0x2234507c6870bfe)) (q (w 0x19b44c181450d02 0x1bda171c9a305c6 0x19b647b81a7033a 0x25d4446c19d0d01) (w 0x23de336833f18fe 0x260e3d4819d0e49 0x1cba4d1c4df0985 0x27fa547c7b3033a)))) (q (q (q (w 0x5344464bfd867e 0x22343a04ad395a6 0x23de00588f6911b 0x23dc614801317f9) (w 0x54c56948f78cda 0xb8c33688f702a7 0xb8e1f388910152 0xb8c41a895910ed)) (q (w 0xad4431884490ef 0x3652431c2290636 0xc6c353883d1862 0x27fc1598339067a) (w 0x21dc43186890026 0x1b8417183e71122 0xd4c31a42e385c6 0x398c15a8ae687cf))) (q (q (w 0x1e14136835307ce 0xb8c05487bb108e 0x223c0b28e6287cf 0x218e1aa873682cb) (w 0xb8c05487bb0c6a 0x22464f58e6290ef 0xf9e1f3822910ee 0x1a8443181650c69)) (q (w 0xb8c05487bb07ce 0x366c5a08af282cb 0x218e594878487cf 0x213c42583391861) (w 0x1a9c42085fd0bfe 0xc7418d823710c6 0x18b43ef89ff0566 0x1eec0b283e70d42))))))) (q (q (q (q (q (q (w 0x59617188470152 0x55c35043e782b2 0x5960b282e307ce 0x5941f3c19d0e6d) (w 0x59605482e30f76 0x1ecc3dc8c450f69 0x1c4005869085c7 0x21de56689fe90c7)) (q (w 0x269c4ff8863062d 0x2a448e863490c7 0x18d60b285751cc6 0x4fa47bc2cd171d) (w 0x18d24acc3bf0786 0x2d0434649ff95e6 0x18d44ff8acd856a 0x198c31ac1650aea))) (q (q (w 0x1a341598c2893ff 0x1bb42ff86f095a7 0x37ec244811715cf 0x25f424784950946) (w 0x18d405484c31896 0x20dc2ff883292fb 0x18a453c8dfa971f 0x70c3634a79887a)) (q (w 0x70c3654bfd8e62 0x27f45fe85ff0e6a 0x30a6241847f07a2 0x13ea5a5c4a71695) (w 0x31c5fe85ff1cce 0x161c6148b4b0376 0xe5c49485850b06 0x23244d38a790886)))) (q (q (q (w 0x2b9a53ccd8f1896 0x16142c18c291696 0x37ec22183971252 0x2e3c53c84950946) (w 0xc6c18e86b10c2a 0xf7426a8bf5062e 0x2b4c035807100ca 0x2044d380a91896)) (q (w 0x13fc262897d0c5a 0x18d44ff81651192 0x128c57d8ae68b07 0x1a4426a8a45091e) (w 0x286456987cb11aa 0x135c26f8635134e 0x25f42c184b913fe 0x2bca2c1c1650aea))) (q (q (w 0x5942ba8583159a 0x1ef426986fe8b07 0x18d64bd88b28b0b 0x1d043528cf51605) (w 0x2a40ab81590d0e 0xeca4bdce630b06 0x1254575497d92b2 0x247431a868101fa)) (q (w 0x285c0ac8ded0976 0x25ec35385830152 0x3a42d54635911e 0x113450b40e981ce) (w 0x25ec35380e90c6a 0x160e0b285750b06 0x6be0d781ad0d55 0x19b231ac3c30765))))) (q (q (q (q (w 0x22c457c497b82a6 0x19b451f82b51276 0xc7463788ac9163 0x27fe22a88631812) (w 0x12ac25383db1675 0x36a44c94a45801e 0xb9c1548a4516f2 0x1ee44ff8993822e)) (q (w 0x27fe03b8dbb0f62 0xc7419f84cb17d9 0x1cd422a88631812 0x27fc0ce872d1326) (w 0x225c44680771b76 0x160c3368189147e 0x24ec51f49938152 0x22c405485831326))) (q (q (w 0x19b40a980a90b06 0x1ec20a9c5830152 0x2e8a2c1c72d033a 0x46466f48b187a6) (w 0x27fe2df8ac69327 0x1a42522c99f163d 0x130253cc00b02b2 0xdf42424ac787b6)) (q (w 0xfb453b4acd8702 0xc746ef4ad38726 0x2bce227899495d7 0x146a563cac71439) (w 0xf7453c451b8a02 0x1aee4d786ba95f3 0x14724d7c28d180d 0x227c2fa451d853e)))) (q (q (q (w 0x2bee11f8082913f 0x105a581cb0506c9 0x2b3428244bd897a 0xef4242450590a2) (w 0x2d2e2ea879a877b 0x21224b9c9730f11 0x122a5f6c63f0c6e 0x211a016c02d0052)) (q (w 0x1ab231bc6370c72 0x1b3a356c199031e 0x17443f64bfd811a 0x177c3d94c298fea) (w 0x335c3944c318f12 0x1f9a0d5c1ab0dce 0x6743da49839306 0x31be3988c699022))) (q (q (w 0x1bfc36e818b0e3d 0x1b460ca86d098ff 0x210227bc01f09ed 0x7c54e4b4b9696) (w 0x329e0ce8b62953b 0x6bc37381a90d81 0x6be13789808353 0x331e3f685df0f1d)) (q (w 0x335e41985df0f35 0x34263998b630e51 0x346e41a85df0f39 0x213a4e9c9d306e5) (w 0x7c27c4bed97da 0x1b460c786d089f3 0x1ca268ec3a71115 0x19b43d68707031e)))))) (q (q (q (q (q (w 0x34f600f81808cdb 0x34fe07881110275 0x1cca6b6c0fd1a79 0x2d626b9c725083e) (w 0x19243db4b598236 0x177c3c94d938c8a 0x1f9c32087f49b2b 0x366614685909b2f)) (q (w 0x1ea26d0c1031a79 0x158c6cc4da39bca 0x1b4c0cf86f69b33 0x1fda0cfcc7f0da2) (w 0xd4c59446d19aba 0x18de31b8bec9653 0x2fb62fb85491ce5 0x31fe36281eb0d69))) (q (q (w 0xc5415882250245 0x7c0c14d5d862e 0x36a644c89aa8307 0x36b603b807d0455) (w 0x27243d989810f11 0x36566ca880e9b5f 0x36ce3f3863b0fed 0x7226dbc1450305)) (q (w 0xbdc4f14dbb8452 0x11742318a6693c7 0x20d40f5879c9b7f 0x38346bc88189bbb) (w 0x2a2600f8a889af3 0x13c26f0c0990305 0x68c3574de58206 0x368c3f341a38dee)))) (q (q (q (w 0x122c07e84f09b47 0xf9e1f388169bd7 0x1bb25c9cb930f25 0x82a6f2c7311bca) (w 0x37be19a8bdb0b1a 0x26ba6f8ca2d0d69 0x9fc09149af8526 0x7140368be69bff)) (q (w 0x7c0c087249c0b 0x68e35681a28303 0x1ab62ea85db1095 0x1ab43cf85cf0f41) (w 0x2e2408c81c89c1b 0x7c0c24e1385da 0x11d600f8474830b 0x61a27dc01f09f5))) (q (q (w 0x7c4434187803e 0x13ce00f84f2910f 0x11ea23cc01f08f1 0x7c23b447b803e) (w 0x101600f840488ef 0x100a203c01f080d 0x7c2044403803e 0x21c600f88708813)) (q (w 0x2af231ec01f0c79 0x7c4a64abd803e 0x2ffe00f8bfe929b 0x2d72562c01f1589) (w 0x7c0404b5d803e 0x2c0600f8b008103 0x3112557c01f155d 0x7c6264c45803e))))) (q (q (q (q (w 0x314600f8c50989b 0x28f259ac01f1669 0x7c51a4a3d803e 0x2df600f8b7c946b) (w 0x2511c01f1445 0x7c5264001803e 0x2a600f80a8949b 0x54a2a0c01f0a81)) (q (w 0x7c1714153803e 0x49e00f812685c7 0x127a0b2c01f02c9 0x7c54b449f803e) (w 0x211427a884c803f 0xe5a54bc6450c76 0x1f6c4148561162a 0x389651686ca9c2f))) (q (q (w 0xe5c46fc38311bd 0x23244fb85b90ac2 0x32fc35d871c9c4f 0x2da60f58b688d77) (w 0x389a65fc6bb0309 0x1022457c5b9115e 0x10f423d4e2d873a 0x100e1e984029c63)) (q (w 0x612719c39d08f5 0xf4c2024e3581fa 0x38ee1ce84789c6f 0x20471ec08b0309) (w 0x441978ad89c7f 0xb9c172853b023e 0x16cc645893715ca 0x343e68786be9c83)))) (q (q (q (w 0x32f2723c627049d 0x21c2724c2d50aee 0xb446fa4e4b8206 0x2d9c1b785f513de) (w 0x33e425682d5197a 0x21cc40a4df58d5a 0x122c07e8df70132 0x39243f985f70a4e)) (q (w 0x15e43c18cf9095a 0x1ee435682d5197a 0x33e2439c8291bea 0x313a6fac6ad114e) (w 0x37aa726c26d05ae 0x6246fb8df50a4e 0x18c42bc878310e6 0x39243f982d5197a))) (q (q (w 0x149e3568cf9095a 0x17d2335c66b080d 0x9d445546ad85a6 0x33e618e8b2890e7) (w 0x13c26f5c09910e1 0x12843454df58c62 0x188c27d44a1893a 0x18c431183649c9f)) (q (w 0x65c31881849ca3 0x39962bc80809cb3 0x205472c8e678132 0x40c72487f30c62) (w 0x32f46fb85270de2 0x2d8c40a452785aa 0x39660a28d3c9c93 0x3992738c0870309)))))))) (q (q (q (q (q (q (q (w 0x305c2fa4e779652 0x2fbe1f98bee982f 0x15145b38a010a69 0x39ee2bc8e629403) (w 0x399273ec5770fe5 0x19ac0c24e8b989e 0x9b43dc4e8f8c62 0x149c3cf86230002)) (q (w 0xf3c2fb4e91902a 0x3a4e0cd8184879f 0x1b2c749808b1cc9 0x3a4e49988150c62) (w 0x24cc3188e670fe5 0x386e2378e1a9ccf 0x1c445148a410a51 0x6240ce81910f72))) (q (q (w 0x149c3cf88151052 0x399a294c631030a 0x1cd474985291c36 0x14a660f846f08e6) (w 0x17da52ec11b14b9 0x30270dc2eb1516 0x2bdc4264e678376 0x17d42a38b70909b)) (q (w 0x2642034af78bee 0x3a4e2ba808096e3 0x277274ac19d0309 0x2dfc1668e979842) (w 0x20417584eb05ce 0x18c440a86230002 0x24ca74cc5270f3e 0x47324e9b8af2)))) (q (q (q (w 0x1ee431888150c46 0x275a74ec5270f3e 0x204168836d110e 0x1e7c31187b90002) (w 0x1bc440a86310a4e 0x123c74e8933095a 0x275c74b8a7093af 0x24cc254854f0be6)) (q (w 0x188c00080811d3a 0x1ee42bf8631102a 0x306a4ebc5270f3e 0x29545fb8c9f0af6) (w 0x404087db0232 0x17d431888150c46 0x2956293879f0bee 0x20417581f11d31))) (q (q (w 0x18c440a86230002 0x295274bc5270f3e 0x188c00080810af2 0x17d474b8631102a) (w 0x306252ac5270f3e 0x295460b8c1985a2 0x205431180010102 0x1ee42fa857f0c62)) (q (w 0x20474d85270f3e 0x18c440a86230002 0x2956293879f0f72 0xf5418485cb0371) (w 0xb9409983330236 0xdcc196893305d6 0x275c74e81f104fe 0x404087db14aa))))) (q (q (q (q (w 0x149c3cf86230f72 0x1ee22e5c631102a 0x149c3cf86230152 0x15d442245cb8b96) (w 0x1ee400080810b96 0x149c3cf86310c46 0x18c471a45cb902a 0x46434349d78e6a)) (q (w 0x305e3188e7094ab 0x98274bc41f10dd 0xed61148159076a 0x1cd451f8687182e) (w 0x3f408b811b0232 0x24cc2e5835d102a 0x305e293879f0af2 0x2dfc74cc15909a9))) (q (q (w 0xb9c2ba8e9d9052 0x305c17581f10af2 0x2f0a74fc5270f3e 0x7ec74f81c7165e) (w 0xbac3ed85791266 0x2cbe293879f182e 0x3a6c52ac11b14a9 0x5ea5e1c5270f3e)) (q (w 0x51438880770d5a 0xd8c69e831d02be 0x1b2c265827b13ba 0x3a5410b808d16c6) (w 0x188c74b848f0bee 0x67459782630c62 0x1fcc40a85cb0e6a 0x57e07e857b1786)))) (q (q (q (w 0xa24365808d13ad 0x15ec3f9815f108a 0x172c39a819d165e 0x9f4572415f902a) (w 0xbac0f882e71052 0x149c3cf815f165e 0x7c474e82e68513 0x57c275828905d6)) (q (w 0x71a144c5270f3e 0x7ec499828910c2 0x1f6c0af82eb09d6 0x153a0afc5270f3e) (w 0x9d436542898c56 0x275e0ce87348d5b 0x1fca0afc15f1cf5 0x275c40a4b2f89e2))) (q (q (w 0x15dc5974bc38b96 0x18c408b89330e6a 0x57c3c185270f3e 0x1fca597cbc301fa) (w 0x201449985771636 0x1e0a60bc15f0f06 0x2f0c07e815f1bea 0x20a42ad884c9beb)) (q (w 0x156e2b98845107e 0x14642ad86290aa9 0x3a4471e86cb049a 0x15cc41b883f108a) (w 0x1b46fa87f30aee 0x1e7c3188c1714aa 0x3f40af87830a4e 0x2cbc3788bc3043a)))))) (q (q (q (q (q (w 0x51418b45198e6a 0xd8c69e8555863a 0x3f42e586310c46 0x3a4439a85191786) (w 0x211228cc15f0f06 0x2643f985190ae6 0x61439a815f0f06 0x1cd45e180fd0c62)) (q (w 0x7410384128a33 0x94412780cf00b6 0x81e16181850306 0x3fc18385771c71) (w 0x1944332864b0cfa 0x149c3af87d9104e 0x18c4117874e8587 0x57c3c185270f3e))) (q (q (w 0x393c40a422f8a32 0x87432e82528827 0x1464293879f062e 0x57c3c181450132) (w 0x188c1b0831d0c62 0x156e31887f30b96 0x1952325c5711c71 0x19f432583070202)) (q (w 0x1f644138b390cca 0x149c3cf86310ebe 0x1e0c13282690a32 0xc1e2e580cf02be) (w 0x229c25685491795 0x212c37885711266 0x156c18382ff05fa 0x149c3cf863109e2)))) (q (q (q (w 0x1e0c04c85190b96 0x18c40c187f302be 0x1fcc0af87830132 0xd94103836285ff) (w 0x1d7c3ec8827040f 0x2642e586310c46 0xbfc3f9815f0f06 0x3a3a17fc7350ae6)) (q (w 0x2642948805091e 0xc1e39a815f0f06 0x14a62948e691009 0x18c4311849f09f5) (w 0x107c73e449f8c52 0xbfc42288150826 0x156e6d286688827 0x211440a841f060d))) (q (q (w 0x1fca183c41305fe 0x104c24783070a52 0xe8470d43078a32 0x1e7c24784138916) (w 0x398c17f85190a4e 0x1e7a294c3071266 0xbfc28c85270826 0x192e18389331cc6)) (q (w 0x1a2c01b80ef0255 0xb0c32f8e4f0852 0x8bc02c8659039e 0xbf418082eb03c6) (w 0x1f64413836506c6 0x1e7c31886230ebe 0xf8428c85cb0a4e 0x1bc44438091012a))))) (q (q (q (q (w 0xbfc4228e910a52 0x2db440a815f0f06 0x398c3ed88290c96 0x2ecc39a83071266) (w 0x1464293879f0c62 0x1e0c17f88451d22 0x12b4209403782be 0x1464293879f006e)) (q (w 0xc1c731893305fe 0xf0454582ea806f 0x12b402cc48b0bee 0x24cc02c8e6281df) (w 0x1e7c28c82ff060e 0x26410340598a4e 0x16424784fa8257 0x211401b87f3083e))) (q (q (w 0x275c40a862305fe 0x30a01bc8150b96 0xdc67d4059980a 0x4bc07b805882bf) (w 0x4be29b85b080b3 0x8be320849509e5 0xb0e0ba88590285 0x64437889970d95)) (q (w 0x1ee439a81970336 0x2f40be42ff93ae 0xc1e17f88148603 0x3702209c5f70151) (w 0x116c60444f3813a 0x20a406f8ab08a33 0xcac22a45278fb6 0xcae19f8c0902aa)))) (q (q (q (w 0x211228cc6630a32 0x15ec2b98783133a 0x1bc442583df060e 0x1f6c41483ed094e) (w 0x25da294c51913e6 0x2a430c879f0b5a 0x1bc429487b90692 0x212c4f983ed094e)) (q (w 0x123c01b87db1052 0x186a294c5190c42 0x14a45b683ed067e 0x198c28c87db1052) (w 0x14a60868dea8a33 0x149a28cc5191959 0x1c40bd83190596 0x3024656845b00ca))) (q (q (w 0x198c0a8833f0c06 0xd4c51143198a32 0xb2c09b80f88a33 0x18c0bd817908ce) (w 0x5440058317062a 0x4de45884c081f3 0x212a0bdc0991745 0xc1c0954467933a)) (q (w 0x1d7c310862d04da 0x1ee2095c8270fb2 0x13ea293c353135a 0xc0a2d8c41f0c8e) (w 0x60c402810b0a7e 0x1bc439a84a71a7a 0x212c2338711028a 0x20a459083191396))))))) (q (q (q (q (q (w 0x1d7c3ec88270fb6 0x149c22d8393071e 0x33ec23284630afe 0x11942318527006e) (w 0xbfe40a82ff0c8e 0xbfc422845b1969 0x2ca217fc39308c6 0x9b41034319864e)) (q (w 0x119e67b877e864f 0x149e3208a971095 0x20a44ee8ae517b9 0x1ecc6c687b68b97) (w 0xaf2325c5790aea 0x15e45da42bd8566 0x19562bd891c8ca3 0x1976159830f166d))) (q (q (w 0xb9232fc15717bd 0x2d5411486550cba 0x19f6337891d03e2 0x11ac247849918e1) (w 0x44c13086dd042e 0x1eac0f886310052 0x19bc32a87a90ca2 0x192a235c0fd123a)) (q (w 0xa0424cc6b7011a 0x1d040ac8c3904c2 0x2d5438f82bd08d6 0x19543d487ab03e2) (w 0xbac48e866f0cfa 0x11ae337891d03e2 0x21dc039817118f9 0x10141e98159098a)))) (q (q (q (w 0xa0435b808d0846 0x75438f87a704b6 0x15d43db857b0f52 0x96e48e866f0452) (w 0x1404318862d0b01 0x98403585790f66 0x1d043da822904b6 0x1ee4172829f10c2)) (q (w 0x7c4175811b16aa 0x96e337846b123a 0x9843db806b09cd 0x1ef41cf831d0aea) (w 0xc6c26a887705c2 0x1e9c3d881591ab2 0x8a4001825b0cde 0x982211c7b5123a))) (q (q (w 0x1eec61c857518be 0x10f42d685af0816 0x1ed4280859d0b36 0x32ec43b87bd073e) (w 0x18b43d3815909aa 0x2c00183fd0c62 0x32cc14f84eb0f66 0x247411487b90846)) (q (w 0x108e12d87b10cde 0x108c235c2b51965 0x108e337891d0452 0x7f449e86a7142d) (w 0x46c3a044e796aa 0xbac33744eb90c2 0x7ec49c87408b03 0x19bc48e84230b02))))) (q (q (q (q (w 0x98413d84988b03 0x1c7c3d88ae50cba 0x1d040fd80290f56 0x247433783fd0cbe) (w 0x197c3a081fb05ca 0x108c2c084e709d6 0x96c337891d07fa 0x7ec15981c684b7)) (q (w 0x2312211c2eb05ce 0x131212dccf704b6 0x2d041a7849982d6 0x125c47d44eb838a) (w 0x167624b8a4c8b03 0x1cda2d7c1f71401 0x944040464b93e2 0x100e20184c08ca3))) (q (q (w 0x195659886491991 0x364c40986470f59 0x19523a7c5730cfb 0x1dfe0ef81d903ba) (w 0x1e9e3e486490f4d 0x2fec30b833d0ca9 0x1eca3d8c5491176 0x1ed2414c80f0c92)) (q (w 0x1e2241bc8110c92 0xc5a426c7930c92 0x1aec23d4887867a 0x205432487b89163) (w 0x1ea432487e6918b 0x19243d749398e9e 0x1c453c47af9016 0x2d12500c22b13af)))) (q (q (q (w 0x243a511c5b90c1a 0x275c5dc4a558be6 0x22ec51185f293af 0xbaa511c90f0e9e) (w 0x22e40cf81451ada 0x83c50083171632 0x19f42ba862703aa 0x36da54bc8bb1426)) (q (w 0xc5c45c819f12d6 0x2a5c32a828f046a 0x16e45a28a130c22 0x1d3c45d8bfb14aa) (w 0x19f42ba8081121e 0x288c2c88a230c4e 0xe3c25883cb0952 0x288e33e890f071a))) (q (w 0x2a5e127801712b9 0x19544e48741040a 0x186c4d5823d02ae 0x1d3c3d288d50c06) (w 0x20dc3d787a70efe 0x158431385750102 0x1e9613188bb0cfa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,869295341987176495),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(15,7453178230496528367648),(16,70427603630808318149271692),(22,118761685377159),(25,1035937327380496551),(27,16241320050),(28,117112015798416),(40,1040449725517127830),(41,932356735578030214),(44,328070088644848200258050067685394326077580),(60,5050884557557899726109563908374667),(64,11677450286),(66,516126),(84,136352395354240),(105,34456821063449881121734662),(107,148112384208340102012529485600803426861523084094229770030329487432),(108,65289816489413132611166344),(109,134700644655253),(116,133605830647955),(118,64383048328715367900954771),(119,75264487744112170787610774),(121,8855401009271242760281),(124,990911227650875531),(144,117659959230615),(145,1026919683100868776),(147,1117019164378587264),(149,599200157689443801897040732191),(150,13556752411),(151,8596646656944328073263),(155,8117513191789357686798),(164,123615100178952994481725446),(165,139104865337501),(167,1094493471136932041),(169,74961887142613322904313953),(175,1089941486756053054),(178,74962256289190918019350625),(179,10335526995),(180,62871116281940435107168392),(189,355825057190502431),(191,941365585442832528),(192,7600409873226278322198),(193,279240771163602958),(194,279240771163570190),(195,279240221072211982),(207,105563586494497),(209,85771571175457),(212,83572547919905),(213,10201727009),(215,4169428061659701846030),(225,4722659249833927499793),(226,133603280740506),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(231,14905419600110310195234),(232,873791246241448070),(233,873793445264703622),(240,8412539555310954938488),(243,8523422700980447428758),(246,1139516820207960209),(247,10847144912192706764806),(256,1035927981531660455),(257,1035923583082487942),(259,174241188552267789527897747155278956322830),(260,139104530301141),(261,12953452717),(266,85771571437601),(273,95669055742099),(277,95669055742090),(279,544988887400505424),(280,16912924735),(281,100067303014454),(290,130302598029450),(301,12885426239),(324,8855486620552029077654),(333,1080969475564880016),(334,4243233079294842822703),(337,7564074890814469292171),(339,1035928531555983534),(341,100617462005907),(347,133606099312787),(349,1089971177462849682),(350,100616723685523),(352,9298023808193931870364),(353,37887237383846363645360515631344091272),(354,174245177351918909838624457204208132227138),(355,16174817343),(356,9335169527061702738093),(359,121508719665298),(363,35968457975834282608156703),(369,8929260065151424921662),(372,1094501165570572456),(383,76473487292155195501846575),(384,544756790596415182150296567953),(385,8194393095520625958989047787683869),(387,16241279009),(392,16308953223),(396,38690238422629056153649181),(403,174243349237365343327637454561544002330638),(405,9335142493367498866845),(406,106115489980585),(421,53199119357155448965939336),(422,136905506881717),(431,1026921331898515606),(435,1040456870530482326),(436,680086977596620831),(444,1040449725516685447),(451,14794739153262386675778),(461,127005875183751),(463,9298023808193931911324),(471,139104395731117),(472,1035941177416278150),(473,1035945575462789254),(474,6752301060729515131019),(475,891353100413998297987756130342),(477,12953559070),(478,972895731106586825),(487,136903694819465),(490,873796744135131270),(495,113263389532298),(499,136347495440417),(509,1080969473349263407),(511,1026935627563204762),(513,990907372111781958),(514,43985767317518),(515,43985767284750),(516,43435675926542),(517,8486470663288825241750),(519,133605831139506),(520,133605831139509),(521,1044953873759264896),(529,873798944769097866),(535,1089971177127100555),(543,436879402505281550),(544,1522279351851835410),(554,1089988771796639890),(563,508932599234945041),(564,1135041811104325811),(565,133602945089675),(566,117655731068958),(570,531473140380483654),(571,531473140380483606),(572,531473140380385302),(573,531472590289027094),(588,909831039383478426),(591,299617459219596615550576746528),(592,123314123386405014953541657),(594,1103514961828012178),(595,8412692696941886718105),(606,8154397743114857177230),(611,941305654340493343),(618,9335079422628663083147),(624,1135044008248533152),(627,1094475326510260362),(628,544988886527975456),(629,40379965826361470586604854062871691403),(630,463918595744325646),(631,26297051441430848226975769),(632,2914864812663677116438),(633,62871780292669494613074056),(634,139104932995265),(635,576514084792107040),(636,576514084792041504),(637,576514084523606048),(638,968391031765778567),(639,9335169527061703000269),(641,41210408780411559450621062945066844192),(642,73450766964290252902662348),(643,1982691),(644,125903880405126),(645,391843957598109727),(646,2203913),(652,549504033309073455),(653,517972787999858758),(654,6604479370572142665775),(656,62871263855890825760325768),(658,133606300901530),(659,1089977221353717857),(660,26297051454946046162239519),(664,8523418197380820164758),(665,1040449725516800150),(669,1026921331898507399),(670,1876088),(671,122406174417886809864421391),(672,648580474654162974),(678,1117024664621465768),(679,1080992019110232232),(681,37783396492999086156800060),(682,11409006619),(684,4169256924873861890073),(685,138851822311340741454767479436266256547874),(686,76473487377709849090875538),(687,76473708765688919074701489),(692,138554573168844),(693,9298240007363049431182),(694,131957301805228),(695,138554371711148),(704,4169401057656271274009),(705,125906967076897),(706,9298023790046486437952),(710,1139544862250991793),(711,1117024663345430617),(714,37178822911735627877507110),(715,4538425991329451671570),(718,38690238350583555736969241),(724,139104530219221),(727,616563963369094326633557729414),(728,4169401058206027358240),(729,16174817453),(730,297140974714950986839901093940),(731,1139544311555875029),(733,1121529913046376658),(739,1094501165570597038),(740,1117027414004367540),(741,76473487139010271941820530),(742,1135043461982617780),(754,5792966772361025167496),(755,119310837670039),(769,14765629579),(771,106114886009003),(773,10470162465),(786,133605428486346),(789,128107534688406),(791,134706416558269),(793,117657945587801),(794,1035945575395172486),(795,138555110064257),(798,563014832325402686),(805,1139543208419590174),(806,6604465837232600956950),(807,14499438098204019736582),(808,783660423244464142),(809,8154384215269987958920),(810,864790096045736065),(811,15089733908562725388294),(812,15089887040847405711394),(814,73147908220990753323966602),(815,113259832303754),(816,136905372786904),(817,16913416315),(818,14499591230488700059682),(819,14647165183078376472610),(820,138851822311333313209921278889463568990242),(821,7969961757748177854478),(822,12886179873),(823,12886392895),(824,62871706699349633019265160),(825,3350823),(826,122408351372412926619615298),(828,963869287847886934),(829,1080990368768385136),(830,16107700353),(831,12953403549),(832,80273610948638),(833,76473745663674070997852354),(834,1035908187906162790),(835,1089951383434608754),(836,1080944184179867760),(837,15052993570294320398402),(838,1139508573937811594),(839,1859791),(840,8929188013056690634891),(842,12507189738243388162054),(843,118761685434439),(844,702641815480746012),(845,1080949131982192752),(848,1116972981198831736),(849,139104932790453),(850,80273610948714),(851,1884387),(852,1859759),(854,8928872712701510950961),(856,136355885244595),(857,1135039060446134318),(861,117659959230487),(865,810742502202146832),(872,9298086840439994327101),(874,76473745632148873069215932),(875,684627416971264024),(876,851249056633938012),(879,76473745614115231361237145),(880,131951798304880),(884,6567734480320564944910),(892,136355885326525),(896,391843406298734618),(908,508960089509019662),(925,783706608773414958),(927,12215124031),(928,864771402066083904),(929,3579024168757156331537),(931,927821796849270862),(933,16980418748),(935,13893107841),(936,4464621029226963206169),(938,436896997308817433),(940,463919145969926223),(942,126455515504777),(944,436896998114123801),(946,103366039814316),(948,1135006073687965820),(950,64682143544355127275266065),(952,950326047667380249),(956,133602072543379),(958,66526426882078),(959,15369502849),(978,34065524349332582892551627541506850834),(979,13087801473),(983,12885958757),(984,75264635367615904592953473),(997,14161395859),(1044,126456723152998),(1051,12885958762),(1062,105565331136566),(1064,133605160050886),(1065,783705507583754289),(1066,599225243416754694206402527264),(1067,508960089509019718),(1068,1026942225639678146),(1069,16912400414),(1070,136351186878542),(1071,4353895526037841174575),(1072,14429905043),(1073,8929188005362055463046),(1074,783720353071489158),(1075,1117012018828288152),(1076,7637717743124333297803),(1077,4464634545523806371905),(1078,105565331505215),(1079,436897547735801887),(1080,292751570045681678),(1081,38689795484595755224915985),(1082,1080943081916342302),(1083,7158183477946310934662),(1084,1089992620221554834),(1085,1026940026280878283),(1086,8412670175645416308881),(1087,16980123808),(1088,3800308532600855978026),(1089,8412584592956965920913),(1090,4464621008333423632416),(1091,139099832139930),(1092,9335169527061367193780),(1093,8412683683694915035271),(1094,7084207325725359611937),(1095,136354878636151),(1096,9150620989090956525687),(1097,136353804632183),(1098,136354878374007),(1099,12886081569),(1100,1094481374092542086),(1101,4169256928722152669222),(1102,118211527385238),(1103,623997044361407791259945992392),(1104,1040450275608158358),(1105,100616656593031),(1106,139104596893867),(1107,136904768675993),(1108,1139547611231568050),(1109,4722659249833994616863),(1110,103914385932352),(1111,76473745663681218024767700),(1112,64684246648837511509065798),(1113,963850593868234838),(1114,132504104542368),(1115,9187383860203657265288),(1116,12885958686),(1117,16913006721),(1118,1134987379708313724),(1119,80273610948704),(1120,1139544862318100653),(1121,139102114128026),(1122,133053792919666),(1123,1802435),(1124,16980418780),(1125,1117005969500332110),(1126,963875885588340800),(1127,117659958960158),(1128,819735405792378934),(1129,9150548936445525671993),(1130,1139536064882999490),(1131,1117010367546597430),(1132,136905573982361),(1133,1121529912374952103),(1134,1116998272918749241),(1135,16376553667),(1136,136353804115998),(1137,134156727926962),(1138,136347428249630),(1139,139104933011672),(1140,1035927976296177703),(1141,12617859211),(1142,12953469101),(1143,16309330098),(1144,139101174382746),(1145,103366039658635),(1146,1135024762164027481),(1147,139102986346675),(1148,14430003350),(1149,508960090113040416),(1150,1116998272918937664),(1151,136351656632416),(1152,132504104698031),(1153,1139547611231699122),(1154,9298280537558256320614),(1155,1139547611231748312),(1156,16913465473),(1157,16644055070),(1158,16644964481),(1159,16644571265),(1160,136351656714294),(1161,1139543209829310624),(1162,103916131229862),(1163,120960373612683),(1164,1135007723424800798),(1165,702614320642777113),(1166,12886327359),(1167,9335147001364232749195),(1168,139102516641946),(1169,810742502202245148),(1170,63228831621216),(1171,4464503913093844484121),(1172,116560246309013),(1173,1139531665762648237),(1174,136354877939814),(1175,15369650290),(1176,216198623187427342),(1177,133056343752823),(1178,846777347206422703),(1179,2040037),(1180,12885958734),(1181,12282175635),(1182,116009685147786),(1183,131955691233424),(1184,88521089155216),(1185,6494024117452704669832),(1186,1049465171377447046),(1187,1035947225669755014),(1188,564565645425489045818807885974),(1189,106113073422369),(1190,508960090112655377),(1191,1135019269840666778),(1192,8412683687543608770754),(1193,6604483882421530288226),(1194,138554371571884),(1195,770149624295243790),(1196,905332936777318548),(1197,36876591452328371157786674),(1198,2170465435547780508135207559380998),(1199,1139547611231699127),(1200,1135044011537268916),(1201,797171222059466766),(1202,1116998267818156087),(1203,563012083009683516),(1204,79170139185167),(1205,113259361722383),(1206,131956832059439),(1207,6530723898583773839392),(1208,6973445756352803045408),(1209,9150449851754151936057),(1210,103365838348427),(1211,38690090871222504912248857),(1212,3800308532600788828174),(1213,864776349599670305),(1214,69521130730605173787492486),(1215,12215238719),(1216,463901001410535438),(1217,113262583201825),(1218,396364601467789343),(1219,864757652734271518),(1220,106115020071065),(1221,1116999922856960055),(1222,391843406298734606),(1223,9335079437474352136386),(1224,1117027414004408500),(1225,8966144558747664728211),(1226,14765670547),(1227,106113140924444),(1228,139104060407989),(1229,13892370462),(1230,4464621008332886638617),(1231,1103514963975757970),(1232,6604465837232668205094),(1233,139102315061402),(1234,1080977169931051089),(1235,1597594),(1236,53802881146522191408857120),(1237,97868213076106),(1238,139104597278913),(1239,8892357570357997478059),(1240,9039481123398356893752),(1241,626464157735033522699033706552),(1242,869293696008462448),(1243,134156727894231),(1244,972895730905194646),(1245,133605092835482),(1246,118211594215559),(1247,8412710711340798935190),(1248,7600923311624432263215),(1249,936862535503896711),(1250,1103501219409182857),(1251,968389382498336903),(1252,927847080649941007),(1253,9335079437474217869466),(1254,14094540954),(1255,806239998461861919),(1256,936862535705477262),(1257,1121515067424448672),(1258,7674777890846848172167),(1259,9335151512661381316779),(1260,601702334265841999153923293240),(1261,1099011915244781735),(1262,1089970077414260850),(1263,76473745663681218561597640),(1264,8597209675625951494338),(1265,4928942482911772913744474685235238),(1266,133602945056918),(1267,4169243409676329164814),(1268,529881862313000388621442007054),(1269,133602945089690),(1270,106114483306650),(1271,12953428128),(1272,1139547611097038878),(1273,9335169527061367455961),(1274,136905574113449),(1275,1139547611231781084),(1276,1121530462131003561),(1277,9039899997201130422428),(1278,7822338328240803946633),(1279,1139544310817661106),(1280,1089988769246183595),(1281,7895909108658951888924),(1282,133605160050838),(1283,133605831188693),(1284,133605831123098),(1285,118211594494102),(1286,6715398548333900587023),(1287,1089951383434608763),(1288,626466576583175281590834577562),(1289,139104463011997),(1290,3210012709596625584153),(1291,133605831098551),(1292,16242221179),(1293,1035941169831927838),(1294,120960373604556),(1295,139104060186717),(1296,4464404833902378024992),(1297,977395481839140993),(1298,1974335),(1299,8412584591307564245127),(1300,106115489833113),(1301,16443154602),(1302,2914864804417272758289),(1303,133605831123122),(1304,134156727894199),(1305,391843957598208031),(1306,2914864804417272725521),(1307,11409768509),(1308,1040450275608019079),(1309,127005270589486),(1310,292759816382890001),(1311,105563317608481),(1312,106114214789265),(1313,9298280542513910939817),(1314,626470808745917169124538679442),(1315,1035925232752582790),(1316,131957301878956),(1317,1135044011537260713),(1318,4722929486155286315037),(1319,100616656568455),(1320,12953297049),(1321,11946770579),(1322,134155989418113),(1323,544997684231815238),(1324,1085473623336894480),(1325,564559297937638673671957897362),(1326,972895730905047175),(1327,118761685926023),(1328,62870636635062723996123271),(1329,132504104698025),(1330,16712007769),(1331,69521204589670402503540930),(1332,12953428122),(1333,8855504605810728960144),(1334,623996742240588306150480822446),(1335,1035928531555958952),(1336,1135041812513890484),(1337,9187451391104967786566),(1338,15906521293),(1339,1089992070465749194),(1340,133055269912715),(1341,139100369076378),(1342,124806650757288),(1343,1089988771796639918),(1344,133605830877331),(1345,1121529913046130869),(1346,1121530463808970968),(1347,626472924513747514806054297794),(1348,247715023881977881),(1349,1080992019110232231),(1350,76171514204273412018700455),(1351,1035933474257379361),(1352,9298276039463033012434),(1353,38688024583653881836445721),(1354,544999334170386520),(1355,183770258590154780710643970632639219646478),(1356,14765211723),(1357,508950193568473105),(1358,995414823251222560),(1359,14094516363),(1360,1080943078694838302),(1361,1080925489730166817),(1362,1085495067303846033),(1363,1094498966547374234),(1364,7895891089862395895824),(1365,106114818744474),(1366,1040450275608510671),(1367,563014832191529022),(1369,4464404833902377828377),(1370,9150512881256066572303),(1371,4722659247085215547417),(1372,4353683833214512390166),(1373,4353868498943659786262),(1374,436899747295928352),(1375,4722803380417381130272),(1376,3578947591070816616470),(1377,508960090381549647),(1378,576527828351696951),(1379,120960373604491),(1380,1139543762806513837),(1381,123617277192009961460531234),(1382,14497276099),(1383,127005875159175),(1384,95669055742095),(1385,1090001416717254861),(1386,9335119967121279697070),(1387,9335043405927614398638),(1388,12617703571),(1389,133605092581515),(1390,819738705199775883),(1391,139104060408001),(1392,3210012722241076453390),(1393,98967590600734),(1394,1026921332368310440),(1395,133051108515864),(1396,118209782268051),(1397,6973445756351863447584),(1398,139101174210705),(1399,819754099772031039),(1400,36876591452328371157786706),(1401,14765711507),(1402,990907380434223279),(1403,75264524628593670587252930),(1404,133055269953675),(1405,918831641232777354),(1406,76471678813087315517464590),(1407,98967590600810),(1408,563003285641371677),(1409,614073271218727776875710906400),(1410,1116992773347090489),(1411,139104932921525),(1412,103366375325843),(1413,139104932823221),(1414,1139545409456677018),(1415,8855306445777454497936),(1416,4353949574183454040134),(1417,132504104575136),(1418,139104932790485),(1419,4353895520541424107599),(1420,1089974476131958954),(1421,3210089279036695240729),(1422,4353868498392762802201),(1423,1139544862251253964),(1424,626472924366137526820678467778),(1425,8117513196186397573151),(1426,14765604891),(1427,76473745632148872733720770),(1428,4722875425365692899360),(1429,698105774689484831),(1430,4612230989720588820512),(1432,864790096045736000),(1433,133605092352135),(1434,436899747295928349),(1435,8929188015255713890442),(1437,1026931779137937562),(1438,130305953980587),(1439,12148097178),(1441,1135041812513849533),(1442,8929215041255417430220),(1443,6752197464743073595478),(1444,1089992070465708237),(1445,136351656632426),(1446,824256599484997767),(1447,139101174317210),(1448,1089975025887764626),(1449,12617924765),(1450,16308953254),(1451,1089971176791556242),(1452,972895730502393991),(1453,819754099772031030),(1454,563003285104230429),(1455,1026942224498704541),(1456,4464643554371925901368),(1457,508960090381475872),(1458,1139544862318362829),(1459,136904701575337),(1460,4353895502396998934550),(1461,136905372664009),(1462,9187505488733838868674),(1463,1040450275608289415),(1464,360331405596942367),(1465,9187505488733100589209),(1466,8116959251233207746591),(1467,66801121378416405469405320),(1468,7969754636150751019153),(1469,121509659508906),(1470,220377507796802436481744510990),(1471,76171514204273412018692263),(1472,133605160050823),(1473,824256600088977543),(1474,8966135533403448066102),(1475,56825306493165181198278796),(1476,968374537145409671),(1477,133605831155925),(1478,9187564044322335940742),(1479,133056343007334),(1480,103365838479507),(1481,100059920646177),(1482,106113610686494),(1483,69521204585161304847884436),(1484,76171477310785264599040050),(1485,76473708738656327737770163),(1486,106115020095645),(1487,139101174382762),(1488,29319661214942041525706777),(1489,355825057190371342),(1490,133603280502931),(1491,9335043381186522153107),(1492,7121294492848293650486),(1493,7637771781922016583734),(1494,136905506963637),(1495,12617859219),(1496,13557530771),(1497,6752183905009883537422),(1499,9335142472474495918250),(1500,1139544858761191562),(1501,1139527816330961034),(1502,9298280528218313646259),(1503,1099011912761753775),(1504,4612194978516896579613),(1506,73450730012249808406995078),(1507,115462546604170),(1508,927839939864977546),(1510,103364428947595),(1511,1974499),(1512,963870387493060671),(1513,1139547611231781052),(1514,7600878270131204579382),(1515,8486321992267675230262),(1516,12953493664),(1517,1139544862250991788),(1518,139100369076394),(1520,11946811531),(1521,131953610063935),(1522,7969961829223346929810),(1523,133603280740522),(1524,6494042137350181625991),(1525,788223404620783751),(1526,75264524637600868633862318),(1527,76472970747287942341345468),(1528,1121530463741853863),(1529,65289410570967669760229521),(1530,16979935389),(1531,16980123824),(1532,1139532212565377168),(1533,139104932954293),(1534,9297807599670978142223),(1535,68727597850686),(1536,136905372663977),(1537,139104395731113),(1538,8892357580805304238225),(1539,1026919682631098536),(1540,14765670557),(1541,1044888445837303838),(1542,15368659031),(1543,136349643120727),(1544,136353804386393),(1545,106114617516192),(1546,7896134288640320413774),(1548,1103488023725990055),(1549,70428415467721786926940354),(1550,355810211233259542),(1551,1089954680358510679),(1552,139101174358189),(1553,927840490828922958),(1554,3800466176182080118798),(1555,8486430115490425069607),(1556,1117019165250478158),(1557,1085473625149415454),(1558,1012654900665982928595003260938),(1559,616555801939071663091001532552),(1560,1035933479626268736),(1561,8928778133259636375584),(1562,963875885588070463),(1563,14094123101),(1565,8855364996965891448886),(1566,918845935957803149),(1567,7121262966551994310710),(1568,7969808679346547925128),(1569,927841582420713487),(1570,576523981403512894),(1571,106114214731921),(1572,4612235521361185693788),(1573,133053792870464),(1574,544988887132012576),(1575,508942495779250208),(1576,576523981403381822),(1577,131957301805227),(1578,1117027411990945981),(1579,138548935098401),(1580,9298276039463032750258),(1581,9298194954321929101383),(1582,12282093703),(1583,9187577558970112794791),(1584,1026919682631073959),(1585,1067478468093370536),(1586,9187577558970112794774),(1587,4722875442959758254112),(1588,105560230076447),(1589,508955141706350622),(1590,216198623187427345),(1591,12885770273),(1593,927820695659610193),(1594,576527830633734206),(1595,12953550881),(1596,9150675058121249792105),(1597,1116991675178483832),(1599,8486322008206566809616),(1600,9150688575523980214422),(1601,139104933011688),(1602,995384038738034832),(1603,9335151504963860447420),(1604,103365502689419),(1605,1121529364297031849),(1606,783706608773414975),(1607,8412526040113757872262),(1608,9335079428127026675880),(1609,106115154485422),(1610,118209782366361),(1611,12953444525),(1612,139104395952301),(1613,69518621698681124309262435),(1614,990911229328998604),(1615,1135041812513841332),(1616,9335133471322622247056),(1617,869298093920968871),(1618,869295345544585383),(1619,4169401060405050613791),(1620,4612194984015327404061),(1621,100067302817846),(1622,14765605021),(1623,8929070908473007734847),(1624,134156727804079),(1627,824256599686299783),(1628,139104597409985),(1629,8412539549813128274074),(1630,133056343490679),(1631,64684246648806721492082702),(1632,6457018031068129869854),(1633,8006783227888810475654),(1634,9335174029561080225960),(1635,1035941176207663182),(1636,98967590600800),(1637,9335169510015715664027),(1638,9335151513211942437019),(1639,76473708765688919074701484),(1640,139101174358187),(1641,599232496750288936749274382366),(1642,16711819465),(1643,126456051982442),(1644,8117499738170718306438),(1645,1035926881885814886),(1646,9150620988537844391975),(1647,1094500068206264470),(1648,133606300901577),(1649,133605092892873),(1650,97318457401482),(1651,139104530219189),(1652,299617156619161784526542594073),(1653,6530723898583639392287),(1654,1026921331898368135),(1655,355810761995763743),(1656,1139511322716823690),(1657,8412710711340395880598),(1658,532543),(1659,516143),(1660,6973445782741283364896),(1661,70376932425790),(1662,16711983320),(1663,1035911484024561697),(1664,869298093920878737),(1665,139100503261331),(1666,79173226815504),(1667,124806113878154),(1668,1080914493405659166),(1669,1116998823144915064),(1670,1085497266528452713),(1671,963849490866233359),(1672,1010193227901060127682560852034),(1673,123315045737123898500644930),(1674,529896674458371435459724976214),(1675,103366240977043),(1676,963856642323038294),(1677,1080990366620901488),(1678,8412683683695116361863),(1679,136905574195431),(1680,117660629778465),(1681,8006850760438381666336),(1682,117659489140822),(1683,64683139596477515096645646),(1684,106114684526745),(1685,7896075754493575372886),(1686,792729753094307879),(1687,3579024164908865626129),(1688,1121530463808848041),(1689,1139547611231649980),(1690,9335174027911947329752),(1691,1089998668676251814),(1692,8892294512816187121750),(1693,873798945037435014),(1694,279240771163602966),(1695,65289927079803932852248712),(1696,9335174029558261653676),(1697,76473598089713781719760982),(1698,136904701452441),(1699,64680704545181797533999146),(1700,977343248056573984),(1701,995357646566055968),(1702,76473487377727443424665746),(1703,355820107844632593),(1704,38690090632502035968614432),(1705,9150404801458388541468),(1706,6752197464743073595422),(1707,8412539549813128274059),(1708,1026921331764297885),(1709,9298023803246062305434),(1710,8966144543903720997018),(1711,8854914590273574658080),(1712,3800470679781707800623),(1713,7969754632302258978961),(1714,806192165813674015),(1715,3210089283435748392991),(1716,1117025762320244814),(1717,138548129783824),(1718,680077630741143578),(1719,644062579161038879),(1720,614061784394123961498654203919),(1721,1080977166776803358),(1722,8389615712),(1723,1135007169910759478),(1724,16913399937),(1725,126456051982423),(1726,1121530462466654360),(1727,72542264228618128427761696),(1728,1089977225380692082),(1729,62266763768837797078106144),(1730,1135044011536818345),(1731,626470506071704371203474423965),(1732,139100905865312),(1733,8892357563211104788625),(1735,133054732394574),(1736,55009666959184381127950367),(1738,126456051982432),(1739,136353267327054),(1740,9335137996364538454189),(1741,136355683197048),(1742,846772399001256074),(1743,117660630130774),(1744,2287643980713756409881),(1745,927847086824210465),(1747,133606166421673),(1748,8965991413818399473798),(1749,103365704106123),(1750,783720353943920781),(1751,69520835551190734189494319),(1752,113260100632654),(1753,138552290582606),(1754,1103507265045233832),(1755,698092029250625550),(1756,8707655931444491026493),(1757,873794546454118534),(1758,873798942822842502),(1759,69521389057112788866498754),(1760,62870046285209169762017416),(1761,69517699032671230961770526),(1762,16241352734),(1763,66800826302568819349110920),(1764,69822624243699284918288522),(1765,138554572234864),(1766,133603280724122),(1767,126456924520550),(1768,103915124400158),(1769,1135039061318017102),(1770,4624926718783162843926515575586956),(1771,7896057738446536679510),(1772,9150512902143969075257),(1773,126458199982199),(1774,8855473083357954695207),(1775,4722659249833994739744),(1776,2914864812663677116442),(1777,1080962878159519856),(1778,45943092210917994177880096),(1779,1139547611231821993),(1780,136905507012789),(1781,2914878323462559227926),(1782,16308953238),(1783,139104597442753),(1784,450653698544249363225538453530),(1785,1026919682966642856),(1787,133053121749022),(1788,126456051982451),(1789,133055269265494),(1790,1094475325906215047),(1791,68915892971992665942253740),(1792,599219805243071465473672863758),(1793,869262905857409130),(1794,133603280740491),(1795,1139544862251032757),(1796,8412562073309226041512),(1797,1094498966950027442),(1798,136355683680375),(1799,16912441374),(1800,1080963428250927248),(1801,532372856547274895651708911754),(1802,126451824091242),(1803,626472924439983059257326633074),(1804,3542130680610878251046),(1806,9335147007960497430700),(1807,106114483224721),(1808,432393396674625562),(1809,9150553451042148909206),(1810,599206504549843646964813783066),(1811,76473745663681218024734920),(1812,1117024661198004336),(1813,1035927980054863896),(1814,463918595677175822),(1815,85772108308513),(1816,950324398400258070),(1817,4353895519991332724758),(1818,680077630741143566),(1819,111605799575566),(1821,4353895520541424082966),(1822,2287607951916737413137),(1823,6419746178422087532561),(1824,75264561580627512442413208),(1825,9298086840441269624910),(1826,9298122867041077305433),(1827,580990743364321294),(1828,8928737604161524850720),(1829,2398324445156013711374),(1830,294663884419202946561789394975),(1832,535964093543481376),(1833,106114483200145),(1834,8486371572000851640494),(1835,15503065118),(1836,698092029250625558),(1837,9298276039463033053394),(1838,70126220951343373172916375),(1839,9187564012985918996616),(1840,1117012018358452376),(1841,136355684073591),(1842,15502655534),(1843,475422173577717847109814812808),(1844,1040450275608486038),(1845,136354944974926),(1846,1139516820879147158),(1847,130306893521050),(1848,644048833722179606),(1849,75264524637588223578980520),(1850,626471412766082598472466792598),(1851,69820188958170200666505248),(1852,73148867037304135663345696),(1855,133056342974570),(1856,1117024656970113136),(1857,1117025764601946224),(1858,1080990362393010288),(1859,1090003066655006832),(1860,1089997567486255182),(1861,8522904704549994823712),(1862,1135033558257033331),(1865,16173744174),(1867,4169401058206027358239),(1868,1139536062332600459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa540e8896b152d 0x26ac6c48157040a 0x1f1c46a86030c36 0xa9415087a50c92) (w 0x1ebc3d3877f0e9e 0x98c45d8561106e 0x189c33e85750102 0x1884153884d0b36)) (q (w 0x20a428085750c46 0x254c33e88370ae2 0x23142b085010b22 0x170c2dc85ef072e) (w 0x188c31085ad0b8a 0x1e9c3bf890f1176 0x19f441b85711052 0x162c52a47a59446))) (q (q (w 0x1ec42c847af8cfa 0x32723d8c67d121e 0x1ec42b0839708c6 0x22ec51187a50f5e) (w 0x19f43d3877f0e9e 0x30142198c9c88c7 0x118c42c867d0e9e 0x2bc23d2c77f0f4e)) (q (w 0x185441b843d0b5a 0x5fc31186210982 0x389c462843907e6 0x22ec33e874f0072) (w 0x15c44148039921e 0x1e9c42c867d0f4a 0x5fe23183c50efe 0x273221ccb0512e5)))) (q (q (q (w 0x148c35344638616 0x1ebe56687c48f4b 0x1ec65428c1b0be1 0x20da426c5611439) (w 0xe42c8495395e2 0x186c2b8823d1052 0x22ec1c684db154a 0x22e404c8e928073)) (q (w 0x16424b9c67d0c4e 0x2dac1cb4a239a6a 0x1e9c3bf84db09ae 0x22ec0bf867d121e) (w 0xe3c4578b448eff 0x1dfc45d874f071a 0x1e9e33e817f121e 0x170c2b18039072d))) (q (q (w 0x231c58385f10caa 0x300445d877f1192 0xe633e817f121e 0x277c4628b11106d) (w 0x1e9c01c8537026e 0x11bc2b88829073a 0x25cc487867d0c46 0x22e445d877f1192)) (q (w 0x19560bf85f48073 0x306c414843d12a5 0x188c31085f70cc2 0x5fc463867d0e9e) (w 0x19542dc88c50b5a 0x22ec3bf80391b3e 0x6543d64039921e 0xe449c417f947e))))) (q (q (q (q (w 0x195604581828073 0x130a33ec03919f5 0x434446874f9cb2 0x22cc46888bf08aa) (w 0x17fc67d466f8cde 0x1e9e67a825a8eff 0x20a640a85ff1021 0x29ba41bc86d0101)) (q (w 0x1fbc280859b053e 0x16e474487f30aea 0x30043f685f50b5a 0x15c42fa85b91b1e) (w 0xd4467d486d8ae6 0x21b43c78cc70f52 0x22be01c85710ae6 0x15cc45788e71b1d))) (q (q (w 0x22e60ca8ab6915f 0x153245dc35319f5 0x37643d448c5842e 0x23263d38cfa918f) (w 0x322487c7a70cf9 0x345a49cc09f0076 0x2f624a9c8b31a32 0x290433c49738312)) (q (w 0x34840c48e1f12e6 0x2956199831692e7 0x1afc3fc819b0e4d 0x132c55e497392e6) (w 0x200c69c80ca950b 0x25cc0438182952f 0x2ac619d8dd6954b 0x4ea05bc0b71ba9)))) (q (q (q (w 0x1c9c39f89731c6a 0x4940a04ab7810e 0x6c40228ab701e2 0x2adc0148140956f) (w 0x81a55bc0450362 0x25cc3e187490ff6 0xe40d8873f15e3 0x12ca582ca510f56)) (q (w 0x86c1e5813901ee 0x200c72f80450362 0x1dd4582826304da 0x11404f80290056) (w 0x2c160438a510f56 0x32c02f85750155 0x3dc602405f8ae6 0x1f1402f81b1016e))) (q (q (w 0x55402281b10ffa 0x17e3938ab7160a 0x1ffc2bc83270ee9 0x1d243fd85ed0a72) (w 0x224c46989730f86 0x1f1403f8b73100e 0xe40d8873f0ffa 0x123c0438a510f56)) (q (w 0x17c4018727156e 0x17c26380ca80bf 0x1eac02287f90362 0x1c9c55b848f14a2) (w 0xa04103877480bf 0x1fec043805f04c6 0x1cfc4b987c30e92 0x29443d580390362)))))) (q (q (q (q (q (w 0x2dcc281405f8e4e 0x13ec20c80c300fe 0x1cfc4b987fd0f8a 0xe402287f90362) (w 0x98c02f8a510f56 0x313c2fb88d2816f 0x2dc193c7ab12e6 0x294414082170eea)) (q (w 0x140e26380c8816f 0x1143fc81b1016e 0x17c3938a510f56 0x200c69c8502816f) (w 0x75c3fc81b1016e 0x1c9c52887ab008a 0x6c40a140b780be 0x140e05b848f008a))) (q (q (w 0x30410d807f13c1 0x85c193877493c3 0x49401789e10502 0x1f1460288030282) (w 0x11452881b10ffa 0x3dc05b848f00be 0xf42193c50301e2 0x7441cb8ab78062)) (q (w 0x85c03b807f0282 0x3c419380c90186 0x2dc247850301ee 0x6c43fe87c500be) (w 0x2a74620405f808a 0x200c5b187e4816f 0x140e602832790fa 0xfac1cb80470186)))) (q (q (q (w 0x132c459822700e6 0x5cc0bc80f701e2 0x25cc3fe87c500fa 0x55402f8ab10ff2) (w 0x1dc4a94b058362 0x55433c80f502e6 0x2c1402f8ab10362 0x201c32080b692a7)) (q (w 0xfe403e8679185e 0x25cc3e2817702e6 0x55402f8ab10ff2 0x2de4a9803b0362) (w 0x30c02c84cb064d 0x3d433c807d02f2 0x1ff43e280b701ee 0x17c55887f912e6))) (q (q (w 0x254c01d81b102aa 0x30c265850280b3 0x3d433c807d02f2 0x25cc3fe87c501ee) (w 0x190454e40b78362 0x4ec1fc8b73100e 0x16405b817702e6 0x1ff43e289530076)) (q (w 0x17c55887f912e6 0x38d202cc1b102aa 0x1c9c0d8873f12e6 0x4e205bc059010e) (w 0x2ac40d881730166 0x2ce05b805900be 0x13e420c841f152d 0x25cc01d80a10fca))))) (q (q (q (q (w 0x2845e688b28143 0x5e42658e530072 0x3c407a867900fa 0x2ac402c81550166) (w 0x1660d887f900be 0x17e40085e10f35 0x1f92050c2d71ca1 0x25cc05080b38aee)) (q (w 0x2de39387911bb6 0x21ba09dc42b09f1 0x5146ae417794ca 0x2dc73242d79a7a) (w 0x13c205bcddb0c62 0x25cc63343278d76 0x188c2b888030ff2 0x376c2bb87e5091e))) (q (q (w 0x19e21fcc8930bee 0x1c9a281c32f0662 0x22ce31889731bc2 0x51418b821d1a8d) (w 0x15e431880811166 0xfe42a280b30a06 0x2dc3d588931bb6 0x6dc19383ba816f)) (q (w 0x1eac35f837306da 0x15dc136826f0fca 0x25cc04085711006 0x376c05b82630c62) (w 0x33ea05bcddb0af2 0x18e467d43278bfa 0x22ce557880887f3 0x2ca43d54953866a)))) (q (q (q (w 0x1dd440089530072 0x25cc18e857917a2 0x191409d4953816e 0x239c5b98d7c94cb) (w 0x16e43fe87c5152f 0x20246998bd307ee 0x2dc5e88801155e 0x33ea4a9c57912a6)) (q (w 0x201c31f8a9d816e 0x8c440085fd12a6 0x15e45e84ab19012 0x1c9c4b98cbe960b) (w 0x9bc57e81829623 0x26458881b70d7e 0x25cc39385770fca 0x2ac458285790eea))) (q (q (w 0x2ac6558833506de 0x1eac58289731d15 0x254e4a98ab111a6 0xdba45cc26d1171) (w 0x239a281c2910a06 0x25cc6274ab196e6 0x73c1918b2895fb 0x34f2191c6450a7e)) (q (w 0xbbc19181470212 0x1643828afd05e6 0x1fec3d588b90dca 0x2f444b987c30e92) (w 0x1c9c68786450f22 0x140c1b940598eea 0xc8e0a38a888213 0x1f0c3fd895d1001))))))) (q (q (q (q (q (q (w 0x14fc0e78267049a 0x1fec17882f90646 0x2540f587c30e92 0x6dc37281b50e0a) (w 0x6dc35d82dd0212 0x1c9c68780590212 0x1e440f58bd1016e 0x260202cc7f90eea)) (q (w 0x1dd43c887ab04da 0x6dc693872684cf 0x1e4413381090ff2 0x7ac02c89e900b2) (w 0x1663ba8bd10f22 0x1aec528876d0e09 0x1c9c5e88973030a 0x99e3ba8d0f0d7e))) (q (q (w 0x2fdc19a8e111c01 0x343c13782671012 0x1dd45e8857f0d7e 0x99e02c87ff12a6) (w 0xcd418a82cd1c0d 0xa4414586791cb2 0xbc62bf897317ee 0x127404a81491a21)) (q (w 0x61469e84f90772 0xbc440484d3149a 0x1b9435d86450e0a 0x4240db87f9036a) (w 0x1f0c3a487fb04ce 0x1c9c3ba8bd112e6 0xbd455886e48213 0x1ff43c887c511a6)))) (q (q (q (w 0x2f4457842678f56 0x1eac13680390e4e 0x2c82084c7750212 0xbc626b8393071e) (w 0x25cc2658b630ff1 0xc8e07582ba85f3 0x1dd408480990165 0x16602c87ff0e4e)) (q (w 0x9cc13885970bd1 0x240c403853906ca 0x20144b9829f01a2 0x200435385fd1012) (w 0x33ec16c82dd0ffe 0x202469188e68167 0x1f944008cfb0bfa 0x254c05988d30af6))) (q (q (w 0x2dc3c88973100a 0x1eac61a803900b2 0x3466fd8cfa8167 0x30d401c8109816e) (w 0x2a72059c0b30b26 0x1fe2138c8010bfe 0xd6439342738c8a 0x202224ec79105b3)) (q (w 0x9c2281c3351a2a 0x9c63c8827305b2 0xdb413c8d430b19 0x25cc3b6832d1012) (w 0xa141b642d98afe 0xb5a2cbc0b300b2 0x34ac35d8727065a 0x165c35f82d90e0a))))) (q (q (q (q (w 0x16440287fd12e6 0x140c0598271093a 0x2ce3fc80b31002 0x1c9c1ac81451549) (w 0xcb460342718f22 0x1ff45ed85c105af 0x16418982250afe 0xd6440080b71166)) (q (w 0x98216cc7910e4e 0xc3c07382b114b6 0x1643fe87c505b2 0x2ce13880b303c6) (w 0x2cc138c27301a1 0x2dc3c8872706b2 0x1ff41968d5c8167 0xb5a059c0590166))) (q (q (w 0x9ce1128bdb059a 0x127405b80b304e1 0x2cc19a82308167 0x202431c85fd19f6) (w 0x2dc40080b3066a 0x9c60ed8d408167 0x15ec3f282f91365 0x1eac4b98361063a)) (q (w 0x14e467d85fd1012 0x30d406889530ffe 0x16405b80b30072 0x2c7c1858e6e85af) (w 0xb662dc8d3313ee 0x240c2bd87e505f2 0x20242bf82d7100e 0x254c3538cfb0bfa)))) (q (q (q (w 0x2cc01c8c3501a2 0xb6202cc059016e 0x234c133890309b6 0x254c40486a700b2) (w 0x2dc67d80d10bfa 0x2cc61a80390afe 0x28ac30b40599002 0x16469240b38672)) (q (w 0x347c538866081a3 0xb5e17b8a2084cf 0x4260688bd10211 0x1fe216cc63b0ff1) (w 0x202427a88070c82 0xe402c880305b2 0x300c40141098212 0x200a17cc67900b2))) (q (q (w 0x169a24ec059075e 0x29ec281c9ad0976 0xbe42cbc2b10b82 0x234a17cc109093a) (w 0x42402c88031bce 0x26843b2449d85f2 0x25c461a80b70f22 0x339c0f58679093a)) (q (w 0x1dd42b88bcf0ffe 0x200c3c8897301a2 0x30d401c810900b2 0x16aa068c2f90f56) (w 0x268424ec3150976 0x15c45e787ff03d6 0x2f4c30d877511a6 0x34419e85630aea)))))) (q (q (q (q (q (w 0x16440180b70f22 0x34617c8c350212 0x15d44008bd1064d 0x34440482d9016e) (w 0x1d9202cc0591006 0xac40ed8bcf1c16 0x1244249868a816f 0x113c22682ba81a3)) (q (w 0xb6631d8a4c8213 0x13d43d142f98f46 0x1afe0c187328bd3 0x2ebc372c1590d11) (w 0x1c160fd87d710ee 0x21dc38282290d35 0x378a382c1fb0fae 0x1c143a4c339067a))) (q (q (w 0x20941af470583e2 0xc2c173435f83e2 0x211431e88488edb 0x1db44f587a71d0e) (w 0xd7c19882370f6e 0x21da1afc70503fa 0x18f61af81fb0fae 0x7ec31e80e70dc9)) (q (w 0x5340a886888dcb 0x89437283128e0b 0x23cc34d46e586be 0x7c441286e515ca) (w 0xd7e0fd863d06be 0xbaa31ecca31611 0x56443b435f86be 0x1b9648680a88d37)))) (q (q (q (w 0x6122afc55f1731 0x63c69e476d832a 0x1ccc3db87a70eeb 0xcbc4768de28f23) (w 0x7ec382870f0f22 0xc6c0a282e503e2 0x18da382c35f01fa 0x2322093c127066a)) (q (w 0x211441e85ff1d06 0xad42bc81270072 0x296c3c841278e0a 0x25d4033870f04c2) (w 0x51418988250fae 0x157c1304637862e 0x15e431b83d50052 0x2f9c14f82a905c2))) (q (q (w 0x1f5c15e81270626 0x139a093c35f01fa 0x46c59b44e78452 0xb9415983d5061e) (w 0x8a4273857b04ba 0x49e1af87d7024e 0x140471d848f14e5 0xaf4344425d873a)) (q (w 0x157e1af831109ce 0x157c41e877f1089 0x46408d86888e0b 0xe43d387048eff) (w 0xd7c3bf88030bb2 0x378a2afc55f108a 0x7c462f863d05a2 0x1f5c1ea868905ca))))) (q (q (q (q (w 0x18f60938c9706be 0x296c196830904c1 0xa417282a915ca 0x325c31e8005005e) (w 0x157c1af88250fae 0x18f62ff895a8abf 0x211441a8e87107a 0x2d542d682e5053e)) (q (w 0x1e9c0cc81848e0b 0x6e23c8c7330f6e 0x1e4419983730266 0x984043809b0d92) (w 0x1c142fa85f3042e 0x8a41af80fd0af2 0x39c2382c1270abe 0x1edc3d38261031e))) (q (q (w 0x32ec64b823d0e1e 0x2094185870515ca 0x157c114835f01fa 0x18da382c2e50e66) (w 0x3f438282290016 0xb94154855f06be 0x5443ba870e8c6f 0x8a407e831b028a)) (q (w 0xd7c17087330abe 0xd7e3d387b70c6e 0x325c62f8a2b1bc5 0x8a431b81f106be) (w 0x1c4a093c1270abe 0x212a1afc7bb031e 0x157e3cf87b9110a 0x130a31bc44d1979)))) (q (q (q (w 0x1e4618a87058df2 0x15be12186130add 0x184e12781851541 0x6ba01bc5d7006d) (w 0x125427b41af8116 0x27f41e280c48f87 0x43423d47fb872e 0x1ffe1ac80848ffb)) (q (w 0x19c2442c30706c5 0x1f2c5e3467187d2 0x8aa459c00b02ae 0xc5c469cce50416) (w 0x7dc72e85ae91e7 0xc1b38b67042e 0x16be67282351be6 0x32b24a9c49511f5))) (q (q (w 0x10c09f498189be 0x26ce0d88bf29343 0x115407280df027d 0xe340258b73114e) (w 0x4fa06fc54b071e 0xe3468e49e9822a 0x32e400084a493fb 0x29c60668656949b)) (q (w 0x1ba2539c14d02e5 0x1ba6136862d1b6e 0x38f205fc0bf0601 0x18841b243018332) (w 0x2a863168184953b 0x32a096c3d30259 0x6644394aa5836e 0x11fc44f48738c8e)))))))) (q (q (q (q (q (q (q (w 0x152c34884c50992 0xa41ea806b12c2 0xc2c15a87e301c6 0xad44b0821704c2) (w 0x48c0f882eb0aea 0x31ac39243d5926e 0x1a463d38897030a 0x1a0445f819d18cd)) (q (w 0x1a4404d87470e82 0xa4043863901fa 0x2b0c45f4691891e 0x11fc04d8c370e8e) (w 0xccc099811f0372 0x49c24786911826 0x84c17580290a92 0x30dc304469192c2))) (q (q (w 0x182618e81270c72 0x1acc561c35b0309 0x21c07e8af18776 0x18241ea4afd8312) (w 0xc24185866315fa 0x85c5fb836d193e 0x7546458b6713a6 0x16b42fb82a9056a)) (q (w 0x322405346098bea 0x325c19882351106 0x182457ec1230416 0x182649b80290552) (w 0x24dc01482a915f9 0x1b7c6618d3695fb 0x292e0ea8a4b0a8a 0x21940538067169d)))) (q (q (q (w 0xdb2053cbf71106 0x13846c2818915e2 0x24dc04380fd014e 0xad40148afd1916) (w 0xf542bd8690814f 0xcb45fb83090616 0x75452580a704fe 0xacc15a860915fa)) (q (w 0x29e01482e10552 0x33ea1eac1850d01 0xe40c2872f006e 0x3f415a86630f4e) (w 0x29c04d8897010e 0xf2c5de46098af2 0xad44b0854f071e 0x22343e446918552))) (q (q (w 0x29c3d383d510cb 0x21c15981cb01fa 0x292e27a87d687ab 0x15e4578cc9b0d49) (w 0x61c0a289a695fb 0x2bc20c3c0fd0132 0x1cec0c387c10aee 0xa7c2d6859b15fa)) (q (w 0x1a040e582b50d0e 0x22fa578c7a70566 0x1f042478417098e 0x1d0457881870bea) (w 0x1a041ea837f06fa 0xacc0e5873b191a 0x191452587e2830f 0x61c45f80010c76))))) (q (q (q (q (w 0x61e15981cb0e76 0x131e0e5830f134d 0x1ebc2478e97117d 0x1a0407e874104ba) (w 0x292c64b8dfe9497 0x1a1434484c704c2 0x1a943a385790aea 0xb8415481870af6)) (q (w 0x72c28482b50d0e 0x13c20c3c3d50566 0x15e445f873b032e 0x2d1c2bb86d70e8e) (w 0x18c401b85d91b9e 0x3f43408a0f030e 0xacc0e582b50d0e 0xf566458e72830f))) (q (q (w 0x131e39986450e51 0x1cc2284c96b0c25 0x1cd4393872f04ba 0x184e60e825d9266) (w 0x20143c189cf1741 0x1e0e39a88150de2 0x23cc1b788831281 0xdca479c33517ee)) (q (w 0x5fc39449419106 0x25040bfca3f0dce 0x203a4a0c1890356 0x11a46be4925924a) (w 0x1ca460e87e6939f 0x1bc458d8804941f 0x17d23f9c7f30e6a 0x201664f845508b6)))) (q (q (q (w 0x1c9c39c859d0ded 0x3f46bc8d3d0da6 0x302449b894119ee 0xaa440284c3028a) (w 0x46c4e782b50566 0x6022cec1870226 0x16742b985710c26 0x273c40284c3028a)) (q (w 0x3f415482b3056a 0x24dc4a08cf70236 0x1c920c0c1870226 0x51469e825d84ba) (w 0x15cc2b8859d966e 0x33940648aa88c27 0x18445bd840d09ee 0x130c26484cb1afa))) (q (q (w 0x34f40c281450116 0x9242be82f108aa 0x6ec01c893719ee 0x2b4c30d42f19426) (w 0x2cdc46a830b1642 0x141c29a85770a86 0x1ccc28c871e947f 0x28fc49982f11b8a)) (q (w 0x25040c0861311e6 0x3f415982b5126e 0x44c62e800905c2 0x92401880230236) (w 0x11da0c0c18719ee 0x20420b3c4f702ce 0x205467b803918a2 0x46c0c087f9056a)))))) (q (q (q (q (q (w 0x20143a742f1830e 0xbc44a088f3139e 0x33dc0c0880d0e52 0xaa415982b50492) (w 0x61c08d811301fa 0x15ec32e82608303 0xaa415982b514b6 0xbc447986b285e3)) (q (w 0xb8415a8e41126e 0x46c0898c5d0012 0x1672178c181030e 0x24dc4a0857b0af2) (w 0x44c07e82b3056a 0xbc43d380810236 0x9820c0c1870302 0x1cc20c3ca5b0c0e))) (q (q (w 0xfbc61e42f1955e 0x31411c822a8b3b 0xdc2d9867c8c0f 0x24642a4872f0246) (w 0x24dc154896104ce 0x3a62309c2b5010a 0x184c4f8867d83aa 0x19f2309c9370302)) (q (w 0x13c4744467d926e 0x1ecc08b8cff0ae6 0x1e9c07e80371266 0x13d444b48f389ea) (w 0x1b2c31e86c49233 0x24640c2808b0d8e 0x18f627a87a7052a 0x1342b084330b21)))) (q (q (q (w 0x86c1e68135138a 0x204479863c809b 0x17cc2d6804d0506 0x19f409185491802) (w 0x3f415482b5053e 0x604007800305c2 0x13d43d38613126e 0x2dcc08f404d8ae2)) (q (w 0x25ac0c2413596da 0x20407e81bb0042 0x13da010c66d0f4e 0x45c4028a0f186e) (w 0xc2c19d866d0042 0x20401c861301fa 0x123c13383d50f4e 0x15cc2a4812300f6))) (q (q (w 0x3c09a858b0b12 0x60400189370aea 0xad402689610566 0x159412340218552) (w 0x4d403d858b0042 0x89c00780030566 0x1344b085490246 0x6041548937056a)) (q (w 0x1e9c07e874e8043 0x11a46ab83d50cda 0x184c01085f5193e 0x25842a48123044e) (w 0xad4154804d04ce 0x860c089370aea 0xe467d835304b5 0x1ee0798812809b))))) (q (q (q (q (w 0x2354308847f13f1 0x18242628a9f09aa 0xc007887700d6 0x180a079c18102b2) (w 0x17dc2f981350c5e 0xed411e8123042e 0xad40ac887701e6 0x3c00182a90566)) (q (w 0xc08f89370302 0x1aca079c2b30302 0x99e040891d0042 0x16bc1dac159169d) (w 0x24dc15482b50a0e 0x24740c0826717ee 0x3cc2be80f30102 0x29ac50f40f38042))) (q (q (w 0x4cc2fb821716c6 0x2fdc0c8836f1106 0x1e043b9871b066a 0x61c3bb86b30df6) (w 0xaa415980a714a2 0x840c0800f05c2 0x1a6a0c3c0f3126e 0x2040c0800f0006)) (q (w 0x1a42133c1870f4e 0x18242bc8261042e 0xb8415482b512c2 0xf360c082290042) (w 0x17cc09a899f08c5 0xacc15a82170bee 0x3cc08b800f0006 0x60449b830b09aa)))) (q (q (q (w 0x1e9c04083cd04ce 0x39c413043d5830e 0x19b42bc825d07aa 0x3f415a8267067e) (w 0x8a4079811705c2 0x1e9c04083cd0302 0x54443140f3830e 0xdbc4a0866d022e)) (q (w 0x60400182b50312 0x138c07c4187926e 0x17bc69b857c81f3 0x4d42f384db0c32) (w 0x15f212ec00f0006 0xaa42b3812316ce 0x840798249126e 0x99c62988ea84cf))) (q (q (w 0x24dc079824904ba 0xacc17081810042 0x1ca2133c61b056a 0xf5635f8b630306) (w 0x33dc1ea80991a11 0xf546b6872487ab 0x61c67b8317028a 0x8407982670996)) (q (w 0xe5c329850887ab 0x135410b854b0432 0xf5410e8069061e 0x17d42fb85c304ce) (w 0x3f415982b504ba 0x24dc0c0800f05c2 0x840798cf70492 0x11fc54f425d830e))))))) (q (q (q (q (q (q (w 0x9242a2857c84cf 0xaa44b0802101e6 0x23aa12ec2b504ba 0xaa412e8123044e) (w 0x1fc212ec9370302 0x99c53c43d59382 0x18bc2fa813507d6 0x99e49b800f0006)) (q (w 0x2d9c2fa84d5193d 0x180c261857d026a 0xaa449b800f0006 0x92412e830b04ce) (w 0xacc0c0802101e6 0x13c438f40f3856a 0x203212ec7a706c6 0x85c06042678b06))) (q (q (w 0x54465d80770432 0x14440c4866d112e 0x269463988128867 0x624060889688c7) (w 0x225c04e843288d3 0x60415482b512c2 0x10ce0c3830901e6 0x61c219833f0cd9)) (q (w 0x10cc5a784e08867 0x6240c383090616 0x14c151894e830f 0xc184830b0666) (w 0xacc0c080a701e6 0x85c2bb869080a7 0xad44b0805306da 0x14e15480f30042)))) (q (q (q (w 0x6e2053c9371d31 0x17dc36f813501f2 0xc05381d5042e 0xdbc5fb8937001e) (w 0x14c5fb8883066a 0x14e49b81810566 0x152c1e084bd09a9 0x1ca2053c93719aa)) (q (w 0x4ec35740f99a7a 0x29c46a413b8e66 0x29e2fb8937001e 0xa8e39a8dc519a5) (w 0xf06001815919b1 0xacc0c080f3014e 0x10ce24083b2814f 0xf642198bef082d))) (q (q (w 0x15dc0538135071a 0x3cc49b800f0006 0x105a053c2b30302 0xf64219807307ea) (w 0x3c0018135071a 0x1cbc0e186c480e7 0xf021ecc0390f66 0x15dc03985f50c5e)) (q (w 0x29c184830b126e 0xad4159818101e6 0x23240c28dc480e7 0xc742bb83d9006e) (w 0x27405283170102 0x1cc043806700d2 0x3cc0c080fd056a 0x14c3d38039030e))))) (q (q (q (q (w 0x15dc01b83d880e7 0xe415a831d1192 0x19c0348317013a 0x14c3d380810302) (w 0xf3407982b50cc6 0x87443440a580e6 0x514362866900ee 0xc043858321064a)) (q (w 0x9b418c83631a7a 0x20ec39787531036 0xe401b8e870f66 0x1a441028cfb0f4e) (w 0x61c0c080fd05aa 0x14c3d380810072 0xf3407982b50cc6 0x15dc052802100e6))) (q (q (w 0xd9c5bf402181e6 0xad40918a4305d6 0x202029c0210552 0x6e2039c6b3058e) (w 0x190427b40a58296 0x52e492859a814f 0x606360885318d9 0x61e6cb84f51b65)) (q (w 0x81a180c63b0e71 0x164c57c436784c6 0xdbc19a84e0879b 0x325c6528c2287b3) (w 0x1e9c1ad877303e2 0xd6c3594433810a 0x138604287a7058e 0x10cc3d38b9f0af6)))) (q (q (q (w 0xcd427042e185c2 0x154c68544338f4e 0x2a343b48d8115fe 0x49c0fe81f109ce) (w 0xcd4198832f0866 0xb843d382c7063a 0x95451d8a468867 0xbc170843306da)) (q (w 0x95604287a706b6 0x1e9c31380210151 0xb8412a82e485c3 0x954655876a84ab) (w 0x956042835b06b2 0xd641ad857b0ed5 0xb8604283590f1e 0xb9c64b81f115c9))) (q (q (w 0x15ec3f5843385d6 0x13863d382e104aa 0x1e9c17086270151 0xfc466a843a8a13) (w 0xcc56f8c5d097a 0x83c4418241148e 0x2fdc736857714d2 0xb9c175877b00e6)) (q (w 0xd6c27087730a12 0x1e9c1708255058e 0x17740b34255810a 0xb862ee87f8858f) (w 0x204c42989310e51 0xdcc11e8c8e8877 0x16e42c644e19482 0xd1c145836c8a13)))))) (q (q (q (q (q (w 0x15962e28e068aa7 0x2a2a2c1cc211846 0xd346f482e50796 0x242405442ad855a) (w 0x2a419685828b13 0x49c2bd87e70c8a 0x17fc0a54583866a 0xdc40a829f0b5a)) (q (w 0xa9c40788110b1a 0xdb43f385770b8e 0x160c04083350002 0x1b5425e403784aa) (w 0x9045348c5d15be 0x39b410780330406 0x15dc153802105d6 0x1d2c3e487e70297))) (q (q (w 0x52a2c5c33506da 0x162c32287f10fae 0x160c01b890d06da 0x1a4201bc3350e96) (w 0xdb472a85c71b0a 0xfe423f82e08297 0x84c5468413142e 0x332402982e705ca)) (q (w 0x203c353814b0662 0x162449b85771926 0x206440885fd1026 0x1f9c6bc80810002) (w 0x35e412a80810002 0x3294647414b806e 0xb8617281f103f6 0x24dc0a58c9700a6)))) (q (q (q (w 0xb8201bc0370b12 0x24dc64b84330042 0xb9401082ea8297 0x1f9c0c382c685c3) (w 0x1fb423f8db10fca 0x15cc5e78571142e 0x3f429d83d90312 0x24dc27a805305ce)) (q (w 0x16cc17088db091e 0x240464942c7806e 0x322c64783f9865e 0xb842d9853b058e) (w 0x365a163c037126e 0xdc16380a90ae6 0x158c24e861a806f 0x29ba163c2b5067a))) (q (q (w 0x15d415a841383aa 0x11fc17344338ae2 0x177461487e51802 0x95467d45838fda) (w 0x308c2c1858b8072 0x285c2ba80b70866 0xdc15a8571179e 0x2acc3fa45838ae6)) (q (w 0x160c2fe87f712be 0x1f9c3f78255035a 0x1d9418e80370f52 0x15cc5e785750866) (w 0x13ac0604583856a 0x2b4403180710d7a 0x56439289eb0386 0x2d541538dbd0422))))) (q (q (q (q (w 0xc742c186e31146 0x1ea421987651846 0x20405b8a810f82 0x15d42b88573179e) (w 0xad401b803904aa 0xae0158dfc8387 0x84615e823715b1 0x10ce38187750e49)) (q (w 0x285a2c1cd3d0e3d 0x16be0e481cd0702 0x285a2e3cbe715b2 0xaf407282111a0e) (w 0x1ea2304cded0016 0x356c0a282550866 0x76c19e82b50676 0x15dc5374433806e))) (q (q (w 0x3f4219857b0c27 0x80a219c2b503aa 0x245446f8bbf13b6 0x22aa31ec1d705a2) (w 0x20434c826d031e 0x1a043a3857b02aa 0xe412a87410d12 0xc740ac8609006e)) (q (w 0x38f435b46538386 0xfec0d583630e3e 0x47c241841710fa 0x50a334c0fd0072) (w 0x27ec16784dd026a 0x2d541e0875d0df2 0x28bc28a866909d6 0x2042be8a170b4a)))) (q (q (q (w 0x1c400782290d4e 0x194c4f585af00d2 0xc74304803704aa 0x18f40e18ded0866) (w 0x369c6114135856a 0xad431e81350aee 0x4d61888ded0866 0x4d470283110b8d)) (q (w 0xbc17241359bda 0x2b64173402f85ce 0x1b43e0802f03a6 0x7543098313062a) (w 0x1ee4625895a805f 0x1cc20e1c7b50f66 0x22c4f342e5831e 0x9406282a30d8e))) (q (q (w 0x33541758c5d03c6 0x218c5008ce50472 0x15dc314829f15f2 0x248441087d3072e) (w 0x18b42bd8081107a 0x222401086170b5a 0xc5c4618c530552 0xad433187ef0ae6)) (q (w 0x28445b6848a804b 0x314c4448021004a 0x20843f785731186 0x248418b82a90fa6) (w 0x17da012c2b50cc6 0xa8e1cb8b6d0c56 0x1314219c3ed0c35 0x8415144eb89b6))))))))) (q (q (q (q (q (q (q (q (w 0x366c0a988288547 0x2ee462980030ae2 0xc5c31085c91112 0x13ac49083150552) (w 0x21122d7c1c50cc6 0xbac2ff81e31136 0xdc04081c3004a 0xff42b9857b0aee)) (q (w 0x275c00185ad0cba 0x16bc01082a310c6 0xa7c4d3892109d6 0xc5410e86631432) (w 0x18a43168317038a 0x335462e84bc804b 0x55c0e58d8f0746 0x108c2be41c382b2))) (q (q (w 0xfc06241c587fa 0x15b432a82410d96 0x186c20a840d048a 0x15ec04081c30982) (w 0x51431681c51b1e 0x11546e281550cc6 0x72c0108a19072e 0xc1c012815902ae)) (q (w 0x35143f980808387 0x18b40e185790aee 0x70e50c8307072e 0x2af20e2cb731341) (w 0x15cc0e1830b186e 0x65c0008d8f1896 0x188440a8c1f0f06 0x20415984551bf6)))) (q (q (q (w 0xa8e5738dc50c5a 0xbac494875d027d 0x10560108b731426 0xa8e3318a190546) (w 0x70c57a862f18c9 0xacc22a80210aea 0x15dc5428b448387 0x2b9c0d68dfb183e)) (q (w 0x312c1cb82a31a8a 0x18b40e180810002 0x70e50c88150c42 0x15c45a28d4b1089) (w 0x2040008c4b035a 0x35142bc8d8f15ce 0xe5c31686210aee 0x39e20d6ca19102a))) (q (q (w 0x17ca151cd8f060e 0x15d420987650c5e 0xa8a209c4cb0546 0x2d1426584130a8e) (w 0x70c50c8815072e 0x152c53742a3835a 0x6ec15380c88827 0xfc20983d116e6)) (q (w 0x22c04386cb10fa 0x1a1c6e283a30dd2 0x26ac4228c4b02ae 0x2be42b980370102) (w 0xc1c15183fd0af6 0x28641cb862d1426 0x6b60d681c30cc6 0x38220e1c62d09dd))))) (q (q (q (q (w 0xa2c67282911456 0xa8e19a82970b1a 0x2c82209c4db1691 0x6b41c784d70ae6) (w 0x198c20987db1432 0x205424a886a897b 0x104c4228b1f0b5a 0xff401b8c4b0cc6)) (q (w 0x2e3c23784bd1096 0x37846e244bd8aee 0x18b46c78b37028a 0xaea260c0050006) (w 0x1c434684eb91ee 0x13be26184c50f96 0x104a2d7c1db176d 0x363c4578b73095a))) (q (q (w 0x182633184f51432 0x132c61984951029 0xf7c0388b568c27 0x14ec34346179166) (w 0x2db423f860305d6 0x9419e89dd1802 0x15cc45987db1432 0x130c3318b0b0aea)) (q (w 0x18ac2778b568c57 0x15d42b988b30cc6 0x371404c83071b6e 0x15d404085731b1e) (w 0x564343462b8c5a 0x23545b68b6a8ca7 0x1f6c50c862b09b6 0x353409b462b8cc6)))) (q (q (q (w 0x19563ed88d51c2e 0x6b43cf810d09e1 0x286432a838d071e 0x22cc18386630fb6) (w 0x15d40408dc50132 0x18ac6fd839d0c5a 0x15c45c785731b1e 0x2dcc26d81368cab)) (q (w 0xbfc0e18a7f0de2 0x18ac6fd839d0caa 0x286433184f51896 0x15c45c783070fb6) (w 0x15cc6c78dc50132 0xbfe31685750102 0x1e7c40a84c102a5 0xc1c3108dfb131a))) (q (q (w 0x363c6e280990ae2 0x18b42ba80810ae6 0x2872260c2ff1096 0x13fe46a84ff12a2) (w 0x16442b1822b0b95 0xf2c1b38003149e 0x1d7c08d8b59113a 0x26418388270fb2)) (q (w 0x15d40408d8f1b8a 0x15cc26084ff0c5a 0x312c3318a190fb6 0x54c31082ff0152) (w 0x205442585710c42 0x255c5ab436785fe 0x172e04c862d02b2 0x222c57381031541)))))) (q (q (q (q (q (w 0x7ac2e58687074e 0x13fc1c683670f3e 0x371404c82ff0982 0xc1c5c78d8f1166) (w 0x15d404085710ae6 0x1f6c50c86630c5a 0x1bc468e805885ff 0xb541c68103021a)) (q (w 0xd9c1838aa086cf 0x34c38044c19432 0x18b416e82df057e 0x7ac00b87d90c52) (w 0x2e3c0488367060e 0x2646c78a190aee 0xa8c1b640918982 0x2b9c45c87b9066a))) (q (q (w 0x1b2c04880591a3a 0x188412484c10116 0xbfc4228a190cc6 0x24616a838d0006) (w 0x16bc4ee856d0165 0x20c73342a397d6 0x260412b8225071a 0xfc151825717ee)) (q (w 0x363c1ef808d0d96 0xc17f86630af6 0x24404082d5071a 0x40c0c280870c5a) (w 0xc1c50c8d1d15ce 0x15b201fc62d071a 0x162151cc530b5e 0x205201fc2d5007e)))) (q (q (q (w 0x15ec59b81451582 0x2440408003060e 0xfc237810d0c5a 0x184c41f403f800a) (w 0x6b44258dfb060e 0x1e7c1c787db071a 0x42c29f4091807e 0x18b41818d3d0306)) (q (w 0x211441387d90ebe 0x202085c84b05fe 0x1c440a2810b0af6 0x2445a2832b0986) (w 0x11540d680a91896 0x198c31686211bf6 0xe3400283070fb6 0x24601f879f071e))) (q (q (w 0x21142bc8751171d 0x2674040410b85fe 0x205462583050216 0x2b9c5b6884b0152) (w 0x1e7c0488d1d16b2 0x28643168621007e 0xc1c17f88450fb6 0x187201fc735071a)) (q (w 0x18844e5899f12e2 0xbdc00283070c5a 0xfc46a8adf1896 0x212c3ed86631432) (w 0x5143808dc48123 0x2c8415180910217 0xfc46a830705fe 0x1e7c3ed86631432))))) (q (q (q (q (w 0x2fac4ee40919bf6 0x2cda0d6c33d061a 0xc1c0488b490216 0xfc46a80050006) (w 0x1e7c3ed86631432 0x2b7c2af40919bf6 0xbfc4228b210546 0x286401f88d5060e)) (q (w 0x198c31680810fb6 0x21f41d589d08607 0x2640458d8f0d96 0xe4c3ed8a19010e) (w 0xc1c18181830657 0x371431680810122 0x4ac6254303828a 0x230c1f68d8f15be))) (q (q (w 0x272c2628443072e 0x18b40408dc50606 0xfc46a82ff108a 0x2443ed86631432) (w 0x23453086ca8607 0x205412f82570e32 0xf4c2528a7b13ba 0x2d5c11283ef07d2)) (q (w 0x363c6e28615000a 0x211426288c307da 0x286401f88d505fe 0x97e18187db0cc6) (w 0x26c21b3c1ad0c35 0xbdc2bc861918f2 0x188419c8b0b1096 0x235417f88450c52)))) (q (q (q (w 0x1f6c3318a19007e 0xfb662583030f3e 0xc740d686ad1109 0x6b631686210c32) (w 0x235417f88450b92 0x1f6c3318a19007e 0xfb462583930606 0x31471244c184be)) (q (w 0xc3430d824507e6 0x17bc10c802d04c2 0x18b4545854f042e 0x15e40a28003060e) (w 0x205420f8176805b 0xfb426081ad005a 0x235417f88451b1e 0x1f6c3318a19007e))) (q (q (w 0x37140aa83030122 0x2e7a016cc4b04be 0xb44d684a519a2 0xfc46a80050af6) (w 0xc0c3ed86631432 0xe5c2218af4805b 0x23540488303005a 0x1f6c3318a19007e)) (q (w 0x24608d84fc805b 0x24604884bd1bf5 0x1f6c001811b0845 0x26641b34177805a) (w 0xf4c6e28a9b0d96 0x5dc59b8ad314ee 0xc17f88450726 0x286401f88d5000a))))))) (q (q (q (q (q (q (w 0x15ec6c787db0cc6 0x28742218a4482ef 0x235400282ff072e 0x1f6c3318a19007e) (w 0x20520bbc1770af6 0x20401686210002 0x15f20d6c62d02ee 0x1ba212fc11b159e)) (q (w 0x371418583038132 0x97c59b8ad30c36 0xc1c17f88451b1e 0xfc46a80050006) (w 0xb43ed86631432 0x312c31681770102 0x159c676425f835a 0xcac374830b0c36))) (q (q (w 0x2d24461811b1b8a 0xc1c17f884504be 0x198c50c803f11aa 0x5dc040802d0fb6) (w 0x6b60d68c4b0c5a 0x21146c7812b1b89 0x312c31681770102 0x23540d68b210152)) (q (w 0xbfc50c87db007e 0x244310802d0cc6 0x235401681ad072e 0x1f6c50c8663007e) (w 0x33c4343402d85fe 0x188467c8024807f 0x56417f8845060e 0x198c0168249007e)))) (q (q (q (w 0x1d9431789f8807f 0x2db45fd82bb13ba 0x13bc26d88d50546 0x2c5ab82271402) (w 0xf3c09f40918fb6 0x272c2ac86f10962 0x1a3406e80e30f96 0x1f6c50c80910d0e)) (q (w 0x2114124802d060e 0x198c01f879f05fe 0x3760ab86528123 0x2c82048c02d0122) (w 0x22ca095c8d50c06 0x2442af41778aee 0xbfc422835d007e 0x924469403f860e))) (q (q (w 0x198c01f87b9169e 0x2052048c02d01ba 0x13145ed860d149a 0x2440058071044e) (w 0x1ee419a8b4f062a 0xbfc3318621007e 0x392201fc02d01ba 0x24618388450996)) (q (w 0xbac07986b1163d 0x363c0488ac70c06 0x135418d81f10af6 0x2864331842f0452) (w 0x20401680dd05fe 0x3712048c62d007e 0x15e45c7839d0ffa 0x2bcc6fd843d0c52))))) (q (q (q (q (w 0x20407282e70f3e 0x130c075862d007e 0x3740488d8f0d0e 0x1d8457340f3805a) (w 0x230c1cb80df102a 0x1724173879f01e6 0x112c21e87db1432 0x27745798dfb01ca)) (q (w 0x3ac18a833d14f6 0x37404886870986 0x185206ec663005a 0x198c06e8b1f15a6) (w 0x2443438af305fe 0x2d8c6c7402d805a 0xc1c17f88450af6 0x132c316803f0102))) (q (q (w 0xc52016c02d102a 0xfe19a8b4f04e6 0x2461c785c3190d 0x2b1c3018b6d133d) (w 0x18bc6818dbd0782 0x14ec10985f70be6 0x1f4c50c82e103e2 0xb42ff833d15fe)) (q (w 0x20f206ec6630672 0x20440a985711cee 0x210418e862d0c42 0x1c34172800301ba) (w 0x312c01685ff067e 0x2b9a079c663066a 0xb9462541539566 0x198c19f870d066a)))) (q (q (q (w 0x272a0d6c02d0bfe 0x742109c38f0886 0x1f4c07988a31276 0xb42ff833d15fe) (w 0x6b40a986630672 0xcd4625831d0c5a 0x17fc06e88410cc6 0xbd454940dd805a)) (q (w 0x312c18e862d0c42 0x198c19f870d066a 0xb42ff80dd0f36 0xbdc1728a2081e7) (w 0x312c18e862d1082 0x198c19f870d066a 0xb42ff80dd0f36 0x1a9407d89e882a7))) (q (q (w 0x864317812b15e6 0x23642ba8b150a96 0xcfc3e984ad114e 0x6b619c833d15fe) (w 0x15d441e857b10a9 0xcfc38681a70c42 0xb42ff83351896 0x33ac2c841d18cc6)) (q (w 0x183c53b83e91b8a 0x17cc5b984af0c5e 0xc7450c86210bee 0x229c3e983351896) (w 0xce419e8aff0a92 0x17fc07986ed0cc6 0x42c5ab425f805a 0xff46fd8a011166)))))) (q (q (q (q (q (w 0x1f4c2a48609114e 0x2bfc0a980dd0f36 0x1c340d38339067a 0x198c19a8c4b067e) (w 0x17fc07986ed03a2 0x2ca441e410b805a 0x69c0e880810216 0x312c18e862d0c42)) (q (w 0x198c19f870d066a 0x17fc408802d0bfe 0x18846a8410b805a 0x37ea0e8c62d02a7) (w 0x74442081ad131a 0xcd4625831d1432 0x1bb406e879b0cc6 0x9ce01685ff01e6))) (q (q (w 0x1fba17fcd511081 0xc1e01685ff0af6 0xf8422a8a7101a1 0x2c8420f84030726) (w 0x15242a5883d11aa 0x6b46fd839d0bee 0x1f443ab881f1432 0xce419e8aff0fa6)) (q (w 0x123c07986ed0cc6 0xc1c04980970216 0xbfc01685ff04e6 0xc743168621171e) (w 0x3743cd83351896 0x15e4331802d0bfe 0x371401685ff1022 0x6b6172870c8127)))) (q (q (q (w 0x3743cd831d02a5 0xcd462581ad0c5a 0x198c01685ff067e 0x3ec08a8d6282a7) (w 0x4ac57986a5037a 0x152c10c862f01b2 0x229c46c825f162a 0xcd462581ad0fa6)) (q (w 0x54c4208a19067e 0x198c19c833d15fe 0xb42ff80f30dda 0x294a095c10b091e) (w 0x2c8212fc0fb1252 0xe4c26b85c31a62 0x6f409e4273871e 0x13c46c7413d9ac6))) (q (q (w 0x2041cb84131b8a 0x97c09e80fd0c5a 0x21040958a0104e6 0x312c0d6809302a6) (w 0x3cc376810b091e 0xcfc19c833d15fe 0xb42ff87d3066a 0x19ba172c6631432)) (q (w 0x6f41ee887d156e 0x29dc5a289951b8a 0x12c2fc80d90c5e 0xb941c6854b01be) (w 0x2804139825f027a 0x1f4c0a988410256 0x123c0d6809301ba 0x2bfc07986ed0216))))) (q (q (q (q (w 0xcd46258339067a 0x286401685ff067e 0x285457340938cc6 0x37ec6e281450c5a) (w 0x7ec5c48b4d01b3 0x55c35281db0eca 0x17fc049831502b2 0x44c65b40dd805a)) (q (w 0x136c0e288d481bf 0x229430d888901b6 0x44c06f8aff18c6 0x1a940aa83130fa6) (w 0x36e18a815902ae 0x26fc6fd81c3005d 0x186c04084db0976 0x18b457f8c63044a))) (q (q (w 0x2b9c18a8dc50626 0xb42ff809301b6 0x362017c6631432 0x7540fa87651c26) (w 0x1a9418987d3005e 0x36c18a815902ae 0xb42ff809301ba 0x37146b686631432)) (q (w 0x24c3168315028a 0x46c06c8024805f 0x24c01240db8126 0x320453a8e7481bb) (w 0x222406e80d91996 0xaa40498a190cc6 0x33ca06cc0db005e 0x2db45ac40df89b6)))) (q (q (q (w 0x7d417040f3872e 0x37c49580f28217 0x28546fd412b8122 0x37140858aff0256) (w 0x36c06c8025028a 0x2864331862d15ce 0x24c01685ff0fa6 0x24aa06cc02f0552)) (q (w 0x2bfc0ff841509b6 0x24408582e10846 0x44c00182a90fa6 0x2a5429c85948123) (w 0x7fc1648b8f107a 0x228c1758aff03c6 0x44c04986630c52 0x24401685ff1082))) (q (q (w 0x286401685ff01b2 0x198c049802f0552 0x1254048884081b7 0x286433180db1022) (w 0xbc049802d0bfe 0x3202048cdfb01b2 0x228c30c8aff0256 0x44c06e809101be)) (q (w 0x1f4c50c866301b2 0xaa4049802d0bfe 0x5640124091805e 0xbc15980910d4a) (w 0xbe049802d0bfe 0x15f457f81591b91 0x96410780251a06 0xff427a836d04e2)))))))) (q (q (q (q (w 0x188401b80a905c2 0xb42ff87d30cc6 0x31a46e240258126 0xb42ff8025005e) (w 0x1e6c3808dfa804b 0x1c340c78145004a 0xb42ff8dc502aa 0x15d46f28080805f)) (q (w 0x1e6c3168d1d0123 0x1f4c2218397004a 0x213450c802d0bfe 0x56435285731b1e) (w 0x3714386818f02ae 0x55433180930c36 0xa8c017802d0bfe 0x198c049861b004a))) (q (q (w 0x31401d81ba805f 0x18b451640c7818e 0x27c12b80c681b3 0x15ec6c780d90d8e) (w 0x159c1f983130eca 0x186412284a5005e 0x9404986630c36 0x564352814506ba)) (q (w 0x554386818f02ae 0xbe6e2802d0bfe 0x1bb402c83a71291 0x1f4c07e8103021a) (w 0x235425d8d3d0f36 0x63c01784db01b3 0x5646e2870d0d4a 0x18b40a2815702aa)))) (q (q (q (w 0x17fc3e98a190cc6 0x2cda017c025005a 0x1400183a70746 0x24206dc8d50916) (w 0x107c41e80db094e 0x136c012879b0c5a 0x20440d387d31432 0x17fc33184df0e1a)) (q (w 0x1459b8d8f005a 0x188427c8003005e 0x1c3440881a70996 0x198c01685ff09be) (w 0x1e6c316809081b7 0x357c01685ff004a 0x363c59b80db022a 0x20440d384cb005e))) (w 0x17fc33184df0e1a 0x2460028003005a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,869295341987176495),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(15,7453178230496528367648),(16,136901480046743),(18,16241844347),(21,133602944868487),(22,16241352818),(23,133051309842497),(25,1035937327380496551),(27,12953509966),(28,1572993),(31,9335133490564881047706),(38,105561304514607),(40,1040449725517127830),(41,9298280534813437223084),(44,14362787926),(47,117659958960234),(57,138551418535982),(60,5050884557557899726109563908374667),(61,1080981568514555993),(64,11677450286),(66,516126),(72,8929219540451830227009),(73,16241893499),(80,294653608033182348305372545055),(82,9335169489672938389648),(83,544988887400513568),(84,136352395354240),(89,139104060088490),(91,133606837493934),(95,66498631664601462463430801),(99,515041091276016251770177159303),(104,123314123386405015691821122),(105,34456821063449881121734662),(107,148112384208340102012529485600803426861523084094229770030329487432),(108,23112537226091046492374138679172056259501001793562),(116,133605830647955),(118,64383048328715367900954771),(119,75264487744112170787610774),(121,616563056268892237742038507655),(124,432379651235725334),(132,968389930576674995),(133,136901479964807),(144,117659959230615),(145,1026919683100868776),(147,131953677688944),(150,6241738779),(151,8596646656944328073263),(154,16308953166),(155,8117513191789357686798),(157,72540862415685063624884254),(164,123615100178952994481725446),(165,136902151168175),(167,1094493471136932041),(175,1089941486756053054),(178,74962256289190918019350625),(179,381324222079993291746180333590),(180,62871116281940435107168392),(187,15503573139),(189,355825057190502431),(191,12886147105),(192,52593586324489135056011295),(193,279240771163602958),(194,279240771163570190),(195,1085480772847018062),(207,105563586494497),(209,85771571175457),(212,83572547919905),(213,10201727009),(215,4169428061659701960721),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(231,14905419600110310195234),(232,4538444013425616412704),(233,873793445264703622),(240,8412539555310954938488),(243,8523422700980447428758),(246,1139516820207960209),(247,10847144912192706764806),(256,1035927981531660455),(257,1035923583082487942),(259,174241188552267789527897747155278956322830),(260,139104530301141),(261,12953452717),(264,100616925012115),(265,9335079440223869354138),(266,85771571437601),(273,95669055742099),(277,95669055742090),(279,544988887400505424),(280,16912924735),(281,100067303014454),(298,639039),(301,12885426239),(302,475407663626669499710039130134),(307,15369502753),(312,1139547611030061237),(324,8855486620552029077654),(333,1080969475564880016),(334,4243233079294842822703),(337,9335142504364158582966),(339,1035928531555983534),(341,100617462005907),(342,9187573055373639606453),(347,133606099312787),(349,1089971177462849682),(350,100616723685523),(352,9298023808193931870364),(353,37887237383846363645360515631344091272),(354,174245177351918909838624457204208132227138),(355,9335147008512803397805),(356,9335169527061702738093),(359,121508719665298),(363,4464404833902378016800),(364,563003285641101341),(368,16711606438),(369,8929260065151424921662),(372,1094501165570572456),(376,563014832191160350),(380,76169041687462014273978397),(384,138547122937886),(385,440743832623868508477413654559),(392,16308953223),(396,38690238422629056153649181),(401,1089987120515678387),(403,576529479699882046),(406,106115489980585),(421,53199119357155448965939336),(422,136905506881717),(431,9150449837458353037343),(436,680086977596620831),(444,1040449725516685447),(451,14794739153262386675778),(461,127005875183751),(463,9298023808193931911324),(471,139104395731117),(472,1035941177416278150),(473,1035945575462789254),(474,139101174317195),(475,891353100413998297987756130342),(477,12953559070),(478,972895731106586825),(486,117661636845683),(490,8855365002462174257199),(492,136902151168160),(495,113263389532298),(499,136347495440417),(508,132504104657077),(509,1080969473349263407),(511,1026935627563204762),(514,43985767317518),(515,43985767284750),(516,43435675926542),(517,8486470663288825241750),(519,133605831139506),(520,133605831139509),(535,1089971177127100555),(537,1139531665762771132),(540,1116998272919207993),(541,72541969292386527460245518),(543,436879402505281550),(544,1522279351851835410),(554,1089988771796639890),(561,131955220938833),(563,508932599234945041),(564,7084342435913606955041),(565,133602945089675),(566,117655731068958),(570,531473140380483654),(571,531473140380483606),(572,531473140380385302),(573,531472590289027094),(588,909831039383478426),(590,1094498969097568434),(591,299617459219596615550576746528),(592,123314123386405014953541657),(594,1103514961828012178),(595,8412692696941886718105),(611,16107184158),(618,9335079422628663083147),(624,564558995558609810826776944774),(627,1094475326510424215),(628,544988886527975456),(629,9335142493365351112850),(630,463918595744325646),(633,62871780292669494613074056),(634,139104932995265),(635,576514084792107040),(636,576514084792041504),(637,576514084523606048),(641,9335151513209727762587),(642,73450766964290252902662348),(643,1982691),(644,9335174031211018813617),(645,391843957598109727),(646,2203913),(652,549504033309073455),(653,517972787999858758),(654,6604479370572142665775),(656,62871263855890825760325768),(658,133606300901530),(659,1089977221353717857),(660,26297051454946046162239519),(664,8523418197380820164758),(665,1040449725516800150),(669,1026921331898507399),(670,1876088),(671,122406174417886809864421391),(672,648580474654162974),(678,1117024664621465768),(681,139101174341777),(682,11409006619),(684,4169256924873861890073),(685,138851822311340741454767479436266256547874),(686,76473487377709849090875538),(690,1139547611030102197),(692,138554573168844),(693,9298240007363049431182),(695,15906611389),(704,4169401057656271274009),(705,7083837988767627690006),(706,9298023790046486437952),(708,138555109679287),(709,105561304514638),(710,1139544862250991793),(711,1117024663345430617),(715,139104529948853),(718,111611974221965),(724,139104530219221),(727,1139543758846927018),(728,4169401058206027358240),(729,16174817453),(730,297140974714950986839901093940),(731,1139544311555875029),(733,1121529913046376658),(739,8965964397168236249222),(742,1135043461982617780),(754,5792966772361025167496),(755,119310837670039),(756,9187564022332639903798),(769,14765629579),(771,515036255499018370953050669192),(773,10470162465),(779,73147613064089370034028698),(786,133605428486346),(793,117657945587801),(794,1035945575395172486),(795,1035946125956661367),(798,8965968900769877213318),(805,1139543208419590174),(806,6604465837232600956950),(807,14499438098204019736582),(808,783660423244464142),(811,15089733908562725388294),(812,15089887040847405711394),(815,113259832303754),(816,136905372786904),(817,16913416315),(818,14499591230488700059682),(819,14647165183078376472610),(821,7969961757748177854478),(822,12886179873),(824,7564079388915934544008),(825,3350823),(826,122408351372412926619615298),(828,963869287847886934),(829,1080990368768385136),(831,12953403549),(832,80273610948638),(833,76473745663674070997852354),(834,1035908187906162790),(836,1080944184179867760),(837,15052993570294320398402),(838,1139508573937811594),(839,1859791),(840,76171514195260712051695784),(842,12507189738243388162054),(843,118761685434439),(844,702641815480746012),(848,1116972981198831736),(849,139104932790453),(850,80273610948714),(851,1884387),(852,1859759),(856,136355885244595),(857,1135039060446134318),(861,117659959230487),(865,810742502202146832),(872,9298086840439994327101),(875,684627416971264024),(876,851249056633938012),(880,131951798304880),(882,136355549552823),(884,440743832623805448186019176462),(892,136355885326525),(896,391843406298734618),(898,1117027411856695450),(925,783706608773414958),(927,12215124031),(928,864771402066083904),(929,3579024168757156331537),(931,927821796849270862),(932,1139542659805020272),(933,16980418748),(938,436896997308817433),(940,463919145969926223),(942,126455515504777),(946,103366039814316),(948,1135006073687965820),(950,2398355969803246813198),(952,950326047667380249),(956,133602072543379),(958,66526426882078),(959,8855405529915917942896),(968,1117027411856605338),(978,1908963),(979,1572927),(983,14497112150),(984,616567892931419408538531381442),(993,4722911471757045719072),(997,14161395859),(1021,37887399687702333822171507468845301900),(1022,4353823459647710224415),(1023,516151),(1051,105565331505198),(1064,133605160050886),(1067,508960089509019718),(1068,1026942225639678146),(1069,16912400414),(1070,136351186878542),(1071,4353895526037841174575),(1072,14429905043),(1074,7195094960148791214113),(1075,1117012018828288152),(1078,9335174030109896532046),(1079,436897547735801887),(1080,292751570045681678),(1081,508942496047554577),(1082,1080943081916342302),(1083,7158183477946310934662),(1084,1089992620221554834),(1085,1026940026280878283),(1086,8412670175645416308881),(1087,16980123808),(1088,3800308532600855978026),(1091,139099832139930),(1094,7084207325725359611937),(1095,136354878636151),(1096,9150620989090956525687),(1097,136353804632183),(1098,136354878374007),(1099,12886081569),(1100,1094481374092542086),(1102,118211527385238),(1103,623997044361407791259945992392),(1104,1040450275608158358),(1105,100616656593031),(1107,136904768675993),(1108,1139547611231568050),(1110,103914385932352),(1112,64684246648837511509065798),(1113,13825851539),(1114,132504104542368),(1115,9187383860203657265288),(1116,38689795484593007452479513),(1117,576527830432096303),(1118,1134987379708313724),(1119,80273610948704),(1120,1139544862318100653),(1121,139102114128026),(1122,1117024664621465777),(1123,9150512907648506642489),(1125,1117005969500332110),(1126,963875885588340800),(1127,117659958960158),(1128,819735405792378934),(1129,106114550423690),(1130,1139536064882999490),(1131,1117010367546597430),(1133,1121529912374952103),(1134,1116998272918749241),(1135,16376553667),(1136,136353804115998),(1137,134156727926962),(1138,136347428249630),(1139,139104933011672),(1140,1035927976296177703),(1142,12953469101),(1143,16309330098),(1144,139101174382746),(1146,1135024762164027481),(1147,139102986346675),(1148,14430003350),(1149,508960090113040416),(1150,1116998272918937664),(1151,136351656632416),(1153,1139547611231699122),(1154,9298280537558256320614),(1155,1139547611231748312),(1156,16913465473),(1157,16644055070),(1158,16644964481),(1159,12885901430),(1160,136351656714294),(1161,1139543209829310624),(1163,120960373612683),(1165,702614320642777113),(1167,9335147001364232749195),(1169,810742502202245148),(1170,126451555524704),(1171,4464503913093844484121),(1172,116560246309013),(1173,1139531665762648237),(1174,136354877939814),(1175,15369650290),(1176,216198623187427342),(1177,133056343752823),(1178,846777347206422703),(1179,2040037),(1180,62870636662092568835793031),(1181,12282175635),(1182,116009685147786),(1183,131955691233424),(1185,6494024117452704669832),(1186,1049465171377447046),(1187,1035947225669755014),(1189,106113073422369),(1190,508960090112655377),(1191,1135019269840666778),(1193,4464621025927757422624),(1194,138554371571884),(1196,905332936777318548),(1198,2170465435547780508135207559380998),(1199,1139547611231699127),(1201,797171222059466766),(1202,1116998267818156087),(1203,563012083009683516),(1204,79170139185167),(1205,113259361722383),(1206,131956832059439),(1207,6530723898583773839392),(1209,14362001441),(1210,103365838348427),(1211,38690090871222504912248857),(1212,3800308532600788828174),(1213,864776349599670305),(1214,69521130730605173787492486),(1215,12215238719),(1216,16980197533),(1217,113262583201825),(1218,396364601467789343),(1219,864757652734271518),(1220,106115020071065),(1221,1116999922856960055),(1222,391843406298734606),(1223,9335079437474352136386),(1224,1117027414004408500),(1225,8966144558747664728211),(1227,106113140924444),(1229,13892370462),(1231,1103514963975757970),(1232,7969898747490334834823),(1233,139102315061402),(1236,53802881146522191408857120),(1237,97868213076106),(1238,139104597278913),(1239,8892357570357997478059),(1241,65289410557456870878118033),(1242,869293696008462448),(1243,134156727894231),(1244,972895730905194646),(1245,133605092835482),(1246,118211594215559),(1247,8412710711340798935190),(1249,936862535503896711),(1250,1103501219409182857),(1251,968389382498336903),(1252,927847080649941007),(1253,9335079437474217869466),(1254,14094540954),(1257,1121515067424448672),(1258,7674777890846848172167),(1260,601702334265841999153923293240),(1263,76473745663681218561597640),(1264,2542573546809656607102101497795490148166779016),(1265,4928942482911772913744474685235238),(1266,133602945056918),(1269,133602945089690),(1270,106114483306650),(1271,12953428128),(1272,1139547611097038878),(1273,9335169527061367455961),(1274,136905574113449),(1275,1139547611231781084),(1277,9039899997201130422428),(1278,1026938926030594183),(1279,1139544310817661106),(1280,1089988769246183595),(1281,7895909108658951888924),(1282,133605160050838),(1283,133605831188693),(1284,133605831123098),(1285,118211594494102),(1286,6715398548333900587023),(1288,626466576583175281590834577562),(1291,133605831098551),(1292,16242221179),(1293,1035941169831927838),(1294,120960373604556),(1296,4464404833902378024992),(1297,626472924403049029917168238768),(1298,1974335),(1299,8412584591307564245127),(1300,106115489833113),(1301,16443154602),(1302,2914864804417272758289),(1303,133605831123122),(1304,134156727894199),(1305,391843957598208031),(1306,2914864804417272725521),(1307,11409768509),(1308,1040450275608019079),(1310,292759816382890001),(1312,106114214789265),(1315,1035925232752582790),(1316,131957301878956),(1320,12953297049),(1322,106114281873562),(1323,544997684231815238),(1324,1085473623336894480),(1325,564559297937638673671957897362),(1326,972895730905047175),(1327,118761685926023),(1329,132504104698025),(1330,508960090381090833),(1331,69521204589670402503540930),(1333,8855504605810728960144),(1334,623996742240588306150480822446),(1335,1035928531555958952),(1337,6936696433976766783628),(1338,15906521293),(1340,133055269912715),(1342,124806650757288),(1344,133605830877331),(1345,1121529913046130869),(1347,626472924513747514806054297794),(1348,247715023881977881),(1349,1080992019110232231),(1350,76171514204273412018700455),(1351,1035933474257379361),(1352,9298276039463033012434),(1354,544999334170386520),(1355,5132066197616877877689982276698306),(1356,14765211723),(1358,4538191810196947730464),(1359,14094516363),(1361,1080925489730166817),(1362,62871263855890825760309384),(1363,1094498966547374234),(1365,106114818744474),(1366,1040450275608510671),(1367,563014832191529022),(1368,76473745663674070125265049),(1370,9150512881256066572303),(1372,4353683833214512390166),(1373,4353868498943659786262),(1375,4722803380417381130272),(1376,3578947591070816616470),(1377,211686776753012750),(1378,576527828351696951),(1379,120960373604491),(1380,1139543762806513837),(1381,123617277192009961460531234),(1382,14497276099),(1384,95669055742095),(1386,9335119967121279697070),(1387,9335043405927614398638),(1388,12617703571),(1389,133605092581515),(1390,819738705199775883),(1391,139104060408001),(1392,3210012722241076453390),(1393,98967590600734),(1394,1026921332368310440),(1396,118209782268051),(1397,6973445756351863447584),(1398,139101174210705),(1399,819754099772031039),(1401,14765711507),(1402,990907380434223279),(1403,75264524628593670587252930),(1404,133055269953675),(1405,918831641232777354),(1407,98967590600810),(1408,563003285641371677),(1409,614073271218727776875710906400),(1411,139104932921525),(1413,139104932823221),(1414,1139545409456677018),(1415,8855306445777454497936),(1417,132504104575136),(1419,4353895520541424107599),(1420,1089974476131958954),(1421,3210089279036695240729),(1422,4353868498392762802201),(1423,1139544862251253964),(1424,626472924366137526820678467778),(1425,8117513196186397573151),(1426,14765604891),(1427,76473745632148872733720770),(1428,4722875425365692899360),(1429,698105774689484831),(1430,4612230989720588820512),(1432,864790096045736000),(1433,133605092352135),(1434,436899747295928349),(1437,1026931779137937562),(1438,130305953980587),(1439,12148097178),(1441,1135041812513849533),(1445,136351656632426),(1447,139101174317210),(1448,1089975025887764626),(1449,12617924765),(1450,16308953254),(1451,1089971176791556242),(1453,819754099772031030),(1454,563003285104230429),(1455,1026942224498704541),(1456,4464643554371925901368),(1457,508960090381475872),(1458,1139544862318362829),(1459,136904701575337),(1460,4353895502396998934550),(1462,9187505488733838868674),(1463,1040450275608289415),(1464,360331405596942367),(1465,9187505488733100589209),(1466,8116959251233207746591),(1467,66801121378416405469405320),(1468,7969754636150751019153),(1470,220377507796802436481744510990),(1471,76171514204273412018692263),(1472,133605160050823),(1473,824256600088977543),(1474,8966135533403448066102),(1475,56825306493165181198278796),(1476,968374537145409671),(1477,133605831155925),(1478,9187564044322335940742),(1479,133056343007334),(1480,103365838479507),(1481,100059920646177),(1482,106113610686494),(1483,69521204585161304847884436),(1485,76473708738656327737770163),(1486,106115020095645),(1487,139101174382762),(1489,355825057190371342),(1490,133603280502931),(1491,9335043381186522153107),(1492,7121294492848293650486),(1493,7637771781922016583734),(1494,136905506963637),(1495,12617859219),(1496,13557530771),(1497,6752183905009883537422),(1501,1139527816330961034),(1503,1099011912761753775),(1504,4612194978516896579613),(1506,73450730012249808406995078),(1507,115462546604170),(1508,927839939864977546),(1511,1974499),(1513,1139547611231781052),(1514,7600878270131204579382),(1515,8486321992267675230262),(1516,12953493664),(1517,1139544862250991788),(1518,139100369076394),(1520,11946811531),(1521,131953610063935),(1522,7969961829223346929810),(1523,133603280740522),(1524,6494042137350181625991),(1525,788223404620783751),(1526,75264524637600868633862318),(1528,1121530463741853863),(1530,16979935389),(1531,16980123824),(1532,1139532212565377168),(1534,9297807599670978142223),(1535,68727597850686),(1538,8892357580805304238225),(1539,1026919682631098536),(1540,14765670557),(1541,1044888445837303838),(1542,15368659031),(1543,136349643120727),(1544,136353804386393),(1545,106114617516192),(1546,7896134288640320413774),(1548,1103488023725990055),(1549,70428415467721786926940354),(1550,355810211233259542),(1552,139101174358189),(1553,927840490828922958),(1554,3800466176182080118798),(1555,8486430115490425069607),(1557,1085473625149415454),(1558,1012654900665982928595003260938),(1560,1035933479626268736),(1565,8855364996965891448886),(1567,7121262966551994310710),(1569,927841582420713487),(1570,576523981403512894),(1571,106114214731921),(1572,4612235521361185693788),(1574,544988887132012576),(1575,508942495779250208),(1576,576523981403381822),(1578,1117027411990945981),(1579,138548935098401),(1580,9298276039463032750258),(1581,9298194954321929101383),(1583,9187577558970112794791),(1584,1026919682631073959),(1585,1067478468093370536),(1588,105560230076447),(1589,508955141706350622),(1591,12885770273),(1594,576527830633734206),(1595,12953550881),(1597,1116991675178483832),(1599,8486322008206566809616),(1601,139104933011688),(1602,995384038738034832),(1608,9335079428127026675880),(1609,106115154485422),(1610,118209782366361),(1611,12953444525),(1612,139104395952301),(1616,9335133471322622247056),(1618,869295345544585383),(1619,4169401060405050613791),(1620,4612194984015327404061),(1621,100067302817846),(1622,14765605021),(1623,8929070908473007734847),(1624,134156727804079),(1628,139104597409985),(1632,6457018031068129869854),(1634,9335174029561080225960),(1635,1035941176207663182),(1636,98967590600800),(1637,9335169510015715664027),(1638,9335151513211942437019),(1639,76473708765688919074701484),(1642,16711819465),(1643,126456051982442),(1645,1035926881885814886),(1646,9150620988537844391975),(1647,1094500068206264470),(1648,133606300901577),(1649,133605092892873),(1650,97318457401482),(1651,139104530219189),(1652,299617156619161784526542594073),(1655,355810761995763743),(1659,516143),(1661,70376932425790),(1662,16711983320),(1664,869298093920878737),(1665,139100503261331),(1666,79173226815504),(1667,124806113878154),(1669,1116998823144915064),(1670,1085497266528452713),(1673,123315045737123898500644930),(1677,1080990366620901488),(1679,136905574195431),(1684,106114684526745),(1686,792729753094307879),(1687,3579024164908865626129),(1689,1139547611231649980),(1691,1089998668676251814),(1693,873798945037435014),(1694,279240771163602966),(1695,65289927079803932852248712),(1700,977343248056573984),(1701,995357646566055968),(1703,355820107844632593),(1705,9150404801458388541468),(1706,6752197464743073595422),(1708,1026921331764297885),(1709,9298023803246062305434),(1712,3800470679781707800623),(1714,806192165813674015),(1715,3210089283435748392991),(1716,1117025762320244814),(1717,138548129783824),(1719,644062579161038879),(1720,614061784394123961498654203919),(1721,1080977166776803358),(1722,8389615712),(1723,1135007169910759478),(1724,16913399937),(1725,126456051982423),(1726,1121530462466654360),(1727,72542264228618128427761696),(1729,62266763768837797078106144),(1731,626470506071704371203474423965),(1733,8892357563211104788625),(1735,133054732394574),(1736,55009666959184381127950367),(1738,126456051982432),(1740,9335137996364538454189),(1742,846772399001256074),(1744,2287643980713756409881),(1745,927847086824210465),(1747,133606166421673),(1748,8965991413818399473798),(1749,103365704106123),(1750,783720353943920781),(1751,69520835551190734189494319),(1753,138552290582606),(1754,1103507265045233832),(1755,698092029250625550),(1756,8707655931444491026493),(1757,873794546454118534),(1758,873798942822842502),(1759,69521389057112788866498754),(1760,62870046285209169762017416),(1761,69517699032671230961770526),(1762,16241352734),(1763,66800826302568819349110920),(1765,138554572234864),(1766,133603280724122),(1768,103915124400158),(1769,1135039061318017102),(1773,126458199982199),(1774,8855473083357954695207),(1775,4722659249833994739744),(1776,2914864812663677116442),(1777,1080962878159519856),(1781,2914878323462559227926),(1782,16308953238),(1783,139104597442753),(1784,450653698544249363225538453530),(1785,1026919682966642856),(1787,133053121749022),(1788,126456051982451),(1793,869262905857409130),(1794,133603280740491),(1798,136355683680375),(1799,16912441374),(1802,126451824091242),(1804,3542130680610878251046),(1806,9335147007960497430700),(1807,106114483224721),(1808,432393396674625562),(1809,9150553451042148909206),(1812,1117024661198004336),(1813,1035927980054863896),(1814,463918595677175822),(1815,85772108308513),(1816,950324398400258070),(1817,4353895519991332724758),(1819,111605799575566),(1821,4353895520541424082966),(1822,2287607951916737413137),(1823,6419746178422087532561),(1825,9298086840441269624910),(1826,9298122867041077305433),(1827,580990743364321294),(1829,2398324445156013711374),(1830,294663884419202946561789394975),(1833,106114483200145),(1835,15503065118),(1836,698092029250625558),(1837,9298276039463033053394),(1840,1117012018358452376),(1841,136355684073591),(1842,15502655534),(1843,475422173577717847109814812808),(1844,1040450275608486038),(1845,136354944974926),(1851,69820188958170200666505248),(1855,133056342974570),(1856,1117024656970113136),(1858,1080990362393010288),(1860,1089997567486255182),(1862,1135033558257033331),(1865,16173744174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e18a82a30ab9 0x9400284db0ae6 0x2443318093005e 0x73c1168d9c8123) (w 0x9b40f589310a7e 0x15dc6e2883d171e 0x207c17982ef0ae6 0x943cd87d10eae)) (q (w 0x1a940668093005e 0xb42ff809115f2 0x2a72066c62d0102 0x137c3868811034e) (w 0x18b401685ff0cc6 0x9b42b9883c81bb 0x20401685ff01ba 0x3362bd80cd0c5a))) (q (q (w 0x15cc4df87cb01b5 0x2b6406d40dd89b6 0x3342bd80dd0ae6 0x136c049802f004a) (w 0x1a92066c6631432 0x37621783151792 0xbc04880cd1166 0xb42ff8093004a)) (q (w 0x24c017831481bf 0x15c428e8b8e8257 0x76c33184a517b6 0x20406f812b0576) (w 0xbc04880cd01ba 0x943cd862d0126 0x2bda09ec02d0bfe 0x2a7c09e884116da)))) (q (q (q (w 0x76c5ed861714f2 0x1a9409582bb094a 0x24406680dd01be 0x1f4c50c866309b6) (w 0x94049802d0bfe 0x3ac2754091805e 0xbc04884c3062a 0xbe01280930cc6)) (q (w 0x24618a83230985 0x2440ac832d0455 0x2b7c58c823b18c6 0x1b1c5168d8e8123) (w 0xa140c48dc50af6 0x1d945fb836f028a 0x2440ed82cd062a 0x2864331862d135a))) (q (q (w 0xbc3da80250126 0x362048c02d0bfe 0x56435284db0fa6 0x18b450c802502ae) (w 0x1c346e28191028a 0x198c048881109be 0x32e2066c02d0bfe 0xb345fb80db0b0e)) (q (w 0x24c0668315055e 0x136c01787b5004a 0xb42ff86630122 0x15cc01f88d281b3) (w 0xaec0058bb107be 0x198c04884db062a 0x36450c80251632 0x17fc01787b50126))))) (q (q (q (q (w 0xb9a012c0cd005a 0x945f3876509ce 0xc4431e402d83b6 0x47a016c025005a) (w 0x2bfa017c025089a 0xfe01282371b4e 0x5ac017804b116d 0x27ec37c816f16be)) (q (w 0xfc35385a5098a 0x946f687d31042 0xc11b802d15fe 0xc344d580710016) (w 0x285c6d386a6807f 0x8dc57f8025007e 0x4408402d805a 0x18b40408621005a))) (q (q (w 0x55c18886a4805b 0x9401689eb02b2 0xfe0ac86a4805b 0x9418882e7057a) (w 0x139c4f5404b861a 0x94016804b1bda 0xc442e382e6805b 0xb6012802d1c0a)) (q (w 0x8aa025ce050b8d 0x7340fe82bd0422 0x9449e8a170d4e 0x2a9c28a8c068123) (w 0x2d540fb852f0b4a 0xb9c0258237061a 0x2062049c0250622 0x12c31083350002)))) (q (q (q (w 0x18b404080250622 0x2d7c2588b76819b 0x29b401784c502d6 0x8dc005800f069e) (w 0x7645538a170eba 0x169451782e9019a 0x8a403880930d4e 0x12c1868b550122)) (q (w 0x17f401282e70622 0x1a9c2d28b0d005a 0x12c18680710126 0xc445aa82e70122) (w 0xb9c048846b004a 0xb6012831116aa 0x2d82017cc4f0e65 0x14c43534091892a))) (q (q (w 0x11da049c40f089a 0x18a423a40cd8c52 0x36e19f8b5281b3 0x1d9206ec3350cd9) (w 0x182c3368d0103da 0x3760c480db01ba 0x1bfc38f818d0d6d 0x63470740df8346)) (q (w 0x1c3457f82910d8e 0x63439c40eb81ba 0x1c543b482910d9e 0xccc1b980eb0bfa) (w 0x3740c4832f0662 0x67440c40eb98ee 0x3743de8e0f023f 0x31a4707412b81d6)))))) (q (q (q (q (q (w 0x3ac09585fd01ba 0x1a942fe88bc81bb 0x17f408f87bc81d7 0x28945f1411f98d2) (w 0x4f629380388257 0x168a089c1131aa9 0x15d405b41538b72 0x5be0c38038816f)) (q (w 0x22020c3c6471651 0x245c563418d86ae 0x68e3238318831f 0x392a0d6c00b0cbd) (w 0xe541094195832a 0x7165668a668387 0x93a0e7cacd1835 0x191427d41ed86b6))) (q (q (w 0x84e12d82e28423 0x2fb2116c37d1421 0xd6469e42458cc2 0x9ce1c78dbe84bf) (w 0x11e215ec35b1c79 0x177c5b442e38bb2 0xba62ee8e3a85cb 0x22e2179c6491651)) (q (w 0xa8c2b442ff8c8e 0xc1e31f85ec8547 0x1fea18cc6471ced 0x190c4f1432383b2) (w 0x81e1aa82068657 0x33ea1a9c3531765 0xe41b143558c86 0x179c2fb435986ba)))) (q (q (q (w 0x7dc2bb82eb0a6a 0xe444fe43678a8a 0x84e01c82128723 0x9ca1abc35712f1) (w 0x45c07742738716 0xcae2ef832a81df 0x103c24683ad0d4d 0x34f402c80fd089a)) (q (w 0xb4012862d0e02 0x12b45c0438b81ba 0xb41c5879a872b 0x5640ab80eb028a) (w 0x17f41c587a28783 0x3ac0a2802d0782 0xe2a1e0c15902ae 0x5640ab80eb028a))) (q (q (w 0xfb66bb879a879f 0x941f9c7910b4d 0x11bc47a89848807 0xf044278403087a) (w 0x332201c02d07da 0xb41f680cd821a 0xe5c1f080d08827 0x1c543b4854b0292)) (q (w 0x1f84555832f0bee 0x1f8c41787671062 0x123c18d8315046e 0x6c44f081688293) (w 0x356c3b486cf0432 0x17dc3fb85bd146a 0x92c3c3857b177e 0x98c06982df03c6))))) (q (q (q (q (w 0x5243de836305de 0x43423785931c8a 0x21c3f188310fc2 0xc74380898d00ae) (w 0x123c18d8315046e 0x18b431084131032 0x17f420180dd0c52 0xf040128449087a)) (q (w 0x20620b4c02d07da 0xd8423b87bd0292 0x18a4316862102d2 0x1c042fe8403021a) (w 0x94224843d01ba 0xfb41e08315063a 0x15e44d54149805a 0x1c424c894282d3))) (q (q (w 0x86618d831502d2 0x1c410c80491675 0x12d210cc31b02d2 0xdcc19181b7071a) (w 0x1da410c8d5b16ce 0xc5411b87e31062 0x131422e806300d2 0xc6c0b480710992)) (q (w 0x2642bb87f68433 0xcbc3de86e90497 0x2042b88dcb0432 0x37431681690452) (w 0xc6c18a840308de 0x15e471f42198782 0x21cc6e542ef8c5a 0x86417786ce8647)))) (q (q (q (w 0xb41f6810d01ba 0xcbc1b187bc8433 0x98c18e862d0c42 0x1ef419186ce85df) (w 0xa0e13f82810506 0x18b4040824b1585 0xb41f6810d01ba 0xbbc14187688497)) (q (w 0x8641258237063a 0xf0418d831501ba 0xf0412b831a8433 0x1b3c14887bc8497) (w 0x92c04082bd1bbe 0x374316862104c6 0x2eb43b4831d021a 0x9420182190d4e))) (q (q (w 0xf0418d8315046e 0x312125c02d07da 0x1b3c43e84170c6a 0x2b0c04c808b0fee) (w 0x2b44001806300e2 0x37431680811356 0x1f8c418810d08de 0x282418d8315046e)) (q (w 0xfb41e082190d4e 0x92e1258025005a 0x8a407580170291 0x1a9c2d584530496) (w 0xc6c01288430432 0x2bac18a40178782 0x5261e080dd0c42 0x3742b98c1d0fdd))))))) (q (q (q (q (q (q (w 0x17f401683ed021a 0x5241368dcb002e 0x52600b85fd0f6a 0x31420b80490765) (w 0x13242bb844910fa 0xa4457080990fde 0x1a40318071001a 0x26ac198832f0006)) (q (w 0x18b40a483150636 0xf0423780dd004a 0x1f4c410802d07da 0x12612480170bfa) (w 0x17f40248e3d0d8d 0xb41f6810d002e 0x3994024c0dd0c5a 0x38cc3f741498c5a))) (q (q (w 0x16ac21e86290af6 0x5243538833004a 0xfb400b85fd021a 0x18b40248081005a) (w 0x94354840e802f 0xc6c03889aa8093 0xf3c02480251376 0xb400b805907da)) (q (w 0x18a43108976802f 0x5266ba88188093 0x86642085fd109d 0xc5200bc0171c1d) (w 0x5a125c3350a06 0x8d4683428397ee 0xcd418a806d0506 0x2fda141c017173e)))) (q (q (q (w 0x72411d8765144e 0x1274074838115be 0x1b43a582830b56 0x17045cf8335062a) (w 0x1b601280170496 0x2c8a066cb750199 0xce453e40e981ba 0x239c012423b867a)) (q (w 0x12ec18a424b802e 0x2c7a141c0170c32 0x1aa404042ef979e 0x2d94423836304da) (w 0xbbe18e856f05de 0x163a191cb631cd5 0x132c40b83230ae2 0x1a9c14182ef0c2a))) (q (q (w 0x9431686210b4a 0x1eec237801701ba 0xa0e247824b00da 0x10f42bc8e331071) (w 0x2752177c85d021a 0xec346813f097e 0xf7420b43238006 0xc8c09286a112fa)) (q (w 0x22c37986cd10fa 0x211c37482ff010e 0xe0423785770ae6 0x1eec1778081105a) (w 0x1cdc01687a100da 0x3ec316862901ba 0x92c224845301b6 0x9414185c1091e))))) (q (q (q (q (w 0x359c3d04283802e 0x1fd217fc62d0102 0x1e8417782ff0506 0x18a4247824b0e6e) (w 0x1e82141c0dd005a 0x10f40168737130a 0xc0c3c742838506 0x1e22177c9850f3a)) (q (w 0xbbe17782ff930a 0xe5c30c83f717a5 0x16e42a285430476 0x23bc353845b1906) (w 0xe0414189030496 0x1cda125c017004a 0x235401687a101d2 0x92c454882d0fbe))) (q (q (w 0x205a074c025002e 0x211c50e84cb194e 0x22a403687bb0e6e 0xe34012824b002e) (w 0x16ac5e783fd01d2 0x16aa074c0250496 0x3a43fa80250d1e 0x9400b824b1152)) (q (w 0x92e048872881d3 0x972020c0410435 0xa6c1fd80410d76 0x160a020c08108de) (w 0x11bc35d84391442 0x3f412e42838bc6 0xa0c10d813f04c6 0xc7411d8041007a)))) (q (q (q (w 0x3ec0e681450c36 0x30240c78a750102 0x14bc2918177139a 0x18b431086a9179e) (w 0x1a9c03680dd005a 0x16fc1cb85c10966 0x11bc2d38515002e 0x16ac1c180e90bc6)) (q (w 0x261c38e403d804a 0xf41c68a1c8083 0x1f0c46e403d87fa 0x36420bbc5e30c42) (w 0x2040bb824b0122 0x1a9c01e84cb0af2 0x18b42d385ad0b56 0x37401680250c52))) (q (q (w 0x1e4a01ec0e900da 0x1eb20bbc6210f86 0x18a423b821b892a 0x5144d4424b821a) (w 0x92c31686210e02 0x10f4074806d01ba 0x11bc46b424b807a 0x20212ec5e308ea)) (q (w 0x18b42b8857905de 0x178c23788d707fa 0x92c12e839d0f32 0x1b406e802d0c52) (w 0x92e01e843d01d2 0x186212ecc6b0e65 0x15c412e423b8476 0xff431484751436)))))) (q (q (q (q (q (w 0x374125877d087a 0x1e72125c03d01d2 0xe7406c425d8ae2 0x35fc21e85710f32) (w 0xbdc01e80dd0f26 0x235c01680e90496 0x92c2f1846f05ee 0x261206cc02d01d2)) (q (w 0x3643c487ad092a 0xf421e824b0082 0xf6074806d005a 0xb43c480dd16e9) (w 0x1f0c3d640d980da 0x3a406e86210996 0x1a3206cc0d900da 0xb417f424b8af6))) (q (q (w 0x1b410d80d900da 0x92c00b40d981d2 0x235c59584c507ba 0x178c23780dd005a) (w 0x3a424a87e701d2 0x3343c7421b807a 0x86c01e80dd005a 0x261421e89d8819b)) (q (w 0x92e01286290c42 0xb12141c21b01d2 0x13ec1f284cf0852 0x18843cc85390f86) (w 0x37401285930c52 0x5c06d8d530c02 0xb43ce878b0bc6 0x86c2bb80e905ee)))) (q (q (q (w 0x238a14dc0d9019a 0x17aa162c0250aee 0x86c31486210536 0x33407482c50b5a) (w 0xa0a066c0cd0ae6 0x1e4c06c80e905ee 0x5da066c02d019a 0x132c07480dd005a)) (q (w 0xbdc1254177819a 0x86e07480d902ee 0xc7c02b801b01a5 0x2634380850b1466) (w 0x12543e3870706c2 0x164c31686210436 0x33426f80dd004a 0x3640bb82f7002e))) (q (q (w 0xbc040401b81d2 0x104392857b0ae6 0x18b401e801b0e3e 0x3a403680dd005a) (w 0x188422689d88037 0xb400d80590c52 0x3840e6402f804a 0x14144e5898f07b6)) (q (w 0x2b3424486a7074a 0x11342078b8110a2 0x164477801713fe 0xf6012802d0036) (w 0x71a017c02f091e 0xde40e6406d83e6 0x129c46a860315e6 0x103c01e86a70956))))) (q (q (q (q (w 0x10e417b878d089a 0x6c02c88ef002e 0xd742f18025005a 0x23b43b2402f805e) (w 0x1a9c4ff8c550af2 0x16422685a7081e 0x5c012802d0036 0x3361c58740807b)) (q (w 0xc5438f815902ae 0xb42f1803d0f12 0x33438f40d9805e 0x364308818f15e6) (w 0x16422685a7002e 0xf43c480250036 0xbe017802d0bc6 0x1cdc3fa8303108d))) (q (q (w 0x15e42bb85710102 0x22a4353803d0f76 0x374316844d081e 0xb400d8059002e) (w 0xfca017c02f004a 0xbc0a2844d1152 0xb400b801b00b2 0x298c6644017804a)) (q (w 0xb2435382c6805b 0x324c63d402f866a 0x15d419a8a63005e 0xf637285890ae2) (w 0xb2066c3f90dc9 0x15c42c48335005e 0xf437280a90c82 0x1d2c648402d819a)))) (q (q (q (w 0x78c170402f866a 0x2041318251007b 0xb41a38c2106da 0x191440c40a98c4e) (w 0x96414c40cd8c72 0xb41708bf7041e 0x178c29e81e081b3 0xa445fb40dd805a)) (q (w 0x36606e80d901d3 0x35f425a8a490c3d 0x32820bbc02d036e 0x33142a181770af2) (w 0x171458386a30686 0x11bc01680d903ae 0x2a401680cd07b2 0x2a631c86451032))) (q (q (w 0x3322066c0ad0371 0x154c14882851926 0x3346bc86c117ee 0x228414440cd8c8a) (w 0x45c45384ad041e 0xb846bc87f917ee 0x2a432280cd005a 0x2a601683d902b6)) (q (w 0x30842a989690101 0x2ff439c40cd806e 0xbc49a8c9281b3 0xcd4066820f15ca) (w 0x2a4170881917ee 0x178c29e86450c72 0x1b22054c627005a 0x20464989b5011e)))))))) (q (q (q (q (q (q (q (w 0x189c01b812717ee 0x78c4b18080819b 0x334170812717ee 0x2a60548627005a) (w 0x189c13182790ca1 0x2a60548d78819b 0x32820bbc3d90059 0x78601685c518be)) (q (w 0x33610780cd01b9 0x1b04394836d011a 0x1c1c57681e10692 0x2a401b86451af2) (w 0x3341b6421b83c6 0x35e404681e10692 0x1c3c0da87330d92 0xdc0f181770436))) (q (q (w 0x2a601682e10152 0x82c1b6832f01b9 0x324c6f983b4819b 0x83c2f1853d04b2) (w 0x5de0168bf705c2 0x5dc45f80010e75 0x37cc5d780a903fe 0x178c29e82591926)) (q (w 0x2fdc01682e1041e 0xb8412c857d066a 0xb401b83fd17ee 0x2a3415b88be82ef) (w 0xb40bb81d703ea 0x6d43488a6e836b 0x5dc3598001005a 0x6241ec41b58152)))) (q (q (q (w 0x3f43948c1d03c3 0xb401b81b505d6 0x5dc05486b30002 0x7d6170802c836b) (w 0xdbc383834109c1 0x178c29e81890316 0x2640c08185005a 0x43c3738cf70e52)) (q (w 0x22fc15982e701fa 0x6d40fa81e303fe 0xdc35980011026 0x372087c1770152) (w 0x7c401682ad192e 0x606087857903ea 0x6045468c1917e1 0x5dc0fa810f0af2))) (q (q (w 0x2d74501410f805a 0x10ea0c0c4fb1c8a 0xff4359800112d6 0x78c0bb80a9006e) (w 0x3720c5c02d05c2 0x62c64b81f1194a 0x37b206ec02d05c2 0x75c3948a8d06d2)) (q (w 0xdc35982030002 0x43c00181770152 0x332087c02d05c2 0xb8408781f1050a) (w 0xb40f080dd005a 0x98c67b8e1881bb 0x7f43598001019a 0x3740fa81e303ee))))) (q (q (q (q (w 0x2a601b80a902ee 0x15c44aa82a70b21 0x2a427a838d19aa 0x2f3c2d540cd805a) (w 0x33bc131836d1686 0x12d423f872901bb 0x4cc2f98465019a 0xdc1248245171a)) (q (w 0xf6417081e30a76 0x13d42d9805305ce 0xb42f1853d0152 0x52e0a5802c821f) (w 0x431d80dd0e71 0x12d423f8073021e 0x4cc2f980cd08ca 0xb9c0a58245171a))) (q (q (w 0xf6429d81e300a6 0x14f401b82e10b66 0x2a401684f50bc6 0x1cbc2ee87268003) (w 0x38bc48d86e6805b 0x44d68230806f 0x23dc09140738f4e 0x33655788128153)) (q (w 0x37622882b90b55 0x34a087c3010e51 0x52e16f82dd057e 0x48a0bbc1031839) (w 0x240c69989f70486 0x6240bc866c8317 0x7861f387ba836b 0x204a020c0410e6d)))) (q (q (q (w 0x411841f5989e 0x90c4fb41fd8f4e 0x65437342039a66 0x82e08885e4832b) (w 0x34fa10dc8fb0e65 0x6543c94243894e 0x1e3c2ac86e2832b 0x1ccc04c87f0848b)) (q (w 0x131443c84c88497 0x6ac4c4860a84b3 0x1e64086872e8507 0xa6e0cb8b1a8513) (w 0xa22153c6bb1839 0x11dc23a898517aa 0xc1a144c4751436 0x107468942ad8a72))) (q (q (w 0x2b8a15bc4f709f6 0x67a162c27b0502 0x5fa0cfc335067e 0x67e0c4819f1a02) (w 0xb1e07884df174d 0x7cc49c8bbb13c1 0xb1c340809f17d6 0x1cb4336833f12ea)) (q (w 0x67c02282c50e46 0x67e1628bf70312 0x15c4399808505e1 0x233c24782e90e5e) (w 0x50c07e81130e4e 0x11439c85e50416 0x304c33680f10016 0x1a0405187250312)))))) (q (q (q (q (q (w 0x1b204dc09f0136 0xf140a189e101e2 0x15d42bd8437071e 0x32406083f500ee) (w 0x1c8c396866d0136 0xb146098045033e 0xccc717406d8312 0x5fa04dc72902fe)) (q (w 0x26e04d818906e2 0x26e04d828502fd 0x2b8a051c02519f5 0x304c1b8832f0662) (w 0x67e0c4866d050a 0x1b604d81d700d9 0xaa41588df7155d 0x1ce43998b53010a))) (q (q (w 0x67c0368dd10e62 0x33042b540858aea 0x1f41238b910aea 0x2141628ae3044a) (w 0x1b46e8818912ea 0x3c45394085833e 0x2f6c16680da83af 0x91e6e8857503b6)) (q (w 0x1a0404f803b0695 0x91c1628ae31722 0x67c6e8808512ea 0x1b60c4809b00da) (w 0x21601c8e7f19f5 0x34f40868df10f1d 0x398c5e2888e8137 0x941588016813f)))) (q (q (q (w 0x29940ae80ae833f 0x18ec30242478856 0xb165eb879a8553 0x3582163ce210f25) (w 0xe7420483570aa2 0xbbe24a84768593 0x3732178c43d0ff9 0x16e454b42ff865e)) (q (w 0xc0e1fe81348603 0x162a183c4951899 0x81a18fc0250002 0x181a191c26b0116) (w 0x24cc18f433199ca 0xc7e1fe81350aee 0xd0e364808b0e65 0xd941b082631b71))) (q (q (w 0xcf426d861a868f 0x14ec5bf8b6d0ace 0xc441708a6f14ba 0x15dc004831f0216) (w 0x20412489370ae6 0xd261fe82550af6 0x10e1d1804307a1 0x380a181c3030049)) (q (w 0xd2e01c86410c76 0x22ea019c0330915 0x396c52f4357893e 0x26dc37c831686c7) (w 0x7121c5c44d0986 0xd1400843b5877a 0x249c40b43458682 0x1e7a1dec7930dce))))) (q (q (q (q (w 0x57c3d380010ffe 0xf060aa8aaa82bf 0x13221e7c64f0cb5 0x57a1e8cdb71c6e) (w 0x2cf430d413d827a 0x4f6012813c82bf 0xf7c1f783e90189 0x107c238840687b3)) (q (w 0x4f440a43df91f6 0x1adc0c98e3c827b 0x43d3419384b6 0xf9e4dd813c87cb) (w 0xfce046866b1469 0x137426c8b6d0a09 0xfe6207813c87eb 0x191437984f50ddd))) (q (q (w 0x100e31d86f50c82 0x102635a808d0f1d 0x103e69984bb02a5 0x9fc13c8e1d005d) (w 0x104e19a8bf7050e 0xa1e143833517b5 0xbc14382571455 0x29c3e4425784fe)) (q (w 0x95c1b640a78fbe 0x8942d74257866a 0x95e000841304ae 0xa1e3ce86450f25) (w 0xdb2201c4030dcd 0x42d78413846a 0xcd42094415866a 0x2b7c535836c8827)))) (q (q (q (w 0x205a211c1d5066a 0x10a639b86cd0336 0x10de3808a0d0305 0x4ec394444b8002) (w 0x514265890d0896 0x9044f68adf17a6 0x6dc5fb83af046a 0x1644bf887f0312)) (q (w 0x105412b83350002 0xa2c64284228277 0x21fc12b8bf7075e 0x4ee09d841313da) (w 0x4ec19a85b917b5 0xa445fc423589ea 0xdbc09d802f17ee 0x9066be85c5066a))) (q (q (w 0x4ec19a82570ec9 0x104c11184a48827 0x9044d68b0b1632 0x95c19a8001046a) (w 0x23a41de42238276 0x333c1668bda846b 0xbc2cb83350eca 0x4ec12b822301d2)) (q (w 0x3a414b836c81d3 0x95c05240e9866a 0xcd41b7822301d2 0x1ca46058540814b) (w 0x22c21d40e98e66 0x3a2111c8e90d82 0xdbc0c48001086e 0x44bf8059066a))))))) (q (q (q (q (q (q (w 0x6dc14c8217028a 0x2fdc12b833506de 0x2ca120c13b014a 0x161c0178765061e) (w 0x2fdc12083350526 0xb7a120c2570276 0x2b0c4b5857718fe 0xa6635a85e1021a)) (q (w 0xaf408684670f39 0x25aa14cc0010532 0x1c74127818d1336 0x98c04080010532) (w 0x23c414f8b4f043a 0x26bc2cb8a00849f 0x6dc1208b4f049e 0x25fc5fb836f0312))) (q (q (w 0x1d2c12b813b014a 0x2960008059066a 0x4ee40886450695 0x7a415282a112b9) (w 0x188c16e82db03ca 0x18ec3b441e58c4e 0x22d45ec81e99992 0x90601c8b1309ea)) (q (w 0xe4120887f1211 0xdc42848b188483 0x35e4486833504e2 0x87401c80010482) (w 0x33343d289068483 0x34cc46f83f716da 0x1d2c58c85b917a6 0xcd40528b4f04e2)))) (q (q (q (w 0xe40008d79121a 0x95e3138e3c849f 0x20ea127c21d049d 0x1f1a14cc80f0c76) (w 0xe427a87e10c76 0x20bc31d880a8543 0x1a7415f8664854b 0x140416f820d076e)) (q (w 0x15c441d81eb053a 0x189c311813d03ca 0x15fc09d821f0382 0x93c27a82a50bc6) (w 0x62412b41e58072 0x39645a7420d8482 0x95e0c480390c4e 0x93c0f585710531))) (q (q (w 0xa5c31d86c0853b 0xcbc5d6836d03ca 0x79612782a10072 0x15cc13b8cef1b65) (w 0x7a410286670cee 0xafc2b886a703ca 0x16cc14e82dd05be 0xe41ae86270c46)) (q (w 0x15fc09d821f0382 0x83412b82a51212 0x79610e8241049e 0x1e4c488863b0bd1) (w 0x4f2102c0390002 0x7a41cc8bad0a36 0x241424586a7041b 0x16cc2b885370a92))))) (q (q (q (q (w 0xe437a88a7095a 0xa6212bc9090afe 0x152424586a7041a 0x12b42d985710a6e) (w 0x95c31d86e7114e 0x13a106c0391212 0x121c09f8959004e 0x123c05384a6809f)) (q (w 0x58c2b081b9009e 0x332c05982cb0996 0xa4c14b802f0152 0x2e7c0c485b317ee) (w 0xcd43a584f5169e 0x40c07e820d0072 0x8140f2810d00b2 0x87409d8241049e))) (q (q (w 0x242c053c0390002 0x2a427a810e8153 0x29e01c80a7049e 0x1e8a054c4030071) (w 0xe400087930c76 0x347c14c818d0167 0x98c48481e9059a 0x58e01c828d0526)) (q (w 0x63613186270499 0x6340f585711259 0x29c0b184f51222 0x391a0b1c0390002) (w 0x14546da418d84c6 0x7a60b18d7883cb 0x2c64252800b19c9 0xe4000858d04e2)))) (q (q (q (w 0x58c124890d0a12 0xdb401c416383d2 0x5ba0b1c16303d3 0x15cc6d9416f8ae6) (w 0xe2102c10f0132 0x162120c163066a 0x3f4081810d041a 0x42b8829905ca)) (q (w 0x2cc09d829f0072 0x35e2087c241021e 0x58c0878039066a 0x7ac1028252821f) (w 0x189c05985710532 0x16ac09e40b3814e 0x58e19a87648277 0x189c12980991215))) (q (q (w 0x24442b8892d03d6 0x13d4053816f0002 0x632059c0390166 0x35e2053c1e9014e) (w 0x1914664416f8166 0xcd40b7418d9bc6 0x2432053c039014e 0x19141a1416f8166)) (q (w 0x7a6263808b0d82 0xe414582910319 0x97c0a28314840b 0x6240db80a90206) (w 0xe4000828706e2 0x814263810f066a 0x35e42b280a703d2 0x29e059803902de)))))) (q (q (q (q (q (w 0x29c04085751219 0x30840c640a98c4e 0x29c040832d0aca 0xe405484f50c4e) (w 0x189c0538e928153 0xe419a80a8814f 0xe40538d788073 0x27a053ccfb0073)) (q (w 0xad45c486a10232 0x15e444a8e63111e 0x225204fc57b02b2 0x27e04f85791122) (w 0x1aa44db81090e09 0x2ce7188a908153 0x1bcc023848f027d 0x21cc3aa86cd1576))) (q (q (w 0x247c49487bb102e 0x28240598bf5169e 0x201c092810d073a 0x27c3fa882d0152) (w 0xc6c3bc857b1072 0xc744f587a1167e 0x211c3548003062e 0x862054c7370aea)) (q (w 0x2ce0f98c7b067a 0x21c40868cdf100d 0x2cc13080870052 0x27ac3d08b3f105a) (w 0x27c053896f062e 0x1e843ff8737063a 0x2ce01c89eb062e 0xcec3668beb18f5)))) (q (q (q (w 0x1eec059835f0332 0x2ce39b8317167e 0x205c231842916b9 0x1c4c427857517d6) (w 0x2cc19983351a16 0x2a444c83170af6 0x28a054c7df0636 0xe400087a7013e)) (q (w 0xc5c00280a916a2 0xe404f8cfa8167 0x1e843ff80a9004a 0x2ce05986a10566) (w 0x2a405983e5085d 0xe4054809f0146 0x2264012409f8636 0x28e0058005002e))) (q (q (w 0x1bd2054c7790279 0x1fba059c6ed0bfa 0x3074087c7f70bfa 0x5be2fe8832827f) (w 0x636087839d18b6 0x2b8a0ccc28506e5 0x1b3a0f4cc230132 0x2643e041f3955e)) (q (w 0x113409e42058e46 0x906158813c841b 0x4f2126c5a50279 0x226409e424f8b4e) (w 0x9de2c9850684af 0xd92143c59f0279 0x164c15d42998072 0xa8601c84fa853b))))) (q (q (q (q (w 0x4f2152c03909ed 0x16fc09e42b18b72 0xaee222813c8567 0x115215ec4490279) (w 0x114c09e42cb8b26 0xb962d0813c859b 0x4f218ac03909f1 0xae409e42b5856a)) (q (w 0xd2e01c83608573 0x267a1afc8db0279 0x164c4c843618b26 0xdc650b813c86cb) (w 0x4f21dbca090279 0xe455f43bd9522 0xfde4fb813c87cb 0x2b12201c9e50279))) (q (q (w 0x16dc09e44138072 0x108e503813c882b 0x4f2104c2090279 0x1a0c09e442990a2) (w 0x10de4ef813c885f 0x4f221dc59313e5 0x53c09e44459716 0x11262d4813c829f)) (q (w 0x4f2208c4110279 0x2eb409e444b92be 0x11465c2813c889b 0x4f2229c0391889) (w 0x240c09e4455974a 0x11c662c813c88d7 0x4f223ac03918a1 0x26dc09e44799702)))) (q (q (q (w 0x12662c98cae890f 0x4f2188c3110279 0x2f9c09e449d9462 0x12be5aa813c894b) (w 0x4f225acbd30279 0x149409e44bd95b6 0x131e671813c8983 0x4f2267ccdf0279)) (q (w 0x338409e44d999ce 0x1386699813c89bb 0x4f2273c8e70279 0xe46ef44eb9506) (w 0x13c62c9893289df 0x398a27bc03918e9 0x164c74444f98b26 0x13f62c98d6889f7))) (q (q (w 0x84a27fc5931591 0x37b409e42138b26 0x59601c81648a07 0x7a283ca810279) (w 0x264c09e401f8072 0x142e2c98e0c8a13 0x4f228dc0391605 0x141409e451d8c4a)) (q (w 0xcae195813c8a0b 0x4f2291c593113d 0xe410345259b52 0x149e2c98d36840f) (w 0x4f2297c9eb0279 0x237c09e415382a6 0x14e6483813c8a63 0x4f21a6c34d0279))))))))) (q (q (q (q (q (q (q (q (w 0x2dc09e453f9562 0xc9e01c8326816f 0x59a2a0c0390f85 0x164c15141678072) (w 0x4d609a813c8547 0x6022a2cda70279 0x12c09e41818072 0x152e2c98b568097)) (q (w 0x92049c0930279 0xe5409e40258b26 0xae015813c872b 0x9622a7c5bb0279) (w 0x80c09e42598b26 0x62e0c5813c8407 0xada042c5930109 0x37409e42b78072))) (q (q (w 0xc8e01c832281bb 0x4f2180c3010279 0xe41ab42ff85fe 0x1546502813c86af) (w 0x4f201cc039068d 0xe2c09e434786c6 0xe2e599813c86c7 0x4f22a9ccb10279)) (q (w 0x103c09e43f587ea 0x103e2ee80a6827b 0x96a2aec5d7014d 0xd46053825b86a2) (w 0x204c40b892514ad 0x36ec18b455f901e 0x94053445588aa 0x15a62ed80a68acb)))) (q (q (q (w 0x29a2b5c20d178d 0x954053456d8a16 0xa922bec4fb0adf 0x23ec3c7457f8996) (w 0x1c340c887308b07 0x16260d082a48b0f 0x1e4a2c5cbff0f45 0x162625686db0b12)) (q (w 0x16222c6c48f0549 0x162637e848f0996 0x163e3c9848f0afd 0x6240d3887f0f11) (w 0x1e842c587930b1e 0x1e4a2c4c6fd0b12 0x6242c74593854a 0x165e2c485958e7e))) (q (q (w 0x12622cfc0a50f4d 0x25fc3d38335065a 0xcb60fe85951616 0x8ca118c59f0461) (w 0x4ac03985ad152a 0x1e84118859712fe 0x8ca039c48f065a 0x26b41b2819f0aba)) (q (w 0x1e8403985890b16 0x8ce47d8caa8257 0x941aa432d891e 0x1e84285812b0f12) (w 0xdc196412b80e6 0x4ac3c9871d095a 0x4ac2ba879c8257 0xcd456a8ade8257))))) (q (q (q (q (w 0x2bcc14e8ad6865b 0x1e5c3c68b6d1616 0x1e3c2bb8df886cb 0x15843ce85b10a32) (w 0xeb40fc85268933 0x14666fc80a683f3 0x126430a85ef03f2 0x1e241b2833d16b6)) (q (w 0x180c14e88d1065a 0x1e4c040848f15e6 0x1e345b680251616 0x4ac2c481f98f2e) (w 0x1b6c3c981a100e6 0x68417c86fd095a 0x123c25686db0f26 0x1cc2b2412b8dfa))) (q (q (w 0x4ae095850b00e7 0x1ca0d0c38d1cc1 0x1ce09580590bb2 0x15b2095cbff0f41) (w 0x1e4a196c0250e7e 0xdbc3c443658b1a 0x1145524499833a 0x5c41a08ba9187e)) (q (w 0x126436d87890d6a 0x163c0cb819d0336 0x216438e879300e6 0xc520b8c7970f1a) (w 0xfa450e44998996 0x1e4a1f4c51d041a 0x149e37e871d0322 0x158638e81970f25)))) (q (q (q (w 0x1ad438e819b0f25 0x1e244c48c3e8adb 0x1e222c4c5271726 0x3d461f858b9726) (w 0x6242c480c88b1b 0x5b41b5858a8b13 0x1e220b6c5270312 0x2f40c48b9306e6)) (q (w 0xd061a08c3e817b 0x50c42c80bf0b16 0x149c0c4878d0f2e 0x162405e80c10b1a) (w 0x2ea205ec5270312 0x2e4c3c4836b188e 0x62429380bd0172 0x32c1a08b868173))) (q (q (w 0xd1205fc5270312 0x2fc05a836b188e 0x23440708b930f12 0xa405c85270f2e) (w 0x2d605e81890272 0x4940ba817107cd 0x2c03b806b00ce 0x50c09c8029016a)) (q (w 0x2d605e85270312 0x2e40c4816d0195 0x163429340b9816a 0x162a05ac0b50172) (w 0x2d402285271752 0x1e5c5af85268173 0x2f63c680b5008e 0x62407a8c3f06d5)))))) (q (q (q (q (q (w 0x2ec1b540bf8a4e 0x1e2405f80bd02fa 0x62405a80b91726 0x1b6a05ac56d0a4e) (w 0x16205ac0b50ac2 0x15c444a40b98ee2 0x1642ed84870562 0x2ee5e782d50bc2)) (q (w 0xb543d688dd0071 0x1cda01cc54104b6 0x1d8c36687bb0646 0x20dc01c87dd1056) (w 0x9f46f9823f01be 0x76c16a828f051a 0x132c2b181dd03aa 0x2ad4612403989be))) (q (q (w 0x164205ec7f50d9a 0x1fd405e8435025e 0x16440b87851072 0x15c42ba857305aa) (w 0x10d42c840bd8ac6 0xcac04785370d82 0x1f9c474880f0592 0x23e16a87ad1022)) (q (w 0x8bc20c8d0d0a3d 0x7ac26580bb073a 0x158c2ba82d5106e 0x12546d182a4817f) (w 0x1c2c59a87b28183 0x23c24a80c1017e 0x15c405e83af106e 0x16401c85730aea)))) (q (q (q (w 0x137c265856305aa 0x146a01cc1dd11aa 0x5646d781cb0722 0xa3c6f9831701be) (w 0x1be412d883704c6 0x36642c885730aea 0x121c1fc857101c6 0x8344df84dd098e)) (q (w 0xb5446a8bcf0072 0x158c0ee81d503b6 0x97a01cc4db09be 0x51448987230cda) (w 0xf9c07e84b70266 0x8240ee89bf159a 0xe2426d84df0ac6 0x23e01c837f0702))) (q (q (w 0x24205ec33d1181 0x2f42d680a51316 0x1f7c3e4808f00b2 0x326405d82d50072) (w 0x151c54385908073 0x136c298823d164e 0xe410182b1096a 0xd4201cc56303ba)) (q (w 0x9405d803909fe 0x123c15040398072 0x246547880e811f 0x219205dc283112d) (w 0x90a05ec009001e 0x64434c40bf8026 0x66c00a40c1917e 0x38bc3944015917e))))) (q (q (q (q (w 0x62443f866c81bf 0x4be05a857e81c7 0xc5c52d84bd19c9 0x1e4c5b0843917ee) (w 0x1e8444a86f9077a 0x1e3424784a716da 0xae424385ad0822 0x1a9c1db879707f2)) (q (w 0x4e610684c3139a 0x1e7435a8d8b0189 0x5b63cb841f0842 0x1943c980b5062a) (w 0x23441e1878f00d6 0x4e423c8429029e 0x27341cb84cb098e 0x1e341db84c307ce))) (q (q (w 0xfe415c8411041a 0x34f2032c7970d4e 0x54c0d08af512fe 0x1e3421480fd016a) (w 0x114408a871d028a 0x83424684c302b2 0x2d460486fd05f2 0x10a43c9848f041a)) (q (w 0x2db428280648273 0x1e5c106878d139a 0x11441b2847880cb 0x53e26580b502b2) (w 0x1e4c23c848f025d 0x234425e8362825f 0xfe415c8065025e 0xf92032c14f0846)))) (q (q (q (w 0x1e3c3c983ef02da 0x123c222887b072e 0x11e41d383ab004e 0x4e40ac84510716) (w 0x1044032851d0986 0x1e5c3c680b507f2 0x2d469e4065841a 0x4bc2bc897e825f)) (q (w 0x1a9c1d6848d01fa 0x1c74261814500ca 0x14b41d8412f841a 0xefc232839707ae) (w 0x39c2468551049e 0x1bc09788d101c2 0x1e5c3c6851d0986 0x164a037c065041a))) (q (q (w 0x1bc265848f016a 0x10a429686a680df 0x1e62032c06500de 0x1e8c2fd855d0aee) (w 0x3862b9879c80df 0x17642858b6d00b1 0x4be05387970f1a 0x7f426f82a30875)) (q (w 0x28943cb878d16da 0x4bc118812f00e6 0x33dc053412f804a 0x1dac01280590bb2) (w 0x1cc0d8832c8273 0x23ea0a7c12f0342 0x2d40fc416d816a 0x1e8c03984e30272))))))) (q (q (q (q (q (q (w 0x123c0b68255025e 0xcfc6c3879d0f26 0x1e3403987a30726 0x4e63cb812f071a) (w 0xa84215814f0d69 0xcfc6c3879d0272 0x1e3405a848f0f46 0xe343c980730f2e)) (q (w 0x4aa039c12f0726 0x4ae039876b19ee 0x1cc300806f0b05 0x1e4c24780b500df) (w 0x4e412e82c48273 0x97406b8798829f 0x53c09585e30f36 0xe1c34986750d3e))) (q (q (w 0x4e4070878f083a 0xa9426687950542 0x1e4c01280b5091e 0x1e2c09783e100e6) (w 0x1cc12e8df880e7 0x1e4c05a848f00de 0x8cc3ce406f92fe 0x123c3c980b50aea)) (q (w 0x30543f3406f80de 0x35e07e835280e7 0x1c22095c00115dd 0xcfc24784cb166a) (w 0x144425a853907ee 0x7740ec8b310a26 0x20c40ef8025101a 0xb5a097c8210bfa)))) (q (q (q (w 0xc7419f8709034e 0x17f4418880d0f4e 0x2cc441687971042 0x940ef812f093a) (w 0x7640ee850f0a2a 0x20842fe88310e96 0x1da42fe8820825f 0x1fac6068b168273)) (q (w 0x17842b8857319b6 0x121c21e87970cf2 0x143c0ef892f093a 0x53e0ee851503b2) (w 0x336c3d384531041 0x7740ec814f0ae2 0x4bc487414f83be 0x1e5c2ea853c825f))) (q (q (w 0x99c6a48cfc82db 0x20b440e85770fd6 0x143c24e85cf0bae 0x53c412880d0a2a) (w 0xba097c12f02da 0x4bc0ee81d903be 0x77c0ee81d90272 0x4ac097402f814e)) (q (w 0x4ae0ef81dd03b2 0x4be097800102d9 0xbe097812b005d 0x4ae3d380010461) (w 0x274097c88d117d 0xff42b74139912e 0xf3409a414f8606 0x2384177416d87fa))))) (q (q (q (q (w 0x243a0b8c7270e6e 0x15dc39781350bae 0x5d61fe80010606 0x5f604e887d082d) (w 0x13e440c80cd1021 0x11742fa8b1f02ca 0x21f421682bb08be 0x9542b984170aee)) (q (w 0xbc52e838107fa 0x1d043b686d6819b 0x9540668087013a 0x407280fd07fa) (w 0x33608b847f14ba 0x15ec04088971585 0x407e83fd04aa 0x69e0438175019a))) (q (q (w 0x33542fb8a8b05c1 0x28f435583050d9a 0x9540d482990aee 0x11fc0ba80fd07fa) (w 0x6a600083fb022e 0x2040d481930db9 0x69c2b984170af6 0x3f41fe8255019a)) (q (w 0xf7408b81750002 0xe0423f8a5d1b7a 0x5f2066c31f01ca 0x2c9469e4175805e) (w 0x5b20bec3fd04aa 0x36f20b6c0cd0906 0x334018816d0702 0x76c14e40cd81ca)))) (q (q (q (w 0x5b62a589ab0456 0x61404581f30685 0x69e70780a68327 0x1b1c41981af1079) (w 0x69e0d381930f36 0x20420d4c8970102 0x50a0ecc84105de 0x182a0eec477091e)) (q (w 0x48444b81df94a2 0x11840a141f3819a 0xe0443e81f988b6 0x3f40ee4203805e) (w 0x8c0c48059087a 0x82607281250242 0x85e00382170085 0xe5c10480f50262))) (q (q (w 0xf5c57d823f03f2 0x80c20b80c30192 0x4841c0818903e6 0xa401880230006) (w 0x15dc6ed80e5024a 0x85a0f9c02f019a 0x2bec11f839701ea 0x105c06180c907ae)) (q (w 0xe04230813110fa 0xa401180310006 0x10f407e81dd005e 0x494011812100b2) (w 0x3342bb8ddb01ca 0xc5c0ea82c08263 0x2c7c2fa80430a9a 0x5c15e82e5072e)))))) (q (q (q (q (q (w 0x29c0178381004a 0xcc425f84b907ae 0x15ec2b98003082e 0x15dc6ed83fd04aa) (w 0x5f40b880f88087 0x11741ff85f5028a 0x103443e843108be 0x6dc09981b10086)) (q (w 0x3f41fe82550262 0x8c090843d0702 0x39409280290062 0x10e01781f3019a) (w 0xdb4462819301d1 0x17d412681d90616 0xeec3b240e98d4e 0x3a417288ed02fa))) (q (q (w 0x16421e81bd014a 0x376c1fe82550102 0x5c48740e98976 0x6a409e86190d62) (w 0x12ec07481b302c2 0x376c35383fd04aa 0x6cc26f81a881d3 0x6f405284e481f3)) (q (w 0xffc262838d01f2 0x103449f82cb01d2 0xff412a857b0ae6 0x3a601785771bb6) (w 0x95404080a5034d 0x3e60de8ddb07fa 0x2c7c1b0853f02e1 0x1ccc3948aaf0e72)))) (q (q (q (w 0xbc21e83810e62 0xb9458f81a88263 0xff412a80a7002e 0x59c6b88184827b) (w 0x88c09e83610bea 0xf5c07c81b30262 0x3a420b84bf0972 0x48402c80fd0266)) (q (w 0x39409280290062 0x9542bd80810ae6 0x3342bb8ddb07fa 0x5b2074c04303e6) (w 0xb2c22e817d097e 0x15dc25c813c81f3 0x2c7a090c5730af6 0x29c00b82e50932))) (q (q (w 0x48420b84190352 0x2042bb82231bb6 0x15cc1fe82550af6 0x105c1f8817c8243) (w 0xc07c812107ae 0x274c58740f98af6 0x11dc24784950d9a 0x88c07c81850116)) (q (w 0x2042b98059087a 0x376c1fe82550af6 0x193400b40f98aee 0x1c7439781eb014e) (w 0x7cc02180e901f2 0x15ec2bb80811bb6 0xc407e83fd04aa 0x33407281250052))))) (q (q (q (q (w 0x5600a86808053 0xff412a85770a31 0xa41068025019a 0x1ae463f814a8053) (w 0x204506808b012a 0x1541fe82550af6 0x10e31b8dda8063 0x40018a290239)) (q (w 0x152445340558666 0x33601783968117 0x2352072c02f094d 0xbc00840e9805e) (w 0x36017800c8023 0x2db2003c02f000d 0xbc59040f9805e 0x4c6017842e8243))) (q (q (w 0x10da099c02f10b1 0xbc5af413d805e 0x5860178b728297 0x263a091c02f0245) (w 0xbc0f3416d805e 0x5f60178a5a82e3 0x14ea0c9c02f15c9 0xbc4df41a7805e)) (q (w 0x77601784ce83b3 0x1e20f3c02f180d 0xbc26a4079805e 0x7e6017850883e7) (w 0x362a101c02f0459 0xbc6024209805e 0x8b601782c2842f 0x21f2117c02f1ab1)))) (q (q (q (w 0xbc0294233805e 0x8fe0178c6080a7 0x62a079c02f01e5 0xbc180418b805e) (w 0x93601783f48487 0xdb2017c02f017d 0x5c051833502fa 0x29c3e48149033e)) (q (w 0x15e46ca87930ffe 0x1a5422040bf8002 0xba423d845701aa 0x34f402b8097073a) (w 0x123c2734097830a 0x69e0d382e081ab 0x11f44a341db83b6 0x60c0ae8074849f))) (q (q (w 0xf3c00c4075815e 0x2c40df801d019e 0x2df412881850306 0x7b200ec26f129a) (w 0x1d2057c26f0442 0xc5409480190a1a 0x87c0588185129a 0x741c2825108ce)) (q (w 0x21c057826f06b6 0x2ab40148e688033 0xdd40bd8720803b 0xdd40bd407586ee) (w 0x1dba057c7bf06ee 0xdd442f40b190be 0x33e3e685df06f6 0x1f342ef85750161)))))))) (q (q (q (q (q (q (w 0x2c61bd83750ae2 0x1d43df8577019d 0xdd442b40758ede 0x215c3e340cf86ee) (w 0x1d62bd80748253 0x1f541bb83750251 0x1d603a87bf0162 0x1d43c580cf0269)) (q (w 0x135c09040b18f8e 0x2c605887d4819f 0x15d43b741298ae6 0xddc1ba8ba30132) (w 0x4a43df87210162 0x1e2c000890e8163 0x1f3405885d700ea 0x15dc03ac0b1004a))) (q (q (w 0x1dba057c721015e 0x1d603a80af0af2 0x79a057c1b706e5 0x2872058c1db0216) (w 0x3fc616410b89ca 0x368439440ff80ea 0x9ec5f441298dce 0x994134865882bb)) (q (w 0x3b622380ec83b7 0x72a05ec0130179 0x123407383ad02b2 0x23e400b820d03ba) (w 0x1361ae804c81cf 0x13a0f6c00112fd 0x6e408a8599087a 0x36c16981570392)))) (q (q (q (w 0x2bbc4788b9f17c2 0xa1413f85ad03ca 0x18b46108bf717b6 0x1bc3c6873f0c62) (w 0x1ffc5128335058a 0x7b40fe85790002 0x194118404f8256 0x13e02780010ffe)) (q (w 0x1e9a095c58100b1 0x796207804f809e 0x662053c04f014d 0x13c16d4199836e) (w 0x1c0c98bdc83db 0x1ccc0c8881283fb 0x1dfc0b8421f8e1e 0x7e20b8c803089e))) (q (q (w 0x55c33d8d1b1d0a 0x17640b8879c83f3 0x7e40ab800b0bb6 0x8c609389aa82e3) (w 0x178440185770ad5 0x5c412b82310f3a 0x55c0058013000a 0x65c409417183f2)) (q (w 0x67440941f98e66 0x5a435342318e66 0x4c00282570276 0x160058157059a) (w 0x5a617184010541 0x1bbc082818500f6 0x13c409819d1006 0x940b880a684ab))))) (q (q (q (q (w 0x4440ec4005800a 0x106413180ca82e3 0x766280883c8197 0x10fa12dc04f0825) (w 0x1edc000879d02d2 0x95403d8105032e 0x200c39987f10dde 0x13c674407b9026)) (q (w 0x13c1918080820b 0x13c69e416980ea 0x976088848884ab 0x94a128c04f04a1) (w 0x13c14c4253809e 0x99e027835884bf 0x60a0c2c04f0309 0x13c16e4183809e))) (q (q (w 0x9f6027834a84df 0x2ffa141c04f05bd 0x13c3a1428d809e 0xa660278ac0851f) (w 0x1a2a14ec0750cad 0x1d42da42a380ea 0x20602780808577 0x2aba160c04f1659)) (q (w 0x13c23a42c3809e 0xb260278926858b 0x28d2069c07501a5 0x13c27b42cb809e) (w 0xb4e0278354859b 0x156a103c075040d 0x13c18c42d7809e 0xb7603a84a085b7)))) (q (q (q (w 0xc9a068c07501a1 0x13c04d42df809e 0x21602780848137 0xc8a15bc075056d) (w 0x13c1e842e380ea 0xbbe0278de085d3 0xfca11ac04f0469 0x13c2ae42f9809e)) (q (w 0xc1602785648603 0x25a0d4c04f0351 0x15a203ac075009e 0x13c0944097809e) (w 0x4a60a28254809f 0x307218cc1550a5d 0x1fc42bc8081043e 0x77402a80fd0e66))) (q (q (w 0xae41d681cb0dc2 0x2a7a18fc3a90fae 0x1f5c072847f07b6 0x12f418f831a8647) (w 0xc8c10684850dc2 0xc7e000800b023a 0xc7c191c0050d11 0x1b8425e831a863f)) (q (w 0x9cc27243278646 0x130c4e68b4f07ba 0x83437084bd153e 0xc9c19182b900aa) (w 0x1b840ee4273863e 0x371a139c273063f 0x6dc338851d07e2 0x394409828f0d92)))))) (q (q (q (q (q (w 0x1fc423c838b0fae 0x8342468027138e 0x9c54486ee804f 0x9e13980010f3a) (w 0x87c01380fd04a9 0x1ccc0aa81450e1e 0x87e14f81ec804f 0x1bbc40981f90549)) (q (w 0x130c24781150996 0x9c106847903ba 0x15fc261402784e6 0x67423c848f041a) (w 0xad408d82ec83f3 0xa042088de284e7 0x31c353808104f6 0x1b2409b83ef0496))) (q (q (w 0xa3c26d83e902da 0x1fc41cc83ad1092 0x3944e3848d1602 0x2a243778391022a) (w 0x7e40a281550e1e 0x204c01387b70fae 0x1e7423c848f0716 0x1ccc10689bd04e6)) (q (w 0x154c45386f8818f 0x47460e808108aa 0x14bc3f887330462 0x130407e84bd07ba) (w 0xc7c34484c90986 0x1edc3eb80c70dc2 0x16002820d004e 0x9e4098aa30f6d)))) (q (q (q (w 0x152063c001187d 0xdc06f40558016 0x37e2f08282806f 0xa22082c5d10209) (w 0x69412341379af6 0x208c3ad8168834b 0x8c62ec80a683f3 0x3a32123c3fd0269)) (q (w 0x1cca139c0a712ce 0x9cc3db86c903f2 0x5a2042c897010a 0x1b04394874d1016) (w 0x14c0fcc1650f5a 0x21418e8317044e 0x14e0008003112e 0x93c29181650abd))) (q (q (w 0x14c0ba83990742 0xc17384cb0606 0x15cc00785770052 0xf742628a9f0886) (w 0x15ec12383cd02b2 0x122c07c81f880a7 0x15dc2bd857302ea 0x70c01480e30406)) (q (w 0x56454f89811186 0xf740078003079a 0x14e02982470002 0x6a2042c4f9014d) (w 0x38e2bd80530aee 0x1784071810d10b5 0x1e540b486b481c7 0x38c38e87890e7a))))) (q (q (q (q (w 0x1ad2071c57b00a6 0x5a63ce879314ca 0xf9c0d4cdf90609 0x38c02c85770387) (w 0x38e44b805307ba 0xa4101889d082d 0x7e626284c908ba 0x7e11a8c0f003d)) (q (w 0xf0c101c5390282 0x96402c8947128a 0xf241e38202844f 0x9641138417078a) (w 0x3a40de81f900b2 0x13142bb802909be 0x3c00180e30992 0x20402983dd0016))) (q (q (w 0x38e2b988970af6 0x13242bb80430609 0x105a0dec05307ba 0x1ca20fcc9470266) (w 0x2632101c0810446 0x21d4380810d0062 0x1641018169062a 0x15cc2bd81bd041a)) (q (w 0x15dc02184c50996 0xc61ee84c900a6 0x38c01881df0355 0x8cc279894e8063) (w 0xc1d983c3071a 0xaf40ba857707ce 0xf7401881bd0992 0x6c445840e3801e)))) (q (q (q (w 0x38c27280591af6 0xe642628053087a 0xf9c00183b3071a 0x132415e81750aee) (w 0x3c1ee8031037a 0x5a6494897c81c7 0x6ec0b4801b014d 0x7a00dc0591af6)) (q (w 0xaf4113801b036e 0xf9c1d980590992 0xda00dc4c509be 0x14e400d81890282) (w 0x25141e180e309be 0xaf40fc81750766 0x132426285770052 0xc01881bd07ce))) (w 0x14c1ee800b001e 0xdc57b0102 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(2,131955824672880),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413281),(11,1458299),(12,2900664380113412069922025073008657),(13,113809789403275),(14,127008090284239),(16,136901480046743),(18,1007731),(19,131954281152545),(20,14161666199),(21,100614911615090),(22,126458199466014),(23,64987289796530653948436616),(25,69521204589650608743833750),(27,10470228001),(28,139104395567159),(30,16711606311),(31,85221950144618),(32,1116998272918429726),(33,126457998655607),(36,4538444041465041969177),(37,846777345394131058),(38,67078128672815),(39,684599923609698330),(40,1040449725517127830),(41,13893034123),(42,106113409409163),(44,14362787926),(47,117659958960234),(50,118209714733110),(54,96216998486046),(55,119309226369078),(57,963883580156223566),(58,2393606614692904121077043770417174),(60,616559730283776518244101374091),(61,8855401038960741212272),(64,1425454),(66,136354877882483),(69,1121528812796190873),(71,119303521828896),(72,126456722931745),(73,968371787627937906),(75,8188223543),(77,62266394973562410019053594),(79,9150620984692910014584),(80,294653608033182348305372545055),(81,13020323963),(82,16980295873),(83,999542),(84,93468824330354),(87,106114684493969),(88,1121496924073320583),(89,138548666654744),(90,12214255649),(91,16174719090),(92,7896156823132741820441),(93,12147884065),(94,13087801377),(95,12953444448),(96,5756041752418271371295),(99,869293696008462390),(101,5903611202507966652465),(102,116561924391106),(103,76473745650155024905994434),(104,15052993577442018517068),(105,4206091864025759563782),(106,139104931954777),(107,6751801091344908345358),(108,1134986279256711183),(109,16980000925),(110,124259243548786),(111,391843407506751510),(112,113811668205622),(114,977399330331181209),(115,1040449721489907826),(116,139103053611202),(117,1134987379708313723),(118,64987621918987124745617555),(119,9187559539076192723097),(121,75263565325837645441851527),(124,1121515618656944322),(127,15089589791725851959306),(130,4464575984431777832985),(132,968389930576674995),(133,9298113891733163573404),(135,138552290533454),(137,824242854582894622),(143,1135012667468292127),(144,76473745650158873196691650),(145,98968060395688),(147,131953677688944),(148,85214298890262),(149,64684246473185580632244249),(150,6241738779),(151,864771402066083873),(152,9335174016915689980018),(153,121510599205058),(154,12281856078),(155,8486430115491096485970),(156,7637816817918155997217),(157,124258908258418),(158,9335174030109561127026),(159,76169927248248601179316246),(164,16912441440),(165,121509458231453),(167,13893034102),(169,1139547610090717298),(174,6457139642003507781767),(175,9335043406478376927403),(176,1121515617918664857),(177,1139516820543619244),(178,9150666050926625734753),(179,46547997923662166885662742),(182,1139526168003281090),(183,126452226809958),(184,8154429269961918849171),(187,2914833287466285522969),(189,355825057190502431),(190,58640023505268317957251218),(191,12886147105),(192,76170222544830296958304288),(193,17594266632206),(194,17594266599438),(195,508942496047685664),(197,76473745587108476802629746),(198,9298194954321861992519),(199,14765670539),(201,100617327837352),(202,6715299442754557566990),(204,106114617385105),(207,1482875),(208,136354006147224),(209,4612194960922563051549),(210,34155733288652300682928142),(211,136901479989383),(212,15436529779),(213,10201727009),(214,13825663123),(215,4169428061659701960721),(218,8117432186925086769185),(225,1035946125352681626),(226,8486475169637500305608),(227,873790146729820294),(228,873792345753075846),(229,873796743799586950),(230,124804368777350),(231,8597218685024632193230),(232,4538444013425616412704),(233,873793445264703622),(235,6936696433977102327948),(236,1080927140004552803),(237,123616354697173141394153506),(238,118207835979890),(239,106113140916257),(240,136352327729185),(242,8188125271),(243,98967590625448),(244,7600869300870536617999),(246,531455546046693398),(247,10847144912192706764806),(249,1139511322314227851),(250,8854869536682698727456),(254,9334876754598251790471),(256,1035927981531660455),(257,8855473083362116239456),(258,113262784274447),(259,247607654672743911656362598414),(260,1085466478256726161),(261,7932807100959110078600),(262,14430134386),(264,508960090113048608),(265,126456723038272),(266,85771571437601),(267,1085484072456175761),(268,138555109105784),(269,8854874052928253198366),(271,806209208243904534),(277,95669055742090),(278,4239503976261267602014413354270856),(279,100616723824797),(280,8188223575),(285,1139544861378838696),(287,98967590600871),(288,12148170866),(289,76473745564587181741719666),(290,510086307918688286936800813088),(293,1080977167783157775),(294,75264155662186448107577458),(296,26391433494542),(297,25841342136334),(298,17594266632214),(299,873796743262683250),(301,8187994167),(302,972895731106128019),(303,35737886392352),(307,35738154827808),(311,531455546046595094),(312,1139547611030061237),(315,1859699),(318,35738154893344),(321,531454995955236886),(323,134705409581170),(326,8389599347),(332,436866758121570326),(333,3579060206901097914393),(334,1841990940500246534),(336,53332220182560),(337,1837523629186318408),(338,53332488683552),(339,64684246648816068347559967),(340,4612235521360850067548),(341,100617462005907),(342,4464643552723061112888),(344,139104933027954),(345,139104664330354),(346,12282388594),(347,123315045737123898165157920),(348,12013690994),(349,36272091640008665385730100),(350,14295916658),(352,563016478237302816),(353,68727396507755),(354,7718395991),(355,819707914578296858),(356,544983387358937113),(357,355801964828868625),(358,8188272743),(359,121508719665298),(361,67078330433601),(363,16949685328359529442341665865445228578),(364,563003285641101341),(365,1040393640692121632),(366,15052993577442018426905),(367,8389574763),(368,16711606438),(369,30225543778783187941187601),(370,134704335839346),(372,7747992842361058353166),(375,355810211233259546),(376,7785057471694914379807),(377,4169401045560368422944),(380,65289926719473073588002833),(383,106115020046450),(384,8188223591),(385,13893034107),(386,966771),(387,544988887064903712),(392,12282028146),(394,53332488618016),(396,100616723734642),(401,131950657454192),(408,62870562857093628412641416),(419,76171477238713925323776114),(420,136903090692231),(422,136903694655602),(425,6752183906659150979086),(427,302093943761077183414962348064),(431,1121515066015146098),(435,1121523315976364201),(436,680086977596620831),(440,124258908299378),(444,1040449725516685447),(453,118207097659506),(458,1121514514984001650),(461,127005875183751),(463,9298023808193931911324),(474,8486475169637500330190),(477,12953559070),(480,12953469085),(490,8855365002462174257199),(492,62267169880960587116134536),(495,34155733464320174276665358),(499,118211057238130),(502,138550679920694),(508,124259243802738),(513,100616455241842),(514,43985767317518),(515,43985767284750),(516,7600878292668978028559),(517,8486470663288825241750),(520,124259243827314),(522,1139534964968824946),(529,124259646742642),(532,118761685827698),(537,1139531665762771132),(540,1116998272919207993),(543,436879402505281550),(548,139103389261938),(549,1139547610090496114),(550,136904365744242),(552,8338748052324194598966),(554,7158183473546854973554),(561,131955220938833),(564,7084342435913606955041),(565,1139547610090455154),(566,117655731068958),(568,9298276030114096889970),(572,118761685311602),(579,134155586953330),(591,299617459219596615550576746528),(594,103366375325810),(599,12282282098),(606,118208976740466),(608,128107534303346),(611,118211527385202),(620,139103388999794),(624,1139547609687883890),(627,139104932790386),(628,544988886527975456),(629,1121520564311597170),(630,463918595744325646),(631,292766964349526048),(632,126458199466099),(634,139104932995265),(636,136354877857907),(637,1035941171979771982),(638,1117005965272440910),(641,12282151026),(643,124257096065138),(654,120960709116018),(656,62871263855890825760325768),(658,7158120411606125953138),(660,26297051454946046162239519),(663,100616723710066),(665,1040449725516800150),(674,127005875314802),(679,1121520566325100658),(680,118761685434482),(682,11409006619),(684,4169256924873861890073),(693,968387179918213234),(702,1035941172181098574),(706,9298023790046486437952),(707,85769021300769),(718,111611974221965),(729,16174817453),(742,1135043461982617780),(769,14765629579),(773,10470162465),(793,117657945587801),(805,1139543208419590174),(812,15089887040847405711394),(816,136905372786904),(822,12886179873),(824,7564079388915934544008),(825,3350823),(831,12953403549),(832,80273610948638),(834,1035908187906162790),(836,1080944184179867760),(843,118761685434439),(850,80273610948714),(851,1884387),(861,117659959230487),(865,810742502202146832),(872,9298086840439994327101),(876,851249056633938012),(896,391843406298734618),(928,864771402066083904),(931,927821796849270862),(932,1139542659805020272),(940,463919145969926223),(942,126455515504777),(946,103366039814316),(948,1135006073687965820),(983,14497112150),(984,616567892931419408538531381442),(997,14161395859),(1067,508960089509019718),(1069,16912400414),(1072,14429905043),(1075,1117012018828288152),(1078,9335174030109896532046),(1079,436897547735801887),(1083,7158183477946310934662),(1091,139099832139930),(1097,136353804632183),(1098,136354878374007),(1099,12886081569),(1105,100616656593031),(1107,136904768675993),(1110,103914385932352),(1113,13825851539),(1114,132504104542368),(1119,80273610948704),(1121,139102114128026),(1123,9150512907648506642489),(1125,1117005969500332110),(1126,963875885588340800),(1127,117659958960158),(1128,819735405792378934),(1131,1117010367546597430),(1134,1116998272918749241),(1136,136353804115998),(1138,136347428249630),(1142,12953469101),(1148,14430003350),(1149,508960090113040416),(1150,1116998272918937664),(1151,136351656632416),(1169,810742502202245148),(1172,116560246309013),(1173,1139531665762648237),(1181,12282175635),(1185,6494024117452704669832),(1189,106113073422369),(1190,508960090112655377),(1193,4464621025927757422624),(1202,1116998267818156087),(1203,563012083009683516),(1205,113259361722383),(1206,131956832059439),(1209,14362001441),(1213,864776349599670305),(1216,16980197533),(1217,113262583201825),(1220,106115020071065),(1222,391843406298734606),(1227,106113140924444),(1232,7969898747490334834823),(1233,139102315061402),(1241,65289410557456870878118033),(1244,972895730905194646),(1246,118211594215559),(1249,936862535503896711),(1250,1103501219409182857),(1251,968389382498336903),(1252,927847080649941007),(1254,14094540954),(1271,12953428128),(1272,1139547611097038878),(1274,136905574113449),(1285,118211594494102),(1297,626472924403049029917168238768),(1307,11409768509),(1308,1040450275608019079),(1312,106114214789265),(1315,1035925232752582790),(1320,12953297049),(1322,106114281873562),(1324,1085473623336894480),(1330,508960090381090833),(1342,124806650757288),(1354,544999334170386520),(1356,14765211723),(1359,14094516363),(1372,4353683833214512390166),(1373,4353868498943659786262),(1381,123617277192009961460531234),(1390,819738705199775883),(1393,98967590600734),(1396,118209782268051),(1401,14765711507),(1407,98967590600810),(1413,139104932823221),(1422,4353868498392762802201),(1423,1139544862251253964),(1429,698105774689484831),(1438,130305953980587),(1445,136351656632426),(1447,139101174317210),(1454,563003285104230429),(1457,508960090381475872),(1459,136904701575337),(1460,4353895502396998934550),(1463,1040450275608289415),(1464,360331405596942367),(1468,7969754636150751019153),(1473,824256600088977543),(1476,968374537145409671),(1482,106113610686494),(1483,69521204585161304847884436),(1485,76473708738656327737770163),(1486,106115020095645),(1487,139101174382762),(1493,7637771781922016583734),(1504,4612194978516896579613),(1507,115462546604170),(1511,1974499),(1516,12953493664),(1517,1139544862250991788),(1520,11946811531),(1522,7969961829223346929810),(1525,788223404620783751),(1528,1121530463741853863),(1530,16979935389),(1540,14765670557),(1543,136349643120727),(1544,136353804386393),(1545,106114617516192),(1550,355810211233259542),(1553,927840490828922958),(1554,3800466176182080118798),(1555,8486430115490425069607),(1557,1085473625149415454),(1560,1035933479626268736),(1565,8855364996965891448886),(1569,927841582420713487),(1571,106114214731921),(1572,4612235521361185693788),(1574,544988887132012576),(1575,508942495779250208),(1579,138548935098401),(1591,12885770273),(1610,118209782366361),(1612,139104395952301),(1620,4612194984015327404061),(1622,14765605021),(1635,1035941176207663182),(1636,98967590600800),(1643,126456051982442),(1646,9150620988537844391975),(1664,869298093920878737),(1665,139100503261331),(1666,79173226815504),(1684,106114684526745),(1686,792729753094307879),(1687,3579024164908865626129),(1693,873798945037435014),(1700,977343248056573984),(1701,995357646566055968),(1703,355820107844632593),(1714,806192165813674015),(1717,138548129783824),(1719,644062579161038879),(1721,1080977166776803358),(1729,62266763768837797078106144),(1749,103365704106123),(1750,783720353943920781),(1757,873794546454118534),(1758,873798942822842502),(1760,62870046285209169762017416),(1761,69517699032671230961770526),(1765,138554572234864),(1769,1135039061318017102),(1773,126458199982199),(1774,8855473083357954695207),(1777,1080962878159519856),(1781,2914878323462559227926),(1783,139104597442753),(1799,16912441374),(1802,126451824091242),(1807,106114483224721),(1809,9150553451042148909206),(1812,1117024661198004336),(1813,1035927980054863896),(1814,463918595677175822),(1825,9298086840441269624910),(1830,294663884419202946561789394975),(1833,106114483200145),(1835,15503065118),(1843,475422173577717847109814812808),(1856,1117024656970113136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577354 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc09c806914a9 0x6c04e860b0016 0x7e2ed83048017 0x15dc02983dd0385) (w 0x1e6c21580188063 0x1aba00cc6b50f3a 0x62071c73314ca 0x15dc10180e31ade)) (q (w 0x2742bd80810ae6 0x14c02c800b0036 0xf7426284cb0062 0x1bdc5ae87388017) (w 0x56400540198e52 0x6e07e81848017 0x19c2018c20d0985 0x12c17340538076))) (q (q (w 0x13b204ec2b50622 0x202421080ad01b2 0x4e647080a681c7 0x5a639c819d0f79) (w 0xba20a1c1610285 0x67604c8175883e 0x1d1c04086890182 0x15dc2bc85711302)) (q (w 0xdfc1c088bf0d02 0x176c16141bd8392 0x7262e780a68387 0x106c20283e30629) (w 0x80e2bc808083f3 0x203a111c26d040d 0x6241b942278602 0xa445ce8cc88467)))) (q (q (q (w 0x252c0c482330516 0x290201bc1ab006e 0x2bc01b41ab8312 0x2e7409183c0815f) (w 0x2bc14581ab0312 0x2b8c0c88cc8815f 0x62470f41ab9246 0x8d62c388108467)) (q (w 0x6aa123c5750101 0x2bc01b8233188e 0x52057c18917b2 0x332003c007001a) (w 0x66c39c4015874a 0x77a0d5c8190d9e 0x202057c037015e 0x72c23841df8af6))) (q (q (w 0x14c0724233839a 0x62428e817f112e 0xe2c23c8009015e 0x52c255817e80a7) (w 0x2bc336847900a6 0x7240f040538012 0x5fc0298025095a 0x45401d8141015e)) (q (w 0x2bc0c4817f112e 0x70e0e180b480a7 0x9420b4c1691031 0x332065c4070196) (w 0x2020e4c8f91416 0xa4242424f84c2 0x131c0358dc084a3 0x5c40a5812f008e))))) (q (q (q (q (w 0x83401883e7139a 0x5fc029818902aa 0x2bc05e88970cda 0x3d419b81728297) (w 0x4bc0a88daa81eb 0x62403e833b03ae 0x225c336817f00a6 0xa340f0407d815e)) (q (w 0x5a40bf814b095a 0x5c6057866d067e 0x2d20b9c11716f1 0x940b88173012e) (w 0x340a58897062e 0x5fc336815101ea 0x25e03e8189015e 0x176c161898102d1))) (q (q (w 0x6241e28173016a 0x2bc44b866d02fe 0x32540e141718296 0x6d419f830902d2) (w 0x3dc0b880cd07e2 0x30c14a822d004e 0x1c4034894318de 0x3d40068045012e)) (q (w 0x19b40bf818902a2 0x52c05780bd112e 0x114105400d80fa 0x4bc0a680f50022) (w 0x5fc0298189001a 0x1f405788970cda 0x4415780ec801b 0x3c44d98045019a)))) (q (q (q (w 0x394017814d0222 0x3403b807f025e 0x19b444b80bd00fa 0x14c057818902fe) (w 0xbe17a826e801b 0x2bfa029c48f0d2d 0x1bb47298989188e 0x8d40cd81970d8e)) (q (w 0x1b1a03bcc6f0e62 0x107c4f781b705f2 0x198457f87ef107a 0x12b45b3834d003a) (w 0x176c66b805f1696 0x1cc4000879b00ee 0x1b1c04682e880bf 0x107c4f781b7041a))) (q (q (w 0x198457f87ef107a 0x1cc403b8b67003a 0xfa03ec4ad069a 0x1a9c1ca84c101ba) (w 0xfe25685f700fa 0x1f6012805f014d 0x23ec3f7403f807e 0x387c45a8afe80ff)) (q (w 0xba421086c7036e 0x2042b987ef0132 0x1dc2ba820d0822 0x25e353807d0e62) (w 0x95c05ec115138d 0x3b610680c38016 0x834076819d0fdd 0x29c03b87d3002e)))))) (q (q (q (q (q (w 0x20f403e805f0e62 0x11c29040f1812e 0x2340e283b50d8e 0x3134174848f010e) (w 0x83407687ef083e 0x29c00b819f02fa 0x1f4c06e80f10102 0x210402f873100ee)) (q (w 0x25c41e86a700fa 0x2f04421403f807e 0x2c3868b4f0fde 0x1a9425e805502b2) (w 0x20f403b81150222 0x11e01f807d0ae2 0x1544028848f00fd 0x20f403b820d008e))) (q (q (w 0xfe01f807d0ae2 0x1b1c023c1990101 0x109c52c883c80ab 0x22402a405f884a) (w 0x1dc1524055812a 0x8ac13f8d2880ff 0x5e411c806315fe 0xccc0aa8241062e)) (q (w 0x134c38681b30782 0x59a031c07d0996 0x294421407d828a 0x342031c03f00c6) (w 0x1540a3805f053a 0x61412a831500ae 0x43403b881f0eae 0x18c39880010f36)))) (q (q (q (w 0x2944386803f1002 0xfc031807e807f 0xc01183d8807f 0x215c1cc848b023a) (w 0x131426183d3089e 0x21c3638145050a 0x40c21f8d2f04aa 0x107c18a84cb0e62)) (q (w 0x15d42bd883d0fde 0x123c000879b00ee 0x8e01f86ed0c66 0x1dc47d85751079) (w 0x5a011c7ef0046 0x15ec0114055843e 0x15dc66b80a68047 0x4244e3405f8002))) (q (q (w 0x1e6c07e81071002 0x9400582570506 0xfc376819f0fa6 0x8c040883303d6) (w 0x42bb8cd70f36 0x17e02f8017053e 0x1e6c03b81770e61 0x8c04086ed0002)) (q (w 0x8e01f805f0fde 0x155a01fc2fb00a9 0x20202ac05b00ba 0x5640f9405b844a) (w 0x17e6b2801680bb 0x153a031c43903d9 0x1024612407f857a 0x6fc12940898d6a))))) (q (q (q (q (w 0x4400340978382 0x466ed80a6800f 0x1ad2068c1e50121 0xa82076c5e10596) (w 0x17843c780ed08e6 0x3c627e80a681db 0xc5207ac2ef0405 0xada07bc41b09a2)) (q (w 0xbf432c810785ba 0x6940c1411181ee 0xada097c08d04ea 0x3dc27482a30936) (w 0x132c0a28030828f 0x14407e82a504aa 0x14600e820d091e 0x19203ec07d04a9))) (q (q (w 0x1f20a5c8930baa 0x43403e414d892a 0x34b40404167892a 0x5ce27c830482e3) (w 0xc1a071c0e30d9d 0x225405341799876 0x4ec0c781ca832f 0x3944dc80cc8277)) (q (w 0x25e04b82068333 0x308a0cdc4a90bed 0x696138861b0ace 0x139a0cdc5430335) (w 0x151c51141b38262 0x6120dfc0e90952 0x4c43d841c187be 0x17c20e1c20d0562)))) (q (q (q (w 0x8341588131039e 0x2fe05f80808263 0xe940bd80e91531 0x110c00a417b8732) (w 0x1a00ac4890916 0x9fc14282790176 0x2042003c18906e6 0x8c408407780ee)) (q (w 0x9bc15f80d28047 0x15c0f580950506 0x394128819880af 0x61204ac0cd0742) (w 0x97202bc25500ae 0x304415040bb889e 0x396296842881a7 0x2020ccc3290575))) (q (q (w 0x92410041c583e2 0x73e0fd80808397 0x2020ebc2290101 0x92405541e584fe) (w 0x7b612487ca8157 0x2020bec17d0101 0x2e0c04041f197d6 0x8065c4808083f7)) (q (w 0x291a105c8770101 0x9243ae42258492 0x8ae68080808453 0x36b2116c2490a49) (w 0x9243b242358492 0x49e09380808473 0x202128c2491165 0x924681425597c2))))))) (q (q (q (q (q (q (w 0x1b6036808084b3 0xcc2019c2490065 0x27c040425d8492 0x58e1248162813f) (w 0x202124cdbb0101 0x574040426188aa 0x1e003808082bb 0x25ca040cc130101)) (q (w 0x154402c426f801a 0x9d66c187b684e7 0x2ea067c38f019d 0x76441a40bb895a) (w 0x1edc16187b483b3 0x3a4461812084f3 0xc746a584e08243 0x12b400e4187830e))) (q (q (w 0x1ccc0c3872484f7 0x33a13fc71f0e52 0xb0c39c40cf8726 0xa1616f87bc8503) (w 0x9ba144c3010e5d 0x8340ba40d181a2 0x1e3c46b88fa8517 0x8a41128468851b)) (q (w 0x89404380ca844b 0xe740c481e30452 0xbaa065c26f0122 0xce256808b0066) (w 0x1fda045c0f7020d 0x8963f3870305b2 0x2e6a071c0e31075 0x36c26f89a3167a)))) (q (q (q (w 0x36e0aa833f1302 0x64610a819100d9 0xcfc4c084df02bd 0x17f417b87bc82bf) (w 0xfe4187856a851f 0x2f1c1728bda8523 0x65c00b830f0612 0x6a40eb81df00b6)) (q (w 0x43c4a98218853b 0xa740cb8dcb0292 0x75c0ef829100b2 0x2f6a14ec6a70352) (w 0xa8e158846b0612 0x1a9c0eb82910021 0xafe17285f4855f 0xc3c55d8bc7091e))) (q (q (w 0x383c00b818d021a 0xa8c15783ed0292 0xa4402c829d1bb6 0x1a9c02d81d703be) (w 0xd1c11942918352 0x8ce10680dd0822 0x4da14ec131032d 0x3560a9843d01aa)) (q (w 0x1a9c14e8059032e 0x93a14ec1df0352 0x56412b838b137a 0x5f61068b4f02fa) (w 0x724074843302d9 0x45403141c99416 0x95c18581c901fa 0x834032829f0ad6))))) (q (q (q (q (w 0x5f43538131082a 0x63c308826080c7 0x121c031800302b2 0xa440d486a7041a) (w 0x67c051862903be 0x1e72031c29d002e 0x1254156417d851a 0x1ccc39787370082)) (q (w 0xc740e8827484c3 0x51404f8317092a 0x18a40be82610e02 0x1554163409f80b2) (w 0x1e4c40b87ad03a2 0x35204fc059013e 0x12ec27040d58d4e 0x21c0b8417d8616))) (q (q (w 0x29406a809e82e3 0x6a414e806300b2 0x63a031c1df0522 0x83411985cd0846) (w 0x50a04fc411090e 0x3340b584290786 0x474167810b01f2 0x77401889cd0006)) (q (w 0xe10683170ad6 0x123c02788fb0449 0x56412b8479072a 0x1fc001814502aa) (w 0x19406e83f9013e 0xa440d486a7000a 0xa0a027c06303be 0x356086898d02e2)))) (q (q (q (w 0xe7c13382791159 0x42085c31d04c6 0x17f40714143809e 0x11e0a48023008e) (w 0xc5c14f810b01a9 0x2c7405980471656 0x43c7078017031a 0x376c0a183ed0292)) (q (w 0x77c031804f00b2 0x34a438940478522 0x4dc0f28c0f092a 0x2f1c17f843d03ce) (w 0x13e05f81d700b6 0xc340aa822b0429 0x2fc1378189009e 0x13c0ad8190809f))) (q (q (w 0x6a402381df017e 0xe741788bc6809f 0x2444c1815500da 0x75c027866d112e) (w 0x346ed80b504de 0x315a027c1df008e 0x34052867f05be 0xb7c0b4406380ee)) (q (w 0x18c3368bf500db 0x346ed8077009e 0x204036404f808e 0x62402d81e70546) (w 0x502031c44d00ee 0x95c092860302c2 0x259c02281f10996 0x2a418e833b0246)))))) (q (q (q (q (q (w 0x2fd40b483170636 0x5fc44b802702aa 0x113403180070cda 0x3403b8ddb009e) (w 0x1a9c0d480470312 0x107c0fd80d2800f 0x9415a8016804f 0x11e19e81fc808b)) (q (w 0x592027c0450109 0x303a013c127004e 0x22fc3fc875903f6 0xfe421e8027101e) (w 0xad4283837104aa 0x1c353804f026a 0x13e0e282e0804f 0x79c15582d117e1))) (q (q (w 0x2c412481570416 0x1c013804f00b6 0x574231818080b7 0x73c10081fb008e) (w 0x55c0278dbd034e 0x8bc189831b04aa 0x9c02d81df009e 0x1140534047800e)) (q (w 0x20ea036c00700c7 0x1b1203bc8871782 0x34ec0e7815d025e 0x1cbc385807702b2) (w 0x1b42eb84fb0f66 0x49c00080470326 0x16c0ef804f045e 0x1141138007004e)))) (q (q (q (w 0xac1274047800e 0xd3c0e9823d039e 0x141c25284eb04aa 0x8bc02382b50896) (w 0x1a9c013804f00b6 0x406880070002 0x1e1238007008a 0x9e40c80e30fed)) (q (w 0x1c7439785df014d 0x11e0af8bf48057 0x26340468d0501b1 0x13e707810f07da) (w 0x54a02dc28f12c9 0x1a12036c46b02fa 0x1a03bc15702b2 0xcdc11f40078406))) (q (q (w 0x3f455c40818676 0x233c0768792811b 0x1f9a054c0a70bc2 0x13ba058c315080a) (w 0x2fe003826d146e 0xdcc14b82930d85 0x5ec24540d18b66 0x15c40d440d3800e)) (q (w 0x51406980a481ab 0x88c17780fd0f12 0x1c3ca873d030a 0x15dc037879d0f1e) (w 0x7c38e81a901aa 0x74162805881a7 0x1bc3cd80d31886 0x34e0d48007003e))))) (q (q (q (q (w 0x1a06ac23100b1 0x132c30140d9983a 0x28e400a88d1062a 0x29c2ec8059089e) (w 0x30ec0ba8c1d01fa 0x1c3c785fb00de 0x15c43d187930f3a 0x1c740d480071886)) (q (w 0x35200ac0d3003e 0x1e8c2fd806f003a 0x7c0d4801501a6 0x7606d8bf4802b) (w 0x23ec5b880fd00a5 0xb8200fc41f183a 0x35c60e405383ee 0x1eb2037c26d0132))) (q (q (w 0x34e3db87a9003e 0x81c16081db028d 0x7043d540d5908e 0x1edc3d489c90f5a) (w 0x1ea43d6801f01af 0x3ca071c00101b7 0x1bc00340ed9256 0x69c19e81a48217)) (q (w 0x33c074874701e6 0x66c003825900ba 0x9dc003896d06ce 0x14cc57440f3802a) (w 0x3ca08cc11903da 0x1c00a80e30216 0x1f9416287ee81e7 0x5407180f300de)))) (q (q (q (w 0x1bc07840f3800e 0x38c079802501e3 0xc8a071c007002a 0x17406780e901da) (w 0x66c3a482711bc6 0x9dc003896d06ce 0x24ec0f9868881d3 0x3d403d81450736)) (q (w 0x544b6836701d2 0x38c3f8800704ee 0x1ec74080a680f7 0x1d0203dc02501c6) (w 0x2bcc656822f00e2 0x2dbc5b184cb0b0a 0x43d688fb091e 0x35a038c05300de))) (q (q (w 0x1c6000807100de 0xc9416b821d045d 0xb6c62783210da2 0x1fa4029851705aa) (w 0xf543d487f70e8a 0x5403880070002 0x35a038c07b000e 0x1bc2be40d381a6)) (q (w 0x54000807101a6 0x36a037c025000e 0x1bc012800101e2 0xb82037c007002a) (w 0x1bbc24588a70a56 0x208c15b82dd091e 0x45c37740719026 0x208c15b82dd00e2)))))))) (q (q (q (q (q (q (q (w 0x9f4565881301ee 0x21243f8875b1046 0x1c00087b704d2 0x45c295848a80e3) (w 0x1bba069c4ad114e 0x1c417080d30222 0x208c003826504d2 0x1edc42487f10eb6)) (q (w 0x1c04b88130002 0x1c600087b71046 0x25e41e82c51005 0x1bbc02a80ff020d) (w 0x3bc0fc818505de 0x94003807103b2 0x21243f8875b1046 0x25c06a883d1026))) (q (q (w 0x1fc442487b71026 0x1bc411875b0496 0x1c00a800100f6 0x6e00d835280ab) (w 0xb840ff805d038d 0x5402980070232 0x313c10e82d680bb 0xc8419286f7045e)) (q (w 0x17439c82f30346 0x1cdc053805308da 0xb543948d7306ae 0x9b43958717004a) (w 0x1ccc00a80010e3e 0x14e28b800700aa 0xa2202ec33904e1 0x14e012805500a6)))) (q (q (q (w 0x410940558ae2 0x87401e825280df 0x2aa010c0210636 0x32426281a700d6) (w 0x8740dd81bf110e 0x110c1298047042e 0xb8420581e30452 0x8400380330002)) (q (w 0x1b142788099000e 0xc142eb826304d6 0x15400a805300de 0x1847334021800e) (w 0x45c342815100ce 0x69a01ec0010236 0x102c25d80771932 0xb841148021007a))) (q (q (w 0x175c131826b0d8a 0x1bc18284f110c2 0x1c00a805500a6 0x15403780990036) (w 0x8e2010c007002a 0x16b4307859b053e 0x152414a85f30b22 0x132c64c8b0b1846)) (q (w 0xa8415286bd0832 0x1fbc247850105c6 0x1fb43f487450fce 0x1bc01084fb10da) (w 0x1c0298015004a 0x884129402180aa 0x40433980ff03de 0x26460e82690116))))) (q (q (q (q (w 0xda401986eb0036 0x1d4c40d883b101e 0xc142788e150bae 0x1bc2be82d50132) (w 0x1c02a8021004a 0x5ca00dc053002a 0xa2200dc01b00aa 0x6e00d802500aa)) (q (w 0x6a010c015029e 0x2c34240258aee 0x175c01284f110c2 0x5400d83490042) (w 0xc0c01280848043 0x5601080150036 0x5413785d90609 0x6e2698ca8802b))) (q (q (w 0x86613802f0dc5 0x1c7c3c481770f51 0x3f428140258dba 0x5409a8007183a) (w 0xf602b87ec8067 0x12012c025000d 0x5fc0124047989e 0x140c38194804b)) (q (w 0x1c04c80150386 0xa7c046806480a7 0x29c02ac01701ce 0x18600a80530872) (w 0x1fd401fc03f05a5 0x40c2ac87f10386 0x5403086e30f1e 0x8ec0c54061800e)))) (q (q (q (w 0x15642b887f080cf 0x1aec06c86e30f1e 0x940bf800700c2 0x1e8461d849e80c3) (w 0x1c0298e4d11fe 0x6ca035c015000a 0x1ac122406f802a 0x15c400a8007000a)) (q (w 0x1784621818480d7 0x1ac02c86bb00e3 0x940bf800700c2 0x2cc17a805480c3) (w 0x15600a80a707da 0x192035c10f014d 0x1c00a80051c9a 0x2b7202ac0550ae2))) (q (q (w 0x1de0ee856b035a 0x5400385590009 0x1e3c371802502fe 0x940bf80550ae2) (w 0x43c026405580c2 0x1aec0388007183a 0x1c030805500b2 0x388a02ac02502fe)) (q (w 0x105406c80fd041a 0x14c00a80550d4e 0x15a030c17f004a 0x1e3c3f680718206) (w 0x1c00a80610dc6 0x331a030c05502fe 0x5fc030889500a6 0x29a029c055004a)))))) (q (q (q (q (q (w 0x37ac08180618166 0x1ee00a8065000e 0x38ac03281031bd5 0x1ee00a800700f6) (w 0x14c03d8cc700d5 0x14e02a802502fe 0x1e3a035c6bb01b1 0x1aec6ed806b0042)) (q (w 0x5fc003805500a6 0x15c40234021804a 0x5fc023c015000e 0x1b4c012871d05ea) (w 0xbc36940538042 0x4240988e22805f 0x1a9c26c8415002e 0xbc07e80a7002a))) (q (q (w 0x216c029872f03d6 0x84012871d000e 0x177c023872e805f 0x1c7417a817f005e) (w 0xbe01086d3004a 0x1ccc01c803f0c95 0x1aec467855910b6 0x84369871d005e)) (q (w 0x86003817f004a 0xcc010402580c6 0x313c72b402f82fe 0xbcc18e809c807f) (w 0x11e00a8007000a 0x11c15a8bcf07f1 0x86a023c0150e52 0x1c9c01684970ae2)))) (q (q (q (w 0x1b4c38f8729008e 0x4d40bf8025005e 0x96a010c0150042 0x29a012c7930292) (w 0x177c02b402d87da 0x1b743c487b30206 0x1c43d9402f8e3e 0x377416440478f12)) (q (w 0x14e3ce86ef108e 0x1e243d981050f75 0x16421c8c4f0dba 0x18e2bb802080ab) (w 0xff409a802f000d 0x121a017c0150042 0x5403186a70562 0x1c7c02386dc80d7))) (q (q (w 0xff409a8895000e 0x1c62780150042 0x841fe81350872 0x14031806b002a) (w 0x11e0108573002a 0x1b44618243163d 0x8403186a70562 0x14a035c047002a)) (q (w 0x1c031806b00aa 0xff409a804700b2 0x82023c0150042 0x11e0bf80470ae6) (w 0x1c2ac8dcb0099 0x14e2f080610bc2 0xf5c20b81330a39 0x95c07c83ab0716))))) (q (q (q (q (w 0x83406e83f917ca 0x2c00a83fd026a 0xbc029802c80ab 0x1a9c02a80591bb6) (w 0x5401083fd026a 0x842b98063008e 0xbe031802e80a7 0x224c0a58051102d)) (q (w 0x18600a83fd026a 0x18c02386a7013d 0x132035c01500a6 0x4d444a800700be) (w 0x164016801507fa 0xbc21c804700d6 0x4d40298063112a 0x216c00a802107fa))) (q (q (w 0x4d40298063112a 0x11c00a802107fa 0xa1c5cf402182fe 0xe2c4de825d0a6a) (w 0x12044e283cb023a 0x388c0d084b710ce 0x8340ac8be50372 0x403b8251003a)) (q (w 0x37bc159800706de 0x15c4052833500de 0x312017c0150042 0x6844e280830716) (w 0xe41048257042e 0xfe40ac81b917ca 0x741068065090e 0x105406e800100ee)))) (q (q (q (w 0xcd427a836f014a 0x1a9c00a8021016e 0x76003802f12da 0x1c00a8c1d0079) (w 0x36201ec103005f 0x4a403b40478206 0x14e0108001002a 0x16403985e100f9)) (q (w 0x8400087e700a6 0xa2a023c0470206 0x14e0038099002a 0x402981c100b1) (w 0x1b9c00380990042 0x15c402386e30dde 0x8346a48be4808f 0x1c010800104a2))) (q (q (w 0x40958725002a 0x1ca439286d30042 0x162029c5710e66 0x54003829b00ca) (w 0x11c3c786db0f26 0x11e010800100a6 0x16cc1b682930245 0x403b83f90616)) (q (w 0x54029c96d016e 0x8400380470d4e 0x1c0108001054e 0x54029802080bf) (w 0x20ea029c6a7000e 0x331c01e406382de 0x84000805f0dc6 0x376c03a403d808e))))))) (q (q (q (q (q (q (w 0x1e6402980590d76 0x401e873d0f1e 0xf600a8021008e 0x383c01080010055) (w 0x7600e8047007a 0x1a9c02a402b8aee 0xa0a01ec021014a 0x444a800719ba)) (q (w 0x12454a86ea808f 0x72407e829f008e 0x1a9c20a8335041a 0x5c00a8021014a) (w 0x141068be5091e 0x405286a701ba 0xac01e8def0b5a 0x8400e80150ae6))) (q (q (w 0x1c4768162808f 0x11c05340498042 0xac01e8001112a 0x1e82023c01d0042) (w 0x123c0238799152a 0x16b402482e517ca 0x1a9c06e803d1bde 0x540528573000a)) (q (w 0xac00e80210002 0xa7c5b48062807b 0x383c00b80b30206 0xf401580070c52) (w 0x376a024c0a7008f 0x4024805380aa 0xac010801d0d4e 0x8401e8001005a)))) (q (q (q (w 0x8400086a700a6 0x65c00ec02b003a 0x11c01080010056 0x5402b80068057) (w 0x302403280b8808f 0xa9416c84cb0dfa 0x1e843d187930946 0x74015871d0db6)) (q (w 0x840008015007a 0x8e200ec021006e 0x2d8a010c241065e 0x7d2015c7a90b0a) (w 0x434017403791ba 0x126023880e807b 0x14e02c810d00ad 0x5844fa84db00cd))) (q (q (w 0x5402e84e70562 0xac3db4055803a 0xca421282ba8057 0x259c18a84930922) (w 0x2334086807d1892 0x17f4015827b00b2 0x1edc02a87bd0b0a 0x1ed42f1801d002a)) (q (w 0xc2015c5710dfe 0x1760aa8015049a 0x15c43da80550509 0x1eb4015805d119a) (w 0x17e25882be8057 0xa7c02c810d01bd 0x54158846b090e 0x1c3d981eb0d4e))))) (q (q (q (q (w 0x109422c819880cf 0x2d7462489670772 0x1ef42c285fd05b2 0x178c00a87b700ce) (w 0x4f2033c6ff0f6a 0x740a984e70962 0x434139406b802a 0xb64023848f01fa)) (q (w 0x1bfc033806b0f7a 0x1ecc61886a7002a 0x4340ee805880cf 0x554023806f81fa) (w 0xac61887b300ce 0x1a015c0150f5a 0x259c3fb4067833a 0x19c3f786d11c86))) (q (q (w 0x5413d820d000a 0x4fa038c055003a 0x1540038577021a 0x1c402c85e1014e) (w 0x16413d87e680e3 0x29c13680250142 0x15403881491026 0x1a012c01d000e)) (q (w 0x15c40124071809a 0x30742bb810e804b 0x17840268055000e 0x540aa806f000e) (w 0x15c4012805d00b2 0x7402f8120804b 0x10c037802f002a 0x54235815300da)))) (q (q (q (w 0xfac272402f8d4e 0x3ac021c13b153e 0x1fc00e8395041a 0x18c02980a3002a) (w 0x1c35380150c52 0x95a029c025005e 0x83405d83f90086 0x5403f801d072a)) (q (w 0x1a9c02980110087 0x1fda008c025005e 0x1f9c6e9810f0552 0x16b42658095183a) (w 0x8342438031139a 0x1a9c03f8007003a 0x15c0314031802a 0x376c0538007002a))) (q (q (w 0x440aa806f0062 0x460128015005e 0x95c00584bd0005 0x2ec1fc804302aa) (w 0x1a9c03f801d072a 0x15cc01e4003802a 0x1ac00180591bb6 0xac01286a70022)) (q (w 0x30742bb878e8007 0x15dc61d4011800e 0x29c008847310de 0x19402c805507da) (w 0x463c48571002a 0x1144012c4b11341 0x1e3c00581210052 0x54c03681871252)))))) (q (q (q (q (q (w 0x1bf400d87a308d6 0x1e4c3c4801d000e 0x54353807f0f36 0x137c270402b8f3a) (w 0xb0c3d1402f867e 0x1e6c3ce802b005e 0xae00a80651bb6 0x376c015806b0059)) (q (w 0x1e4c03280110d4e 0x1bda001c0150006 0xb0c00d88cf00ba 0x1c7c39980550e72) (w 0x15c400187310e52 0x3ec01281208023 0x1b415c80290d02 0x54c00580cf005e))) (q (q (w 0x113400e827f08d6 0xa0400380150d4e 0x1cbc2ef87310e66 0x216c01c89f08037) (w 0x4439785df0036 0x1ea2001c0030e3a 0x540038051003e 0x440b380588023)) (q (w 0x1eb447e87bb0f6e 0x95c00588c68023 0x9b408a806704be 0x1c00280e7041a) (w 0x231a002c01d002a 0x6e136825f0a52 0x1c00d80d90fe1 0x1402c8577021a)))) (q (q (q (w 0x440038037002e 0x18472688ca800b 0x4400280711c52 0x5e2002c003000e) (w 0x5403280590aee 0x1400187930f42 0x16c10c40058ae2 0x1eb40a687ba8023)) (q (w 0x1bc18581c88037 0x231c55c401f81fa 0xa7c44a8007183a 0x7c353801507f2) (w 0x541fc8415041a 0x30c00280030d4e 0x7400a820d07f2 0x20e200fc0050d4e))) (q (q (w 0x43444a814d008e 0x7c02c810d0092 0x7e0018005112a 0xa94716812d05dd) (w 0x1e4c0038c430f1e 0x235c02c80050f32 0xc00f801500ca 0xa609480be804b)) (q (w 0x31406481b10b39 0x72c4e1820f03aa 0xae00e803b000e 0x12cc5cb8bf501f5) (w 0xbe00e8015057a 0x5b41eb84490199 0x3f401a83a3005e 0xec12e802b0052))))) (q (q (q (q (w 0x253420c86b51756 0x1a9c00e80070422 0x67c03288d70f26 0x5400b82570146) (w 0x1e2400280e10016 0xb34012801f0006 0x1400f87a10f32 0x4410f401f8006)) (q (w 0x6c026810d002e 0x1640168007021a 0x1a9c00a801f013e 0x160018005112a) (w 0xa7c6e1803f000d 0xb4c38e8007002e 0x10438e88e50e3e 0xe00180050e6e))) (q (q (w 0x7408b80930805 0xa002c015056a 0x1e41af40118066 0x353c27786af04c6) (w 0x5410e8069046e 0x5e18e8007003a 0x27400b81590a5d 0x7417382e10226)) (q (w 0x1c7c00a8135056a 0x1140028138802f 0xe0018011002e 0x137c0da823517e9) (w 0x47c19f8155000b 0xc44b866d000e 0x1c19f80048023 0xc3368155112e)))) (q (q (q (w 0x178400880a6800b 0x46001826f016a 0x1784008800510b5 0x16001826f016a) (w 0x12ba008c0150a89 0x7445180110196 0x1418c8235026a 0x225c00a866d000e)) (q (w 0x20402540118006 0x24417382e10736 0x742e985dd03c2 0xad4001866d04de) (w 0x29c0088015000a 0xc4a001c005008a 0x1600a81bd04ae 0x540ac84bd169d))) (q (q (w 0x12008c003014a 0x944106801106f2 0x5419a801d000e 0x95a002c003014a) (w 0x441fc81c9022a 0x105419a801d041a 0x1a9c00180a5002a 0x42002c0050023)) (q (w 0x10a002c0050aee 0x5452884ad01ca 0x460028003003a 0x311c70f802114f9) (w 0xc0db8015000e 0x14008809f003a 0x7a44c64017802a 0x290470f8b95018e))))))))) (q (q (q (q (q (w 0x1c0578bd906e6 0x16400e8003036e 0x5e0018001002e 0x118c002809b0031) (w 0x66001800100b2 0x43c1f6806f1839 0x400a80071c1e 0x640a280a90006)) (q (w 0x2944057801100b2 0x118c0028001003a 0x460018571002e 0x2a7c26583d30161) (w 0x27c1bc81cd031e 0x1400e800d041a 0x118c003896b04a2 0x4400a8571002e))) (q (q (w 0x1402780a6801b 0xc000889300b2 0x6416f81aa8033 0x5c008800d1126) (w 0x1400180010046 0x2f64068896c801b 0x2b40db8003000e 0x460068003003a)) (q (w 0xc1dd8c2b06d9 0x1e4c0448798802f 0x16400b898d0f1e 0x2bc021844d12da) (w 0x400e801514a2 0x1c008896b000a 0x5e001800d0d4e 0x8c00882df004d)))) (q (q (q (w 0x1a9c00b809f112a 0x40028015001a 0x134c36c400d8006 0x8c6f18cc90ed2) (w 0x2f6470f899706de 0xc0db80051482 0x55c0e64011803a 0x1c12b822d07f2)) (q (w 0x5410680bd002a 0xfb2005c00b003a 0x383c0318dcb035e 0xc00080071ad6) (w 0x142bb8ddb014e 0x4006800b0022 0x600685730006 0x2400040038706))) (q (q (w 0x1e1c08000800b 0x2004c37d0001 0x4c000400b801e 0x3e1bf8000801b) (w 0x5543e480c102e9 0x3400280070992 0x81400780010016 0x3439186890f82)) (q (w 0x80c000800b000a 0x177c1b8878c8023 0x400180070bae 0x43424687c48007) (w 0x514060829901fa 0x11426489810f1a 0x2400387c901d6 0x2c00680050002))))) (q (q (q (w 0x1f3c00180a7001e 0x4600087230022 0x5140aa80c105dd 0x3400287c10992) (w 0x4003800f0016 0x42009c0010e46 0x3040c14011848e 0x14264814502aa)) (q (w 0x1c007800b001a 0x460098010802b 0x2940a2897b0e01 0xc0c3c680eb0992) (w 0x1c002800108de 0x44006800b001e 0x400a8722800b 0x9bc04787ae800f))) (q (w 0x14053400b8002 0x1f3c3e4800b0006 0x21c20b84190aee 0x440008723000e) (w 0xf0012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h79 h92 h93 h95 h109 h111 h112 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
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
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4119 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z965,Z1965,Z3177⟩,⟨Z293,Z1214,Z2205,Z3613⟩,⟨Z517,Z1411,Z2499,Z3948⟩,⟨(R Z747 u143 143),(R u98 (R u65 Z1694 65) 98),Z2871,Z4030⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4144 u117 117),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,Z2020,(R u63 Z3232 63)⟩,⟨Z333,Z1239,Z2241,Z3823⟩,⟨(R Z561 u79 79),Z1513,(R (R Z2620 u55 55) u179 179),(R Z3967 u79 79)⟩,⟨Z790,Z1777,Z2948,Z4048⟩⟩,⟨⟨⟨Z175,(R Z4160 u117 117),Z175,Z175⟩,(R u82 Z1115 82),(R Z2089 u45 45),(R u63 Z3270 63)⟩,⟨Z400,(R u18 Z1297 18),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3909 u112 112)⟩,⟨(R Z616 u92 92),Z1538,Z2678,Z3988⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),Z2998,Z4080⟩⟩,⟨⟨(R u65 Z225 65),(R Z1176 u95 95),(R u98 Z2152 98),Z3375⟩,⟨(R u65 Z443 65),Z1381,Z2374,Z3927⟩,⟨Z700,(R Z1629 u160 160),Z2793,Z4012⟩,⟨(R u82 (R Z916 u66 66) 82),Z1905,(R u63 Z3037 63),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4123,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z973 18),(R (R Z1984 u55 55) u167 167),(R Z3200 u190 190)⟩,⟨Z305,Z1218,(R (R Z2219 u111 111) u123 123),Z3639⟩,⟨Z524,(R u93 Z1478 93),(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨Z777,(R u98 Z1730 98),(R u119 Z2891 119),Z4035⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1063 93),Z2028,(R u63 Z3237 63)⟩,⟨(R Z348 u79 79),(R u93 Z1262 93),Z2257,Z3868⟩,⟨Z574,Z1519,(R u119 Z2627 119),(R (R Z3972 u79 79) u112 112)⟩,⟨Z794,Z1789,(R Z2963 u125 125),Z4067⟩⟩,⟨⟨⟨Z186,Z4164,Z186,Z186⟩,Z1129,(R u109 Z2096 109),(R u63 Z3274 63)⟩,⟨Z404,(R u82 Z1319 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3914⟩,⟨Z620,Z1542,Z2691,Z3995⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1838 98),Z3015,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1187,(R u98 Z2160 98),Z3491⟩,⟨(R u65 Z450 65),(R (R Z1391 u92 92) u123 123),(R u63 Z2390 63),Z3933⟩,⟨Z711,Z1646,(R Z2800 u117 117),Z4016⟩,⟨Z934,(R u98 Z1932 98),(R Z3093 u188 188),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4136 u112 112) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),(R u119 Z1994 119),Z3222⟩,⟨Z314,Z1225,Z2224,Z3665⟩,⟨Z542,(R (R u93 Z1494 93) u95 95),(R u98 (R u82 Z2583 82) 98),Z3958⟩,⟨Z781,(R u98 Z1737 98),(R Z2911 u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1087 18),Z2044,(R u63 Z3243 63)⟩,⟨(R Z378 u136 136),(R u93 Z1268 93),Z2269,Z3899⟩,⟨Z595,(R u93 Z1528 93),Z2636,(R (R Z3976 u79 79) u117 117)⟩,⟨Z814,Z1795,Z2971,Z4072⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1154 u55 55) u151 151),Z2106,Z3321⟩,⟨(R u1 Z420 1),(R u82 Z1332 82),Z2343,Z3918⟩,⟨(R u93 Z652 93),(R u63 Z1560 63),Z2719,Z4004⟩,⟨(R u82 Z901 82),Z1850,(R u63 Z3023 63),(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1197,Z2179,Z3498⟩,⟨Z486,Z1397,(R u63 Z2402 63),Z3937⟩,⟨Z717,(R (R Z1656 u95 95) u128 128),(R u127 (R u119 Z2837 119) 127),Z4021⟩,⟨Z948,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4140 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1012 82),Z2011,(R (R Z3226 u125 125) u128 128)⟩,⟨Z320,Z1231,Z2233,Z3756⟩,⟨Z554,(R (R u93 Z1498 93) u125 125),Z2609,(R Z3962 u79 79)⟩,⟨Z785,Z1746,(R Z2933 u185 185),Z4044⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4156,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1108 82),(R Z2059 u112 112),(R u63 Z3266 63)⟩,⟨Z389,(R u93 Z1280 93),(R u109 Z2307 109),Z3904⟩,⟨(R Z612 u92 92),(R u93 Z1533 93),Z2652,(R Z3980 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1810 34),Z2992,Z4076⟩⟩,⟨⟨(R u1 Z206 1),(R u119 Z1162 119),(R u34 Z2131 34),Z3328⟩,⟨(R u65 Z434 65),(R Z1363 u155 155),(R u109 Z2362 109),Z3922⟩,⟨(R u109 (R u93 Z664 93) 109),(R u63 Z1572 63),Z2753,(R Z4008 u117 117)⟩,⟨(R u82 Z909 82),Z1882,(R u63 Z3030 63),Z4097⟩⟩,⟨⟨Z277,Z1210,(R Z2195 u171 171),Z3559⟩,⟨(R Z509 u66 66),Z1402,(R Z2459 u176 176),Z3942⟩,⟨Z721,(R u34 (R u1 Z1668 1) 34),(R u127 (R u119 Z2850 119) 127),Z4026⟩,⟨Z953,(R u98 Z1949 98),(R (R Z3123 u92 92) u128 128),(R Z4115 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R (R Z1979 u55 55) u167 167),Z3194⟩,⟨(R Z298 u66 66),Z1215,Z2211,Z3632⟩,⟨Z518,Z1412,Z2512,Z3949⟩,⟨(R Z748 u143 143),(R u98 (R u65 Z1695 65) 98),(R u119 Z2886 119),Z4031⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1044 u29 29),Z2021,(R u63 Z3233 63)⟩,⟨Z336,Z1245,Z2242,Z3848⟩,⟨(R Z563 u79 79),Z1514,(R u119 Z2621 119),(R Z3968 u79 79)⟩,⟨Z791,Z1779,(R (R Z2959 u123 123) u125 125),Z4049⟩⟩,⟨⟨⟨Z176,(R Z4161 u117 117),Z176,Z176⟩,(R u82 Z1120 82),(R u109 Z2091 109),(R u63 Z3271 63)⟩,⟨Z401,(R u18 Z1299 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3911⟩,⟨(R Z617 u92 92),Z1539,Z2681,Z3992⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),Z3003,Z4081⟩⟩,⟨⟨(R u65 Z226 65),Z1182,(R u98 Z2154 98),Z3445⟩,⟨(R u65 Z446 65),(R (R Z1388 u92 92) u95 95),Z2375,Z3928⟩,⟨Z701,(R Z1630 u160 160),Z2794,Z4013⟩,⟨Z917,(R u34 Z1910 34),Z3071,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4133 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z1985,(R Z3201 u190 190)⟩,⟨Z308,Z1222,(R (R Z2221 u111 111) u123 123),Z3641⟩,⟨Z525,(R u93 Z1479 93),(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨Z778,(R u98 Z1732 98),(R u119 Z2892 119),Z4036⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1072 u117 117),Z2031,(R u63 Z3239 63)⟩,⟨(R Z352 u79 79),Z1264,Z2258,Z3895⟩,⟨(R Z587 u140 140),Z1520,Z2630,(R Z3973 u79 79)⟩,⟨Z795,Z1790,(R (R Z2964 u123 123) u125 125),Z4068⟩⟩,⟨⟨⟨Z187,Z4165,Z187,Z187⟩,Z1135,(R u109 Z2097 109),Z3317⟩,⟨Z405,(R u82 Z1322 82),Z2329,Z3915⟩,⟨(R (R Z643 u29 29) u45 45),Z1545,Z2693,Z3996⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1839 98),Z3016,Z4090⟩⟩,⟨⟨(R u65 Z233 65),Z1190,(R u98 Z2161 98),Z3493⟩,⟨(R u65 Z452 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2392 63),Z3934⟩,⟨Z713,(R (R Z1653 u92 92) u95 95),(R Z2801 u117 117),Z4017⟩,⟨Z935,(R u98 Z1936 98),(R Z3094 u188 188),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4137 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1000 82),(R u119 Z1996 119),Z3223⟩,⟨Z315,Z1226,Z2228,Z3703⟩,⟨Z546,(R (R (R u93 Z1495 93) u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3959⟩,⟨Z782,(R u98 Z1739 98),Z2912,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4153 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1093 18),Z2053,(R u63 Z3246 63)⟩,⟨Z380,(R u93 Z1273 93),(R Z2270 u112 112),Z3900⟩,⟨Z598,(R u93 Z1529 93),(R u119 Z2639 119),(R Z3977 u79 79)⟩,⟨Z815,Z1796,Z2972,Z4073⟩⟩,⟨⟨(R Z193 u66 66),(R (R Z1155 u55 55) u151 151),(R u109 Z2109 109),Z3324⟩,⟨(R u1 Z423 1),(R u82 Z1334 82),Z2345,(R Z3919 u79 79)⟩,⟨(R u109 Z653 109),(R u63 Z1562 63),(R (R Z2721 u55 55) u181 181),Z4005⟩,⟨(R u82 Z902 82),Z1852,(R u63 Z3024 63),(R Z4094 u117 117)⟩⟩,⟨⟨Z244,Z1200,Z2180,Z3506⟩,⟨Z489,Z1399,(R Z2456 u176 176),Z3938⟩,⟨Z718,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u127 (R u119 Z2840 119) 127),Z4022⟩,⟨Z949,(R u98 Z1943 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4141,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u92 92),Z2013,(R (R Z3227 u125 125) u128 128)⟩,⟨Z329,Z1232,Z2235,Z3765⟩,⟨Z558,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z2615 u55 55) u179 179),(R Z3963 u79 79)⟩,⟨Z786,Z1751,(R Z2934 u185 185),(R Z4045 u117 117)⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,(R u82 Z1109 82),(R Z2063 u112 112),(R u63 Z3267 63)⟩,⟨Z391,Z1285,(R u109 Z2309 109),Z3905⟩,⟨Z613,(R u93 Z1534 93),Z2653,Z3982⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1814 34),Z2994,Z4077⟩⟩,⟨⟨(R u1 Z211 1),(R u119 Z1165 119),(R u98 Z2145 98),Z3352⟩,⟨(R u65 Z437 65),(R Z1364 u155 155),(R u109 Z2363 109),Z3923⟩,⟨Z671,(R u63 Z1573 63),Z2755,Z4009⟩,⟨(R u82 Z910 82),(R u109 Z1887 109),(R u63 Z3031 63),Z4098⟩⟩,⟨⟨Z283,Z1211,(R Z2196 u171 171),Z3560⟩,⟨(R Z510 u66 66),Z1404,(R Z2460 u176 176),Z3943⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),(R u127 (R u119 Z2852 119) 127),Z4027⟩,⟨Z960,(R u98 Z1950 98),(R u63 Z3125 63),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R (R Z1982 u55 55) u167 167),(R Z3198 u190 190)⟩,⟨(R Z299 u66 66),Z1216,(R (R Z2217 u111 111) u123 123),Z3635⟩,⟨Z519,Z1413,(R Z2537 u117 117),Z3950⟩,⟨(R Z749 u143 143),(R u34 Z1715 34),(R u119 Z2888 119),Z4032⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4146,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u93 Z1051 93),Z2025,(R u63 Z3235 63)⟩,⟨Z342,Z1251,Z2252,Z3854⟩,⟨(R Z564 u79 79),Z1515,Z2623,(R Z3969 u79 79)⟩,⟨Z792,Z1780,(R (R Z2960 u123 123) u125 125),Z4065⟩⟩,⟨⟨⟨Z184,Z4162,Z184,Z184⟩,(R u82 Z1121 82),Z2093,(R u63 Z3272 63)⟩,⟨Z402,(R u18 Z1303 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3912⟩,⟨Z618,Z1540,Z2682,Z3993⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1836 98),Z3004,Z4082⟩⟩,⟨⟨(R u65 Z227 65),Z1184,(R u98 Z2157 98),Z3488⟩,⟨(R u65 Z447 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2381 u112 112),Z3929⟩,⟨Z704,(R Z1631 u160 160),Z2795,Z4014⟩,⟨Z922,(R u34 Z1916 34),Z3081,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4134 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R u119 Z1987 119),Z3220⟩,⟨Z309,Z1223,(R (R Z2222 u111 111) u123 123),Z3644⟩,⟨Z531,(R u93 Z1481 93),(R u34 (R u18 Z2561 18) 34),(R Z3956 u117 117)⟩,⟨Z779,(R u98 Z1735 98),Z2897,Z4037⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2041,(R u63 Z3240 63)⟩,⟨Z353,Z1265,Z2259,Z3896⟩,⟨Z592,(R Z1521 u29 29),(R u119 Z2632 119),(R Z3974 u79 79)⟩,⟨Z796,Z1792,Z2965,(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4166,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1151 u55 55) u151 151),(R u109 Z2102 109),Z3318⟩,⟨Z406,(R u82 Z1323 82),Z2341,Z3916⟩,⟨(R u93 Z650 93),Z1546,Z2695,(R Z3999 u112 112)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1840 98),Z3017,Z4091⟩⟩,⟨⟨(R u65 Z237 65),Z1191,(R u98 Z2163 98),Z3495⟩,⟨Z455,(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),(R Z3935 u117 117)⟩,⟨Z714,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2802 u117 117),Z4019⟩,⟨Z936,(R u98 Z1937 98),(R Z3096 u188 188),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4138 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1008 82),(R u119 Z2000 119),(R (R Z3224 u125 125) u128 128)⟩,⟨Z317,Z1227,Z2229,Z3706⟩,⟨Z547,(R (R (R u93 Z1496 93) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3960⟩,⟨Z783,(R u98 Z1742 98),Z2917,Z4042⟩⟩,⟨⟨⟨Z139,Z4154,Z139,Z139⟩,(R u82 Z1103 82),Z2056,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z382,(R u93 Z1274 93),(R Z2271 u112 112),Z3901⟩,⟨Z600,(R u93 Z1530 93),(R Z2644 u123 123),(R Z3978 u79 79)⟩,⟨Z817,Z1799,Z2989,(R Z4074 u117 117)⟩⟩,⟨⟨Z194,Z1156,Z2114,Z3325⟩,⟨(R u1 Z424 1),Z1341,(R Z2354 u45 45),Z3920⟩,⟨(R u109 (R u93 Z654 93) 109),(R u63 Z1563 63),(R (R Z2722 u55 55) u181 181),Z4006⟩,⟨(R u82 Z906 82),(R Z1874 u45 45),(R u63 Z3025 63),Z4095⟩⟩,⟨⟨(R Z272 u2 2),Z1202,(R Z2191 u171 171),Z3517⟩,⟨Z497,Z1400,(R Z2457 u176 176),Z3939⟩,⟨Z719,(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2841 119) 127),Z4023⟩,⟨Z951,(R u98 Z1944 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2016,(R Z3228 u125 125)⟩,⟨Z330,Z1233,Z2236,Z3794⟩,⟨(R Z559 u79 79),Z1500,(R (R Z2616 u55 55) u179 179),(R Z3964 u79 79)⟩,⟨Z787,Z1763,(R Z2938 u185 185),Z4046⟩⟩,⟨⟨⟨Z173,(R Z4158 u117 117),Z173,Z173⟩,(R u82 Z1113 82),Z2064,(R u63 Z3268 63)⟩,⟨Z395,Z1288,(R u109 Z2311 109),Z3906⟩,⟨(R Z614 u92 92),(R u93 Z1535 93),Z2654,Z3983⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1826 98),Z2995,Z4078⟩⟩,⟨⟨(R u1 Z212 1),(R u119 Z1168 119),(R u98 Z2148 98),Z3353⟩,⟨(R u65 Z440 65),(R Z1366 u155 155),(R u109 Z2364 109),Z3925⟩,⟨Z680,Z1606,Z2756,Z4010⟩,⟨(R u82 Z912 82),(R u109 Z1893 109),(R u63 Z3035 63),Z4099⟩⟩,⟨⟨Z287,Z1212,Z2198,Z3582⟩,⟨Z512,Z1406,(R Z2461 u176 176),Z3944⟩,⟨Z723,(R u98 (R u65 Z1689 65) 98),(R u119 (R Z2855 u117 117) 119),Z4028⟩,⟨Z961,Z1958,(R u63 Z3126 63),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),(R (R Z1983 u55 55) u167 167),(R Z3199 u190 190)⟩,⟨Z300,Z1217,(R Z2218 u111 111),Z3637⟩,⟨Z522,Z1418,(R Z2539 u117 117),(R Z3952 u112 112)⟩,⟨(R Z750 u143 143),(R u34 (R Z1729 u2 2) 34),(R u119 Z2889 119),Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1057 93),Z2026,(R u63 Z3236 63)⟩,⟨(R Z347 u79 79),(R Z1260 u29 29),Z2253,Z3866⟩,⟨Z565,Z1516,(R u119 Z2626 119),(R Z3970 u79 79)⟩,⟨Z793,Z1781,(R (R Z2961 u123 123) u125 125),Z4066⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,Z1126,Z2094,(R u63 Z3273 63)⟩,⟨Z403,(R u18 Z1306 18),(R (R u109 Z2327 109) u125 125),(R Z3913 u117 117)⟩,⟨Z619,Z1541,Z2690,Z3994⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z3013,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),Z1186,(R u98 Z2158 98),Z3489⟩,⟨(R u65 Z449 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2388 63),(R Z3931 u112 112)⟩,⟨Z706,(R Z1632 u160 160),Z2799,Z4015⟩,⟨Z924,(R u34 Z1923 34),(R Z3092 u188 188),(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4135 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),(R u119 Z1990 119),Z3221⟩,⟨Z310,Z1224,Z2223,Z3651⟩,⟨Z541,(R u93 Z1490 93),(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨Z780,(R u98 Z1736 98),Z2901,Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4151,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),Z2043,(R u63 Z3242 63)⟩,⟨(R Z377 u136 136),(R u93 Z1267 93),Z2265,(R Z3897 u79 79)⟩,⟨Z593,(R u93 Z1527 93),(R u119 Z2633 119),(R Z3975 u79 79)⟩,⟨Z797,Z1794,Z2966,Z4071⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1153 u55 55) u151 151),(R u109 Z2103 109),Z3319⟩,⟨(R u1 Z417 1),(R u82 Z1331 82),Z2342,Z3917⟩,⟨(R u109 Z651 109),Z1552,Z2696,(R Z4000 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),(R u63 Z3019 63),Z4092⟩⟩,⟨⟨(R u65 Z238 65),Z1192,Z2170,Z3496⟩,⟨Z463,Z1395,(R u63 Z2401 63),Z3936⟩,⟨Z716,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2804 u117 117),Z4020⟩,⟨Z941,(R u98 Z1938 98),Z3111,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4139 u112 112),Z88,Z88⟩,(R u82 Z1009 82),(R Z2006 u111 111),(R (R Z3225 u125 125) u128 128)⟩,⟨Z318,Z1228,Z2230,Z3745⟩,⟨Z548,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2594,(R Z3961 u79 79)⟩,⟨Z784,(R u98 (R Z1745 u66 66) 98),Z2919,Z4043⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4155,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1107 82),(R Z2058 u112 112),(R u63 Z3265 63)⟩,⟨Z383,Z1277,(R Z2275 u112 112),Z3903⟩,⟨Z604,(R u93 Z1532 93),Z2647,(R Z3979 u79 79)⟩,⟨Z820,(R u34 Z1802 34),Z2990,Z4075⟩⟩,⟨⟨(R u1 Z205 1),(R u119 Z1159 119),(R u34 Z2119 34),Z3327⟩,⟨(R u1 Z426 1),Z1350,(R u109 Z2361 109),Z3921⟩,⟨(R u109 (R u93 Z663 93) 109),(R u63 Z1571 63),(R (R Z2726 u55 55) u181 181),(R Z4007 u117 117)⟩,⟨(R u82 Z907 82),(R u109 Z1880 109),(R u63 Z3029 63),Z4096⟩⟩,⟨⟨Z275,Z1208,(R Z2193 u171 171),Z3547⟩,⟨Z498,Z1401,(R Z2458 u176 176),(R Z3940 u79 79)⟩,⟨Z720,(R u34 (R u1 Z1666 1) 34),(R u127 (R u119 Z2849 119) 127),(R Z4025 u112 112)⟩,⟨Z952,(R u98 Z1948 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4143 u117 117),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z2019,(R Z3229 u128 128)⟩,⟨Z332,Z1235,Z2240,Z3799⟩,⟨(R Z560 u79 79),Z1512,(R (R Z2619 u55 55) u179 179),(R Z3966 u79 79)⟩,⟨Z789,Z1768,Z2947,Z4047⟩⟩,⟨⟨⟨Z174,(R Z4159 u117 117),Z174,Z174⟩,(R u82 Z1114 82),(R Z2086 u45 45),(R u63 Z3269 63)⟩,⟨Z399,(R u18 Z1290 18),(R u109 Z2320 109),Z3907⟩,⟨(R Z615 u92 92),(R u93 Z1536 93),Z2673,Z3984⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2997,Z4079⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z1171 119),(R u98 Z2151 98),Z3357⟩,⟨(R u65 Z441 65),(R Z1367 u155 155),(R u109 Z2365 109),Z3926⟩,⟨Z681,Z1609,Z2757,Z4011⟩,⟨(R u82 Z914 82),(R Z1901 u117 117),(R u63 Z3036 63),Z4100⟩⟩,⟨⟨Z288,Z1213,Z2200,Z3603⟩,⟨Z513,Z1407,Z2488,Z3946⟩,⟨(R Z745 u143 143),(R u98 (R u65 Z1692 65) 98),Z2859,(R Z4029 u117 117)⟩,⟨Z963,Z1959,(R u63 Z3135 63),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
