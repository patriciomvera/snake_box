import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2383728 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439284441139) (lf 16980353229) (lf 131951865233436)) (node (lf 7674566190327676371080) (lf 68723839311931) (lf 4501501009324950700074) (lf 868410)) (node (lf 6936696433977169445004) (lf 15638077641) (lf 139104664576213) (lf 6936696433977169445004)) (node (lf 12416524455) (lf 16309215443) (lf 778303) (lf 12416524455))) (node (node (lf 13356032135) (lf 12416622741) (lf 14564335777) (lf 983070)) (node (lf 86321931657363) (lf 4362592311) (lf 7449960551) (lf 15369617486)) (node (lf 35736342749201) (lf 14832771277) (lf 7986667575) (lf 35736342749201)) (node (lf 12684992683) (lf 52232775721031) (lf 3318163) (lf 12684992683))) (node (node (lf 13624270987) (lf 135801968320663) (lf 2007269) (lf 1335416)) (node (lf 118209782145171) (lf 106115557105825) (lf 4722875450107926020144) (lf 1876074)) (node (lf 1368227) (lf 113813078204559) (lf 8389615723) (lf 1368227)) (node (lf 792729753094504590) (lf 135804116066455) (lf 9664544784) (lf 792729753094504590))) (node (node (lf 25840603750407) (lf 101717107875993) (lf 9076870068535266394278) (lf 113261912113206)) (node (lf 7969714099905612644488) (lf 127007486189767) (lf 4501537041969656250418) (lf 138554572243056)) (node (lf 30239724216359) (lf 114912858284177) (lf 139104060407996) (lf 30239724216359)) (node (lf 106114751783081) (lf 14832787659) (lf 10201415704) (lf 106114751783081)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 14832803997) (lf 1335326)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 68727060930667) (lf 16912449594)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 1103514964915290292) (lf 8117414157133615890572)) (node (lf 11879653513) (lf 1089988771796639890) (lf 8658067577) (lf 11879653513))) (node (node (lf 110511187370119) (lf 9002857885867424759956) (lf 14765654176) (lf 475171)) (node (lf 954862087250813074) (lf 4228341807) (lf 7449927727) (lf 133054732320846)) (node (lf 35736342700049) (lf 15906480269) (lf 16577781975) (lf 35736342700049)) (node (lf 15906250925) (lf 4353854988144777773078) (lf 83572547584016) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 9076626847213796245654) (lf 4353927054535982596134) (lf 105564793733166)) (node (lf 963870386017198226) (lf 106115489988768) (lf 132507057856689) (lf 16913309820)) (node (lf 10773348927599370633250) (lf 1071971074416656526) (lf 8255266875) (lf 10773348927599370633250)) (node (lf 1071952929991475342) (lf 1108004270018969750) (lf 138548129792016) (lf 1071952929991475342))) (node (node (lf 113809185431687) (lf 864792845361676440) (lf 9076870067985174806694) (lf 12214681654)) (node (lf 7969822190145161560200) (lf 127008023109831) (lf 134706483716275) (lf 7969822190145161560200)) (node (lf 100616656707719) (lf 16174948557) (lf 1056879) (lf 100616656707719)) (node (lf 132503030849681) (lf 14765670602) (lf 138548666662936) (lf 132503030849681)))) (node (node (node (lf 9597689991) (lf 1089971177462849698) (lf 139103053717661) (lf 12885426206)) (node (lf 14161191059) (lf 106115557073053) (lf 139104127393965) (lf 126456722931776)) (node (lf 3468267126628559273998) (lf 113813212455051) (lf 8121147495) (lf 3468267126628559273998)) (node (lf 8560118009301034123400) (lf 14295916693) (lf 8658034753) (lf 8560118009301034123400))) (node (node (lf 900803498022609030) (lf 4353710855362368127014) (lf 106994141352965631956762658) (lf 14362001443)) (node (lf 47830836387863) (lf 4228243487) (lf 16175194287) (lf 15369683030)) (node (lf 106113677893777) (lf 4058707078566841466894) (lf 66528440393833) (lf 106113677893777)) (node (lf 1433647) (lf 135804250415315) (lf 95667175669776) (lf 1433647))) (node (node (lf 112711552966797) (lf 35737953558553) (lf 135805324288167) (lf 126455514972206)) (node (lf 101715094462613) (lf 1679561) (lf 1085498367919587504) (lf 15436021862)) (node (lf 1417385) (lf 62127843434513) (lf 4722929499901061201980) (lf 1417385)) (node (lf 62125695688745) (lf 14564384981) (lf 95667712540696) (lf 62125695688745))) (node (node (lf 783705509597364358) (lf 4501284810151336230954) (lf 132506789404873) (lf 138550679928886)) (node (lf 10537361547) (lf 963883583378350214) (lf 1108019665061036210) (lf 10537361547)) (node (lf 127005338427527) (lf 132505178546321) (lf 1007727) (lf 127005338427527)) (node (lf 132504104607913) (lf 14094516378) (lf 100066027552796) (lf 132504104607913)))) (node (node (node (lf 11208351879) (lf 12685058227) (lf 6375989279) (lf 15435874334)) (node (lf 12013756563) (lf 139100905906333) (lf 7584211051) (lf 12885884992)) (node (lf 18144022470673) (lf 14027432139) (lf 7986896983) (lf 18144022470673)) (node (lf 95669055742114) (lf 16443482325) (lf 3178789) (lf 95669055742114))) (node (node (lf 10403029131) (lf 101717107957927) (lf 827491) (lf 15436374118)) (node (lf 118207768879251) (lf 4722659250934311682080) (lf 1080995317645164718) (lf 133055269191766)) (node (lf 12953329817) (lf 114912858300559) (lf 4722911483303528562744) (lf 12953329817)) (node (lf 4058562945234340462606) (lf 135804250415255) (lf 113259361976336) (lf 4058562945234340462606))) (node (node (lf 25840603766799) (lf 106115288719541) (lf 127008828350631) (lf 11677925422)) (node (lf 119309428007061) (lf 125358554317000) (lf 1990771) (lf 983146)) (node (lf 1876141) (lf 132505178595533) (lf 139104127525053) (lf 1876141)) (node (lf 62125695639569) (lf 119311441666201) (lf 113259898847256) (lf 62125695639569))) (node (node (lf 97317584773263) (lf 1548349) (lf 1049465172316979368) (lf 14362001466)) (node (lf 103914386186389) (lf 14564270279) (lf 2007157) (lf 103914386186389)) (node (lf 8486285992611741450374) (lf 14430150867) (lf 974943) (lf 8486285992611741450374)) (node (lf 8855301943827497320616) (lf 1810637) (lf 117658213859356) (lf 8855301943827497320616))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 14832738461) (lf 133051376877596)) (node (lf 7674638247921714299016) (lf 68723570860085) (lf 4501501009324950503466) (lf 16107044922)) (node (lf 8117288054694580748428) (lf 14027399305) (lf 139104664576181) (lf 8117288054694580748428)) (node (lf 11342766217) (lf 14430134419) (lf 4722915986902753198142) (lf 11342766217))) (node (node (lf 7305658333200028598407) (lf 16443187381) (lf 14765719760) (lf 16912449566)) (node (lf 117108257235091) (lf 4362592303) (lf 7449960527) (lf 126457662455886)) (node (lf 18143888220177) (lf 15906513101) (lf 16577880295) (lf 18143888220177)) (node (lf 15906218155) (lf 48934106488855) (lf 3162467) (lf 15906218155))) (node (node (lf 11476885643) (lf 828762948696850582) (lf 1892455) (lf 16912769148)) (node (lf 118209782145159) (lf 106115288670369) (lf 4722875450107657584688) (lf 16108003440)) (node (lf 1400995) (lf 131405532717199) (lf 8389615675) (lf 1400995)) (node (lf 1071953480082866342) (lf 1108004270019068102) (lf 131951059927056) (lf 1071953480082866342))) (node (node (lf 43433863667727) (lf 106115288703129) (lf 8781695141208057757862) (lf 117659958689846)) (node (lf 7969822190145161576596) (lf 113812943986823) (lf 135806129692883) (lf 16241328242)) (node (lf 56628540203047) (lf 16174948559) (lf 1139544861982818492) (lf 56628540203047)) (node (lf 132503030849705) (lf 14832787611) (lf 131951596797976) (lf 132503030849705)))) (node (node (node (lf 1335435) (lf 133602810945683) (lf 16980353229) (lf 11677319198)) (node (lf 10134659219) (lf 68723570810909) (lf 139104396091597) (lf 113262583201856)) (node (lf 2287540397372235497486) (lf 8560262142083443769480) (lf 1135041811574325428) (lf 2287540397372235497486)) (node (lf 15637815465) (lf 14564368595) (lf 8658067569) (lf 15637815465))) (node (node (lf 110512261177481) (lf 1499191) (lf 14497218720) (lf 1335354)) (node (lf 954862087519248530) (lf 4228341791) (lf 7449731119) (lf 13825409102)) (node (lf 88521223381137) (lf 1695823) (lf 16577781943) (lf 88521223381137)) (node (lf 12684992653) (lf 4353854988144777674774) (lf 85771570872336) (lf 12684992653))) (node (node (lf 86321394720907) (lf 1107986675685179542) (lf 4353927054535982366758) (lf 113261375242286)) (node (lf 963870386017198214) (lf 106115221553312) (lf 132507057660081) (lf 15435907174)) (node (lf 1384611) (lf 1071971074416623758) (lf 2072701) (lf 1384611)) (node (lf 1450033) (lf 1108003719927611542) (lf 85772107743256) (lf 1450033))) (node (node (lf 113811198713999) (lf 33539064487979) (lf 1908841) (lf 131953610063926)) (node (lf 1269787) (lf 118211393151111) (lf 134706483585203) (lf 1269787)) (node (lf 127005875314855) (lf 14027432081) (lf 1056863) (lf 127005875314855)) (node (lf 106114751766673) (lf 120960373571738) (lf 10469228572) (lf 106114751766673)))) (node (node (node (lf 11208302727) (lf 1089970077883973778) (lf 139103053652125) (lf 13825064990)) (node (lf 10403111059) (lf 139101174472877) (lf 1080994217999302828) (lf 12885770304)) (node (lf 3468267126078467915790) (lf 13758980235) (lf 8121147479) (lf 3468267126078467915790)) (node (lf 1400875) (lf 14832836821) (lf 8657969217) (lf 1400875))) (node (node (lf 900812294115631238) (lf 4353710855362368126998) (lf 126459139874978) (lf 14362632278)) (node (lf 47832447000599) (lf 1581121) (lf 16040911055) (lf 126458199326806)) (node (lf 10805813393) (lf 4058707078016750108686) (lf 66528440295481) (lf 10805813393)) (node (lf 4058562945784431853606) (lf 119311441748119) (lf 100065222246416) (lf 4058562945784431853606))) (node (node (lf 918828891648401546) (lf 66524816023607) (lf 128108608413863) (lf 11677810734)) (node (lf 88520954929289) (lf 1745097) (lf 1085498367919390896) (lf 138553901154406)) (node (lf 1482921) (lf 62127843418129) (lf 4722929499900524331068) (lf 1482921)) (node (lf 35737416622097) (lf 119311441764505) (lf 100065759117336) (lf 35737416622097))) (node (node (lf 927820697673220230) (lf 4501284810151336230938) (lf 132506789404841) (lf 12885426234)) (node (lf 85772310036618) (lf 1035941177416278150) (lf 1108019665060905138) (lf 85772310036618)) (node (lf 127005875298439) (lf 16174948497) (lf 1007711) (lf 127005875298439)) (node (lf 132503030800529) (lf 1810525) (lf 10469457948) (lf 132503030800529)))) (node (node (node (lf 13355835527) (lf 12148170901) (lf 14832836817) (lf 868382)) (node (lf 14161240211) (lf 864795044384964764) (lf 7584211047) (lf 138551351017536)) (node (lf 35736342749213) (lf 14832738507) (lf 7986896951) (lf 35736342749213)) (node (lf 94569476931722) (lf 14832803989) (lf 3309861) (lf 94569476931722))) (node (node (lf 13624254603) (lf 101717107957911) (lf 1876195) (lf 1335402)) (node (lf 100615582834823) (lf 4722659250934043246624) (lf 1974385) (lf 14362280022)) (node (lf 12953329809) (lf 131405666967751) (lf 4722911483303528431672) (lf 12953329809)) (node (lf 97318524477583) (lf 135804116164807) (lf 117657408552976) (lf 97318524477583))) (node (node (lf 43432789811215) (lf 101717107974297) (lf 131407143297191) (lf 138550143057966)) (node (lf 119309428072601) (lf 1630279) (lf 4501537042520553046098) (lf 16912449642)) (node (lf 1876149) (lf 114912858316945) (lf 139104597410012) (lf 1876149)) (node (lf 62126769446929) (lf 14564368537) (lf 117657945423896) (lf 62126769446929))) (node (node (lf 114909770817679) (lf 35738222026805) (lf 1080992018976014504) (lf 827450)) (node (lf 103914386186381) (lf 15638012103) (lf 68727597867123) (lf 103914386186381)) (node (lf 8486322021408760414342) (lf 133605092925651) (lf 974911) (lf 8486322021408760414342)) (node (lf 8855234388183685070992) (lf 2072797) (lf 15369207836) (lf 8855234388183685070992))))) (node (node (node (node (lf 1204359) (lf 63225878470707) (lf 16980353181) (lf 10469965852)) (node (lf 7674638256168252850316) (lf 68723570860077) (lf 4501501008774590709802) (lf 16241279034)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 139104664330421) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 133605092909203) (lf 2023663) (lf 15637749927))) (node (node (lf 84122371432583) (lf 12685058197) (lf 120960776274080) (lf 11678277678)) (node (lf 99516339658901) (lf 4362592287) (lf 7449960495) (lf 13825294414)) (node (lf 35736342732825) (lf 14027432077) (lf 16577880279) (lf 35736342732825)) (node (lf 12685025453) (lf 52232641470487) (lf 3342691) (lf 12685025453))) (node (node (lf 13624369291) (lf 1107986675685277862) (lf 65427989127267) (lf 100067235512366)) (node (lf 819738705199775878) (lf 106115490054320) (lf 132507192107217) (lf 16242221170)) (node (lf 1466531) (lf 1071971074416656582) (lf 8255332459) (lf 1466531)) (node (lf 1071953480082866318) (lf 972895731106496662) (lf 133050571571216) (lf 1071953480082866318))) (node (node (lf 96216999387275) (lf 106115288604825) (lf 9076843046387410583718) (lf 15369420854)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 135806129692851) (lf 138554706460786)) (node (lf 100617059377319) (lf 14027448465) (lf 1056891) (lf 100617059377319)) (node (lf 106114751783057) (lf 14832722075) (lf 133051108442136) (lf 106114751783057)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 14832738461) (lf 12214255646)) (node (lf 10403094675) (lf 106115557138589) (lf 139104396091565) (lf 117660629778496)) (node (lf 3468267126628559306774) (lf 1663051) (lf 2023543) (lf 3468267126628559306774)) (node (lf 12416524425) (lf 14832804051) (lf 8658067521) (lf 12416524425))) (node (node (lf 110512261243017) (lf 31339772796967) (lf 1859683) (lf 12886237248)) (node (lf 1237015) (lf 4228309039) (lf 16175194343) (lf 138552290541646)) (node (lf 106113677893785) (lf 4058707078566841499718) (lf 16577650871) (lf 106113677893785)) (node (lf 15906349229) (lf 4353854987594686316566) (lf 9663922192) (lf 15906349229))) (node (node (lf 112710479093899) (lf 1107986125593821334) (lf 128108608643271) (lf 117659421818926)) (node (lf 963870385950048390) (lf 811075) (lf 132506789224625) (lf 131956831289446)) (node (lf 1417379) (lf 1071970524325265550) (lf 4722929499901061333084) (lf 1417379)) (node (lf 35737416622125) (lf 1777753) (lf 10200793112) (lf 35737416622125))) (node (node (lf 113811198697611) (lf 67624059232299) (lf 66528037642343) (lf 133053121708086)) (node (lf 32437673631771) (lf 127007486173319) (lf 133605898215603) (lf 32437673631771)) (node (lf 100617059360903) (lf 16174948553) (lf 1056831) (lf 100617059360903)) (node (lf 132504104607917) (lf 14765670554) (lf 10940022812) (lf 132504104607917)))) (node (node (node (lf 13355786375) (lf 1089971177395601554) (lf 6376054863) (lf 14362001438)) (node (lf 12013723795) (lf 139101174472861) (lf 1135037413527748780) (lf 131954281152576)) (node (lf 1318945) (lf 13893197963) (lf 8121147447) (lf 1318945)) (node (lf 58827831894059) (lf 16443449557) (lf 3293443) (lf 58827831894059))) (node (node (lf 900812294652502150) (lf 4353710855362368028694) (lf 1089997568963535010) (lf 1876131)) (node (lf 47832447049751) (lf 4722659250934311747632) (lf 16040911023) (lf 14362165334)) (node (lf 12953329821) (lf 114912858300615) (lf 70926621122649) (lf 12953329821)) (node (lf 4058562945784431853582) (lf 135804250415303) (lf 9664151568) (lf 4058562945784431853582))) (node (node (lf 918828892453707914) (lf 66524279136281) (lf 131407143526599) (lf 131953073193006)) (node (lf 119307817394327) (lf 1876169) (lf 1085498367650955440) (lf 16107044970)) (node (lf 1876137) (lf 62127843385361) (lf 139104664527037) (lf 1876137)) (node (lf 62126769446959) (lf 14564384969) (lf 10201022488) (lf 62126769446959))) (node (node (lf 927837190347636870) (lf 4501284810151336165402) (lf 132506789159081) (lf 548922)) (node (lf 1286173) (lf 1035945575462789254) (lf 1099011914909499570) (lf 1286173)) (node (lf 6715398561535624495238) (lf 8855378520966094717072) (lf 1007679) (lf 6715398561535624495238)) (node (lf 132504104607889) (lf 68725718556701) (lf 105563585773596) (lf 132504104607889)))) (node (node (node (lf 11208417415) (lf 16443154611) (lf 14832836769) (lf 16107044894)) (node (lf 14161436819) (lf 1135011022027194524) (lf 7584211023) (lf 14362001475)) (node (lf 18144022437905) (lf 15906480331) (lf 7986798679) (lf 18144022437905)) (node (lf 1417261) (lf 9003002018649834406036) (lf 3326245) (lf 1417261))) (node (node (lf 10403045515) (lf 101717107859607) (lf 1908965) (lf 16107462768)) (node (lf 118207768879239) (lf 106115557171377) (lf 4722875450107926216784) (lf 138552827412566)) (node (lf 864779649611399312) (lf 114912858267791) (lf 4722911483302723125304) (lf 864779649611399312)) (node (lf 131403519221927) (lf 118211661586583) (lf 15369109520) (lf 131403519221927))) (node (node (lf 43433863553039) (lf 106115288719529) (lf 135805189808295) (lf 12214288438)) (node (lf 119309428007049) (lf 56630687948871) (lf 4501537042520553046066) (lf 133057014022256)) (node (lf 1026919682631073954) (lf 14027448521) (lf 139104597409980) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 14564270233) (lf 15369175064) (lf 106114751783085))) (node (node (lf 114908697043081) (lf 35738222026797) (lf 67627280851019) (lf 1876026)) (node (lf 121506572230797) (lf 13490512009) (lf 68727597867093) (lf 121506572230797)) (node (lf 8486322024707295297670) (lf 16309199059) (lf 909407) (lf 8486322024707295297670)) (node (lf 8855301943827363070096) (lf 1810589) (lf 126454307012636) (lf 8855301943827363070096))))) (node (node (node (node (lf 1335431) (lf 100617462112403) (lf 16980353237) (lf 138548935098396)) (node (lf 7674638256168252850312) (lf 68723570860061) (lf 1941613) (lf 983098)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 1135041812513980596) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 16309182611) (lf 2015470) (lf 12416589993))) (node (node (lf 92919001325703) (lf 16443220149) (lf 14765719712) (lf 12215148598)) (node (lf 117108525703317) (lf 4228341815) (lf 7449927759) (lf 131955220676686)) (node (lf 35736342732817) (lf 15906611405) (lf 16577880247) (lf 35736342732817)) (node (lf 11879686285) (lf 4353854988144777773126) (lf 3187075) (lf 11879686285))) (node (node (lf 13624500363) (lf 1107986675685277846) (lf 4353927054535982596166) (lf 11677417518)) (node (lf 963853893275631750) (lf 106115490054304) (lf 132507057856721) (lf 1876088)) (node (lf 1859747) (lf 936862535504150670) (lf 8255332411) (lf 1859747)) (node (lf 1071953480082833550) (lf 1108004270019068054) (lf 9664659472) (lf 1071953480082833550))) (node (node (lf 113809185431691) (lf 833265998702641304) (lf 9076870068535266164902) (lf 126456051843126)) (node (lf 7969822190145161576584) (lf 118210990497927) (lf 134706483716307) (lf 16912449656)) (node (lf 127005338443943) (lf 132505178595473) (lf 1056887) (lf 127005338443943)) (node (lf 132504104607919) (lf 14161633435) (lf 10201530392) (lf 132504104607919)))) (node (node (node (lf 89070240874630) (lf 819754100241744018) (lf 16980353181) (lf 475166)) (node (lf 12013707411) (lf 139101174472885) (lf 132507057627309) (lf 15369502784)) (node (lf 3468267126628559306766) (lf 13893214411) (lf 8121147507) (lf 3468267126628559306766)) (node (lf 15637881001) (lf 16443416787) (lf 8658034801) (lf 15637881001))) (node (node (lf 756688309946753158) (lf 30239992635415) (lf 63229100089443) (lf 13825761358)) (node (lf 30238650343447) (lf 4228309023) (lf 16175194319) (lf 14362124374)) (node (lf 10805813401) (lf 4058707078566841499662) (lf 1112522164304265398) (lf 10805813401)) (node (lf 15906218125) (lf 119311441748167) (lf 10939924496) (lf 15906218125))) (node (node (lf 95118293082253) (lf 1515577) (lf 135805324288199) (lf 15369355310)) (node (lf 88520954929301) (lf 11953940565911115726914) (lf 1085498367919587536) (lf 133056342933606)) (node (lf 1482915) (lf 1712209) (lf 4722929499901061333052) (lf 1482915)) (node (lf 35737416622121) (lf 66526426882073) (lf 10939990040) (lf 35737416622121))) (node (node (lf 113811198697607) (lf 67624059232283) (lf 66528037642281) (lf 12214796342)) (node (lf 10537361555) (lf 127008023044231) (lf 1108019665061036242) (lf 10537361555)) (node (lf 127005875364007) (lf 14027399313) (lf 1007735) (lf 127005875364007)) (node (lf 106114751733905) (lf 14765605018) (lf 95667980976156) (lf 106114751733905)))) (node (node (node (lf 10134610055) (lf 12416622771) (lf 6376054815) (lf 1875998)) (node (lf 14161207443) (lf 139100905971869) (lf 1957999) (lf 133053792796736)) (node (lf 18144022470681) (lf 113263389532298) (lf 7986896999) (lf 18144022470681)) (node (lf 96218878664843) (lf 14564368533) (lf 3350935) (lf 96218878664843))) (node (node (lf 9597722763) (lf 4353710854812276670486) (lf 133056209641634) (lf 15435874339)) (node (lf 100615582834835) (lf 4722659250934311747616) (lf 16040714415) (lf 131955757547606)) (node (lf 10805780625) (lf 131405666967755) (lf 4722911483303528562776) (lf 10805780625)) (node (lf 4058562945784431820814) (lf 119311441649815) (lf 105562780467216) (lf 4058562945784431820814))) (node (node (lf 1171471) (lf 66524816023577) (lf 131407143526567) (lf 133052584837166)) (node (lf 101715094462601) (lf 1745101) (lf 1085497268139327664) (lf 16241279082)) (node (lf 1482925) (lf 14027448525) (lf 139104664395965) (lf 1482925)) (node (lf 62125695688721) (lf 14564384921) (lf 105563317338136) (lf 62125695688721))) (node (node (lf 114908697059469) (lf 4501284809600976371738) (lf 1080992019110461608) (lf 13825065018)) (node (lf 103914654638235) (lf 14027399367) (lf 1108019114164240562) (lf 103914654638235)) (node (lf 8486322024707362447522) (lf 1728595) (lf 974959) (lf 8486322024707362447522)) (node (lf 7084346957107568115856) (lf 1810645) (lf 113260167282716) (lf 7084346957107568115856)))) (node (node (node (lf 13355901063) (lf 12685090997) (lf 14832771233) (lf 16241279006)) (node (lf 7748434236364146507923) (lf 4362592315) (lf 7584210991) (lf 117661569302606)) (node (lf 35736342749209) (lf 13758980237) (lf 7986798647) (lf 35736342749209)) (node (lf 11879686315) (lf 1761367) (lf 3293509) (lf 11879686315))) (node (node (lf 11476787339) (lf 135802102669479) (lf 1941733) (lf 16241680498)) (node (lf 118209782161559) (lf 106115557171361) (lf 4722875450107926216752) (lf 15436914790)) (node (lf 811043) (lf 131405666967695) (lf 8389615731) (lf 811043)) (node (lf 96218744414351) (lf 135804116164759) (lf 126453501706256) (lf 96218744414351))) (node (node (lf 25840603750411) (lf 106115288719513) (lf 9076870068535266394310) (lf 105565330604086)) (node (lf 6789122479188201341064) (lf 118211393167559) (lf 4501537042520552914994) (lf 16107110512)) (node (lf 1368103) (lf 132505178595529) (lf 139104597278908) (lf 1368103)) (node (lf 132503030849709) (lf 977398781112287384) (lf 126454038577176) (lf 132503030849709))) (node (node (lf 6493974569610265067656) (lf 35738222026781) (lf 4501501009324950700106) (lf 15435874362)) (node (lf 121508719730837) (lf 14564335817) (lf 68727597867061) (lf 121508719730837)) (node (lf 11879653543) (lf 14295916691) (lf 909375) (lf 11879653543)) (node (lf 1466419) (lf 14832803997) (lf 10469851164) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1922374c3810785 0x16da375c1d703b6 0x1bae37585b103aa 0xd22376c2ff05b1) (w 0x111a377c34d05ee 0x1bac26146f18a22 0x1b3424f86508de7 0x126c25486548deb)) (q (w 0x1640da46f58dea 0x1be60e982ba8def 0x1bee035835b0691 0xb6237ec1db0575) (w 0x144429b43d987b2 0x95c15d46ff88da 0x1c0e15281108e03 0x8c2382c49b0b05))) (q (q (w 0x91a383c2a104a6 0x61423d4709849e 0x1c3600b834a8e17 0xd2c387c3190dd9) (w 0xb64188800e8e23 0xb62389c2df05d6 0xb621adc35b06c2 0x58c0d943118622)) (q (w 0x1c560ea82ba86c3 0x14ea38bc27f0c01 0x1aca38cc247049e 0x1b3238dc5110a26) (w 0x1aea38ec4990942 0x1c7e38d86d10a3a 0x1c8632c85130c99 0x1c8e28985210cdd)))) (q (q (q (w 0x1c8c35d85150cc5 0x1c46388834c8e47 0x1c9628885150ccd 0x1c94337851f0da1) (w 0x1bce23686f28e4b 0x11e2393c1950369 0x142a394c2fb08a6 0xa0c2a7472b8446)) (q (w 0x12fa141c58909fe 0xd20e8c1d108de 0xbfc1e440138026 0x11b4225446f85ee) (w 0x1cb6236853c89ff 0x442397c5110b12 0x85c1074731815e 0x1cd61fd869a8e67))) (q (q (w 0x10a439bc38b0e1d 0x1ce61f783ed084e 0x161a39dc16f08c1 0xa9415c473d8a5a) (w 0x1d061ee842a8e7f 0x1d0e34482950ce5 0x161a3a2c3630855 0x18cc00747478a52)) (q (w 0x1d2e13080de8e93 0x188a3a6c29f0571 0xb2a3a7c611052a 0xdb4215475183e2) (w 0x1d56153860e8ea7 0x1d5e07780f1001d 0x3a3acc643001d 0x18ac007475b8c5a))))) (q (q (q (q (w 0xb2c0d2829c8c57 0xd7416c475d858e 0x10ac20584070ebf 0xba41a24761884e) (w 0x1d7e1fc875e8ec7 0xb6420583570851 0x1d963b083dd07b6 0x1d9e205840705b1)) (q (w 0xa4c2b081a90591 0x100418783ee8ed3 0xf4e1e983d88ed7 0xf0a1ecc16f0385) (w 0x19223b6c3810a4a 0xb623b7c68b096e 0x1a3c345877186ae 0x188c20b86bc8ee7))) (q (q (w 0x184c20b869e8eeb 0x184420b868c8eef 0x106420a86148ef3 0x18d400747778eee) (w 0x91a3bdc2d90c6b 0x11042ad477d8a5a 0xfa4387877f887e 0x1b9a3c0c3fb0852)) (q (w 0x156a3c1c6bd0a26 0x1e1616c85090646 0x1e1e35585150cc1 0x1e2614f82ab0c21) (w 0x1e2e30685210c29 0xb22313c627001d 0x1e3e149878d83ba 0x1a3433182530d75)))) (q (q (q (w 0x1e4e0b7824c8f23 0x5723cac3f705b1 0x190c32d879783ba 0x14fc2a847998d92) (w 0x1e640f0865a8f37 0x1ac4319815c8f33 0x10fc220855c8c67 0x1b24321815c8f3b)) (q (w 0x19e428986868c87 0x185428986208f3f 0x1e8e1eb87228f43 0x184a3d2c5150c41) (w 0x16723d3c61d093a 0x161a2cbc1490b2e 0x7843cb459d8a4e 0x10ec22084f08f2f))) (q (q (w 0x1eae1c183c68f53 0x1eb60a081450499 0x1ebe34c850f0d2d 0x1ec632f85150d31) (w 0x1ece34685190d2d 0xb123dac4b70b0d 0x125c2c347b783ce 0x16342c486988f73)) (q (w 0x18442c886208f77 0x1efe2c886ba8f7b 0x1f062c785930d31 0xb643b383690851) (w 0x1f0e347869b0d2a 0xa4c3e2c1ed0591 0x5040a282448f8f 0xe6c07f80aa8f93)))))) (q (q (q (q (q (w 0x444305439b844a 0x182c20b864c8f97 0xd1402080708f9b 0x105c35847cf8696) (w 0xc6c16c47d18c2e 0x9123e9c429068a 0x1e5c0de87d58432 0x22c1cd47d78f92)) (q (w 0x182c15586468737 0xac4154860e8fb3 0x1e5a3ecc7d90fb7 0x1e5e3e4816f0faa) (w 0x1f2632584190c15 0x186a3eec31507d1 0x119a3efc61d0932 0x7223f0c16f096a))) (q (q (w 0xbd402387e382de 0x1b425b834b0692 0x186425386128fcb 0x184c251861a8fcf) (w 0xa0413f86068fd3 0x19fc13f85fc8fd7 0x17bc144865a8fdb 0x1844151860a8fdf)) (q (w 0xa9415886488fe3 0x68c0e147f18fe2 0x1fce1b181df09a6 0x13fe30c84ff0c39) (w 0x1fd631084190d55 0x1fde31084170d75 0x186430e849b09fd 0x1896312800e89ff)))) (q (q (q (w 0x1eb629687ad001d 0x1fe634f84a70d65 0x186a317c62f001d 0x2aa3fdc61f085e) (w 0x144427f421b8436 0x110427744ff8c42 0xac40db47fd8876 0x5e60a081788fff)) (q (w 0x134c268830108f1 0x128424d86d49003 0x5940f081c69007 0x147428b86b8900b) (w 0x186407685fc900f 0xc1426a48098cfe 0x129432a480b85fe 0x1264329480d8daa))) (q (q (w 0xc2a406c80d093e 0x14ea407c35f08e2 0xbb41a5481189f6 0x205614482b69027) (w 0x205e143819504e9 0x20660a8815704cd 0x206e2c0856b0df1 0x9ca40ec3cf0a75)) (q (w 0x11b425e481f840a 0xf12411c4891043 0x6040bb482586f2 0x209e175802282ef) (w 0x1372414c4890a99 0xa72415c573040a 0x72c0da482d843e 0x1302418c2c9105f))))) (q (q (q (q (w 0x10fc24a483383ae 0x14a429286ce906b 0x1acc29186b8906f 0x15ac4114837906e) (w 0xa1c13a48238afa 0x20ee14385529073 0x15f441ec1950371 0x11ac29c483f8b02)) (q (w 0x210e27d86209083 0x15cc26f83a50465 0x72c0db43a58b02 0x1b4429486ba89bf) (w 0x210e4218622908b 0x211e37185250d75 0x212633185270d71 0x212429685250cd9))) (q (q (w 0x212e17b82f49093 0x8dc12a8205108d 0x154a426c50d046a 0x7c1a5484f8912) (w 0x214e12a823490a3 0x212e1a6884b0691 0x21560e2819304e9 0xada42bc19f0335)) (q (w 0x215c0e348598f22 0x7fc119485b8392 0x217e0af823490bb 0x722430c1cb0575) (w 0x218e2c281410286 0x216e431858510b5 0x218e12882530bcd 0x7c4432c29d0589)))) (q (q (q (w 0x21a60a8815310cf 0x21ae34381950cb1 0x21b632282530c91 0x14ea437c1630469) (w 0xa1c307487184aa 0xb62439c5510bd6 0x24c007487586be 0x81413b4877802e)) (q (w 0x6e243cc5810ae6 0x13ec1d2487b82c6 0x21fe27c855a90fb 0x1842440c27f056d) (w 0x14ac21a488384a6 0x75c0da44358a4e 0x221e3b383e8910b 0x22262c0857d10f5))) (q (q (w 0x6da445c3950a11 0x2bc11941b782c6 0xf12447c255111b 0x8ca1e9c3d30172) (w 0x224e12a8891840a 0x20fa44ac1e70c39 0x121c43f489782c6 0x65443c487f89b6)) (q (w 0x1584113855a90f3 0x68c0d481c49133 0x6940e2489b8b0a 0x226c2b0889d8342) (w 0x5fc0e2489f8b0a 0x722451c17b1143 0x161442d88a58086 0x156c1138508914f))))))) (q (q (q (q (q (q (w 0xe3c1c448a98ac2 0x22b612e82c49157 0xd2a457c1ef00fd 0x132c24948b186be) (w 0x211421788468997 0x15f42b98484908b 0x22d613c82b89167 0x22ca45bc3990ac1)) (q (w 0x13ec35648b9861a 0x1d7e1fb875e9177 0x108a45ec4270856 0x11ac29e48bf86c6) (w 0x230e18380889183 0x1bf62c0856b0df9 0x231617e82fb0321 0x231e32a81d30b85))) (q (q (w 0x231a464c3cf0a79 0x231a465c1b103aa 0x15ac39648c78dd6 0x95434c48cd8af2) (w 0x12dc259817c919f 0x234e18782d891a3 0x235e1e888d587aa 0xf1c16f83d105b1)) (q (w 0x236e1c188d98796 0x1a3c18a830f001e 0xc543ad48dd8c5a 0x14b446e48df8182) (w 0x184246ec77911be 0x238634588df8832 0xb7c1e448dd91ba 0xe2c46a48e387aa)))) (q (q (q (w 0x14b401083c90796 0x1a3c46e801d0ef2 0x1dca46ac8df0d16 0x2354195834708de) (w 0xf241e5838b0032 0x743bc852d0042 0xe041f8446f91c2 0x239624484c091bb)) (q (w 0x239e25982e90699 0x1dca3b1c4b30ec5 0x108a474c68b06ba 0xb7c1d782d907f2) (w 0xf5418548eb86f2 0xfe40c2818305b2 0x1b425983ef02f2 0xde44758347068a))) (q (q (w 0xd1c1d7842291d7 0x23a447583e3007a 0x1a3c1c183790eb6 0xb7c16c48eb8d16) (w 0x1f7401e83f9068e 0xfe416c48ed87e2 0xf441fb842291df 0x23ce1fc83e891e3)) (q (w 0x23b400780c111b2 0x109a476c52d11e2 0x2fc1f58757027a 0x23a446c83d107ee) (w 0x23ac476835706ca 0x235423788df0d16 0x1de4316868f0a5a 0x1d5e14385f488df))))) (q (q (q (q (w 0x14e246ac3f707d1 0x235447448ed88da 0xe4c16c48d58656 0x23c447982d891eb) (w 0x5f425b834505be 0x1d8c237862d0d1e 0xd1a479c77911aa 0x23cc47bc0190042)) (q (w 0x1a2a46ac8e111aa 0xb7c1a248f391c6 0x23ee34588e911f3 0x23f646a83790ef1) (w 0x1a2c47488f711d5 0x237c47e88d50ef2 0xc3c47882d891ab 0x1a3c19a82df11d7))) (q (q (w 0x5f2478c8d50ef2 0x23c4470417d9146 0x1a2c1e888d29147 0xe0c1e186110832) (w 0x228c46a87790d1e 0x18b446a8041001e 0xf0a478c7790a52 0x14a4478838307aa)) (q (w 0x10400788a30ef2 0x1ca478c62d11aa 0xf54185833906de 0x235402088a30ef2) (w 0x23c40bd8183030a 0x23aa478c62d08de 0x1a3c20c868b0672 0x23c430888d50ef2)))) (q (q (q (w 0xf1404983ec91d7 0xd2c47483d107ee 0x1064345838311a2 0x228c23787790c22) (w 0x23c6316800f11d6 0x1a2c47488d10695 0x228c237862d0832 0x14a40be48d191d6)) (q (w 0x2344308417d8b0a 0xf441e148d185a6 0x5f418982d906f2 0x11bc3bc862d0d1e) (w 0x234402388eb1146 0x20920bec8d511e2 0x228c3bc88e907a2 0x2096195817d003a))) (q (q (w 0x233239bc7370791 0xf5c2eb869904aa 0xf243488695079a 0xd2c2c284b3095e) (w 0x11bc32f8779104a 0x5f400e80191146 0x1e54211417d91c2 0xc3c1da833505be)) (q (w 0xd2c1e888e888df 0x1064345846f078a 0x11be2c2868f0c22 0x1a2c1a5837911d1) (w 0x237c23783bb0b0a 0x134c0c5847888df 0x15cc41c4825899e 0x11bc3bc48398b02)))))) (q (q (q (q (q (w 0x228e1ca82d888df 0xb62468c3370b0d 0xa6a46ac3d107aa 0x92c32f48eb834a) (w 0xf2a478c24f04aa 0x233434a48fd85d6 0xf24183882691ff 0xe0c38982d90eb6)) (q (w 0xc54316868f06f2 0x5f434788d9061e 0x237c345830f08de 0x16042bc885288df) (w 0x209e1b184d28e27 0x1de2480c2f905b1 0x23541e2446f88de 0x1a3c1f087791207))) (q (q (w 0x2416187846f0682 0x1de2483c09d07d9 0xc3c482842311aa 0x11be23783390d1e) (w 0xfb2482c15104d1 0xf8448149098636 0x11bc470490b8636 0x243646f88e888df)) (q (w 0xde41d8890f8846 0x12bc47888fe9223 0x1a2c3b183450d22 0xf340be86110832) (w 0xf241eb86990bae 0xde4486846f1222 0x23c63bc846f07d2 0x13ec26d842f0d25)))) (q (q (q (w 0x14a434b86990d22 0x240c1e483770702 0x15cc39a83f911aa 0x1de4478868f0af2) (w 0x1de420c88f291e3 0xfdc1fc82d90c22 0x65441c48f38d1e 0xfa41d787789073)) (q (w 0x23c423788f30846 0x23fe1fb88ee91e7 0x23fa486c2870ce5 0x237c345877905be) (w 0x1de246fc8f10d1e 0x23cc46f8423076a 0xeec3bc48df91e2 0xeee478846f07d2))) (q (q (w 0x2362237c05d0369 0x1a2c474835706f2 0xeec30887790832 0x1e521ddc8df0d1e) (w 0x237c17b83bb0642 0x11221ddc8f10d1e 0xc2c32f846b02c6 0x19c09e80d3017e)) (q (w 0x10ac349842f001e 0x1a5c3b78691002e 0xe0447d8763068e 0xb7c1e1809707c2) (w 0x15f42bc832b06ba 0xb641fe83bb0c5a 0x1a3c1fc88d507ee 0xc3c1a348df91c2))))) (q (q (q (q (w 0xf541e888d50ee6 0x24c3ad801f0786 0x1a2c316868f10ee 0x23a619a83c28ee7) (w 0x23c618788d50846 0x1064345877307d6 0x237c1dd868f0c22 0x23ce46f83ec8ee7)) (q (w 0x1dcc479804507d1 0x21fc23f477391be 0xecc1bc890e90ff 0x1dce1dd88df0ee6) (w 0x1c4a46fc46d097d 0x20ac339471382c6 0x197c2bc873509f6 0x1a4421786990a5a))) (q (q (w 0x1dcc29286970a52 0x1c4c05e85d68e6b 0x1cd41f680930eb6 0xeec1df80ad062a) (w 0x1a4434c852d0cbe 0x23ce34987730a52 0x23cc1f4841f0689 0xf042c2868f117a)) (q (w 0xeec3b983b9077e 0x1b443b48e191c2 0x229a43bc34d07e2 0x1cd421183ed0672) (w 0x106434588770d26 0xee447086490c22 0x1dcc2c283c1077e 0x5f61dd817d0c5a)))) (q (q (q (w 0xee62b9856b0aa5 0x12f20bec17d0ef1 0x20e432743bb8912 0x154e1ae87708783) (w 0x18b62c0857d0e4d 0x1cd625783630689 0x934123818102f1 0x173e2e7800e8ee3)) (q (w 0x13cc3b9c4f90a75 0xb2c10f82c88ef3 0x21de25a84329073 0x229e2ab82270a15) (w 0x23861e3838d084d 0xb620a5c14b001d 0xc8421348f386da 0xb5c1ef88fb8856))) (q (q (w 0x124c2ad490f85a2 0x130a488c2d9072a 0x1c3c213491388da 0x97416349158852) (w 0xb2c0d282c6922f 0x244e1a889129233 0x246e21482ff084d 0xe542ad491d87f6)) (q (w 0x16042b582ba923f 0x16e40e9864a9243 0xbd2491c8c7095e 0x10ec21948c5918a) (w 0x55401582d88867 0x249617c82f08057 0x249e1c08525078d 0xfb4494c39909dd)))))))) (q (q (q (q (q (q (q (w 0x9fc3a6492b86fa 0x24be1fd855e925b 0x24c632280590b65 0x3ca484c90907e1) (w 0x2c408649338132 0x81c1234935882e 0x4ec1b58428926f 0x24ee28785829273)) (q (w 0x24f618082f708cd 0xc5a49fc0ed1269 0xfb41f48941808a 0x20562c688149287) (w 0x251610e84eb0a11 0xdd24a3c591056d 0xb4c21184270266 0xc9c24a494985ae))) (q (q (w 0x252e2c98582892b 0x13424a6c4f90a6d 0x122423f494f83e2 0xd24a8c5410932) (w 0xb1a17ec01505fa 0xf6c16c4953825a 0x11ac26a495587ba 0x95c15d853d0396)) (q (w 0x23ce1b488f292af 0x135426781a90929 0x256e02d810e92b3 0x257615580ed0219) (w 0x257e2d481190b95 0x22404280110069 0x258e17483ca92c3 0x228625b88a10391)))) (q (q (q (w 0x2596022803d0691 0x4424b3c5110b05 0x16c381496980b6 0x25b605a83aa92d7) (w 0x25be15780b50219 0x25c60b5847308c1 0x5e24b9c7d90b05 0xb741d5497582fe)) (q (w 0x5a4130824a92ef 0x25ee2a1858292f3 0x19524bec2af0c89 0x11b4378497f8dfe) (w 0x260605f85d08de3 0x1d92446c2af1119 0x25fc32849838272 0x261609b807092ff))) (q (q (w 0x261e1e1801f078d 0x26261a4801b0689 0x26224c5c24f0595 0x7c4164498d86c6) (w 0x264609c82c6931f 0x264e4c382f30785 0x26561a2898905e9 0x914123801d02f1)) (q (w 0x266605883aa932f 0x266e193831d07d1 0x267619383230845 0x17424cfc2af0c15) (w 0x97412249a1826e 0x26960b584609347 0x117c230802105e1 0x26a61768468934f))))) (q (q (q (q (w 0x1c2e22f870b08d1 0x21b412a81390ba1 0x2bc08649ab8c8a 0xb3e2cf82ce935b) (w 0x13bc27b821d0a15 0x95c09282b68b3f 0x14442c78536935f 0x16c197453788da)) (q (w 0x26ce02d83309363 0x182a3f8c1390fe1 0x95c4c0497d92fa 0x156a436c64910da) (w 0x9e41624981880e 0x10a41c9842a936b 0x26e63b3855a936f 0xf0a4ddc5230b0d))) (q (q (w 0x162c2c149bd85d2 0x25fe4bf8658937f 0x19624e0c2510575 0x60c00949c38b1e) (w 0x60e047821a8027 0x84a10dc1470865 0x5040ba4213828a 0x10ce220850882eb)) (q (w 0x66221bc147086d 0x50c0cd41998286 0x5ee0a0817a8337 0x1ca210ac1450429) (w 0x11042834509887a 0x8460a282108a0f 0x1caa107c145041d 0x110428547298882)))) (q (q (q (w 0x124e21f84928a17 0x11ea23bc43d08ed 0x10f423c447b887a 0x1cae0a2873288f3) (w 0x231a399c52b0fc1 0x5040bb47e18566 0x222e220888a82ef 0x10d242bc14310ad)) (q (w 0x51c43b4435828e 0x231e220894490ef 0x258a453c399114d 0xab44cf49458a52) (w 0xa0e2a1828292c7 0x203a09fc13f0861 0x10fc265443185c2 0x1bee25b86fa8997))) (q (q (w 0x25e2407c2b31245 0x163c0e849238176 0x2436144890c83a3 0x1e5a3f9c4af0fe5) (w 0x16143eb4797857a 0xe9628d83a48faf 0x213243ec51310f9 0x150c40b484d854e)) (q (w 0x25262048948902f 0x8da379c49b0de5 0x146c41542a7854e 0x223e157888e9057) (w 0x24fa4bcc2af0465 0x10644ad493f8556 0x25b6290896c92b7 0x1e1227fc4ff0c31)))))) (q (q (q (q (q (w 0x1f343e547858efe 0x62ca8000933f 0x5222cac5990291 0x169c2d141498b36) (w 0x62d080008b33 0x3a167c5a1059d 0x53c00741418282 0x51e0a3800e829f)) (q (w 0x3a0a1c143001d 0x5340074145828a 0x166e304800e829b 0x3a2d0c639001d) (w 0x18f400745a38c7e 0x17b62f6800e8b4f 0x3a304c641001d 0x16bc00746398c76))) (q (q (w 0x1e003815c801f 0x572005c00b02b9 0xb3409f400d801a 0x10ec21b413f8872) (w 0xb360c2850882bb 0x231a21bc43b10ed 0x11044534509871e 0x132e19184ca8b5f)) (q (w 0x74231dc4af1319 0x145438341d1893e 0x18fe20b896e8c7b 0x1f5a320c52b0f2d) (w 0xaa440b4707857a 0x1bce2c786f28553 0x223a3cbc0030fc9 0x45c49f47d78a2a)))) (q (q (q (w 0x205e20b896c8fcb 0x121c24489b90cb5 0x1284327846d097a 0x12842c148778ca6) (w 0x54423c84d4914f 0x2094463c8350352 0x25be43b865492db 0x108a4c6c23b0e55)) (q (w 0xfa44a1839511a2 0xb641be83f709de 0x512468c21b0c9e 0x25ba4dcc00b000e) (w 0x12e24b7c34f06d2 0x1dc24e2c36906ae 0x1d324e3c005012e 0x16c4cf49c98502))) (q (q (w 0x158407b80f2933f 0x13dc04c864f0b3e 0xc7418c84291397 0x86c48483e90626) (w 0xf7a4e6c3f905ae 0x271421484230fe2 0x23441fc82d70b0e 0x147445347f18702)) (q (w 0x1fc432883810c9a 0x191c2a488d1139a 0x27341c087cd0ca6 0x2c430547f191a2) (w 0xc4c4e549c58752 0xf7c1c0890907d2 0x122c21484230272 0x196c324865506d2))))) (q (q (q (q (w 0x19642c485910b1e 0x23441fc82d70436 0x270c32a47f18fe2 0xc3c4ca48d186d2) (w 0x182c49a85d09387 0x272e37981150272 0x272c45e839510ed 0xd3c1b183650caa)) (q (w 0x149432686510c9e 0x2cc42e48778cb2 0xf6c1ca85d109ea 0x21dc4db84231356) (w 0x1494326850d0436 0x258c07589430cb2 0xb641fb837d07da 0x1fc429386450c9e))) (q (q (w 0xa3c04c820e90bb 0x1924280855f09ea 0x21742c485910cb6 0xb641be83f707da) (w 0x1964293821b0c9e 0x122c412485d8fe2 0x163c32d865510ef 0x161432788d10b12)) (q (w 0x234642e87f10cb2 0xc641f484e312dd 0x267a4b1c3f90cb2 0x4dc30585b1016a) (w 0x108c325811507be 0x25f44b189c30852 0x217416b88d107f2 0x149c29286450c9a)))) (q (q (q (w 0x1fc632887f10b0a 0x13da42ec38d1251 0x25e2468c4f1071e 0x20342c14929816a) (w 0x25be256858692c7 0x182a4bcc4a30b05 0x1c842c1499f821e 0xfdc19589429357)) (q (w 0x20d24e5c64f05b2 0x273626784d50352 0x273e32989510ca9 0x192c4e8c4b30b0d) (w 0x272e3f885231396 0x124a4e9c0b112b9 0x275e2af89d5835a 0xdf44e549819302))) (q (q (w 0xae24e5c64f05b2 0x194a4ecc6eb0fde 0xa4416449db92f2 0x277e4b7865493bb) (w 0x27862e886eb0e01 0x10a24d8c3511361 0x10341b589e38266 0x279e43084d293cb)) (q (w 0x26ea4f4c5150b05 0x1c31249eb895a 0x277a4f6c00b001a 0x27be32584a31362) (w 0x1c224f8c11f1269 0x2d4088470983fe 0x27d62a4858293e7 0x1c843ec86530c8e))))))) (q (q (q (q (q (q (w 0xda41f4880d0702 0x27de4e583f90632 0xfa4186830f13dd 0x16c430583df0702) (w 0x148c32989390272 0x108c21482d70fe2 0x15042c149ef87f2 0xfbc01e807093f3)) (q (w 0x192c18783491312 0x258c25689f90946 0x27e6329865b0a82 0x158423981a503ed) (w 0x12b424584cf09a6 0x27f62a4864693f7 0x4dc4fc89fb12c6 0x1fc4329872107be))) (q (q (w 0x108c21487d905ae 0x272c4fb89ef07f2 0x273c25689e693f3 0x193c32d859f085a) (w 0x273e32481150a46 0x273c2b08279128d 0xfa412b830d063a 0x27e41eb83810ba2)) (q (w 0x108c08a89ef0c92 0xfe416b87f10852 0x27dc32c89cb0fb2 0x27be18c83e8939f) (w 0x27de30581151269 0x1f224fcc2ef0795 0x1f341c083e9061e 0x272e4e589cf07f2)))) (q (q (q (w 0x196c4e7c5890cb1 0x19642c789de93f7 0x1fc64e587f10a46 0x14e24e5c42f09b5) (w 0x12bc2c349df84aa 0x280624384d293ff 0xea23cac64f0f29 0x28161e78a038162)) (q (w 0x4d409789e10c91 0x17441e789c493c3 0x281e2958586938b 0x13ec29b4a09895a) (w 0xde429689929417 0x194c2a28962941b 0x195c508c50f141f 0x15142c14a138fe2))) (q (q (w 0xaea50bc653142b 0x1143124a19849e 0x261c1f483ed0126 0x26243124a1b878e) (w 0x196250ec3e712ca 0x2712509c7d91426 0x15144bc49c58272 0x1fc432b850f0ca6)) (q (w 0x284c3ca88bf0c96 0x160a4bcc7d90cb2 0x47449a4a138a8e 0xd8c4fb8428943f) (w 0x17440758a111286 0xe2c1ed864d07da 0xb643ec897907a2 0x195c32c87950c9e))))) (q (q (q (q (w 0x24c07949798fe2 0x4d43e6890313ef 0xfa419a80450c9e 0x109c1f687c90846) (w 0xf4c05e86249423 0x189632787cd1206 0x18942e882570df9 0x19542d88a110c92)) (q (w 0x1f2445f8365066a 0x4541f483ed008a 0x1f32312c423084e 0x1f32312c62506f2) (w 0xb644bc862507a2 0x189632c87950c9e 0xb2c16381a503f5 0x1e5649d86588dfb))) (q (q (w 0x44240ac86d1029 0x275c2ad486d8162 0x25e607583ec9207 0x27824e3c09d138d) (w 0x89c21949d7822a 0x275e09989d693c3 0x1582508c5370ca1 0x26aa4f0c55b13c2)) (q (w 0x14042774a21893a 0x27b632789ec9447 0x2896208841305b1 0x278448fc393123d) (w 0x14a4238845e944f 0xb22514c2e5095a 0xc042684a2b83ea 0xdec2774a2d89a6)))) (q (q (q (w 0x194a517c5250a02 0x27e2518c9ab0946 0x149450d49f98186 0x13ec4144a1b8702) (w 0x11a417d84609467 0x27f64fe8652946b 0x194a51bc24f056d 0xbbc1e44a398a82)) (q (w 0xb9c16c4a3b8a52 0xfbc04d8388947b 0x29064798428947f 0xf341ee8a030ba1) (w 0x290e18289cc9407 0x26ba4ecc9d90c91 0x27623f7c5ef0fde 0x16c42f78649024e))) (q (q (w 0x26bc3f789a0935f 0x122432947ef8c92 0xd3c1b786eb0982 0x275c3f749a18fe2) (w 0x196c51c8a308fdf 0x95c1e6853c935f 0x39c1cd80e893af 0xf44213439b858e)) (q (w 0xda431249d99482 0x276a518c42306da 0x196c32b853f0a1e 0x1fbc21249db8cb2) (w 0x28c432a849d1342 0x1fc41ea865b0cb2 0x10aa212c9af13b6 0x1d4c32a849d1342)))))) (q (q (q (q (q (w 0x276c3f883d50cb6 0x20542f747ef935e 0x19641c083fd078e 0xf5429286490cb6) (w 0x4544d789db0fe2 0x2732212c4250fde 0x17be16884ad08e2 0x149421582f70dd1)) (q (w 0x26bc4ed87f107aa 0xf1c05681108dd3 0x182c2d8805b0702 0xf5437481150276) (w 0x10944ed87f10a4a 0xb5c4f04425935e 0x122c50746e98646 0x195c287842513c2))) (q (q (w 0x1fbe31282d70cb2 0x2404d831707dd 0xcac40ac9430712 0x26863f782d305a2) (w 0x196432b850f142d 0xf545188655093a 0x10941fd87ef1342 0x2686127853c8fdf)) (q (w 0x250c1bb8a030c15 0x28c41ea864d0e42 0x1fbc3f882d10656 0x1fbc50d8a208e43) (w 0x26aa4d7c7210caa 0x1fbc3f889af07aa 0x27f43908655093a 0xb62212c42507f6)))) (q (q (q (w 0xb2a201c40307fe 0xc3443f472183ea 0x1fbe1f683ef06ee 0x93412582170425) (w 0x26ae0618a3a90ff 0x1bb24bcc9790c7d 0x9d2376c3930642 0x28fc1f449af81da)) (q (w 0x27f607783ec93b7 0x280e16982d70c49 0x17ba507c38709ed 0x12e42c34a1785fe) (w 0x28860d6855e9437 0xb62518c30d12a1 0x12342ae43218642 0x28fe1fd84229477))) (q (q (w 0x291625982e908bd 0x291e1a282f91329 0x276a4cfc057133d 0x1c341e44a49861e) (w 0xb5c524470d85d6 0x29362a288a69497 0xfba4cfc0eb133d 0xfc1a44a4f8806)) (q (w 0x287604d8a1c94a3 0x1942529c4fb0f35 0xa3c4f64a55914e 0x640ba4a578526) (w 0x296e09882c694b3 0xf1a52ec31b11e9 0x133a52fc3850182 0xd6443a4a61863a))))) (q (q (q (q (w 0x23e61af88f890eb 0x231a531c30f0ec5 0x86410748c7863a 0x298653089cc94cb) (w 0x253a463c8c71049 0x14644b1494f88e6 0x14fc4b14a678c9a 0x141c1ce4a698a32)) (q (w 0x29b60b989a894d7 0x119a4fec38713f9 0x26f2537c17305da 0xba429483c9012e) (w 0x117c182870a94e3 0xb5c24589e094e7 0x29de0bf817494eb 0x157c2ad832313a9))) (q (q (w 0x25fe27c897e93ab 0xfa253cc2d70925 0x2876187876b143a 0x9ca53dc52313a1) (w 0x1dac07586470a92 0x9e40d681ff0926 0x192c2ad855f09e2 0x25fe4bf8653084a)) (q (w 0x160c32885110cb1 0x161a328c4970966 0x86c4bf4a7d8a1a 0x29fe436860a92ff) (w 0x160a540c3fd0851 0xe141e14a838e3e 0x267c1f54a8585be 0xd141a48115075e)))) (q (q (q (w 0x23541fc830f0852 0x10943258a030aa6 0x29a4326499f8c9e 0x1892534c65b133e) (w 0x193c50185531486 0x29261fc8a48950f 0x280c4cf8a69150e 0x267e26c84250c96)) (q (w 0x242c02b80ad0f95 0x154c16f834b068a 0x193c212864b1406 0x242e1fc8625022a) (w 0x10ac32d853f14ce 0x280c2a9899f0846 0x299e212864b0c9e 0x295632985ef14a9))) (q (q (w 0x299c485864d0a32 0x10ac21183f90c4a 0x192c5018553133e 0x196c29f864f084a) (w 0x267e08a8a7e9217 0x29f452a8a7d12c5 0x154c48586570fe2 0x1094325864f1406)) (q (w 0x276a485c65b1472 0x1504328496387f2 0x1094325890b0ca6 0xb7c1e146518cb6) (w 0x20343ca490b8702 0x194e32986570a8a 0x174446a899f0c99 0xbe41a5805712aa))))))))) (q (q (q (q (q (q (q (q (w 0x194c2578a1d0c4a 0x19441fd84290846 0x192c3278a030aa6 0x2cc3e54653884a) (w 0x10a408a859d0c8a 0xf742e883d50c9a 0x1fc417c834b00ae 0x19441fd84230ca6)) (q (w 0x10943258a030aa6 0x12bc4bf47958c9e 0x194c3ca85850966 0x19441fd8423079a) (w 0x10943258a030aa6 0x81415344258c9e 0x194e1c589428ca3 0x1fc4513848b05b2))) (q (q (w 0x27123cac3fb0c9e 0xf544a1864d06ee 0x192432a879505a2 0x10a432c85910b1e) (w 0x273c32d83fb0ace 0x163c32a47cb884a 0x1f2c17f86590f2a 0x1e5621289cf0cb6)) (q (w 0x1423982f50f9d 0x295c16080f309aa 0xe2c49787dd07da 0x4ec09a82d9072a) (w 0x12bc50e88d50852 0x1f2e32783fb06c6 0x140c45580f307d9 0xc5400289ed125e)))) (q (q (q (w 0x1f3c0d481f10582 0xbe440584cf0e6a 0x4ec46a87cb060a 0xd8c2148a1d026a) (w 0x192432a83fb095e 0x16242c8858f0cb6 0x109432787950cb2 0x108c1fd89fa8f2b)) (q (w 0x17423e5c795084a 0x182c02d8139133e 0x162432d83fb084e 0x192c2c886490f2a) (w 0x163c32a83730b62 0x16c621286590f96 0x1934305c3791285 0xfec47983690b62))) (q (q (w 0x16242c7865b0caa 0x109432787cb0cb2 0x192e1fd88be8b63 0x16242c7865b0caa) (w 0x10943ca85b10cb2 0x16c60d4855c884b 0x14a327c7d90849 0x25c0a04795863e)) (q (w 0xbac1e447cb803a 0x19a425186608fe3 0x1c8c174872492ff 0x27161eb83c8933f) (w 0x1c424e7c2570cdd 0x23f417583c90716 0x239624c88e493db 0x43a427c541109d))))) (q (q (q (q (w 0x75415c49fb80c6 0x7340e781489407 0x73e28b8a12839b 0x1994006800b0c4d) (w 0x287620385609427 0x57251cc4a30cd1 0x118a52ac45f13d6 0x148c388815d0376)) (q (w 0x1284322866714aa 0x1994334880b094a 0xbe418282d3092e 0x29da51cca390cc2) (w 0x135452ac0190376 0x57424c84630cd6 0x19aa52bc4970cd2 0x28e633484991472))) (q (q (w 0x295c52a852308cd 0x1264335849709aa 0xd2c33484a10cce 0x19a42518661092e) (w 0x295e4db87d294ab 0x198451c866511a5 0x79c0e148d38946 0xfb4077819b027a)) (q (w 0x107446983db0716 0x199422887f314ae 0x1bc313806b1472 0xd1402084a50c8a) (w 0x128c33084970696 0x199c24c866b14aa 0x125c2c386690942 0x284e0038a1291a7)))) (q (q (q (w 0x29561ca838b09dd 0x19ac25183630cc1 0x234e46986690932 0x1f7252bc06d0699) (w 0x28e41ac82d90716 0x125c03683490dda 0x12643344a678cca 0x299e5338a698cd6)) (q (w 0x29de450817b0391 0x299a53ec2190abd 0x12943344a67862a 0x174a533ca670c8a) (w 0x23544aa86631332 0x15f42bb83cd0cca 0xb624ccc8d305b6 0x2664306496392c6))) (q (q (w 0x258c1c383e89333 0x266416b830f07f2 0x189c1748a390cca 0x19a4250866705da) (w 0x23ba469ca6711a6 0x215c0e448ef8726 0x26c1f44857838e 0x7a40e3496387de)) (q (w 0x234e469897e9333 0x28e61c9838b07d9 0xc5e484831707e1 0x299e10d84f50a5d) (w 0x284a53fc91b07bd 0xd942144a138cca 0xa3413182c6950f 0x27760f589dc9513)))))) (q (q (q (q (q (w 0xd241a5831b1201 0x27944aa431b8b0a 0x2a2e14682c69203 0x2a36148828d1425) (w 0x2a3e22782fb08f1 0x189a548c18502f5 0x134a549c06900ce 0xa1c4274a95834a)) (q (w 0x98c1328a12952f 0x2a6e17082d89533 0x138e271838f0865 0x2a762c0856b056d) (w 0xfb254fc1950901 0x15f43f74aa18ece 0x231a3f7c5730af2 0xf41f54aa39486))) (q (q (w 0xc541a2834d0dda 0x2a9e42184da954b 0x1212554c46d0c41 0x1c52555c1c90326) (w 0xf22556c17d04ae 0xfb2557c3c30f96 0x6542424ab18726 0x5440ef88009567)) (q (w 0x2ac655882d8956b 0x16042b58251056d 0x9441194ab784fe 0x2aee04a81449573) (w 0xfc41f7838d0641 0x874107432185ee 0xd2a55ec4f709de 0xbe417947378e6e)))) (q (q (q (w 0xe0c55fc3cb078e 0x2b0e1c084f69583 0xe04277821d09ed 0x2b1410784f6958b) (w 0x160455c4ac78702 0x24245584ab98af2 0x2b260ed89c89563 0x92a565c16d10ad)) (q (w 0x218c15b4acd82de 0x722567c5810ad6 0x5d2568c1430282 0x5d622f8469030a) (w 0x2ada569c2db0895 0x49c4964ab7824a 0x23f41c583c8925b 0x160411a4ad585d6))) (q (q (w 0xc342424ad78af2 0x204e259881295b3 0x2b6e2c0856b0571 0x93412582590425) (w 0x119e182846695bb 0xaea56fc2e908d1 0x10142fc4ae18f22 0xd34190834895c7)) (q (w 0x2b9617282d88643 0x91a0bac2e902e9 0x5e40a981810426 0x7543a64ae790fe) (w 0x2bae0eb85b495d3 0x1afa576c1d51381 0x2bbe21d843d148a 0xba447387371289))))) (q (q (q (q (w 0x2bc60e581b28e6f 0x2bce3ac82810c55 0x2bd618282fb0791 0x9c257bc4550435) (w 0x6443f4af9832a 0x6c2344afb95ce 0xb945584afd8032 0x6d257fc3cb078e)) (q (w 0x57c0d94b0183aa 0x2c1618684829607 0xe2243ec20510f9 0xb8c4584b07871a) (w 0xdf455048b1895e 0xbec1a54b0985b2 0xd7e257835f139a 0x109c21584090aa5))) (q (q (w 0x2c362a9842a9617 0x119a429c0b310a5 0x272a233c4b305c2 0x2322587c5730af2) (w 0xbd2464c5790ad6 0x8641094b1185f6 0x2c5617c82f49627 0x1c062c0856b0e01)) (q (w 0x15cc2bc842f09b9 0x16d44ad860e89bb 0x162c4bd4b178cee 0x17403185ac92f7) (w 0x184c02c85b89633 0x1f242124b1b9632 0xac4156860c963b 0x2c860318110963f)))) (q (q (q (w 0x2c8e05a85210751 0x19dc30980ed0bed 0x18740768600964b 0xe042774b278d06) (w 0x1a2c03186109653 0x17140f286969657 0x2c00385a2965b 0x7740034b2f8d8a)) (q (w 0x6840cd4b3183c2 0x3259ac1c31667 0x1c3154b378c2e 0x166a59cc67d0016) (w 0x2cdc30b800b000e 0x1d563aa860c966f 0x1c0a181410385 0xaac32e4b3b8016))) (q (q (w 0x2cfe3aa8b3d855e 0x3459c4b4184be 0x25f658f897c9673 0x10ca58fc00d1675) (w 0x2cee2b0855d0732 0x187a5a1c7fb0891 0x2d1627c884309e2 0x2d1e5a087890c1d)) (q (w 0x23b25a4c00d0eb5 0x2d225a5c57b0ada 0x2d2634780070016 0x1ca255ac4b11569) (w 0x19ca5a6c4f111a2 0x2d043c48b47054a 0x2d1e25881c29683 0x134426a83231069))))))) (q (q (q (q (q (q (w 0xbb61768022969f 0x2d460c381810385 0x10ca5a9c23f0b0d 0x28842ad48b7916e) (w 0x2d2e27d8b4a9443 0x141a5aac48d1569 0x15fc1984507916e 0x13c245bc2dd0b02)) (q (w 0x2bd423c4b57886e 0x2d6647984d495eb 0x25125adc4b50b0d 0x169409f4b5d8706) (w 0x14942c345978b2e 0x10a419281088b4b 0xe1455f4325881a 0x14b40b6824c96bf))) (q (q (w 0x97412c800a96c3 0x22ee45d86a896c7 0x124a5b2c4ad0435 0x2d9e2af855d064e) (w 0x153a5b4c52314cd 0x2dae24485750ada 0x11225b6c4890c35 0x16145a6444988da)) (q (w 0xdac1b782d896df 0x5c00e81c696e3 0x2dd63b3856096e7 0x18825bbc61711fd) (w 0xfc0cd4b798a22 0x5445a88b7b838e 0x237a5bec1870302 0x17ba5bfc4a903aa)))) (q (q (q (w 0x18625c0c2d311e6 0x143c3104b7996f2 0x2e1625684789707 0x250a5c3c4d309ae) (w 0x1140794b89871e 0x2e3647984229717 0x1eda5c7c4b10b0d 0x2e463ec8789051e)) (q (w 0x2e425c9cb1b0369 0x2e46307875504b2 0x157a223c517088d 0xc1423d4b95852e) (w 0x15425ccc18f172f 0x1ddc2c14b9b87e6 0xd940358348973b 0x183c2a18622973f))) (q (q (w 0x2e8e25784d49743 0x17525d2cb4101c5 0x176a5d3c687079e 0x18525d4c5d30a5a) (w 0x18825d5cb3f0a5a 0xaac5d58bad879e 0x11ea5d5c2ab0b9a 0x8f40e04baf8602)) (q (w 0x57c3ea4bb18596 0x69432084ff166e 0x185c16382cb03ce 0x166c0cb8bb08fab) (w 0xdd25d8c1dd0182 0x2ec40328b4700da 0x30411e814d0342 0x2cdc0ee82c9078e))))) (q (q (q (q (w 0x261c16d87d504b2 0x18841e786150786 0x185c2e682d9071a 0x23ec59f8bab0556) (w 0x1961e6842b084e 0x188c3b68b4b0c3d 0x2cdc1e782930c2a 0xb2412782590c42)) (q (w 0x1f5630c83cd0596 0x96416387070b0d 0x18743ea81dd166e 0xbdc39982d50b9a) (w 0x10ac032836d0602 0x2cfc5d582ab079a 0x1f5612e82ca80cb 0x2cfc0328bb183c2))) (q (q (w 0xb5c1ba40658f12 0x121c2a74bb385a6 0x2ede10e8244976b 0x18523d6c7ad0e91) (w 0x1f8a5d6c5cd175a 0x244c30e47e3896a 0x12dc25881cb0c26 0x4ec2d681c90382)) (q (w 0x244e3f186190c42 0x186a5dcc1bd0b0d 0x2d0a5ddc46d0776 0x188c1fd83e90702) (w 0x18741a8846d1776 0x71425b84b10c26 0x1864489815f1772 0x10c022803d0fc6)))) (q (q (q (w 0x2d0e310813b0b5a 0x3cc060809b078d 0xf3409a8bad1686 0xaac2bf857b0ada) (w 0x1e240328b3f1756 0x261c060859a9687 0x30c56e4bad878e 0xe041c1859b02da)) (q (w 0xfec3114add975a 0xd4417b8bbb0846 0x12c430982f30c3a 0x5bc2c38619096e) (w 0x1fec224861c975b 0x5bc30c85870962 0x702224c38102be 0x124c023804103ba))) (q (q (w 0xfec45483ef063a 0x15d43fd8aa70962 0xaac30f86170af6 0x1862553c3770b0e) (w 0xde42248aa716b6 0x18842bf857b0702 0x244a224c2ab15ba 0x2eb41f880470082)) (q (w 0x2b7400184490786 0xf3c30a813b0b5a 0x15fc2b683cd0c42 0x1e240328b3f1756) (w 0x19615585cd1686 0x112c16e87b50c25 0xf0c17d89928893 0x77414982c49227)))))) (q (q (q (q (q (w 0xfe01f81c2954f 0x92c12280950425 0x101c249856295bb 0x1943ec4b4385ae) (w 0xcc181842a80cb 0x8945d280e90176 0x7840ee81e5166e 0x2d0409c82c70596)) (q (w 0x18443aa8065079a 0xce3ec829f0556 0x196148828d166d 0x14a01fc03f038d) (w 0x25543a942258652 0xdcc58d429f85a2 0x6140e3475586c6 0xb441af4ba58316))) (q (q (w 0x2b0e2928ac286bf 0x26b25d5c1db0981 0x12d44dd49ad822e 0x7c40f68a12975b) (w 0x2eee1fe87389773 0x2ef621483d10aa5 0xaa25dfc8d50855 0x3b41394bc181da)) (q (w 0x19825e2c2871787 0x12942c14bc780c6 0x2f2e25287269793 0x10d25e6c3d511dd) (w 0x6a426544358876 0xee01d87948997 0x291224ac43f0929 0x97c54c47958a52)))) (q (q (q (w 0x2a260968a88948b 0x2e7a4a7c4ad129d 0x14ac4fc4a99896e 0x27262c689c893f3) (w 0x239252fc52d14bd 0x149456248e58b16 0x26e600689b8958b 0x213a5cfc58914a5)) (q (w 0x105c591484f8b16 0x2d560ac8b549647 0x2b7a5abc58516ad 0x30c5b04adf8966) (w 0x2a162928a8496c3 0x2b1a4f9c41713e5 0x152454f4ac78a4a 0x2dfe2c78b7e953f))) (q (q (w 0x28ca2cfc7fd0b3d 0x12dc53b4a338a8a 0x2b262c98ac894ef 0x2bb218dc3930635) (w 0x12cc0ba4aed8542 0x2c061518b0082eb 0x270a5e7c5891275 0x10644d849c385a2)) (q (w 0x281620b8a049363 0x6d25e8c58d0aa1 0xa844e04bd38546 0x21b620b886c8543) (w 0x1c5220ac415074d 0x16242c147158546 0x279e2c889e69383 0x32a4abc59112ad))))) (q (q (q (q (w 0x26f2064c0c9000a 0x12bc47c40cb8a52 0x26f62948ade91f3 0x27ca485c5251215) (w 0x129454f49f3855e 0x28ce2c78a32953f 0xc6a39bc4b30e6d 0x56455a431b8dda)) (q (w 0x2b7e2c98aec956b 0x2f3a0bac52902e9 0x12744d84aed8a7e 0x28162898a049363) (w 0x1c52526c5171499 0x146450a47158b26 0x2ce633e8b38942b 0x2f3e468850b09e1))) (q (q (w 0x3ca5eac16d10fd 0x1a025ebc003000a 0x2f425ecc67f0942 0x1bc25edc6890512) (w 0x206416246f18936 0x842298a9097bb 0x2f7e186847e88a7 0x2f8612c828f0589)) (q (w 0x68c0cd4be3963e 0xb125f2c1c3007e 0x2fa658f8be784b2 0x2fae12e8259163d) (w 0x6b441ac2d11069 0x161c11f82c508f2 0x12c45f2816f02ca 0x2fb626a8b3f0fb2)))) (q (q (q (w 0xd3c3ec84b109a6 0x2f940b28b1e97df 0x134c5f7848d1722 0xaac3ec86170962) (w 0x161a5f7c34f167e 0x2fbc3c442418482 0x2fc61438b9e97df 0x2c7c1628219048d)) (q (w 0x68c4004bf397d6 0x5bc40281c502b2 0x5e25fac4b1038e 0x13425fbc213000a) (w 0x10525fcc43d087e 0x2fbc45b441585ba 0x12c45f58bf500ae 0x1e243ec82ab0c2e))) (q (q (w 0x1ec26948b7967e 0x6840d180730592 0x1ee0b781c3007e 0x2fd430988b70c32) (w 0xaac30b84b117d6 0x22de59f87890fb2 0x134c0ae833d08d1 0x70c12681a3041a)) (q (w 0x2fb25f7c4b102de 0x2fbc4008b5506c6 0x185445b806d0b36 0x12c45f58bf504ba) (w 0x1e243ec82ab0c2e 0xe2c55748b7967e 0x2f9419e88750796 0x2fbc4008af509aa)))))))) (q (q (q (q (q (q (q (w 0x12c430b806d0b36 0x8e45a2853a97db 0x20045aa821b17ca 0x1884019857b0ada) (w 0x185c2588beb049e 0x2cfc3c487d904ba 0x22dc5f6807b0556 0x12c45f58bf504ba)) (q (w 0x1e243ec82ab0c2e 0x2f94400407b967e 0x8e6258852b047e 0x70c0d188c109a1) (w 0x15b403d816d116f 0x93c31080330af6 0x9742588beb0472 0x1e243ec82ab0c2e))) (q (q (w 0x8f445b407b967e 0x15b41278beb00f6 0x1e2459f80330af6 0x18843ec84b10c2e) (w 0xf6455a407b8556 0x8e625881ad0342 0x12c40b781651001 0x90c2938b1287b3)) (q (w 0x22de00280170496 0xf64589cb7b0385 0x2d1611c84b10c2e 0x149c30f88430a9d) (w 0x2f925bdc6230b0e 0x1ec1628b450962 0xaac59f87890fb2 0x20d641a847897db)))) (q (q (q (w 0x59458f8b9116f5 0x8e45a2848717da 0x15b403d82c504f2 0x185c3c48b3f0aea) (w 0x1ee3ec84b10556 0x11ea5a2c0471095 0x18825bdc461146a 0x50c00d87331182)) (q (w 0x9745bd815d041a 0x15b4125824d049e 0x1ec01982ab0af6 0x70c59f852b0f12) (w 0x1cce25a81c7007e 0xcc2bd856d0ef1 0x2dec0ae82ab0c42 0x91404b824f04ba))) (q (q (w 0x1ccc00b8abb0286 0x12d40e381c3007e 0x1e2403d8b3f0a56 0x188439686188e67) (w 0xaac2bd856d0c3a 0x2e46127807b0066 0xcc2bd856d0e59 0x1e2459982c497db)) (q (w 0x1ccc5c8803f0386 0x16042bd89769723 0xaac30980330c2a 0x23741094977815a) (w 0x2fbe12282c50432 0x2e442c28789167e 0x10c0cb804716c6 0x25dc06080c30b36))))) (q (q (q (q (w 0x12dc3c48b3f0382 0x1ccc30c86171722 0x15b44d041978556 0x188401981c18af6) (w 0xf40208bef0556 0x1e2459f80c10b36 0x1874310846d0b0a 0xaac399861900f6)) (q (w 0x25de0cb80171722 0xd445b1c13b0b59 0x25400b80c697df 0x92c122819712ee) (w 0x2e4409c8585167e 0x15ec2b689a10f12 0x1874310846d0066 0xaac399861900f6))) (q (q (w 0x65c4d082ca832f 0x1874310861908da 0xaac2bd856d0e66 0x65e3c4807b0066) (w 0x1ec30e8bed0c41 0x2cfc0cb816f0c32 0x1cce3c4898b0556 0x188a4bbc28f166d)) (q (w 0x2cdc553898b96da 0x5943be82c50432 0x188423680330382 0x18740cb816f0c32) (w 0x2cfc3c482ab00f6 0x11b42bf856d097a 0x65c0b786190c42 0x1ec30e873317de)))) (q (q (q (w 0xaac3098b3f0f12 0x25de55389768383 0x8f416284bd1316 0x5942bf856d0382) (w 0x5bc30c862108da 0x1ccc5f78b3f032e 0xaac309807b0c3a 0xb7427f41c18f12)) (q (w 0x57c30981c10c2a 0x2cfc0cb816f0c32 0x11220e0c2ab00f6 0x15ec421861f0a4e) (w 0x18842368b3f0afe 0xb144bb85370556 0x5940af8033049e 0x1864310807b0c3a))) (q (q (w 0x1e2459f819702de 0x15ec2b6853d0556 0x1864310846d0066 0x187459f819702de) (w 0x1ed203dc2ab00f6 0x1ec30a81978a5a 0x1f641558b3f0382 0x7060e588e480f7)) (q (w 0xd2a224c45709e1 0x90c0af81bb15a6 0xd3c2bf857b040e 0x7840ee8b3704b2) (w 0x16b41a88613096e 0x1f6403d878903ca 0x14ac30c862108da 0x166a0ddc2ab167e)))))) (q (q (q (q (q (w 0x12dc1a483151596 0x1bc036859a89ff 0x184c1a784ff0e67 0x1e240f285ad06a2) (w 0xaac59f87d900f6 0xfec505862289ff 0x6ec049809707da 0x186430f862109fe)) (q (w 0x2cfc019852b0a4e 0x184c25b85870556 0x1e240f285ad06a2 0xce3ec807b0556) (w 0x2b320ddcaa90c31 0x8240ae44ff8a56 0x12d40b78461048a 0x7840ee8b3704b2))) (q (q (w 0x2cfc155807b0fb2 0x11ac15581bb0f12 0x118429581ba88c3 0x15b42618b3f0556) (w 0x1ec01981cb0afe 0x1b3c23686e28067 0x118614d855e8377 0x2cc4005800d0b41)) (q (w 0x18224bbc1e103ba 0x1b1c003800b001a 0x774554c2591317 0x13ec35e4acb830e) (w 0x22543c44acd8d72 0xaac03d87d90066 0x1ee111892e8067 0xaae11184e31285)))) (q (q (q (w 0x71c01f801700e5 0x1e26019860e89c7 0x79c44acbe509a5 0x2b4e25882410962) (w 0x2fac59c82270f6d 0x1cc1ce8bf5100a 0xd8c20f842111e6 0x12c40f38bf90066)) (q (w 0x12c45b98ad30276 0x22c04b800903ce 0x8e45f5408b967e 0x2fe416582c9167a) (w 0xfa569c4b103ce 0x12c45b9862b0482 0x1e24569808b03ce 0x152045cb3f0066))) (q (q (w 0x1ac04142418652 0xf6427d8bb495a7 0x149c34486850d0e 0x15b459c8bf3051e) (w 0x12c40f38bf90aea 0xcc59f81650116 0x79c3db823904f2 0x8fc5c7408b967e)) (q (w 0x1eda045cb3f0116 0x12c401f8b471666 0x200211cc08b03ce 0x2fac12e81a31412) (w 0x2d1c59f8bf90472 0x22e0f384b10116 0x1404981790485 0x8e60f888ac82f3))))) (q (q (q (q (w 0x28ea456c0bf0ef9 0x1582283c48d0a0e 0x22c3ec4a3b87f6 0x2cc620688d48117) (w 0x2392599c3e10785 0x122425f4b6d86a2 0x1b1427d86c896e7 0x13ec5974b918d8e)) (q (w 0x2c00686090eb2 0x51a5dacb91000e 0x10ec003800b001a 0x2fb621784e097d7) (w 0x2fbe37084fb0db9 0x19ba5f9c84f0dad 0x187a5fac66d09f6 0x10845234bfb9086))) (q (q (w 0x2ca62928b2897fb 0x2ffe2928381130d 0x2ca23a3c4b50e8d 0x149c5fd4c0189f2) (w 0x2dce5b9861a97f7 0x300e28483e30abd 0xf1c1e582f911e9 0x1206217848091eb)) (q (w 0x2d9c59d8a790865 0x6400b824a94f3 0x301e1718346980b 0x2cea5b5c4fb16d5) (w 0x16b20d4ca790352 0x20d45a74a7983ae 0x1df6060877c906b 0x188259dc1f1104d)))) (q (q (q (w 0x1872604c6230b12 0x128430d4c0b9416 0xb743094c0d8c32 0x109c0c4839a981f) (w 0x153a608c1390596 0x304e244858b09f6 0x99460ac1390595 0x306601985d4982f)) (q (w 0x306e2ed84170b99 0xfcc5198a7b0bc9 0x2e042f185e70bc2 0xfe41fd82d90bd2) (w 0xd1260ec5dd07ee 0x175260fc3c307c2 0x2ea42f384fb1056 0x17a41a283e10786))) (q (q (w 0x1794217839f07f6 0x30742ef88d50eda 0xb6460d82df0bc2 0x20ae1fc85dd07ee) (w 0x12bc2f18a330bcd 0x1db42f285e11056 0x17a460d88d505be 0xfdc1fc83fb05b2)) (q (w 0x17743af83f30bba 0x176420c85cc9057 0x173a415c82b183b 0x1c2ee800b001a) (w 0x3ac13b4c218bba 0x18e2611c03307de 0x1b04006800b000e 0x340038142984b))))))) (q (q (q (q (q (q (w 0x2c003862e984f 0x9d2614c6a1001a 0x81c1224c2b8066 0x12a425286ca840f) (w 0x2f2e0198bca985b 0x276a617c42f153d 0x12942414c318e1e 0x9d2241c549032a)) (q (w 0x151c40f4c338a92 0x30d65fc8b1e903f 0x1743544c378962 0x151c2a286809873) (w 0x30ee28f86ce8a8b 0x30f605a80af0bb5 0x112e0b1851f0895 0x30fe102851b0465))) (q (q (w 0x310632e81950cd1 0x424082803900a5 0x640cd81c48073 0x5dc0bd8c438006) (w 0x2c433c41778302 0x198a0bdc5d50c1e 0x311661e85d30162 0x3a623c0330369)) (q (w 0x1c2d04c498016 0x312e35f800b001a 0x2cba626c28f058d 0x1646234b2f801a) (w 0x2e8a623c4a5032a 0x23d41f64c4f86ce 0x1db2628c3811212 0x1db2629c2fb060a)))) (q (q (q (w 0x244a62ac2f705fe 0x113404a8145062a 0x21745ff876d09e6 0x314c16c8a5d0732) (w 0x24242928c5111ba 0xcca226c38107da 0xcc4bd43338832 0x314e05a823492f7)) (q (w 0x9ca4d1c5271345 0x47c38a4c578066 0xb6c0114c5984ae 0x94408f82b68047) (w 0x12ac03187fe98b7 0x317602c87028fff 0x1ae262fc2a50f11 0x315a630c51b0a42))) (q (q (w 0x1bac34a4c6381da 0x129435246eb9196 0x164436f4c658956 0x122454f4c678b26) (w 0x31ae206895498d3 0x31b61eb86b10bf2 0xf7a637c1e50591 0x7ac1644c71872a)) (q (w 0x24160ab890498e7 0x31d60198c450219 0x31de35a84990d6d 0x15dc2b38533097d) (w 0x31ee02c810e98f3 0x2b72222c445097d 0x5c44d44c7d89b2 0x12fc298854e98ff))))) (q (q (q (q (w 0x2e760358b9c9903 0x25ea641cacd0a9d 0x1ac3bb4c858932 0x32260378856990f) (w 0x322e037816d038d 0xd22646c3150f95 0x2722647c067062a 0xcc42c4c918396)) (q (w 0x1aec3c8894690b3 0xcc15b4c938066 0x325e140858d192b 0x198c0198c5b0bb5) (w 0x326607685f898b7 0x160a64dc37309a5 0x327e2a18c9d8066 0x10aa650c06f0e91))) (q (q (w 0xc546504ca386ca 0xb6417c8a470e22 0x328635884b71386 0x2dc2480c9011945) (w 0x329621584270812 0x17e4653c9e512aa 0x46c2ed8ca98b76 0x325c08a811f0242)) (q (w 0x1a343c886150d62 0x46c6544cab8cf2 0x176c35881150242 0x94c64b4ca9823e) (w 0x32be25086b4995b 0x125c26c8587106e 0x32ce14886329963 0xb2c14882650c65)))) (q (q (q (w 0x4d439c4cb58592 0x3ac07685f907fa 0x147c64f4cb78d62 0x32e63318bad0d66) (w 0x162c4238b8f0d6d 0x211e26c8cb90b12 0x32d60968a891969 0x32e633c8cb1108d)) (q (w 0x2a2c48782210071 0x4d4544828d1977 0xd5c4e14cbd87fa 0x4e44aa88bc997f) (w 0x7240af884c9983 0x15c085484d896e 0x9d40c9884d1987 0x21362a186630066))) (q (q (w 0x70a42ac03310a9 0x330c42a4cc582be 0x176c622884c9987 0x12dc3da8cbf1982) (w 0x32e43bb8bad196e 0x19e465586150d62 0x211e4238678909b 0x7840ee8cbd04cd)) (q (w 0x2a1c16482c71982 0xff409a84b7197e 0x17e44238777175a 0x32c44268279050e) (w 0x211e65586790d62 0x32d4165889d1059 0x2f0c2fc484d8592 0x22762a18033196a)))))) (q (q (q (q (q (w 0x150c0198cb704e5 0x7743194273840a 0x32c665a8a8903c2 0x1852524c2d71491) (w 0x19e435c866304e6 0x77465e863284e7 0xa1c2fc81e103ca 0x32e409a82c89973)) (q (w 0x9cc13c82870bf2 0xa3465942738cf2 0xb241658b7d1967 0x6846624cb9826a) (w 0xb2c127882d0462 0x211c1394cbd8592 0x29ec34f42739956 0x1adc24d849d0d66))) (q (q (w 0x128c35a484783ce 0x16ec035869f198b 0x32d442685f90232 0x17e2663c115092e) (w 0x331c2ed81171972 0x17e2423c497108e 0x47408c85db1512 0x7940ee85bb0c66)) (q (w 0xcc65e4cb983c2 0x224265ec6790a96 0x32f46588cc7988a 0x15dc42386b9040a) (w 0x152c3318033092e 0x32e4165824f0cf2 0x32ac13981150c2a 0xcc5ce884c908f)))) (q (q (q (w 0x152c39186790a86 0x2f3a426c6bb0b12 0x213421bc585086e 0x45442388390a96) (w 0x32d42fc81190b76 0x18541398cab1972 0x70c0c98c2a908f 0x150c2a58cb7086e)) (q (w 0x45c2fc8cb30302 0xb2c33c88470bb6 0x32e416482791072 0x9cc08a8cab0c2a) (w 0x185444e8678886f 0x81466382c904f2 0x93c21b86b918c2 0x9cc08a8cb90596))) (q (q (w 0x19e433180330c2a 0x2eb435942739956 0xd5c4aa44378936 0x77410b8632908f) (w 0x213616482c703c2 0xa3410780991775 0x9cc3588135109a 0x2f142fc484d9956)) (q (w 0x19e42a18033109a 0x9ce30a827303fe 0x18ca426c1e318ed 0x1a3244ec2970532) (w 0x72c5704b9d90b2 0x128c218869e95c3 0x125c35a8be502ee 0x15845168a2482ef))))) (q (q (q (q (w 0x31dc5e2c48d0863 0x1aca5e7c4970d62 0x1ad45f284a102ce 0x1ac42188cb3892e) (w 0x10dc35b4431892e 0x2f3c3198431086f 0x22d601988b48863 0x8a24fac9f50d69)) (q (w 0x18cc28180a51432 0x72c2b4803303be 0x213663b884d113a 0x1fe42ad850110e9) (w 0x13445168473144a 0x125c3588cb309a6 0xc0c26a4437886e 0x125c40581770612))) (q (q (w 0x8a451284130926 0x140c052855f0aba 0x10dc44e8bcf0c66 0x1af433c86b1109a) (w 0x1f045ce40a584e6 0x9e444e81e30d6e 0x140c207855e82ef 0x1af40ef81e30c66)) (q (w 0x164c570422984e6 0x5dc11486b70d1a 0x9cc35e86790066 0x156c28088f282ef) (w 0x8a625886b109a6 0x122c209c955084d 0x9cc35e86b10452 0x28942ac8a2c8453)))) (q (q (q (w 0x1af435884b10452 0x216433c422984e6 0x1ad221bc68d0b26 0x9e421b47f98a92) (w 0x4bc0bb82290d6e 0x3a405080cc8453 0x202c0168c4301ce 0xb643198be516fa)) (q (w 0x158428085030916 0x1af42588bc50abe 0x1af420286b104e6 0x1ddc4fa402d84e6) (w 0x1c8c01986b10eca 0x164c13986bd0cf2 0x8a4016868d0d6e 0x1a3409780a502ee))) (q (q (w 0x296281892e805b 0x19e2073c0191521 0x9fc074c68d1926 0x1a3433c802d0bf2) (w 0x1aec2c882ba805b 0x72c33182510066 0x176c1288c9482ef 0x9e43df82298cc6)) (q (w 0x9bc2c144378cf2 0x2136019810d0066 0x27f42a98ca10845 0x8a44268777175a) (w 0x1aec39185910862 0x10dc2af85010a06 0x5dc35e86b1081e 0xb42ed8615188a)))))))))) (q (q (q (q (w 0x5de33c82730d1a 0x17e40768ab71359 0xcc01685db02ee 0x185434686630cf2) (w 0x5de65786b2805b 0xaea114c32312a9 0x154c21144318b26 0x151c6308c9c886f)) (q (w 0x1ddc66287bf0d72 0x1ac409787650d3e 0x213634686bd0cc6 0x19e242cc5471939) (w 0x21360168273109a 0x21342fc827f1785 0x151c30a868d0066 0x198c01686b9040a))) (q (q (w 0x4ac112484d8cf2 0x87408281070ac6 0x2404c808f02ae 0x89210ac2150422) (w 0x41c0958225835e 0x2404c808f020a 0x13a42728509157a 0x17e410a855f0ac2)) (q (w 0x2134074827904fe 0x1a3413986bd0cf2 0x81401686b881d3 0x856331867903fe) (w 0xcc62d85670465 0x198c30a8c4504a2 0x3184448484d8bb6 0x4cc11248918d72)))) (q (q (w 0x2640478105020e 0x13942848abd0012 0xb42af856109d2 0x9fc2fc82790d7a) (w 0x854074868d109a 0x944448867904e6 0xcc07485db188a 0x185434686630cf2)) (w 0x5b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048975366),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,109962371203209),(17,6124994650490130194503),(21,954875282531164297),(22,66498816150059348054949920),(25,516155),(28,544755279439118145865691332752),(29,111611974123661),(31,1071953480082833547),(50,869298643206905886),(61,139100838895797),(69,16174817343),(82,139104529907893),(100,117659959230615),(101,1040450275608510671),(115,1049465169229701263),(159,194621209362531),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,14905419600110310195234),(165,92918531571846),(166,95117554827398),(167,99515601338502),(174,1982691),(186,69823804979453883109982342),(187,126458199400534),(188,569508035411287266775788642451),(189,117657945194519),(190,12885680192),(193,116560246309013),(203,118211393020079),(204,11678351531),(205,11544125578),(212,9335142504360870052017),(219,33249260347934903160397838),(221,1089997561312190569),(224,797205861105492048),(230,122105197422654854925770786),(231,38689869474257676955795515),(232,544997684566941737),(259,9076626847213997572243),(263,100067639189650),(264,133053122248883),(265,133052988022930),(269,1884387),(276,1067478470576709785),(284,1085473625686335657),(288,1067447680156934282),(313,963870387560489046),(321,563016481123033141),(335,1085492868012048537),(336,4722659247085215547417),(339,4353697344013394558998),(340,4612167936026263920666),(341,9113795075281329422521),(358,15637995687),(359,14942313105852063088706),(374,69823103782471361639809159),(382,109412682498185),(392,8412670174545636294795),(395,115462546604170),(397,9113718514638158160014),(400,8781677113613797769358),(402,923341288442667156),(409,4058639521273291726862),(429,1026937277300465809),(431,1135039611141693582),(432,33249260347934903160397866),(461,66801121396443998319747208),(466,35063091947850996377903154),(476,563009333425307708),(477,38690238422653799192395856),(480,567029130878025358091177140250),(489,68916704763853643288092819),(492,72846488521905530851418279),(513,125359158263965),(521,1026941675011047577),(522,4353895520541424107599),(530,95663820357678),(536,4169256928722756698144),(537,134706416484532),(538,16577749175),(539,1026941675816779983),(546,316948619769650501590033653808),(547,4243246590093725286470),(548,74357941011913781099774119),(549,4058752127206894788655),(550,1094502817858248858),(553,128106460790951),(560,76473561092630748780134556),(563,9076838535089926774950),(567,33248374904215516744073233),(571,131957033582760),(572,128108541313192),(573,131957033337000),(576,36876480744838482845556778),(577,486447588594638895),(585,131957301805228),(586,138554371711148),(613,15906513073),(622,4280162597888548659250),(623,6530642832140206915598),(625,71938687118358557056229520),(639,1040432681274695830),(643,9335142504910625865901),(644,16443400371),(645,138554908508340),(667,544999334170386520),(674,1007731),(681,125358554357967),(714,14315123789751604543522),(715,282281160255261575416230772770),(716,3187043),(717,80273610948638),(718,16309403831),(719,9298267032263778271442),(720,1035908187906162790),(721,1089951383434608754),(722,16309403863),(723,1080944184179867760),(727,16443482301),(728,1139544858761240749),(743,684627416971264024),(758,702641815480746012),(759,1135039612752363721),(772,80273610948728),(773,990910129817370828),(786,918844286824349742),(787,819735405792378934),(789,80273610948666),(790,3948031106177258872846),(791,927821796849270862),(793,963869287847886934),(794,125903880405126),(796,80273610948714),(797,132505044336775),(798,544971292731129894),(799,391843406298734618),(800,69823878667341090608521391),(801,1135006073687965820),(805,139104395919567),(807,11677712430),(808,4353949547791886106646),(809,990911229328998604),(884,1139543761397358797),(885,8855301942176215605295),(886,125359158403281),(887,1071970524325290126),(888,544997684231815238),(889,58034859457024725688836176),(890,131956831797359),(891,33247747651866065744683025),(892,38688024583651682209234961),(893,932357836364963985),(894,72542670448848202592682128),(895,4722911482203815600216),(896,4464539943539661078553),(897,3468280637427441385486),(898,38690127764709004070862910),(899,72241730306570348957933743),(900,1107986123713880115),(901,609139043659274608960014450886),(902,74357719529374510963351687),(903,1026940026280878283),(904,71939498959765728715653262),(905,36573806500493921026777110),(906,508942495779250208),(907,8855139778499468304443),(908,4989925902355422946072028712435800),(909,126458199482487),(910,131956831281259),(911,15436791927),(912,1085473625417711761),(913,14362787959),(914,15436529783),(915,33249407921889691860066318),(916,138554908508345),(917,101717040849042),(918,38690090871220856651710520),(919,4612231016111619637304),(920,28412044404924499361996814),(921,932341339932188702),(922,132505044336838),(923,74357461329000674490499214),(924,125359090827418),(925,74357719601440902302064815),(926,15973671095),(927,4722659249833994616863),(928,114362699481241),(929,851266649557827642),(930,132505648357536),(931,15503909039),(932,963850593868234838),(933,55314591967526261657600136),(934,4722659249834732945440),(935,851266649557827614),(936,1085473625417785504),(937,132505648308384),(938,132505177284623),(939,7084252354570109820987),(940,1134987379708313724),(941,864771402066083904),(942,9298028309044847181980),(943,125359158337743),(944,1139536064547512480),(945,1040449725382910154),(946,1139536063943147673),(947,139103523545288),(948,1139531664957218976),(949,139102114128026),(950,133605160050886),(951,1076465869292830766),(952,74357424232830200660017286),(953,9039481123398356762680),(954,138552827412575),(955,14362984543),(956,4990074464832576766290177739653176),(957,7822338331537795268742),(958,968375087236792467),(959,16980418780),(960,1139530016965148832),(961,138552827412599),(962,76473487305665451004592308),(963,113261912449102),(964,516126),(965,117659958960158),(966,869298093920985248),(967,1139516820342284448),(968,963875885588070457),(969,9076838516396282732694),(970,1044962122311327951),(971,64685206127272410331078795),(972,9298028306845622304814),(973,4722929496602459209788),(974,16980418748),(975,14362271802),(976,14362271774),(977,119309226680439),(978,7986405406),(979,131955220668446),(980,135256239546546),(981,1108004270018576531),(982,6752183951195412414550),(983,133053792837696),(984,105565331054656),(985,1089988770453708864),(986,16510476463),(987,1085473625686343855),(988,2015343),(989,12885958781),(990,12885958686),(991,117656401920065),(992,12885958769),(993,64080448001983927787847744),(994,1085473625686253728),(995,1139543209829310624),(996,113261375381550),(997,116009685147786),(998,117659421892654),(999,71938761044959085263454342),(1000,15369683039),(1001,589328375293915394503161200800),(1002,869295345208991904),(1003,544965794837291033),(1004,1425471),(1005,516143),(1006,120960373612683),(1007,16107036702),(1008,1080959577744744497),(1009,1040432130981970062),(1010,391845605254864921),(1011,126457662529566),(1012,13825335326),(1013,1134992872366907451),(1014,1035913683047817277),(1015,76472675351635299217981535),(1016,9076770979996004171911),(1017,1085481321395232934),(1018,13825409119),(1019,14362280031),(1020,117655999266875),(1021,133047819984926),(1022,135256239546578),(1023,355810761995763743),(1024,72846562344936464721510568),(1025,16107036775),(1026,8781519474430888452238),(1027,133055269232743),(1028,126454307012635),(1029,1085498366644265136),(1030,16107552879),(1031,8818327372738400362545),(1032,38690238458686994794610744),(1033,1040445877024571527),(1034,8929215041255417430220),(1035,396364600662482975),(1036,101717040799896),(1037,3505174138770073845777),(1038,38690090871222504845148185),(1039,4243030393119402549274),(1040,38690090848701209583083600),(1041,37783396483988588099002448),(1042,72846562344936464721772744),(1043,1085498367919382704),(1044,38690238463189494776291420),(1045,121506236194840),(1046,1135011022362738844),(1047,6530642832140206948366),(1048,477901680581132207316355334158),(1049,38689795687284129957011473),(1050,623994626362181098610017796264),(1051,135797337276502),(1052,106115020226720),(1053,38690238463185095320100893),(1054,33249407921889691792883726),(1055,3948031106177191690254),(1056,8596759265629327753272),(1057,138546317778974),(1058,1112455085839638614),(1059,1026940026079535257),(1060,135797337145398),(1061,71939572733228475556675718),(1063,563012083009683516),(1064,8781587041617827709063),(1065,36574359866791184122036249),(1066,589312657892904058555336187930),(1067,1071952929722843274),(1068,4722897970854976274491),(1069,1112485326369177738),(1070,1108019114164330709),(1071,6161743979463638966294),(1072,6530723898583773806624),(1073,83567246254135),(1074,76169447907695389188653212),(1075,623994624701735413707848360092),(1076,9298244486775031799964),(1077,95665565556779),(1078,3210012709596625575950),(1079,35667111987164711735386134),(1080,38690090871222504912248857),(1081,47152829894470438874742814),(1082,1085492868750647503),(1083,626470506440720332865060577480),(1084,34760565345026766501437466),(1085,33249260347934903093248014),(1086,309521584070567438007828676663),(1087,9076888055991378296978),(1088,38688024583653332080656413),(1089,864757652734271518),(1090,34156212967058508525740046),(1091,1139536064144818376),(1092,3800457151388492054542),(1093,134706416525492),(1094,4353683833214512390169),(1095,4464643520833666670617),(1097,299617157061771050655619948566),(1098,8892402614600339939494),(1099,32342566131844918475612174),(1100,139104060407989),(1101,1112519411833872526),(1103,9335165011363018154126),(1104,932341341543014542),(1105,1103507267595632840),(1106,8781438400290404548747),(1107,38690127764705705535979582),(1108,9335142502164531478740),(1109,1103514963975757970),(1110,968375087236792473),(1111,58336906516558436010918024),(1112,1085481323139809415),(1113,481939042574352426),(1114,6973445756352601653280),(1115,6973698022810101866631),(1116,914289554805743658),(1117,9298248997517256466510),(1118,125358822776992),(1119,132505916866767),(1120,8596759265629327523896),(1121,65591900464948588764602508),(1122,569517102945257209550647640198),(1123,623994626362149572315262312648),(1124,4464580492431599271961),(1125,1080943079768596527),(1126,4464621029226829250616),(1127,864726316652879897),(1128,1108019114164265138),(1129,119309226336310),(1130,125358889951436),(1131,1026940026482188491),(1132,74357350589986688298746006),(1133,74357350589985038829535379),(1134,133605092835482),(1135,38690090848701209583083568),(1136,9076770979996406907030),(1137,1108003719726309526),(1138,563012083009585200),(1139,1040449725315760270),(1140,74356907868128919403749579),(1141,864795044385005724),(1142,38690090871222506590363704),(1143,125359158403272),(1144,74357350612507435416019147),(1145,132506453704913),(1146,74357350617011035043365014),(1147,936862535503896711),(1148,1085485721589465289),(1149,14497194144),(1150,9076766473647597731975),(1151,15302631624),(1152,8412647630705888796817),(1153,1139544862251253964),(1154,105565532823704),(1155,120958292803731),(1156,14094540954),(1157,1094493471136932041),(1158,105561505374237),(1159,117661502800024),(1160,626470203840285505689719734444),(1161,74357535124984718876623054),(1162,1026941675548270752),(1163,869298094457823392),(1164,106115221528736),(1165,14765596832),(1166,16980189344),(1167,139104060383445),(1168,427877702486589472),(1169,1107986124989735047),(1170,977398780709625990),(1171,133605160050838),(1172,4353823445353052389407),(1173,1108019114164265114),(1174,4722659249284238778385),(1175,16980541628),(1176,6715398548333900587023),(1177,98416760938634),(1178,3210012709596625584153),(1179,9076626847213997441171),(1180,120960037953681),(1181,38690127778220902934364222),(1182,9076870067984033980582),(1183,3209999198797743497241),(1184,113263389532315),(1185,120960373604556),(1186,1040449725517127830),(1187,4464404833902378024992),(1188,1080982672120594589),(1189,36876591438814822623879230),(1190,9039481123398356893784),(1191,1085497268072095913),(1192,563012083009732682),(1193,869298094524833945),(1194,125358889861273),(1195,40047821101525890471377577928273690649),(1196,76171219038349435975999696),(1197,2914864804417272758289),(1198,3468253615829677219862),(1199,5756068777307792465944),(1200,515043509127709532471063355532),(1201,14765605011),(1202,1071971074416271499),(1203,38690127778218153685532734),(1204,28412671625748202878320657),(1205,28412671639259001760432145),(1206,623994626362149572315262320840),(1207,16510755047),(1208,74357830308926942323597481),(1209,6420043465481356427358),(1210,1035925232752582790),(1211,69521647212432485109850214),(1212,8117513196186397573151),(1213,4612217505313207337019),(1214,12215238719),(1215,113261912383542),(1216,9335151511562272547020),(1217,1139536063943418009),(1218,6420192101313167835270),(1219,1108004270019068039),(1220,1071971074416656519),(1221,98967590600824),(1222,101716839293074),(1223,1085473625686220960),(1224,106115490054297),(1225,74357424381469331744735432),(1226,71939572733229025648525512),(1227,74357424237336549335089320),(1228,8892402596457726746766),(1229,15906521293),(1230,15906570445),(1231,113812809629815),(1232,6825871834553210699864),(1233,8965986915168185295014),(1234,74357719601440902302064809),(1235,609138438975003871660595593416),(1236,74357719596934552620417159),(1237,1040450275608289415),(1238,28412044404923949471973401),(1239,36874525164759745867014173),(1240,508950193568473105),(1241,33248928387619565296934929),(1242,106115221553213),(1243,14295892128),(1244,1026919683100868776),(1245,16309403879),(1246,1040455773166624934),(1247,37783433399998032659595326),(1248,37783433413511580320776254),(1249,8781686124661746294989),(1250,1108003719121936534),(1251,9076834028190153687187),(1252,562985691509030944),(1253,36876591452328371157786706),(1254,9298244511517264969932),(1255,819690870134980633),(1256,16510673103),(1257,28412966760142583349092377),(1258,1139544862251253969),(1259,65588948625576935450746905),(1260,1085492869287567520),(1261,1089992070465749194),(1262,869289846577012881),(1263,38690090871222505985990681),(1264,1139543762471190740),(1265,120960238985361),(1266,13758603409),(1267,4888650045273050160951217225138208),(1268,38690127778218153081290807),(1269,16309428455),(1270,609138438827357851027225297031),(1271,120960373629133),(1272,3210026236888182112281),(1273,391843406298734606),(1275,85772310077578),(1276,1040449725516931207),(1277,28412671625756449282711578),(1278,133605428011155),(1279,16510755023),(1280,1085498366040080493),(1281,38689795484596856615723040),(1282,544983389170819097),(1283,15973802167),(1284,16175128759),(1285,4612231017211802476632),(1286,69521204589672051770982583),(1287,1108019114163978387),(1288,69519654639778162639831086),(1289,819754099772031030),(1290,38689869474259875979255870),(1291,1135039612752437449),(1293,1108017465165201582),(1294,139104060350652),(1295,3210012709046534217745),(1296,139104597278893),(1297,9335160520411197382866),(1299,1139543762471190745),(1300,1085494518957662409),(1301,1085473625686147217),(1302,1085498367919333552),(1303,1139544311555875029),(1304,914299451417124962),(1305,4612231017211802509404),(1306,9076870067985174831270),(1307,6825871803763126665248),(1308,14564368538),(1309,16980476092),(1310,8412683688093364576391),(1311,16980312272),(1312,1085492869287542944),(1313,76171219038341188296474825),(1314,869296444452053046),(1315,71939572746743123132670154),(1316,133055269953741),(1317,1089992070465708237),(1318,4722884455657577889854),(1319,1026931779137937562),(1320,8781587041621250498699),(1321,4722929499351238279228),(1322,1108019114164297941),(1323,8781582535272575656075),(1324,819750800968704143),(1325,869298094524833937),(1326,1026942225639629000),(1327,1094493471136735379),(1328,9298244511517264969931),(1329,1040449725382910157),(1330,103916064104594),(1331,74660172408256897933033650),(1332,131953610055734),(1333,623994927929458630678025765012),(1334,74357719596934552620556423),(1335,74357719601440901026996359),(1336,1040450275608486035),(1337,609139043659274608960014590150),(1338,1139543762806735053),(1339,69520872399639044158505094),(1340,648580472037040158),(1341,16309346511),(1342,1139544860908757171),(1343,8117544791213314670744),(1344,13959954589),(1345,69521130410832555129159742),(1346,8966090515553747280019),(1347,120960171901073),(1348,106115020071065),(1349,869295895300276381),(1350,7121294492848293650486),(1351,135805324026024),(1353,7637771781922016583734),(1354,8892402629995650326701),(1355,38690238422652148917952541),(1356,113813010899089),(1357,8523422699330979070151),(1358,427877702755090464),(1359,486447590205251631),(1360,1139536064144801946),(1361,5111763979158729296411577003114699),(1362,71939498959764629204025483),(1363,1139516820946280621),(1364,7121276478999808508024),(1365,4827646814858508382819339622694986),(1366,3894539593125353214127489931280409),(1367,9076770979995400331402),(1368,1026940026146586778),(1369,36876296263881447094837295),(1370,1085497268004839597),(1371,3505174140419878133785),(1372,3505174138220519301142),(1373,98416425255046),(1374,9076892583233458716818),(1375,74357424376962983069401222),(1376,74357424376960780288024710),(1377,133605831139506),(1378,133605831139509),(1379,1094498968694866066),(1380,4612194960923368357905),(1381,7121276479000144109688),(1382,9298249001915302977622),(1383,5608238076110458773536),(1384,8781438389294415822982),(1385,62871780364736984255660168),(1386,9076766475296865173639),(1387,427872754617073686),(1388,7489927593560938135594),(1389,427877702755024928),(1390,9076888056542275207334),(1391,4169256924873861890073),(1393,1139532216121606172),(1394,8523422700980582056135),(1395,609139647826820308621220528262),(1396,38689795484595757036986400),(1397,648580472641036335),(1398,4612231017211601076286),(1399,1108011416844623974),(1400,6530642832140206948390),(1401,9297816614570505543741),(1402,9076847549436543697046),(1403,16040878279),(1404,36876185380734129878220847),(1405,609139647826820308621220528271),(1406,9076870067985174356103),(1407,74357461329000674691858582),(1408,4169459592354651783182),(1409,6161707950666083065898),(1410,7489927593561005318186),(1411,1089992620221554834),(1412,9335147001364501561498),(1413,1026939476189118621),(1414,1026939476525047968),(1415,4280162597888548659282),(1416,1049465171377447046),(1417,1071953480082882726),(1418,1035947225669755014),(1419,7600707110803429654554),(1420,79170139185167),(1421,113259361722383),(1422,113261375111214),(1423,71939498793112749145948328),(1424,28412671625756449282711574),(1425,396364601467789343),(1426,113260167282715),(1427,131951865233435),(1428,134156727894231),(1429,927847080649941007),(1430,8929021365024385925136),(1431,8929251051358054056050),(1432,1026942225639727261),(1433,9076793498544434143430),(1434,8781501456184088248458),(1435,98967590600734),(1436,98967590600762),(1437,8892402629995583250601),(1438,12214329375),(1439,1491007),(1440,12416393279),(1441,9335151511561802580140),(1442,589328979830607654717857292422),(1443,1085464278964977830),(1444,864790096045736000),(1445,37783396492999085888364600),(1446,9298267032263778050226),(1447,9298244511517264707756),(1448,1071958427885191337),(1449,130854300344487),(1450,1139543212312354989),(1451,1099011915781652655),(1452,8892402627797969436848),(1453,16510673071),(1454,1040449725315334291),(1455,609139950058419345058776113286),(1456,968374537145409671),(1457,106113676853264),(1458,16175194339),(1459,1139544862250991788),(1460,74660172466803693088850098),(1461,37783396492999086156800060),(1462,4612194984014454849553),(1463,9298253519265872683186),(1464,125358554357905),(1465,38690238422653798990610462),(1466,1139540463399272636),(1467,14832697374),(1468,15436013598),(1469,74357793415438794904371366),(1470,130854300278953),(1471,4464621031976145002543),(1472,1135039612752527561),(1473,7986896926),(1474,1085498917473812648),(1475,8892393607402695819432),(1476,1103502869280702668),(1477,111610900471954),(1478,1085492869287575764),(1479,16510754991),(1480,138554707320949),(1481,62264992867876677941059626),(1482,1139544860908757149),(1483,131957033476264),(1484,131957033476281),(1485,8154037410059590205500),(1487,563016481593065532),(1488,16912441374),(1489,1085495067505451184),(1490,1071984816164249742),(1491,83568857112634),(1492,1112472676616028184),(1493,38689795687284129957158929),(1494,16309346479),(1495,131957033410728),(1496,869295345141883040),(1497,1080981022584717456),(1498,9298248983227028275317),(1499,9076901567341157327014),(1500,8892199938323725557814),(1501,125355064271002),(1502,8412706208841018761376),(1503,1026938926500774048),(1504,4612167936026263937053),(1507,7600878243190485016591),(1508,38690127764705704931737647),(1509,481917598943272974),(1510,125359158403287),(1512,4612235521359776063548),(1513,4058576456583313965070),(1514,74357866954686318811168903),(1515,10470252679),(1516,15435948090),(1517,76166828163743761809489949),(1518,7121289989249203282072),(1519,7489927593561005318242),(1520,1139516820879220912),(1521,5132038958098465443771321981173928),(1522,1071987015254663334),(1523,869298094457921712),(1524,4827778044664619290737872855204008),(1525,124806650757288),(1526,36876591447820373215297586),(1527,9298249016208954138736),(1528,4612231017210392829981),(1529,8928787144308591132732),(1530,1089971173771354166),(1531,73148498399705322359160999),(1532,132507124932784),(1533,1135042908065275934),(1534,71939572746743123065520289),(1535,133605160050823),(1536,133605831139445),(1537,1139526716819398811),(1538,1107986675684991111),(1539,7674777890850203615367),(1540,16912490526),(1541,72540161407894961613635614),(1542,15435948062),(1543,927798153926205470),(1544,972883634733523097),(1545,37783433413509931254767676),(1546,106115221553305),(1547,106114684625049),(1548,10201063448),(1549,117657945497624),(1550,113259898986520),(1551,609138438569107941996858302662),(1552,810742502202212376),(1553,8117477186631100678186),(1554,98967590600810),(1555,8412526040113959207050),(1556,927840490828922958),(1557,549472143847800858),(1558,15435948079),(1559,4243237584543737667631),(1560,73148424792893906021417169),(1561,3947882487940049616922),(1562,72846562092705195218010280),(1563,8892141388229699272872),(1564,8929151935873978343439),(1565,1089997561647743031),(1566,963853886832238615),(1567,4243030392569445408790),(1568,100059182391339),(1569,8781442908838975299719),(1570,963870386016215063),(1571,3947868970543292342289),(1572,564555065922452710034360025104),(1573,1035926881885814886),(1574,1139516820946329760),(1575,1085495067438088337),(1576,9076892584333305659542),(1577,35666521691354353029660703),(1578,133605092892873),(1579,549472143847866394),(1580,4464621008332886630425),(1582,28412155049360144600317969),(1583,532543),(1585,4501275802401721540637),(1586,13825335343),(1587,16107184193),(1588,4612194984015730008111),(1589,1026942225639252121),(1590,995414824928854044),(1591,869298093920878737),(1592,1103501220080320664),(1593,869298093786661009),(1594,529893348547168792494691573786),(1596,4464648056323023773744),(1597,28412044368895702343041041),(1598,9076626847213930463347),(1599,74357719596934552620490887),(1600,21270183535853054407774092759971364912),(1601,41875590740225960753318467533686882364),(1602,4612217505313006010427),(1603,963866537256673375),(1604,8781582520427020894343),(1605,8781582524825738797191),(1606,950373334453117079),(1607,1071971074416189579),(1608,797205857883873312),(1609,529896371968486447993596633120),(1610,4722659249834733010976),(1611,562985691509096480),(1612,7895909072372517560347),(1613,1085498367919128721),(1614,4722915986902753198139),(1615,4722929497701635309627),(1617,118761148645521),(1618,1026939473034977425),(1619,1026908686508040337),(1620,963817603619627039),(1621,963875885588389974),(1622,4612230989720387510304),(1624,7896075754493575372886),(1627,7896075705558730268699),(1628,64684652589828459817345055),(1629,36558110797642049318500154341990793360),(1631,1071983169514365133),(1632,1026934528185737369),(1633,323978059874364442115528546053783501881366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2383728,get4 s2383728 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2383728 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b8a047cc930d19 0xb4346808f04fe 0x32a413986bd0cf2 0x422016c68d0c2a) (w 0xcc40f408f872e 0x10a41ed8b7081d3 0x229c35a4215884e 0x32c409a8cba844b)) (q (w 0xb1c09c8c7489cb 0xa3c2af828f0446 0x140c5248492903f 0x207c3bb892f0ac2) (w 0x79c27285f901da 0xa3c30a8cb903ca 0x13960ee81e10c66 0x139240fc2631321))) (q (q (w 0x9cc35e867907f6 0x88c2af44e5805a 0x22462588b7c909b 0xb1244ec5491939) (w 0xcc4d6484d909a 0x19e44fac0ed1323 0x305c2ed82950bf2 0x1af414782930c66)) (q (w 0x198c01684e504e6 0x1ddc25b8cc29433 0x9e40198a190ae6 0x45c622867901da) (w 0x176c30a82950bf2 0xa3c1498633182e 0xb427282730d7a 0x176c4c886629433)))) (q (q (q (w 0x4d42fc80ed0272 0xb42728a190592 0x99a4c8c6790c2a 0x12dc497822316fa) (w 0xb1409c89910eee 0x9cc35e8a190592 0x18ca016c4e5005a 0x7544e442738526)) (q (w 0x264625286b489cb 0x32ac35e4a198c9a 0x1c8c50c8582944b 0x28662a1802d0066) (w 0x134c405832705b1 0x2a461fb88f2864f 0x8d24d7c033135d 0xcc1184235988a))) (q (q (w 0x9c601982708463 0x7d46274ae1840a 0x2e760ca86b495c7 0x121c24488270d6d) (w 0x32dc2a18c2a9787 0x1af433c8a250c2a 0x1aec2c48a18978b 0x1ad250cc6790d7a)) (q (w 0x1adc2dd81d711ca 0x10a41a7836306ca 0x4d450c877707fa 0x19e45e282870bf2) (w 0x289435e802d0c9a 0x19e4016864d173a 0x28960f686329433 0x1ada5e2c0331791))))) (q (q (q (q (w 0xd3c4724bc993d6 0x2be657c86b4979f 0xb4326849f1791 0x26464c885829793) (w 0x19e2139c28f04e5 0x17c0004c5b8ff2 0x274107400180c2 0x186280855e80bf)) (q (w 0x12a4630c5911939 0x1a74000861498eb 0xad40e688890c62 0x80410186b5032a) (w 0x164401986310d5e 0x60b1823118ea 0x1adc2dd81331481 0x6cc35881d503a6))) (q (q (w 0x1ae42af85010367 0x12a4019820504d6 0x17e4207827902c6 0x10a2000c00104fe) (w 0x431e41cd86e6 0x25bc35b400182c6 0x164401982b503aa 0x43598205106e)) (q (w 0x1aec391868d0f22 0x198c016864d1432 0x19340198af90cf2 0x6ca100c679005a) (w 0x4fc54f41b38066 0x6cc0b085950b32 0x157c24385010d6a 0x9ac35c8bc90ac2)))) (q (q (q (w 0x1acc31886af040a 0x1aec39187910002 0x9e4331802d0c9a 0x17e4207827b04fa) (w 0x1a3433c820104fe 0x2c1461140019432 0x4fe2078561090e 0x4fa0b0cc450c29)) (q (w 0x435a84a5032a 0x80413c827f0bf2 0xb432686790d1a 0x2f2435940019432) (w 0x4fe016864d0952 0x9d20d9c13b150d 0x1ad40ca8615196e 0xe4c19342018066))) (q (q (w 0x154c1e684228407 0x24bc27c85010a76 0x160c358877707f6 0x80413c80330d72) (w 0x8d2118c663040a 0x289211ac6630066 0xb1c40f82c904ca 0x8d430a426b8272)) (q (w 0x8d613c826b0e46 0x18cc23881f109a9 0x140428188f305b2 0x15842af848d0916) (w 0x1acc1fd84ad0d62 0x163c35b823502c6 0x1aec10082790462 0x198c10286b90e46)))))) (q (q (q (q (q (w 0xcc57882ca8403 0x9542ed8139049e 0x4fc100822d173a 0x198c33c82050d72) (w 0x1aec50c802d0c9a 0x2e7413b413f8002 0x80630a8cb70066 0x10a42138229144d)) (q (w 0xd8c26a422987f6 0x4fc100864c845b 0x601686790002 0x2016c767084d) (w 0x1ee2000c6790ff2 0x281c0bb413f8a4e 0x80657486b682ef 0x1aca118c4e50c99))) (q (q (w 0xcc0e74235839e 0x5de0bb8000839f 0x2d1a135c21f0ab9 0x88c135427587b2) (w 0x14ac11a884884d7 0x19e401981770b0e 0x143c35c41778456 0x9de05b8748846b)) (q (w 0x9ee295818f1349 0x9f6238837109a9 0x1c12193c52b12e1 0x87c12243718066) (w 0x1c7c11245958432 0x16342a180330d66 0x281c34686790d7a 0xfcc1dc42258002)))) (q (q (q (w 0x32fc5e18955117e 0x95c2ed87770d62 0xcc4e482b70396 0x19e435e82810b1a) (w 0x1ad411286bb0d1a 0x12242ce8c82844b 0x150c35a82250d6e 0x19e435e82810b1a)) (q (w 0x281c00086bb0d1a 0xff44f142258002 0x18c64aa84228b33 0x229a31eca070d65) (w 0x234ec6b30e3e 0x1a3435d859102ee 0x1abe23a82d882ef 0x2b723c8c20d141d))) (q (q (w 0x22fc5c447f982ca 0x289c2ad8a7513c2 0x20de000859d07f6 0x227c64383391765) (w 0xfb41f480f70536 0x108c2138227071e 0x289c2b0855b13c2 0x167441b858707f6)) (q (w 0x25c60bb82250002 0x158413c88370401 0x19e44b8864d07f6 0x5dc2b582250d1a) (w 0x22fc5ef8a468403 0x1ad4217877706c6 0x80424385730afa 0x1acc2ce86b907f6))))) (q (q (q (q (w 0x8940bb85870a56 0xce421148378002 0x24bc3a4888b12c6 0x226c0d6806d00de) (w 0xfec524849302ae 0x16742c388370eee 0x89410081770002 0x45bf863c82ef)) (q (w 0x1adc10084870d76 0x5dc326868d106e 0x12d4574864c82ef 0x80633c82810b1a) (w 0x125c01984ad1505 0x89633c858d0a86 0x89435b82011505 0x150c0bb84970066))) (q (q (w 0x80634686790b1a 0x8c2112c4af0eed 0x1a340bb8777096e 0x80411286b70cf2) (w 0x1dda100c6bd02ee 0x7543268231896e 0x1ad42a4869c8b1b 0x164401984b50c7b)) (q (w 0x12b431e469d8d76 0x164433c80330c7b 0x152463048378d76 0x31e415d489b8cf2) (w 0x9e42b084871136 0x20dc35b86b515d2 0x19e4019869d0c9a 0x8041fd8177092e)))) (q (q (q (w 0x20de34686bb0b22 0x1ada10ac1370429 0x1a7432681d50c7a 0xcc35d8591106e) (w 0x18f60bb868d0cf2 0x158234ec05d17a5 0x1acc5bf8487116a 0x8c4326856b0966)) (q (w 0x18f411286b707f6 0x19e434681770402 0x80635d863d0eee 0x804112858d0d6d) (w 0x5de34681770c7a 0x5dc3468ca90c29 0x18cc1398c7282ef 0x40bb825904ba))) (q (q (w 0xb2c0f782728403 0x8060bb8201058e 0x89630184fb0c0d 0x8c638e88030d95) (w 0x9ce36b84a30d51 0x1b8a2c6c2530be1 0x27ca31ec5130a32 0x1644f9464d80b6)) (q (w 0x20de2398c4e9007 0x1b6244dc4a51429 0x74c39f48b5949a 0x25c64f986688e7f) (w 0x24a2450c06d1141 0x26960ff89298a42 0x1a9a4f1c05713e5 0x1afa507c4a30932))))))) (q (q (q (q (q (q (w 0x10f435089a7094e 0x19c24d3c43b05aa 0x14743334a198a82 0x61c0e34a258a42) (w 0x2a7e5e3860c9507 0x273e43189cf0ba5 0x218e43188cf0bad 0xe7c62280b30b99)) (q (w 0x175c15185d0919f 0x2bc60058c2695d3 0x1b1257ccc2d0b05 0x1b145974b058ffa) (w 0x1a760e9869c965f 0x2e76255849f0d4d 0x9125e1c63f0cd5 0x1742db4bc78282))) (q (q (w 0x22d43684bc98d16 0x3b431f48b58dc6 0x2f7e0b58adc97a7 0x2ec034817305d9) (w 0x3462442ed804a 0x8744dc4c23800e 0x1b842a18682984f 0x2f1e0a28bc69893)) (q (w 0x1aa2435c86b0db1 0x8244564c618a1e 0x7cc41b4c7584b6 0x18f411a86ba906f) (w 0x31de05b859a846b 0x262a2c6c58d0c09 0x198a63cca1304a6 0x320e51286b30a3e)))) (q (q (q (w 0x2c003800d0bd9 0x1acc28c86ce9927 0xa8c15c4807900e 0x1c00685a69943) (w 0x6b45a74ca98016 0x1ec42c14cab89a2 0x159c2b284e0995f 0x32c60d684d089c3)) (q (w 0x199a0cfc19f15e1 0x19b2578c51b0a2e 0x309261dcaf11876 0x32d659c8cb38a92) (w 0x151434285490dad 0x141a65cc583196f 0x152435245078526 0x6544d74cbb8cee))) (q (q (w 0x330e0758112997b 0x331634385490db1 0x331e30d85490c1d 0x3326149828f1315) (w 0x2ce253cca790c39 0x1882665cc25178a 0x1a1c37386051782 0x333e2a18680999b)) (q (w 0x188c668c0ed12b5 0x15043444cd38b92 0x15243344cd58a92 0x65436a4cd78cba) (w 0x23942e14cd98d06 0x160a66dc5c10b92 0x55c0fd4cdd846a 0x18c30741fb82a6))))) (q (q (q (q (w 0x239430e4cdf8cee 0x2bac3414ce18c46 0x1a9c0eb85b895d7 0x33962a3861e99c7) (w 0x339e59c85430c85 0x33a62a385430dc9 0x33a4344853f0d09 0x33ae28986aa99d3)) (q (w 0x138264ccc990cf1 0x145436f44e1885e 0x7bc5544ced8cd6 0x2aa616482c703d6) (w 0x33be28980b10bcd 0x1e7a654c6c31951 0x32644fd47e58fca 0x18c43649fb8d3e))) (q (q (w 0x33ce65a858299e3 0x1852611c5bd1845 0x18ca67ac5bb18f6 0x9743a84cf78a26) (w 0x33ae675869e8ea3 0x33e630285130bf1 0x1b7a67dcaed165d 0x2b7267ec6b70a26)) (q (w 0x2f146124cff8b2a 0x333e66a8cce9a03 0x1704681c05910d9 0x4c43904d058fb6) (w 0x34263ed85829a0f 0x127c30c8a090c39 0x28243694d0b8952 0xa5452d4d0d8952)))) (q (q (q (w 0x1b542a4868294b7 0x141e0ab85069a1f 0x2742688cce90b05 0x333c36d4d138a56) (w 0x34562c18cd599aa 0x345e33f85490d95 0x116e125845b0795 0x44408680631649)) (q (w 0x1ca41ca876c9a33 0xe045a684f308aa 0xb5c1cc89429a37 0x51c5394d1d8e52) (w 0xba406580c1154a 0xf2a68fc9f9128a 0x29cc1e4445988b2 0x277609889dc9a43))) (q (q (w 0x348e33f85110d0d 0x349606080c3028d 0x33ee3218cfb1315 0x349e28785110d9d) (w 0x1b6268cc7db1a31 0x145c3714ccd999a 0xbf617e80829a53 0xfaa642c5171909)) (q (w 0x143c2e34d2b81e2 0x1b72697c5c51a5b 0x3482698c6e115da 0x1b6a690c2e915de) (w 0x1d8a699c689032a 0x29cc5d780cb191a 0x110c1748aef0f2a 0x321436f4a7396f6)))))) (q (q (q (q (q (w 0x1b9c37186d10db2 0x110c6904c858d0e 0x21fc0108ae6991b 0x2f7a010c3c9138e) (w 0x1aea5efc1530a56 0x34a43684d218a5a 0x34c436f4d279a4e 0x1b7428786de9a53)) (q (w 0x318663086aa9a63 0xf2269ac5170d99 0x2b468c4d3785d2 0x16c62d88b669a33) (w 0x34e617484b30e21 0x158421984911711 0x349c65c4d3b8abe 0x41609881049a7b))) (q (q (w 0x5440f88473169d 0x14ac1c08d1e9a7f 0x82459b4d1f8966 0x24ec30f4d41932e) (w 0x351666385829a87 0x33d63ed8c9919e9 0x24da6a3c93b0dc9 0x24ec4c54937816e)) (q (w 0xe440c14d49965e 0x2fc45683c701c6 0x60e10c899681c7 0x8664cb8bf715b9) (w 0x26e257cccd515f1 0x22b463a824b02d6 0x1782456c52b017e 0x34225fbc5d50a92)))) (q (q (q (w 0x14fc3214c7599d2 0x324e2fd8c929a97 0x219a6a6c5110d7d 0xc545e3486782a2) (w 0x1b3428e86b69a9f 0x17f428e85f89aa3 0x93422b8b4c9aa7 0x32c41644b4d8a4e)) (q (w 0xc0c01a4cb183da 0x18aa042c07f010a 0xcc5764d55993a 0x1f1614887c49aaf) (w 0x35662e3805d0d55 0x90261ccc390b89 0x152c66741af835e 0x1bae0d886ea8483))) (q (q (w 0xc9a226c43d0899 0x8ac4674327895a 0x269e24b89a6919f 0x2e0239bc5290e6d) (w 0x1afc4bb4b8185aa 0x1cee25a873a92ef 0x9f2619c0331865 0x6445b427d895a)) (q (w 0x26b615789ac916f 0x2072629c52118a5 0x994608481d8a26 0x31462928c509823) (w 0x237a59dc4af1675 0xa8c37c48df8b1e 0x20ee2a1883a8df3 0x2602400cbf91001))))) (q (q (q (q (w 0x2640bc4981880e 0x214e28a885282f3 0x24025e2c5491789 0x4ac65349018256) (w 0x1a76255869c8257 0x317239fc1210e7d 0x14a457f4c5d8242 0x329e25581b495ff)) (q (w 0x2c8215ac2a30569 0x129441e4b218832 0x333e288853c907b 0x38a413c4af104d) (w 0x14fc4df40e38a5a 0x1cee295873a937f 0x314a14fc2d5053d 0xcc61f4c53855e))) (q (q (w 0x356e2958b5a987f 0x260246fc49b11bd 0xac467849818a02 0x80e5fc820299e3) (w 0x116a6aec2b11641 0x14a4646445b8b0a 0x304e2a08c12991b 0x2f9a539c52914e5)) (q (w 0x16ea0fdc28f03f6 0x33ac6ac805d0a26 0x16ec28985c69abf 0x33de67b898a9ac3) (w 0x1adc6b1c1d71795 0x358c36c4d658d6a 0x35846b285130dbe 0x1f526afc79f1abe)))) (q (q (q (w 0x96462647d583de 0x359e24388de989b 0x203463ac23518e9 0x340c2f24d698362) (w 0x18626b5c61f0b8a 0x177a6b6c6131a26 0x1ee429585bf1a06 0x1f6c25584a91ada)) (q (w 0x172468185e89adb 0x35b4684853f0c46 0x1f6c6b582350fb6 0x1ae429f89909ad7) (w 0x8d43ed8d6b0d7a 0x45409d81391323 0x303e60786189ad7 0x35b62f485410bc1))) (q (q (w 0x35be2e485410b81 0x4fc6b8ccd51a11 0x75c5b64d6b9ad6 0x1f6c67781109ae7) (w 0x1e846b08cf500b2 0x4d409d81391ad6 0x1f6c6a24cef822a 0x1f6c65c4d0b9a16)) (q (w 0x178468286b49973 0x32e409d8139094a 0x2e2a65ccd0b022a 0x13dc1f683e9041a) (w 0x24c1264d058a4e 0x86c22b81470132 0xfa46828bd7008a 0x2fdc502837707da)))))))) (q (q (q (q (q (q (q (w 0x149c6848cc507f6 0x4e42ce8cf5092e 0x342c65c81350276 0x357a65cccef022a) (w 0x8d409d8a0914f6 0x2dca65cccb90e3e 0x237a5b9c62314f2 0x26dc1ef4cef8912)) (q (w 0xdd4685c42b19eb 0x32743414d45921e 0x2bae6ab8aea9ad7 0x19e26abcc9d0d11) (w 0x20743194d75974e 0x7b46108bb51316 0xb1c164824f04b2 0x202c67a481d8ea2))) (q (q (w 0x135c1828d0a9843 0x23c2134cf58856 0x4742d5408f8812 0x257e4af85cc8813) (w 0x35de30e81170c01 0x2572618cc310851 0xa344c54d79822e 0x18146bec9dd1af7)) (q (w 0x36064aa842a9aff 0x264267dc25919f5 0x16b403285eb0246 0x35a465c87510b9a) (w 0x257c08b84089b07 0x26466c189910813 0x109c6c1c3db1481 0x35a465c881c9b0b)))) (q (q (q (w 0x7d4610842a903b 0x1c3e74c2186e6 0xd8c68582d505f2 0x1f141468c290e8a) (w 0x207461089911842 0x35a465c87510362 0x207663a84ab092e 0x31941b18b9b0851)) (q (w 0x9e42b88d0d09f6 0x207412f8cb9058e 0x129436b8d6918ea 0x31d425286d918ea) (w 0x109c2658a26903b 0x32e416583fb0852 0x289c2134991903a 0x222c2af4b9b87f6))) (q (q (w 0x6a41644c21884e 0x6a665c881d189a 0xa4c59788591671 0x264412e880d0352) (w 0x32e440e8c4d0362 0x32dc68041a9846a 0x6a43e387511672 0x32e440e8c4d046a)) (q (w 0x207665c89168353 0x2166654897b1671 0x19da48bc2590c86 0x19fc689899196da) (w 0x1a0c34386810e5e 0xcc2da8679174e 0x165a63ac0330d12 0x31a40e882830872))))) (q (q (q (q (w 0x31d468a41d18912 0x97c0e5891703d6 0x32e416482c7049e 0x29ec38f4283903a) (w 0x165e5b68cea8873 0x35843c186b50872 0x1b6453d85968873 0x1c7c3c184390a26)) (q (w 0x33dc0f58cfd1ac2 0x72c12c881d0506 0x6a465c82c70592 0x332a141c1a9027e) (w 0x335412c81ed19ee 0x207414182c70592 0x11242ce42839972 0x16544cb84398a4e))) (q (q (w 0x112659c8209044e 0x1c7c3ea8d131abd 0x89c21c85948b2f 0x165c67b82278412) (w 0x149c65c8d710e3e 0x10e60d48283034a 0x183c66f81170221 0x19fc68987db02f6)) (q (w 0x1a24343824f0e5e 0x19e45d385d50d06 0x2ce414885f304be 0x10e4165883904ba) (w 0x335464e82831972 0x18143f286208b2f 0x27ea3f2c5130bce 0x17e468987a1022e)))) (q (q (q (w 0x1c7c2bd825f0bb6 0x165c67b82910fca 0xb2c12f825d1072 0x10e61418cb90872) (w 0x165e21588c312c1 0x10e60d4813f0871 0xa0c16581a50891 0x10e465c87510a4e)) (q (w 0x109a224c1b10352 0x1f9610d8a5510ba 0x1f9425688c11961 0x2e9c0d68cf511e6) (w 0x96412f82bd1672 0x1a1c33e8449049e 0x149c14186790f3e 0x6a421c8cb90ea2))) (q (q (w 0x1f960198d148893 0x10e43f28a090e3d 0xf3c2f044498892 0x165461247e58d6a) (w 0x25643e981a5059a 0xd8c21489b70406 0x31943608b810e8a 0x112424b84a5185a)) (q (w 0x32e414184390ea2 0xb62141c1a90a4e 0x1d844878a55123a 0x6c410d84b91306) (w 0x10e648e8d44859b 0x119448a84ed110d 0x25541ee89250816 0x10e4608892307b6)))))) (q (q (q (q (q (w 0xb34689818b0faa 0x974165817f1346 0x32e4293859d02aa 0x3552166c1a90506) (w 0x1c005800d196a 0x10e41fd87688873 0xb242d88441092e 0x6a42ce8c4d059a)) (q (w 0x357a21cccb90506 0x1c7c67b8d1303d6 0xb3462682c90872 0x309221cccb90506) (w 0xa4c59c8cf7178a 0x32e462682cd0872 0xfec21442cd8506 0x11261fd877e8873))) (q (q (w 0x26e446883fb1481 0x1f1c3a88b650892 0xa0c2ce8c4d059a 0x6a60d485271972) (w 0x1202141c1651625 0x1adc35a86b30912 0x8c467486bd0d72 0x1b945f986dc859b)) (q (w 0x1b440e786868903 0x12d45bd41cf8dc6 0x1b422cac52b02de 0xdc634386df06e2) (w 0x16c635983cf0bbd 0x1a243418cef0cfd 0x282a40ecc9d0d02 0x1a14341867f174e)))) (q (q (q (w 0x160c01986790d12 0x230e1188ce9046a 0x230c468cc9d0d0d 0x230e11a8ce90462) (w 0x178c30e89d30c01 0x230c6ad864e921f 0x1b4a48bc1a90272 0x1b3a48ec6db149a)) (q (w 0x1b4a492c6d70942 0x20024b0c6db0942 0x20040d68835906a 0xa0e1418b1e93a7) (w 0x2ad40ae852b15f9 0xfc3f981a300e6 0x27ee25881c3038e 0x8d466e88111249))) (q (q (w 0x24743724ab599d2 0x1f9445385b0923b 0x5bc48e88b5156a 0x2f9c1278b1f13f6) (w 0x4e411a82390f6e 0x79c2588bf90276 0x6a4045842519d2 0x16c43648a7922e)) (q (w 0x188c2e485e90d5a 0x21a44e948b58d7a 0x229c15f8a0910d3 0x22c21281e70962) (w 0x229e0d48917026a 0x190448bc259058d 0x7842ca843b17d6 0xfcc519464183ba))))) (q (q (q (q (w 0x25dc6778c24923b 0x274e0f08ca90396 0x8d440ec2311039 0x193c0e5864119d2) (w 0x19041b888a70352 0x193c67488a7046a 0x97c46143718352 0x356c45383710596)) (q (w 0x30d21b8c1a90c9e 0x193c0f384b11072 0x68413a48c38ea2 0x7b4164864f035a) (w 0x229c1b888c302b2 0x243c34141a18352 0x12dc2ce42758d6e 0x5ec1d582dd0cee))) (q (q (w 0xcc33c867f1aea 0x6840d4864f0e3e 0xb3e1aa82ce86e3 0x1c7c66a83710b05) (w 0x4e40d0813f06ab 0x6840d4864f175a 0x1c1e383859c86e3 0xb1c0f081dd1af5)) (q (w 0xa443c648a78596 0xb2401f8b348f1b 0x1906320816f096a 0xb2c163815b0e0d) (w 0x21643cc470784be 0xb2c0f081dd0e0e 0x1c7c09f835504be 0x6a432783710c82)))) (q (q (q (w 0x21a43db43558342 0x16721b8c4b103ce 0xd540d4864f0962 0x1642e041a18342) (w 0x19066bb85e286ab 0x188430c846d16e5 0x4742e347078c3a 0x1b340eb85be90b3)) (q (w 0x230e0ee89d290d3 0x2ed429c846d1895 0x862487cd271952 0x1e6210ccadd02fe) (w 0x20723ccc1b11186 0x73c0e58d2719aa 0x2dac340481d8462 0x160c01986850d06))) (q (q (w 0x9e46938cd50462 0x33541188d569187 0x230c0e749d39a4e 0x207411882c513a6) (w 0x1a0c5a5867e839f 0x160c01986890d0a 0x93c6938cd50462 0x153a0e7cc85039e)) (q (w 0x230e13c881d9802 0x72c46f49d3858a 0x335410d89d30912 0x1a243408489039e) (w 0x8c42c181a10066 0x25ec33f49d399aa 0x274e11889d30da6 0xb1c4fdc1350bf9))))))) (q (q (q (q (q (q (w 0x14c42a78279050e 0xa1c40e45318a22 0x19fc29884be956b 0x1b2c0e584890a22) (w 0x122440e44bf8a22 0x1b2c25f82c504f2 0x6844e985110da6 0x73c66a821b0462)) (q (w 0x1b342888d6a897f 0x335411884bf0a63 0x8c43cc8972897f 0x1e6625f825919aa) (w 0x18dc26c828503a1 0x193c24485111902 0x1b4c33f86cb12ee 0x8c40e587990a22))) (q (q (w 0x12fc12c81cf19aa 0x13f41fa854c83a3 0x12f41a982ce850b 0x19ec244828b0292) (w 0x33bc0ec86290cea 0x16d42f98285103a 0x1224236813b026a 0x97412c8b39033a)) (q (w 0x52446182c88293 0x335410d82310342 0x12fc24481d1039e 0x1a020a4c23112f6) (w 0x33541188149193a 0x52666a82311aae 0x5240cecc9d0cfd 0x27ea0a4ccd50462)))) (q (q (q (w 0x17f20ecc511156a 0x76433f4285956a 0xa120ecc4890a22 0x7641648c4b0522) (w 0x1b4c33f86cb0912 0x6840e881490a22 0x9640e78cd50436 0x32720a4c4bf04ba)) (q (w 0x52429841d18a22 0x18120a4ccd50462 0x25ec34341d9956a 0x682142c6e70dbe) (w 0x12243438cd503b2 0x76637386df0db2 0x72c327844518d1 0x1a1c09a82cb114e))) (q (q (w 0xa2e37386df0912 0x2f2c167c0590c41 0x72c565864f06a7 0x27742e381350592) (w 0x96412e898b0522 0x1b6414281d90516 0x73c0a486d10d0e 0x1fe20a4c2310436)) (q (w 0x61453941cf82a6 0x12cc3ca89bd191a 0xa1649d8b2e83b3 0x34bc6308d730dad) (w 0x127c688428b8a1e 0x334c356428b8516 0x76414586890c0e 0x1f6409d828b82ba))))) (q (q (q (q (w 0x4540a481a10c9e 0x111612e8bde87eb 0x5240d0874707e9 0x187463d85c287eb) (w 0x454327813b164e 0xfd43a386830066 0xfa21fac1490342 0xd4467044bd8702)) (q (w 0x186c53c85ad0c26 0x13f64c885b4897f 0x12fc1c08d1908b5 0x4ec29685871a26) (w 0x5241fa864f022a 0x2c9c154445b8342 0x116c34186010daa 0x75c37b445b8c9e))) (q (q (w 0x188c09d85c90a63 0x1f6422d86e11a66 0xf2a22dc64f101a 0x347411d84ef08aa) (w 0x344c314c3811a36 0xfd422d852d0b0e 0xfd45d681a10292 0x1ffc63043f58292)) (q (w 0x45c301445b9a12 0x116c6a146378bca 0x193c0ae880d03b2 0x33a43ec8cff02be) (w 0x14b416382cb0396 0x116e1fa81490342 0x34a233ac4bf0c39 0x76433a84090516)))) (q (q (q (w 0x33a46a1428b82ba 0x1e660318bca8cf7 0x1fe66128c291672 0x23823ffc1cb03d6) (w 0x20761b58b7111aa 0x1d4020803d07e1 0x30c2328085077a 0x165c5d7881d047a)) (q (w 0xb2441681ab02b2 0x97c12c852d0ffe 0x5740ec864f04ba 0x524406828b0cf6) (w 0x116c3ec825f07ea 0xa72042c64f0342 0xb1c16581a5044e 0x2bbc68f42278a5a))) (q (q (w 0x1a0211ec4430a5a 0x18a42d2428b89fa 0x13f611e845b8a5a 0x6840428227844e) (w 0x6843a383f50292 0x150c49d40858292 0x4d404243f5893e 0x2f2c1fa86d68b2f)) (q (w 0xa2e58d87db0516 0xa2c57581d70b89 0x34a46a3864f101a 0x33a40ae880d03b2) (w 0x52432781a10fb6 0x19448b8b368517 0xb1c146828487eb 0x1114674880d19f6)))))) (q (q (q (q (q (w 0x193c0a485970fb6 0xa16042828b13ba 0xedc1de89490b3d 0x330c081428b88ca) (w 0x2354054840d009a 0x115427683c307a2 0x2c6c33a80ad0516 0x30c2c38d13178e)) (q (w 0x62c456824b041a 0xa340aa816b1346 0xb1c16586fd0522 0x2a632787db0a5a) (w 0x5ae1e488fb15c9 0x5240d084fd0151 0xa340e587f88153 0x116c4ee82c70596))) (q (q (w 0x1f544ee83f5047a 0x193c2cb82850152 0x1d1c04281490342 0x43a042c1490342) (w 0x18842e380ed059e 0x45409a813b0c0a 0x21432c86870066 0x2aa45e08d7e8153)) (q (w 0x18843558d730b8e 0x1b7c0ae86d903b2 0x1b9c34384450cb2 0x97c1eb80e2847b) (w 0x684054823c81c7 0xd4a054c0850292 0x4ec113423d83ae 0x1b64343823d0b8e)))) (q (q (q (w 0x2a404286590dbe 0x1f546be81a10292 0x8f42e3813b1552 0x1b7c32c86d90d0e) (w 0x6840a48747010a 0x2a629689fe810b 0x526693808b1a21 0x212113c2591515)) (q (w 0x68429687b90292 0x2f120a4c0851412 0x974433423d8a22 0x22c57c428582a6) (w 0x2024154428b810a 0x1b4c365867f0bfa 0x167a145c28b0a22 0xe0468282cf90ba))) (q (q (w 0x4d4145864e86a7 0xa2c09a8ccc8517 0x14b41a9428b8c9e 0x5240d0821b06a7) (w 0x262c0e88c4a8293 0x1f141138b3903a3 0x30b414587510292 0x2824042864f19aa)) (q (w 0x128c3514149810a 0x14b45c781488517 0x73a042c0850342 0xfec69d414984ba) (w 0x12c45aa8be88343 0x25ca11cc23903ce 0xede65b8d27101a 0x101c1e1833b0845))))) (q (q (q (q (w 0xcee4458433071e 0x1d9a1fac3fb1a09 0x157c11d815911c6 0x116e29684f116ce) (w 0xfd2276c0eb1541 0x4d410d83f58702 0x2141db864f0352 0x165e288889c89fb)) (q (w 0x6a4163829507e9 0x18a610d80850c9e 0x154c1ea87670851 0x19ee51784410ec2) (w 0x309459c823d1895 0x19ec22d82931992 0x86c25c862904ba 0xedc2ce864f0352))) (q (q (w 0x8f604284fd189a 0x257c2f581230b59 0x161458943b78812 0x10260f08165039e) (w 0x16140de8bb716cd 0xa3c4a68b6688b7 0x11b455384091672 0x4e46ba89a10d06)) (q (w 0x1a1c341867f08da 0x1c7c11e80850066 0x1c7c1188cb70b06 0x13f6672860e8973) (w 0x1582314c5470d05 0xd444d9467b9ace 0x19fc33b85b505ba 0x1c7c2c180330f12)))) (q (q (q (w 0x3264019895a8f8b 0x185433c869f0b76 0xddc502469f8f8a 0x331c5fb83fb1a0a) (w 0x4d40428cc518b6 0x1a7c6b547c58272 0x86c08a871f0f8a 0x167425b813b026a)) (q (w 0x4fe11e84b9027e 0x35d466285490fc9 0x102612e84088973 0x33ca34fc1e10595) (w 0x126c59c80330e3e 0x1e3c5d88ca91896 0x21409f8c4d047a 0x2ce465a81d0827f))) (q (q (w 0x31343c78bb103a3 0x2f8422d85868f8b 0x93c5538b39051e 0x21429681490e5a) (w 0x8c40ce8cb7193a 0x8f409f8cb71a4e 0x8c46938cb711a2 0x21409f821b07ea)) (q (w 0xa4c69d4149826a 0x132c4ce8be10926 0xfec2118bb31152 0x5241e681970cfa) (w 0x4ec042823d027e 0x32dc6938231193a 0x4fc10d813507ea 0x8f411887c5010a))))))))) (q (q (q (q (q (q (q (q (w 0x165c341413f810a 0x4fc36f86cd0daa 0x30b469e413f8462 0x4d41fa808b0c9e) (w 0x4fc04281a90436 0x1f1c0e8408b8c9e 0x30b40458751189a 0x22e09f80850c9e)) (q (w 0x16740a4c409163d 0x12c45aa8bf917c2 0x21409f808b03ce 0x2ce414981a08117) (w 0x34c44428d2e827f 0x32dc3ec81950b06 0x17020cbc64f1636 0x1a9430d85ff19a2))) (q (q (w 0x76409f8197832e 0x2034045815d088a 0x4ec0fd8135022a 0x193c0d487d9010a) (w 0x11469283ca833b 0xfd41f683e908aa 0x686295838107f6 0x193c0d4819d0b3a)) (q (w 0x676042808b026a 0x74620782951841 0x65a11ec29318e5 0x38c6a4823d076e) (w 0x7643ec813f03a2 0x20340ae8cb7088a 0x67432781a9189a 0x1582071c0850116)))) (q (q (q (w 0xa5421482c90996 0x16740d0813f881e 0x67432781a901c6 0x14ac5ad80850116) (w 0x22c295896f0116 0x195c27d8a108117 0x1df2071c6550cb2 0x11b46674197841a)) (q (w 0x6a606087aa833b 0x19ca22dc2570e29 0x21fa2cbc03318be 0x293a396c24d013a) (w 0x2fc13b477d81e2 0x1eae2a4869284ef 0x52c0a6814f1965 0x15242e0462b8c56))) (q (q (w 0x1f662c2824a8f8b 0xd323d5c7ab0ce5 0x14cc26147f9896e 0xdec27945338576) (w 0x1e4629387908fff 0xfb242ec21b196e 0x5940064867880a 0x1a442508692910b)) (q (w 0x229e0238a50913b 0x22b62d084a10c71 0x1a4434b8a4d0d25 0x2346257834c9187) (w 0x178243bc87705b1 0x271c27b48e18942 0x21da47dc527041a 0x70a48bc2d706b2))))) (q (q (q (q (w 0x24ee25881e302ca 0x2b9a0d4c52d0351 0x87453e494d938e 0x257e14b8106843b) (w 0xd12145c28b0d95 0x129c352497390ea 0x2e8a145c28b0942 0x5e4121818512ea)) (q (w 0x212a0bcc0930132 0x13da4bbc045007a 0x323a04dc0990136 0x212a4c8c4af06ce) (w 0x268618a806d11ba 0x315a4d1c0c118a1 0x1182384c2b70e12 0x105c35a44619442))) (q (q (w 0xaa42fc49b38c36 0x274e20b8c990cf2 0x27ee1f783370845 0x45409787010b99) (w 0x29542a94a11882e 0x2844527c8bd0852 0xff43bb87d103aa 0x29560ea8ada94a3)) (q (w 0x21c04081a703f1 0x16b42e680251246 0x295408a8127024a 0x9fc10d892b0aa6) (w 0x1f343e88bd70bd6 0x27fc30e860f02fa 0x960bb84170eee 0x1fdc012821b14a1)))) (q (q (q (w 0x105c3bb89ff0c3a 0x960be87cd02ee 0x920fccc690ee9 0x1732012c7771a26) (w 0x188c08a81250452 0x1fdc3e88c1314aa 0x294613f84170c3e 0x8a43b089d70b99)) (q (w 0x17ac3118a110453 0x7542368a5118d2 0x186421789ff0c3a 0x1ddc3e885790ad6) (w 0x26cc20b861f0fee 0x5cc25989a893af 0x940ae89d71353 0x5f40bb84170c1e))) (q (q (w 0x1c1a012c7cd0eee 0x2c0a383c57d0ad6 0x35024ebc57d0b02 0xb0415f82930322) (w 0xc1418389d70cf6 0xfec3b589fb05b2 0x1f4409d8a790e0e 0x27fc30e859d0fee)) (q (w 0x1f340ca84170c32 0x344c10d892b1366 0xf8460347078eee 0x293c1fd88ef0b3e) (w 0x24ac2a98707117a 0x344c10d87d117ae 0x105c3078777004a 0xff409a8a4e8e0f)))))) (q (q (q (q (q (w 0x185402c8d6493af 0x8044e9877494a3 0x185452885bb0276 0x86c4eb87070cf2) (w 0x1f343e889ff1a26 0x1c1e3bb80251366 0x27ec1f6838b0711 0xe263bb83fb0b0e)) (q (w 0xe243ba82871825 0x26cc0028bd70bd6 0x7e24fdc61f0c1e 0x27ec09a822703a2) (w 0x187430c861f085e 0x27ee4d987f70c1e 0x145eb83890599 0xd3c4118774859b))) (q (q (w 0x4d4113842903a2 0x1adc0ca82cd07fa 0x27ec20b86b30cf2 0x26cc3e687f713fe) (w 0x26a43838777004a 0x963bb870702ba 0x187430c83cd0e5d 0x1dd416c89d30616)) (q (w 0x24ac1f783fb07f2 0xd0c10d89d717ae 0x344c23b89b3067e 0x1fdc3e8825d0b3a) (w 0x93c00d80110f9a 0x5c43f89ff180a 0x1ddc00280250032 0x183c31689b28023)))) (q (q (q (w 0x440bb86eb082e 0x9402b806913fe 0x1ddc3da87770f9a 0x15f456c83208023) (w 0x16143bb87d10ae6 0x187c2958619085e 0x4fc0fc40198a4e 0x187400c8bd7026a)) (q (w 0x10bc3e6860f032a 0x26cc30f852b0c32 0x660088527082e 0x4d445f8bd71471) (w 0x231c43b8d0b07f6 0x1f4431d83631162 0x328a012c5850eee 0x7e609d81b30636))) (q (q (w 0x16ea09fc135027d 0x19e40fc82cd94a2 0x1f4466080250032 0x149c52487cd0a56) (w 0x1fba00cc7770022 0x6b433d402597ae 0x945088b9b0926 0x754634862307f6)) (q (w 0x1ddc52487f70c3a 0x105c30f842f0c1e 0x2b6431d40259366 0x654217802503f3) (w 0x105c307861f0c32 0x26cc00c817d02ee 0x149c29585730afa 0x663e687770022))))) (q (q (q (q (w 0x19ec1f7874f17ad 0x22cc311830d07f6 0x65430e8a7918d2 0x65421781f90c1e) (w 0x105c307861f0c32 0x14ac3fb85730afa 0xacc00c80690f9a 0x7e63bb80110a4e)) (q (w 0x294418dc8b90c75 0x19e42dd842f032a 0x26cc0fc88490d66 0x1f34008852b0456) (w 0x6600c877700d2 0x654217831b0049 0x105c307861f0c32 0x26cc00c817d02ee))) (q (q (w 0x14ac29387770f9a 0x5b464440198022 0x442c28019004b 0x111a008c7770006) (w 0x1bca00cc57d0742 0x4dc4aa8423069e 0x1a608a87010b9a 0x1a20fcc48916fd)) (q (w 0x2f5a034c17d082e 0x266c2b0878101ee 0x2354477850b062e 0x23f43fe83d107aa) (w 0xe045ff8ac51652 0x44061852d0006 0xc3c57d83468637 0x1ed42a982d9067f)))) (q (q (q (w 0x1447182eb15aa 0x1dfc00880c30a5a 0x2dc41ba434387f6 0xf24211837905ce) (w 0x286a173c8d51286 0x2f5c07b8c0316c2 0xc8c18e842907de 0xb9c16b89e11336)) (q (w 0x14b41fd877f0686 0x86c18d80110186 0x1b0c5c8853685cf 0x23541a1c6c70d7e) (w 0xd5c19f4389879a 0x86c18d80050712 0x14b406182eb0792 0x12dc42b42eb8022))) (q (q (w 0xbac0b6806f067f 0x106435042eb8006 0xde451e43a18c2e 0xf2646a89870792) (w 0x111e30e845b0b99 0x1a9435381f90d59 0x1a8a0fcc4470832 0x336a223c6190832)) (q (w 0x207433a88cb0242 0x7e408a8429069e 0x33ba0fcc3d70742 0x1a9435386ad19c6) (w 0x5f449c86750832 0x844c341f983f2 0x1fd4061852d03f2 0x1762010c7c9088e))))))) (q (q (q (q (q (q (w 0x2f5401041f9823e 0xbac1d083c907f2 0x30c296800505ce 0x8610d831b0022) (w 0x1a9a071c0e30cb5 0x42173c61d0832 0x137c26b40a98152 0x2c6c5eb83ef063a)) (q (w 0x15f42c08939026a 0xfe416b8a4106d2 0x8405483a10792 0x21fc0b48af502be) (w 0x14061821b0636 0x135a175c0110a5a 0x16042b5831d10c2 0x20fc2da445b86d2))) (q (q (w 0x4cc58d881b0b82 0x45422d83ef17ae 0xe8416b83f91482 0x1fd4175817d04ae) (w 0xb5c5c683d7183a 0x2a41d083c907f2 0x5a457a815f0042 0x1410d831b10fe)) (q (w 0x1f24008852d0186 0x845c780210152 0x1f62010c0110a5a 0x11a423284ad1732) (w 0x26ac177838102ba 0x14b4010817313f2 0x293a008c0110186 0x861ee88ef01aa)))) (q (q (q (w 0x16b4307892d0bd5 0x5f40bb86eb082e 0x15ac0978139026e 0x2a401088bc8153) (w 0x4406387d10a4e 0x2682010c7cd11f6 0x82054c4b712ee 0x8610d85270f6a)) (q (w 0x169c3ac88290c71 0x17ca0b9c5730ad6 0x108a175c57317b6 0xf42a98347162a) (w 0x1f443ee83ef06fa 0x2a5c2f5431b862a 0x1dd44e9861d0c1e 0xc6c1f983fb07fa))) (q (q (w 0x1f3447d8771028a 0x1ed429380110ad6 0x8410d89b30a4e 0x1fac5e840218eee) (w 0xb3e1fd82ce8637 0x4411d8d4f07d2 0xe0429384f70f22 0x5141fc87dc8477)) (q (w 0x1ff4008823b11b2 0xe0429384f70f22 0x166c20c862e8477 0x24ac1fd859e8793) (w 0xd4a22dc38107da 0xf2422d80f107ea 0x149c00887910476 0x188c20c86ac8477))))) (q (q (q (q (w 0xbae18d82ea86a7 0x86010821b0475 0xd2a18dc5010ffd 0x302c30f43f58082) (w 0x282c35c445b8c32 0x116c20b86b30d6e 0x25c1f683fb0eea 0x255406387f70126)) (q (w 0x1ddc52487d1079a 0x1d2420b859a89bf 0x1acc20b86188a17 0x1adc20b861c8c5b) (w 0x18541e7845a8c5f 0x105c51986b88ceb 0x20ac3ba87f70cea 0x2dc1f683f307f6))) (q (q (w 0x18bc0108093012e 0x2de4d980110a16 0x1fec22d846d0031 0x274c3fb86150c3e) (w 0xfb41fd83fd0eea 0x1f343b889c70132 0x18bc31680210022 0x6429b445b9366)) (q (w 0x187c3fd88430033 0x14de3fb841708da 0x116e3bb87b508b5 0x1dd41fd80690451) (w 0x15ac3fb846d18d2 0x1ddc52487d10af2 0x105c3e6817d03aa 0x1fec559860e80d3)))) (q (q (q (w 0x8a62b9857d082e 0x6cc11482cd0cf1 0xfec3e689b30eee 0x1fec034860e8453) (w 0x5dc4d9862f082e 0xfec4b1830d0452 0x62034c0110a16 0x105c30f87fb17f6)) (q (w 0xb140bb401988da 0x93c0ff824312ea 0x304c13c853909ba 0x1dd400c86b9159a) (w 0x842bc856b00d2 0x116c3fb846d1366 0x18bc008850b016e 0x8fc5f240698c5a))) (q (q (w 0x124c55381dd0453 0x102400642cd8b0a 0x15844f085050526 0x1f44166c2cd0ab6) (w 0xfec22d87771492 0x95c46444098042 0x227c282888489bb 0xdfc051839d10ae)) (q (w 0x255421185530672 0x29243e884dd0b9a 0x1fdc23685850eee 0xfec4b1862f08b6) (w 0x5f4010862d082e 0x142c05b80690812 0xfec16681770022 0x843bb8a490fa2)))))) (q (q (q (q (q (w 0x4428580b708b6 0x10bc4a8406980d2 0x28c448e89628147 0x1dd400c86b9085e) (w 0x2dc22d87f700d2 0x18bc31680211366 0x240a00cc0110a16 0x29241fd87dd1156)) (q (w 0x22f2034c0090eee 0x2b9c26f80c70272 0x1f4400881770f6a 0x8400c87770012) (w 0xb363da8ae6816f 0x10261f88b0707dd 0x18b40348537016d 0x10244bb85850c5e))) (q (q (w 0x640108009062a 0x1daa00cc7770022 0x157c249829501e6 0x14b42c3833b0ab6) (w 0xf241fd814d029e 0x9a45e340b78022 0x52c0a7852d017e 0x8405b87ad0022)) (q (w 0x2de0088019073e 0x258c55f830f11b1 0x1dfc05b80c10706 0x64296801107f6) (w 0xde41d98436816f 0xc34051433b87d2 0x1eb400886350676 0xe7c27d817307e6)))) (q (q (q (w 0x4431c85a70eb2 0x116e47483e882e7 0x16841e481730c11 0x6401080110b46) (w 0xd0c46d4173816e 0xfe41c44343861e 0x2afc1e6834312c6 0x5cc06083830352)) (q (w 0x6429680210022 0xcec16640b7816e 0x242968011062a 0x289a0b9c3fb0efe) (w 0x1dfc1d988d51336 0x6b469d434387f6 0xde44f0849302ae 0x1ba426ec3fb1286))) (q (q (w 0x5cc1fd83430846 0xd0e0108019016e 0x2c0418be10279 0x1cb40b281bd0026) (w 0x10a40088587129a 0xf5c01e80f107f6 0xca44ce832307de 0x278416883130922)) (q (w 0xde41fd877f09ba 0x14b40088343157e 0x6401080b702e6 0x17ec3fc83c08027) (w 0xef436086c90cfa 0xb341f780eb0676 0x1f741f7803d01e2 0x6429680210022))))) (q (q (q (q (w 0x2dc18a80130012 0x11dc017830a8107 0xa7410c82c4805f 0xbc0a9815104ba) (w 0xd1c0368067027a 0xb6446a842b05be 0x14b401080110aa6 0x5ce00c80bf016e)) (q (w 0x1b043648a330d8d 0x5cc0dec6c30d8a 0xc5400983f30042 0xff41fb83f9016e) (w 0x2e442a641738106 0x1b2424485730ad6 0xb6410cc6c30d82 0xfe41fb817311c6))) (q (q (w 0x14b4010808307e6 0xfa2041c0130032 0xecc46a81738626 0xca620c86a8859b) (w 0xcee30d84190d49 0xcea194c3290c3d 0xde44c943439046 0xd3c1a187f48783)) (q (w 0xd4c17384470846 0xe8405b8019059a 0x2c3a05bc0830026 0x2afc1bb87f509f6) (w 0x642968011016e 0x84194801306a6 0x6604184470676 0x641f98a330fe9)))) (q (q (q (w 0xd4c19d80210652 0x4e04182e70026 0x1bfa00cc57305d5 0x11fa010c56b1722) (w 0x24ba041c5730afa 0x289c0ab81ad1116 0x289c24980b787f6 0x1022175ca4907f6)) (q (w 0x142c18a89650b3a 0x4c25783630022 0x28e40c7817888ff 0x313c405887708f2) (w 0x12bc1a587cf00f2 0x79c147814882f3 0x257c00641498472 0x66c433893b0122))) (q (q (w 0x14c0a4813d01de 0x2c541a58179190e 0x255410d8791016e 0x441fd88bf0852) (w 0xd8c25789c30fa2 0x14e23f80090026 0x270c3e88aa317f9 0x620a4c363095e)) (q (w 0xff41f9861f1086 0x8e64ff801282f3 0x1d142148a4311dd 0xd8c25789c30fa2) (w 0x5dc20b81788927 0xd7c038813b02fa 0x22fc1fb82d90eea 0x12bc4e184930292)))))))) (q (q (q (q (q (q (w 0x8e429387d106c6 0x14c23f80090022 0x8a441341798026 0x22fc1fe81e706e2) (w 0x12bc02984930292 0x8a60bc80130f6a 0x2fec30f82810f35 0x15ac0bb84170c1e)) (q (w 0xfcc114817d0eea 0x14c2498149117e 0x12bc0bc859d0f6a 0xf5443b40538026) (w 0xebc1f4414987a2 0x10f453041798e6a 0xb7c5994229918e 0x25b223fc2d911f2))) (q (q (w 0x52226fc9cd087a 0x8e20a4c4af06c6 0x2982029c0530a5a 0x12bc5238229060a) (w 0x10f421f84ce8473 0x153602987768a6f 0x18d629680c11581 0x14b421182cd15cd)) (q (w 0x4431a83c90742 0x4c5b2823b0962 0xaa2166c54d00a6 0x19d62fb8677164a) (w 0x15ac33a841910e5 0xcec25887c90ae6 0x8ec194835309f6 0x14c2a6801316ca)))) (q (q (q (w 0x19d61bb8b0e8477 0xfec1fe823b0fe9 0x8ee02982cd07e6 0x161a166cbcb0c1d) (w 0x8ee2a6852d0476 0xe8447988d50781 0xdb42a6852d00a6 0x4e009823b06d2)) (q (w 0x8ee3bb80539a26 0x153618a896507dd 0x29c455781471379 0x10446b86b385d2) (w 0x2bbc3b182e90696 0x14ac22180110966 0x2d32374c23b0026 0x30404c81970342))) (q (q (w 0xfb41f480450792 0x8ec00980110702 0x2c1e441978dd2 0x7ec18e844512c6) (w 0x12d400888a9016e 0x108c46a83d10026 0x4ec37483a10476 0x2de2148135032e)) (q (w 0x10646718bcb0ced 0x2c6c19d82e7097e 0x1f2409d80b7032f 0x1ba42148013096a) (w 0xf5c08a8c1d155a 0x16042b584230852 0x1f243fa82e70476 0x2de3748013096a))))) (q (q (q (q (w 0xe041d7815d0e15 0x111650380128343 0x12fe33b84190c1d 0x250a05bc0b70889) (w 0x28cc19d417382e6 0xca43fa82e7088b 0x235416c82e50eda 0xfec1fc83f706a6)) (q (w 0x4c1d080b707e6 0x4a05bc6e90476 0x2de05b823b9412 0x1ba62dc84190b59) (w 0x12241bc8b711066 0xf243e4833b02e6 0x15ac21081a90e8e 0x2dc1a780130afa))) (q (q (w 0xb9c00883a10eee 0x65a379c3530476 0x109c3e483d116e2 0x8ec05b80130e8e) (w 0x65e37983a10eee 0x15ac26084871151 0x1ba40eb834f0afa 0xf240b9837916e2)) (q (w 0x2dc1d084210352 0x1f2411d82e70022 0x4c3bb81970e8e 0x23541918a268027) (w 0x65c00984270983 0x4e1d08777016e 0xc641e488d50351 0xe041f683e9008a)))) (q (q (q (w 0xe843bb80b70026 0x11143fa40118022 0xd4c16c8c550652 0xfcc1fd83f907ee) (w 0x1ddc1d082e70022 0x154a008c23b016e 0x105c2dd401386f2 0x2de31781d714f2)) (q (w 0x65e33c84170c1d 0x420d4c3790195 0x9ec5ef401180a6 0x183420c866080a7) (w 0x20441a9423b8022 0x15e42b58a7504f7 0xe8446a83cd0652 0x108c1eb8c1d04aa))) (q (q (w 0xf2611d87770fea 0xf342bc856b04f5 0x1ddc1eb8c1d04aa 0x5f213dc23b0fea) (w 0x21e411d44198276 0x3ac25a87c9097e 0xc744cd83ef0342 0xcec1e4827b13c2)) (q (w 0x23541ea83d10652 0x6863bb84230742 0xf341e488cd05cd 0x108c1eb8c1d04aa) (w 0x111c11d87770fea 0x23b422341a18342 0x11164f7894284f7 0x13764f0899d09b9)))))) (q (q (q (q (q (w 0x1ba63748b1b1ac5 0x2c745ad8bed088d 0x15e42c082050dd2 0xcec11d83290ae6) (w 0x23cc1738b7106ee 0x6843bb844506f2 0x5f20d0c4bf0742 0x94c60e84bf8272)) (q (w 0x30fa374c23b04aa 0x282c17346f3849e 0xca421183c9079a 0x68429484470fea) (w 0x23cc17343c98eee 0xd3c222834306f2 0x111c3fa83a10792 0xd0e3bb81a10a52))) (q (q (w 0x235451383b11335 0xde447984dc8763 0xd4c1d88423088a 0x1ddc0d083a10686) (w 0x18643eb85de8343 0xec60578c3e8687 0x17321e4c0af0215 0x21f412a8253097e)) (q (w 0x12fe00884170c1a 0x8635f80210d85 0x12bc0bc853711ad 0x764187838882f3) (w 0x2bc389438982ba 0x19fc34385d509bb 0x1bfe008865d0c1e 0x1b5436e8bef1395)))) (q (q (q (w 0x1c1e2b985790d9a 0x16cc24481d711bd 0x1c2e33486671526 0x160430c83c90bbd) (w 0x187a3acca0b0e9f 0x1d3c3ac85e509ba 0x76400887070e16 0x179a383c05702ba)) (q (w 0x160433786210792 0x13742f443c98022 0x1c1c31186710da6 0x10a408a80e30792) (w 0xd141a384b700ae 0xfbc1bb83af01d6 0x441c4896307d2 0x5740ec83d7079a))) (q (q (w 0x1952071c1a102f2 0x1b3436a86dd185e 0x1b3c10283428713 0xe24008867b0cce) (w 0x4d407b817d0fc2 0x191a1a1c0f313ca 0xf41e483430dfe 0xd141a384b700ae)) (q (w 0xfa41f783af01d6 0x2354243811512c6 0x1dfc513842911ae 0xf5c0ae81d901c6) (w 0x38e21181a102f2 0x4430684170cc5 0xd0e20b861e82f3 0x65c20b84bf0c3d))))) (q (q (q (q (w 0x17321c4c0110002 0x105c467861f1126 0x15e42c08001032e 0x1fdc4aa81790022) (w 0x68407187d11492 0xebe29787b481c7 0x82071c0e30845 0x235421d86c703b2)) (q (w 0x1c042e94021879a 0x218c49043c98022 0x7442b87e10792 0x4d4097817d018a) (w 0x24c08a801101e6 0x19b405186668793 0x4433586690ce2 0x160402c810a8147))) (q (q (w 0x42c55586548217 0x1b5430e85c3085e 0x12fe2b9857d0d9a 0x71a26ec86911c9) (w 0x1b2c26e86250382 0x10bc04141c18ad6 0x277c2f040838912 0x15ac0e0846d0106)) (q (w 0xd3c25f84fb0af2 0xd5c1ae836506c6 0x1c4c55586248107 0x1b6c36985e9085e) (w 0x15cc2be856b0106 0x1b92041c35706ba 0x1b740dd86d70776 0x31400e80a30106)))) (q (q (q (w 0xd3c008857d0ad6 0x1dea041c0ad06c6 0x2f4067814f14d6 0x1b644228950819f) (w 0x33c04186df0dce 0xcd41e183c50126 0x3ac1868339066e 0xd743ee83ed07d2)) (q (w 0x4541ab8021073e 0x38c1b1815d03b2 0x2c3c35f40838342 0x154c3628b910d82) (w 0x764041837706f2 0x684071836302ba 0xd8c1ab8021084e 0xf22010c1a101c6))) (q (w 0xd8c3ee842706ca 0xcd41e283370672 0xde41f684c107d2 0x38c010877f0aa6) (w 0x838342 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1499231),(9,1026938926702141647),(12,76168082582886366858412097),(16,1135040161770037343),(17,6124994650490130194503),(18,8781582524825671385223),(21,954875282531164297),(22,1139536064547455136),(23,39881505362609284601698881876350075014),(25,516155),(28,544755279439118145865691332752),(29,111611974123661),(31,1071953480082833547),(41,8929296115395498270889),(47,116010692018355),(48,1139544311153205436),(50,869298643206905886),(52,9335142504362614546527),(61,139100838895797),(65,1089992070532112479),(66,1135013221251416158),(69,106115154051166),(71,959370085461631116),(77,1108019114163789971),(81,76171255940843674211532854),(82,139104529907893),(84,73450730007746760213094534),(91,8855401004872055005231),(100,117659959230615),(101,1040450275608510671),(113,133055672615007),(115,1049465169229701263),(116,517946946456313882),(130,66498041368780108440174737),(133,28713722353922603848220689),(149,125354862911633),(159,16980123805),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,76473450457222096489210063),(165,92918531571846),(166,95117554827398),(167,99515601338502),(174,1982691),(176,963870386016665623),(181,609136323207178033428004339862),(185,120960373604491),(186,69823804979453883109982342),(187,14362869846),(188,14362075190),(189,117657945194519),(190,12885680192),(193,609136019536732959239023476904),(203,14362075194),(204,11678351531),(205,11544125578),(206,4722911480553876947000),(207,1026919682966642856),(208,133055672598623),(212,1040450275608535247),(215,130302598029450),(217,120960172171409),(219,33249260347934903160397838),(222,1135040163112329308),(230,132505916407953),(231,9076888056542275166377),(232,9335142478521809764509),(236,1080990919330291919),(252,7600743148397011410975),(253,76473413397076021429518480),(256,1139528364207513686),(257,8892402621749917253808),(259,9076626847213997572243),(263,100067639189650),(264,133053122248883),(265,133052988022930),(266,125359090770065),(268,9298249016216201715804),(269,1884387),(270,139102986346675),(274,9298248970029465772060),(275,869295345544462493),(276,76171219038348335122047176),(278,1085498367650947248),(280,16108011631),(282,16242098295),(284,76171219002312391680196815),(285,13825204278),(286,1139516820207960209),(288,1024123),(309,139104060121269),(312,549472143847866410),(313,133054732320879),(314,72543445085986410440933408),(315,6752197464743073595478),(317,4665464278826160645403632825262136),(318,1085494517279621265),(321,71939498806625747118448812),(322,9298244486774964691100),(325,15436726383),(335,132504641339545),(336,4722659247085215547417),(339,4353697344013394558998),(340,4612167936026263920666),(341,9113795075281329422521),(346,4722659249834531618863),(358,481911551562072078),(359,1108019114164330706),(371,131955220676703),(373,9335142504362816487631),(374,8523328107792261324935),(382,515043206896254624415253381260),(392,8412670174545636294795),(395,115462546604170),(397,9335160520410459185330),(400,8781677113613797769358),(402,923341288442667156),(403,1085494518957400233),(404,133054732320863),(409,4058639521273291726862),(413,13825294431),(415,932341341274357898),(417,133048558149719),(425,138552290541663),(426,648576623611994127),(429,1026937277300465809),(431,1135039611141693582),(432,33249260347934903160397866),(440,76171219002299195527127196),(452,8929187990514755903583),(461,66801121396443998319747208),(464,15369617503),(466,35063091947850996377903154),(471,8929260077251355394223),(472,4243016880121228550169),(475,85772108693537),(476,563009333425307708),(480,74357424381469331946062024),(489,68916704763853643288092819),(492,72846488521905530851418279),(506,8781587041621317828747),(513,125359158263965),(516,1089988771125084306),(521,1026941675011047577),(522,4353895520541424107599),(524,88520417599552),(530,95663820357678),(536,4169256928722756698144),(537,134706416484532),(538,16577749175),(539,1026941675816779983),(540,16980246688),(546,120960373629134),(547,126457662455903),(548,2072805),(549,4058752127206894788655),(550,133606300901530),(553,128106460790951),(556,74357461324497075064594582),(557,74357055446587857553727695),(560,9335151500565276950684),(563,9076838535089926774950),(567,33248374904215516744073233),(571,131957033582760),(572,128108541313192),(573,131957033337000),(575,4990069518514172629393699015090380),(576,9298249016208484171836),(577,486447588594638895),(585,76171219002310741942599775),(586,138554371711148),(604,117657945727065),(606,133605428486346),(608,76473487341698646607061201),(613,15906513073),(623,76171219038348335122055368),(624,4759777943804996894770),(625,71938687118358557056229520),(626,4612194960923368480800),(630,1139536064144801819),(638,16241352734),(639,1040432681274695830),(643,1139543762806513837),(644,16443400371),(645,963850593868234847),(664,34156212967058508525854737),(665,21270102398784581381550849206648176672),(667,132507124932816),(674,1007731),(678,1071977671553573003),(681,125358554357967),(710,819740898450939932),(714,8855477611151603654824),(715,1572927),(716,13959930001),(717,80273610948638),(718,16309403831),(719,9298267032263778271442),(720,1035908187906162790),(721,1089951383434608754),(722,16309403863),(723,1080944184179867760),(727,16443482301),(728,8486466127797655748697),(743,684627416971264024),(758,702641815480746012),(759,1135039612752363721),(772,80273610948728),(773,990910129817370828),(786,918844286824349742),(787,819735405792378934),(788,131949650665584),(789,80273610948731),(790,126458199326815),(791,131955757547615),(792,1026941675279843481),(793,963869287847886934),(794,8486470661088258187398),(795,8928926776787827171359),(796,80273610948714),(797,132505044336775),(798,16241320023),(799,391843406298734618),(800,1080949682677350433),(801,1135006073687965820),(805,139104395919567),(806,3210089283434741751825),(807,11677712430),(808,4353949547791886106646),(809,990911229328998604),(826,7785048479891305848927),(846,355820107844632593),(847,869295894897696928),(855,8892380107599735521449),(857,74357461274957478961954950),(884,927830042045308985),(885,1080969473349263407),(886,125359158403281),(887,1071970524325290126),(888,544997684231815238),(889,833229156942012438),(890,131956831797359),(891,33247747651866065744683025),(892,4722659247634904252433),(893,932357836364963985),(894,72542670448848202592682128),(897,3468280637427441385486),(898,38690127764709004070862910),(900,334868258183285418070996763473763977396250),(902,74357719529374510963351687),(903,1026940026280878283),(904,71939498959765728715653262),(906,508942495779250208),(907,8855139778499468304443),(908,4989925902355422946072028712435800),(909,126458199482487),(910,131956831281259),(911,15436791927),(912,1085473625417711761),(913,14362787959),(914,15436529783),(915,33249407921889691860066318),(916,138554908508345),(917,101717040849042),(918,9076888071385682067606),(919,4612231016111619637304),(920,28412044404924499361996814),(921,932341339932188702),(922,132505044336838),(923,8523422700980246069390),(924,125359090827418),(925,1044962122311065775),(926,15973671095),(927,4722659249833927499793),(928,114362699481241),(929,851266649557827642),(930,132505648357536),(931,15503909039),(932,963850593868234838),(933,55314591967526261657600136),(934,4722659249834732945440),(936,1085473625350676640),(937,132505648308384),(938,132505177284623),(939,7084252354570109820987),(941,864771402066083904),(942,9298028309044847181980),(943,125359158337743),(944,1139536064547512480),(945,1040449725382910154),(946,1139536063943147673),(947,139103523545288),(948,1139531664957218976),(950,133605160050886),(951,1076465869292830766),(953,9039481123398356762680),(954,138552827412575),(955,14362984543),(956,4990074464832576766290177739653176),(958,1026931779137937547),(959,16980418780),(960,1139530016965148832),(961,138552827412599),(962,76473487305665451004592308),(963,113261912449102),(964,516126),(965,117659958960158),(966,869290946961080477),(967,1139516820342284448),(968,133605830877331),(969,9076838516396282732694),(970,1044962122311327951),(971,64685206127272410331078795),(972,3947959048583220944927),(974,16980418748),(975,14362271802),(976,14362271774),(977,119309226680439),(978,7986405406),(979,131955220668446),(980,135256239546546),(981,12885909568),(983,133053792837696),(984,105565331054656),(985,1089988770453708864),(986,16510476463),(987,1085473625686343855),(988,2015343),(989,12885958781),(990,12885958686),(991,117656401920065),(992,12885958769),(993,64080448001983927787847744),(994,79173092073488),(995,1139543209829310624),(996,113261375381550),(997,116009685147786),(998,117659421892654),(999,71938761044959085263454342),(1000,15369683039),(1001,589328375293915394503161200800),(1002,869295344739156113),(1004,1076461478293586070),(1005,516143),(1006,120960373612683),(1007,16107036702),(1009,1040432130981970062),(1010,963853891262038105),(1011,126457662529566),(1012,13825335326),(1013,1134992872366907451),(1014,1035913683047817277),(1016,9076770979996004171911),(1017,1085481321395232934),(1018,13825409119),(1019,14362280031),(1020,932356186829086862),(1022,135256239546578),(1024,8892402629997126615208),(1025,3209981192645638348817),(1026,8781519474430888452238),(1027,133056343752823),(1028,126454307012635),(1029,1085498366644265136),(1030,16107552879),(1031,8818327372738400362545),(1033,1040445877024571527),(1034,8929215041255417430220),(1035,396364600662482975),(1036,101717040799896),(1037,3505174138770073845777),(1039,106115490029721),(1040,38690090848701209583083600),(1041,37783396483988588099002448),(1042,72846562344936464721772744),(1044,38690238463189494776291420),(1045,121506236194840),(1046,1135011022362738844),(1047,6530642832140206948366),(1048,477901680581132207316355334158),(1050,76171219038348332974309544),(1051,1085494517682217105),(1052,106115020226720),(1053,4722929492202868924445),(1054,3947882487389488463886),(1056,8596759265629327753272),(1059,1026940026079535257),(1061,71939572733228475556675718),(1062,9335043399330544656560),(1063,563012083009683516),(1064,8781587041617827709063),(1065,4464503913093844484121),(1066,589312657892904058555336187930),(1067,1071952929722843274),(1068,648584319253864473),(1069,1112485326369177738),(1070,126456119320699),(1071,6161743979463638966294),(1073,105563317280823),(1074,76169447907695389188653212),(1075,139102315061402),(1076,8855473062466562695215),(1077,11677925419),(1078,3210012709596625575950),(1079,35667111987164711735386134),(1080,38690090871222504912248857),(1082,1085492868750647503),(1083,626470506440720332865329037512),(1085,33249260347934903093248014),(1086,309521584070567438007828676663),(1087,9076888055991378296978),(1088,38688024583653332080656413),(1089,864757652734271518),(1091,1139536064144818376),(1092,3800457151388492054542),(1094,4353683833214512390169),(1095,4464643520833666670617),(1096,132503567720617),(1098,8892402614600339939494),(1099,32342566131844918475612174),(1100,139104060407989),(1101,38689869460741929801596975),(1102,126456723005504),(1104,932341341543014539),(1105,1103507267595632840),(1106,8781438400290404548747),(1107,1071971074416402571),(1109,1103514963975757970),(1110,1035908187906162799),(1111,58336906516558436010918024),(1114,623986464931924225894860177440),(1115,851281496924872839),(1117,9298248997517256466510),(1118,125358822776992),(1119,132505916866767),(1120,8596759265629327523896),(1121,73148498453720474971537470),(1122,569517102945257209550647640198),(1126,4464621029226829250616),(1127,83568722632727),(1128,1085481323207377038),(1129,119309226336310),(1130,125358889951436),(1131,1026940026482188491),(1134,133605092835482),(1136,83570333638680),(1137,1108003719726309526),(1138,563012083009585200),(1139,1040449725315760270),(1141,864795044385005724),(1142,38690090871222506590363704),(1143,125359158403272),(1144,74357350612507435416019147),(1145,132506453704913),(1146,74357350617011035043365014),(1147,936862535503896711),(1148,1085485721589465289),(1150,9076766473647597731975),(1151,15302631624),(1152,1026934525031293073),(1153,1139544862251253964),(1154,105565532823704),(1155,120958292803731),(1156,14094540954),(1157,1094493471136932041),(1158,105561505374237),(1159,41875590804629672433925468801681268792),(1160,626470203840285505689719734444),(1161,74357535124984718876623054),(1162,1026941675548270752),(1163,626470506440720332864993468616),(1164,106115221528736),(1165,14765596832),(1167,139104060383445),(1169,1107986124989735047),(1170,133056342933615),(1171,133605160050838),(1172,391843957598208031),(1173,1108019114164265114),(1174,4722659249284238778385),(1175,16980541628),(1176,6715398548333900587023),(1177,98416760938634),(1178,3210012709596625584153),(1179,9076626847213997465747),(1180,120960037953681),(1182,9076870067984033980582),(1183,3209999198797743497241),(1184,113263389532315),(1185,120960373604556),(1186,1040449725517127830),(1187,4464404833902378024992),(1188,1080982672120594589),(1189,36876591438814822623879230),(1190,609139647826946414360199872646),(1191,1085497268072095913),(1192,563012083009732682),(1193,869298094524833945),(1194,125358889861273),(1195,40047821101525890471377577928273690649),(1196,76171219038349435975999696),(1197,2914864804417272758289),(1198,3468253615829677219862),(1200,138553901154415),(1201,14765605011),(1202,1071971074416271499),(1203,38690127778218153685532734),(1204,28412671625748202878320657),(1205,28412671639259001760432145),(1207,16510755047),(1208,6715092272221681606670),(1209,72846562308897770688823494),(1211,71939572733228472402534534),(1212,8117513196186397573151),(1213,4612217505313207337019),(1214,12215238719),(1215,113261912383542),(1216,1139544312495382732),(1217,1139536063943418009),(1218,6420192101313167835270),(1220,1071971074416656519),(1221,98967590600824),(1222,101716839293074),(1223,1085473625686220960),(1224,132505043869835),(1225,74357424381469331744735432),(1226,71939572733229025648525512),(1227,74357424237336549335089320),(1228,8892402596457726746766),(1229,15906521293),(1230,15906570445),(1231,113812809629815),(1233,8966144558747664728211),(1234,806192165813674015),(1235,1108011416777506927),(1238,3468235600881277681689),(1239,4501275802401184669725),(1240,508950193568473105),(1241,14362165343),(1242,106115221553213),(1243,14295892128),(1244,1026919683100868776),(1245,16309403879),(1246,1040455773166624934),(1247,37783285812534644101070910),(1248,37783433413511580320776254),(1250,1108003719121936534),(1252,562985691509030944),(1254,9298244511517264969932),(1255,100065759207481),(1256,16510673103),(1258,1139544862251253969),(1260,1085492869287567520),(1261,1089992070465749194),(1262,106114483200145),(1264,1139543762471190740),(1265,644062579161038879),(1266,13758603409),(1267,4888650045273050160951217225138208),(1268,38690127778218153081290807),(1269,16309428455),(1270,609138438827357851027225297031),(1272,3210026236888182112281),(1273,391843406298734606),(1274,3468253628474060939289),(1275,85772310077578),(1276,1040449725516931207),(1278,133605428011155),(1279,16510755023),(1280,1085498366040080493),(1281,38689795484596856615723040),(1282,544983389170819097),(1284,16175128759),(1286,69521204589672051770982583),(1287,131955220668523),(1289,819754099772031030),(1290,38689869474259875979255870),(1291,1135039612752437449),(1292,1135007169910759478),(1294,139104060350652),(1295,3210012709046534217745),(1296,139104597278893),(1297,9335160520411197382866),(1298,126456051982423),(1299,1139543762471190745),(1300,1085494518957662409),(1301,1085473625686147217),(1302,1085498367919333552),(1303,1139544311555875029),(1305,4612231017211802509404),(1306,9076870067985174831270),(1307,6825871803763126665248),(1308,14564368538),(1309,16980476092),(1311,16980312272),(1312,1085492869287542944),(1313,76171219038341188296474825),(1314,869296444452053046),(1317,1089992070465708237),(1318,4722884455657577889854),(1321,4722929499351238279228),(1323,8781582535272575656075),(1324,819750800968704143),(1325,1139516820946133137),(1326,1026942225639629000),(1327,1094493471136735379),(1328,9298244511517264969931),(1329,1040449725382910157),(1330,103916064104594),(1331,74660172408256897933033650),(1332,131953610055734),(1334,74357719596934552620556423),(1335,74357719601440901026996359),(1338,1139543762806735053),(1339,69520872399639044158505094),(1341,16309346511),(1343,8117544791213314670744),(1344,13959954589),(1345,8781483441235420299406),(1346,8966090515553747280019),(1347,120960171901073),(1348,106115020071065),(1350,7121294492848293650486),(1351,135805324026024),(1352,132506453778641),(1354,8892402629995650326701),(1356,113813010899089),(1357,8523422699330979070151),(1358,427877702755090464),(1359,927841582420713487),(1360,1139536064144801946),(1362,71939498959764629204025483),(1363,1139516820946280621),(1367,9076770979995400331402),(1368,1026940026146586778),(1371,3505174140419878133785),(1372,3505174138220519301142),(1373,98416425255046),(1374,9076892583233458716818),(1375,74357424376962983069401222),(1377,133605831139506),(1378,133605831139509),(1379,1094498968694866066),(1380,4612194960923368357905),(1382,9298249001915302977622),(1383,5608238076110458773536),(1384,8781438389294415822982),(1385,62871780364736984255660168),(1387,427872754617073686),(1391,4169256924873861890073),(1392,4501523500931586908202),(1393,1085495067438227601),(1394,8523422700980582056135),(1395,609139647826820308621220528262),(1396,864786796167815192),(1398,4612231017211601076286),(1399,1108011416844623974),(1400,126456051982451),(1401,9297816614570505543741),(1403,16040878279),(1406,9076870067985174356103),(1407,8523422700980447428758),(1408,4169459592354651783182),(1410,135255299866738),(1412,9335147001364501561498),(1413,1026939476189118621),(1414,1026939476525047968),(1416,1049465171377447046),(1417,1071953480082882726),(1418,1035947225669755014),(1419,7600707110803429654554),(1420,79170139185167),(1421,113259361722383),(1423,71939498793112749145948328),(1424,2914864812663677116438),(1425,396364601467789343),(1427,131951865233435),(1428,134156727894231),(1429,927847080649941007),(1430,8929021365024385925136),(1431,1089970077414260850),(1432,1026942225639727261),(1435,98967590600734),(1436,98967590600762),(1437,1085497266461483177),(1438,12214329375),(1439,1491007),(1440,12416393279),(1441,9335151511561802580140),(1442,589328979830607654717857292422),(1443,1085464278964977830),(1444,864790096045736000),(1447,9298244511517264707756),(1448,1071958427885191337),(1449,130854300344487),(1451,1099011915781652655),(1452,8892402627797969436848),(1453,16510673071),(1454,1040449725315334291),(1455,609139950058419345058776113286),(1457,106113676853264),(1458,16175194339),(1460,74660172466803693088850098),(1462,4612194984014454849553),(1463,9298253519265872683186),(1464,125358554357905),(1466,1139540463399272636),(1467,14832697374),(1468,15436013598),(1470,130854300278953),(1471,4464621031976145002543),(1472,138554640228553),(1473,7986896926),(1474,1085498917473812648),(1475,8892393607402695819432),(1476,1103502869280702668),(1477,111610900471954),(1478,1085492869287575764),(1479,16510754991),(1481,62264992867876677941059626),(1482,1139544860908757149),(1483,131957033476264),(1486,131955220668463),(1487,563016481593065532),(1488,16912441374),(1489,1085495067505451184),(1490,1071984816164249742),(1492,1112472676616028184),(1493,38689795687284129957158929),(1494,16309346479),(1496,869295345141883040),(1497,1080981022584717456),(1500,8892199938323725557814),(1501,125355064271002),(1502,8412706208841018761376),(1503,1026938926500774048),(1505,72542264296171569928200218),(1507,9076626847211648532614),(1508,7600923328665922953231),(1509,481917598943272974),(1510,125359158403287),(1511,941321049181347888),(1513,3209999211442194341917),(1515,10470252679),(1516,15435948090),(1518,7121289989249203282072),(1520,1139516820879220912),(1521,5132038958098465443771321981173928),(1522,1071987015254663334),(1528,4612231017210392829981),(1530,1089971173771354166),(1531,10201554968),(1532,132507124932784),(1535,133605160050823),(1540,16912490526),(1542,15435948062),(1543,1035941169831927838),(1544,118760209195161),(1546,106115221553305),(1547,106114684625049),(1548,10201063448),(1549,117657945497624),(1551,609138438569107941996858302662),(1553,810742502202146832),(1554,98967590600810),(1555,1103507265045233832),(1556,927840490828922958),(1557,549472143847800858),(1558,15435948079),(1560,73148424792893906021417120),(1561,481918149437243418),(1563,8892141388229699272872),(1564,8929151952371149299727),(1565,133056343490679),(1566,963853886832238615),(1567,517946396499173398),(1568,100059182391339),(1569,8781442908838975299719),(1570,963870386016215063),(1571,3947868970543292342289),(1572,138554572234864),(1573,1035926881885814886),(1574,1139516820879220896),(1576,1094500068206264470),(1577,391843957598109727),(1578,133605092892873),(1579,549472143847866394),(1580,4464621008332886630425),(1581,14362304598),(1582,3468280645673778593809),(1583,532543),(1584,133054732361806),(1585,4501275802401721540637),(1586,13825335343),(1587,16107184193),(1589,1026942225639252121),(1590,995414824928854044),(1591,869298093920878737),(1592,1103501220080320664),(1595,6752197464743073595422),(1596,6715425585332478287929),(1598,9076626847213930463347),(1599,74357719596934552620490887),(1601,126458199982199),(1605,8781582524825738797191),(1608,797205857883873312),(1609,810742502202245148),(1610,4722659249834733010976),(1611,562985691509096480),(1612,963856087935868955),(1613,1085498367919128721),(1614,4722915986902753198139),(1615,4722929497701635309627),(1616,4722659249833994739744),(1617,118761148645521),(1618,1026939473034977425),(1619,2914864813214439653390),(1620,1080962878159519856),(1621,9298244511517264814256),(1622,4612230989720387510304),(1623,475423985933294473692345532478),(1626,98967590600827),(1627,1982587),(1629,13825433678),(1630,36876185371726380062203933),(1631,1071983169514365133),(1632,1026934528185737369),(1634,1007736),(1635,1007646),(1638,138548935065647),(1640,23878572599384038466363409),(1642,2064507),(1643,12214820918),(1644,131948911910955),(1651,1135006073687965819),(1652,16913416315),(1653,117661569572942),(1654,131953610121328),(1656,3210089279036695240729),(1659,963869287847886967),(1660,117658214129692),(1662,131955757604976),(1665,26296424184570101287297041),(1667,1085473625417687185),(1669,963884682889658520),(1671,16107135088),(1673,15503843511),(1675,15436046438),(1680,135801967935574),(1681,15436013626),(1682,1022435325195247754),(1683,16242229367),(1685,990907380299702411),(1686,79172824096784),(1687,133050571612176),(1689,138546786983979),(1690,1080990362393010288),(1691,9076838534540707881110),(1692,69823878775441777262977166),(1695,9298244511517197738153),(1698,72543445311192783310225552),(1701,9297969755651815989363),(1702,126459206115447),(1704,1080990368768385136),(1705,1035945572509343772),(1708,927820696128970767),(1709,15503646895),(1710,355810211233259542),(1712,117657408823312),(1718,138548666654744),(1719,138548129783824),(1721,4612194984014454841361),(1724,3468253615279787155478),(1728,1026935077941280921),(1729,8892357585203887341721),(1730,1085492869287116953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2383728 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74085885b0c49 0x20c31085c70c12 0xcd41e280ad0126 0xfa422d80eb0672) (w 0x4541bc87dd07da 0x1dfc26084270aa6 0xd741b2856b0042 0x860d080e306ae)) (q (w 0x187c2e6825510f9 0x440008197082e 0x13ec1a1408382f2 0x20a067c775159a) (w 0x38c3e8835712aa 0x843fb87750342 0x20c1c484268107 0x20e01087f70eea))) (q (q (w 0x42e2dd84170b59 0x5f44678ab90b99 0x6ee20b8135025e 0x94c2e6898302f9) (w 0xe7427c83a504aa 0x8140dd80f3011a 0x40cb84170c3e 0x1fdc2a981790022)) (q (w 0x38c1b182eb0ec2 0x68401087d10106 0x20c010806907da 0xe3c0d080e306c6) (w 0xd8c2a983571206 0x843e8808301c6 0x27ac17340218342 0xe041f4830d12a2)))) (q (q (q (w 0x167c216821b0042 0xcec1a9894305ae 0x1a601083810a4a 0x1ff403488d70845) (w 0x841c083e90a4a 0x111446b845a80d3 0xe043fe83e900d2 0x306a034c0210a4a)) (q (w 0x954129817d0272 0x29ec010408382f2 0x1062046c0690eee 0x2de31780b716fe) (w 0x18b411c872f0c5d 0x1ddc2148083011a 0xf3403487750fee 0x258c4c4850a811b))) (q (q (w 0x119a071c7770a9a 0x3ce2bc858110be 0x161c29188230c59 0x18bc1be83e9066e) (w 0x2341a783630aa6 0x26cc3e887770042 0x23603487750fee 0x161c29188210c59)) (q (w 0x154c1be83e9066e 0x15f42b58423069e 0x12243fb87d10042 0x1ddc04688bf0c5e) (w 0x1a603489b30eea 0x156c1e686e90ee5 0x11144cd84230852 0x15e42b587f51286))))) (q (q (q (q (w 0x23c4010838100d2 0x1dfc292838107d2 0x1dda046c0690042 0x6ee04681a193fe) (w 0x38c259819d0c59 0x18bc04187770ad6 0x586467816081c7 0x38c18787731205)) (q (w 0x1ddc2bc856b0376 0x10a40418423079a 0x38e04687f700d2 0x26cc3e68bcb032d) (w 0x27f4285419d8396 0x6740f3806f027a 0x202c388807900ae 0x1534214887705f2))) (q (q (w 0x16142918cbf12aa 0x1dfc046877701c6 0x67603484230042 0x157c53380f71265) (w 0x148c1be85011472 0x18bc04188cc8377 0x153431681bb033a 0xf3407185850a46)) (q (w 0x8400884230852 0x2343fb877700d2 0xd5c4c0855281c7 0x38c0ddc363033b) (w 0x1a43bf808d0eee 0x1ba43fa40218042 0x28cc17340698856 0x841f98b81011b)))) (q (q (q (w 0x1f22071c3530676 0x273456b84b102c6 0xfec47a8913015a 0xfe41d088d50476) (w 0xb9c33a84470042 0xd4c27d83f31466 0xcec223802107f6 0x15ac42089588383)) (q (w 0x2341d080210af2 0x13ec07181c10b0a 0xb641fd835307e6 0xfe41d0833b07ee) (w 0x1a419487f50042 0x841fc83a111aa 0x12bc29b8bcc80d3 0x12bc29b847f011b))) (q (q (w 0x23520e0c3f707f2 0xf5c41582550cca 0x19a2175c0210022 0x19ac338866d1466) (w 0x31409c817d04a6 0xe0c1f08347002e 0xb6416f88e30786 0x704175842b037a)) (q (w 0xfe41fd83f30022 0xbae034802107ee 0x20ac3e982550cc9 0x10741eb83d5076a) (w 0x1c219ac5850022 0x20aa19bc13b06e2 0x94c12b86270172 0xf1400b833702fa)))))) (q (q (q (q (q (w 0x23e41a583e1062a 0xff41fd801105be 0x137c215824f0042 0xce601083f907f6) (w 0x94c4158cc102f9 0xd1418680a304aa 0x16141fb82d905be 0xcee1fc83fb0a52)) (q (w 0x95434781390bb9 0x5540ac866518f2 0x10ac19c833b02b6 0xbac2c28529066a) (w 0x1a401083f70022 0xf5436382d885d7 0x19641448ca0866b 0x203c2b586e70c0a))) (q (q (w 0x31409b813902fa 0xf8425b8347002e 0x238c1e18c1f0706 0x4436382d905be) (w 0x1a419583fd07f6 0xfdc19a842b022a 0xcda19cc02107f2 0xee219bc3fd07f6)) (q (w 0xbc24481e1136a 0x4ec03883370dbe 0x5c30480b910c6 0x1b641f08315078a) (w 0xb6416f83450696 0x14a433786c70dce 0xcd421583390b0a 0xfec1f9801105d6)))) (q (q (q (w 0x1a401083f707f2 0x6f446a42eb849e 0x841fc83fb07e6 0x2360108069011a) (w 0x4e40be880f0575 0xd1c00b80c5026e 0x307c1c183e1096e 0xb6416f88e30786)) (q (w 0x16042b581c10432 0xfe41fd83f30022 0x454175832b07ee 0x84034808d0856) (w 0x19c45fa8538837b 0x70600885790ad6 0xcdc40c82c31069 0xcd601083fb0022))) (q (q (w 0x64112890d159d 0x2adc344401982fa 0xcd40be80190c0e 0xff41fd83f31056) (w 0x8962c28021022a 0xf4c0be8af31539 0xbac0e082251982 0x11ac294842b022a)) (q (w 0x5c1fd8a6108ea 0xb7c1f083c50696 0xb6447c8315011a 0x841fb83f90a6e) (w 0x70603481bd0b0a 0x243403c8a010771 0x182405c8335027a 0x5c0e086e70c0a))))) (q (q (q (q (w 0xc5453083c508ea 0xb7c47c834b07c2 0xfec1f9853705b2 0x10ac1fe83f707f2) (w 0x16142948021011a 0x1b1a0e0c069037a 0x56c0aa8159121e 0x9e45cf8480844b)) (q (w 0xcd60f0818d058a 0xb1413c8a530901 0x15ac19a830b031e 0x2d44432433583c2) (w 0x1b4c21784850326 0x78419a86e50db6 0x1c4017815302a2 0xfcc2b9857d0276))) (q (q (w 0x10ac01083fd07f6 0x1b4c44b865a805f 0x1ac00c86890db6 0x4541fe802f027a) (w 0xfec11282d90856 0xfdc1fc856b07e6 0x5c02b8021061a 0x16141a283150696)) (q (w 0x52c23b830a8033 0xbe1e283d301a6 0xbc18680190145 0xc541a583c5002e) (w 0xb6416f834507c2 0xfec175822507ee 0x14a42c281c10ad6 0x234034842b037a)))) (q (q (q (w 0x1a1a00cc02107f2 0x1b6424483b9050e 0x6437386050dbe 0xff41fd83f30382) (w 0xe0416740198042 0x1692017c0210a4a 0x1a600c802f16ca 0x1a417386f10fe9)) (q (w 0x111c16d802f085a 0xb6446a876d05ca 0x1ff401083f707f2 0xbe00c85250702) (w 0x1ff446a890b05b1 0x6401785250702 0x6601083f707f2 0x94c415839b02f9))) (q (q (w 0x106c20f824f04aa 0xfdc1fc82d90606 0x9ec0718328805f 0x15ac3fa84fb005e) (w 0xd4c11d83290af2 0xb6447982e707f6 0xe8401083f707f2 0x8643af402f8032)) (q (w 0xbc1b183fb07e6 0xb62017c0190042 0x14941c08c550ffa 0xfdc1fc8019005e) (w 0x21c441540198042 0x15e42b583cd12aa 0x841fc87d102f2 0x105c2f5402f8032))))))) (q (q (q (q (q (q (w 0x6401083fd0bf2 0x23600c81a080d3 0x1f443af80830855 0x20e00c87770042) (w 0x15e42b588ed0c59 0x18bc01083fb019e 0x210422f40a38032 0x28c25982e102ba)) (q (w 0x33c017808d0106 0x1ddc1fd85790ad6 0xfdc1fc87d105b2 0x643fb80190042) (w 0x2e04414862e805f 0x1fdc29780cf1366 0xfcc00885730ad6 0x1f4416c83fb0eea))) (q (q (w 0x6401083f707f2 0x2554415402f805e 0x841fc82550106 0x20e00c81790fa2) (w 0x18b2051ca170471 0x28c31780f3119a 0x441e6895502c2 0x1ddc3af83fb02f2)) (q (w 0xfdc1fc87d105b2 0x643fb80830042 0xbc53d87768023 0x112c3e640a38032) (w 0xb6c171850b0152 0xb643bb81790afa 0x841fb83f90fa2 0x18bc316846d005e)))) (q (q (q (w 0x2dc0db40a98032 0x12dc02b842b0f9a 0xe1c0548345068e 0x18b410d859f07c2) (w 0x16044d984890146 0x1dd40bc83f70afa 0x843e8875f07f6 0x443fb802f0eee)) (q (w 0x4600c808d0c5e 0xfcc2b5883b032d 0x841fd80190eea 0xa1c0cb408d80d2) (w 0x841fd80190eea 0x6540cb406980d2 0x5e40f387cd1112 0xd7c02b89b30c5a))) (q (q (w 0x1614046848709a6 0x1f4416c875f07f6 0x643bb83f707f2 0xbc00885230042) (w 0x142c10589b88147 0x206c3e6806f03be 0x13e427a80a302fa 0x1e408580690aa2)) (q (w 0xc54046848709a6 0xbec23a873507c2 0x124c4ac835f022a 0x1dd41f985730ad6) (w 0xb643bb875f07f6 0x841fb83f90fa2 0x642c287f70106 0xbc00885230436))))) (q (q (q (q (w 0x18bc244808c8023 0x643ba89b30022 0x2f2a008c02107f6 0xdf44a1401980ba) (w 0x15c5e5402185ae 0x1a61e785d8805f 0xaea041c3e10845 0xf941a3408d939e)) (q (w 0x2a6572876c8147 0x20b205bc2f70785 0x33e16582c91032 0x13ca069c1951855) (w 0x23fc20940e396d2 0x27a2079c36d06d2 0x442c1410b8022 0x5f6431865e82f3))) (q (q (w 0x65e2c785890dc1 0x686507849d0da9 0x1b7a0dec195194d 0x16aa0e0c5890b16) (w 0x1a8a105c1210236 0x32ba10cc6ab0a22 0x45c30842258022 0x172a11dc5f50bae)) (q (w 0x444bd427b823e 0xb9e0ca869c859f 0x1a4a175cc9109a5 0x3272181c68b0946) (w 0x129c34843298022 0x144434843358d16 0x68435243378d32 0xdbc2154339941e)))) (q (q (q (w 0xd0e04a898c8677 0xd16366851f0cd5 0x9ea0cbc1970dcd 0x1444366427b8236) (w 0xdc6132869e86a7 0xdbc1c4c1370855 0x1a2c2c886aa8737 0x1f046338694873b)) (q (w 0xe9651b84fe8743 0x9f2086c0110219 0xd4c36f43b583d2 0xee613f8c9486a7) (w 0x1a9a1ddcd4d0d8d 0x1b521e4c6ab0b1e 0x18721e9c6d90b1e 0x135a1f2c6210b1e))) (q (q (w 0x4ec19d441783da 0x10661ea87668677 0x1a52216c25313cd 0x164434d44458e2e) (w 0x17aa223c7bb0dce 0x8ec13d85cd024a 0x8ee1518a02824b 0x17a20cbc1c1032d)) (q (w 0x1a6c370867115be 0x16fc0b185b28383 0x43e008810e84f7 0x43a225c5150d8d) (w 0x72c5c9445b81d6 0x119e00889ac88bf 0x1cc223ac01112d5 0x49c2d6447f8022)))))) (q (q (q (q (q (w 0x1aaa240c20b0bd6 0x146c37144859176 0x143c33744898a2a 0x1b62249c4890cda) (w 0x44225fc6ab0946 0x441d341118022 0x44e0088112874f 0xeb21d5c0110755)) (q (w 0x441d443ad8022 0xcbe008832e8753 0xcb2198c0110661 0x44381432d8022) (w 0x137e0088aec89bb 0x2702285c01112b9 0x44212451f8022 0x14e60088a4c884b))) (q (q (w 0x193a2b5c0111429 0x444fa45738022 0x15f600889be8af3 0x226a2c0c011193d) (w 0x4462e45838022 0x18b600889688c4b 0x259a317c0111295 0x4438246478022)) (q (w 0x9d600882748c9f 0x22a32ac0111af1 0x44042408b8022 0x4600888c2810b) (w 0x43a32cc56d1269 0x584306465b81da 0x159c1d34161988a 0x19d61bb83a68cc7)))) (q (q (q (w 0x105a33dc3770751 0x4742db4417891e 0xcb6186832c891f 0x176c2e689290ba5) (w 0x1a96186832e8d3f 0xeae2b382dd0755 0x39e5a380e70389 0x1094374c0590221)) (q (w 0x1bfe43d86188de3 0x1c062b685690369 0x5aa381c12b0c05 0x474088416b871a) (w 0x109a383c05b0e0b 0x1d1c212470b91fe 0x1c5e1fe84268e27 0x442397cd5b0849))) (q (q (w 0x8ec397473180ae 0x1cbe02b84dc8477 0x1aa23a7c3fd0c05 0x180c17480ed12b6) (w 0x143409780bf138a 0x1a5c0908d270af6 0x19b42b382350116 0x1d66342861f0912)) (q (w 0x251413480731505 0x1cb410b80050012 0x5bc27f824d10fe 0x1be432b424d896a) (w 0x484693850d049a 0x1a5c2f282570c3e 0x19b42b382350116 0x93669786e30912))))) (q (q (q (q (w 0x1aa402b831511cd 0x30431681110b46 0x93612680ad0186 0x484693857b0eb2) (w 0x8d404586971a5e 0x187c244866d0ace 0x109c0b583c68e5b 0x9320b5c0bf07ae)) (q (w 0x34bc0908d270af6 0x159c11a808b0d2e 0x5ac30f84890cda 0x349c28686c50e5a) (w 0x936244866d046a 0x1434362813702d5 0x122433682351a4e 0x19c1a5416b849a))) (q (q (w 0x1224504866c849b 0x1c54389472d9a4e 0x187c08f8d270af6 0x8d4045869704ae) (w 0x1b8c244866d0ace 0x1cb436e816b0bca 0x1226101842a82d7 0x1372389c0c30fe1)) (q (w 0x244083472d815a 0xc00480c68123 0x1d662468a94820f 0x5e23b5c18f165d) (w 0x5ac0bc4771893e 0x1dde25581788eeb 0x22bc597477b8d52 0x3ee148828d01f6)))) (q (q (q (w 0x98e1328263165d 0x38607086ed0111 0x5e2132c0570225 0xcec201479b8b1e) (w 0x3f404047ad884e 0x20620183070836 0x195c15880630225 0x4540d986a918de)) (q (w 0x3ec0c68b2e81fb 0x3ac04080fd051a 0x20636281150f5a 0x27c40b80230b45) (w 0xa3459782110302 0x40c082804b00fa 0x10a45b883970716 0x19b446a86b9079a))) (q (q (w 0x1eb4371858f0116 0x8e36289e5022a 0x8a025c7710cad 0x32440c808107fa) (w 0x1ae4058858f0116 0x1b8c2f2861f11aa 0x1b144f281150f5a 0x21c1838d0a8047)) (q (w 0x8c36e81f506e6 0x279408a87ad11aa 0x277424a40238d8a 0x10a4182840f09ae) (w 0x1f60fa83731a16 0x2a02040c0eb0225 0x20408140fb822a 0x2dc403b86ed072e)))))))) (q (q (q (q (q (q (q (w 0x2c4011805701f6 0x22c59e85e50d72 0x235403e86dd0b1e 0x1b144f287ad0dc6) (w 0x1dd2011c61f022a 0x1de37186dd0b1e 0x163c0458b3d19d2 0x127452d86e30dba)) (q (w 0x2a0436e83650d52 0x1eb446a807d0046 0x45436289e50c3e 0x12e019804a8047) (w 0x8c2e2811d0c3d 0x125c0bc40238bca 0x3ee0b5877a80fb 0x187a07ec58f0dc5))) (q (q (w 0x10a2011c0230c6e 0xa7c362810591fe 0x1b140798023022a 0x1b8a079c023022a) (w 0x12740bc41138f36 0x12640bc418d8d52 0x10a41ab80fa872f 0x74407f8ce901f7)) (q (w 0x1b8c15886030b1e 0x255432b80df0232 0x30440f081890b8a 0x8c362815303de) (w 0xb2c30f80f30dba 0x12a06fc115058e 0x33a408c858b165a 0xa3c34286030dca)))) (q (q (q (w 0x69406f8b2f051a 0x4540b582cb058e 0x187c07986dd0566 0x171408c86028097) (w 0x45415e81eb064a 0x364362895504c6 0x38410a40df8046 0xa4430181190b8a)) (q (w 0x37406f82c90356 0x187c08a86c501b2 0x376011804b04c6 0x4642e28ca30319) (w 0xa4c1488ce90c06 0x37e30f811502d6 0x7ac2e281190e9d 0x37421380df0592))) (q (q (w 0x2d0413186e30b1e 0x1b7401181150096 0x402025c61f01e6 0x46402c86030102) (w 0x7ac0d386570b8a 0x2b430f82bd03ba 0x12c06882631682 0x1fa040c023022a)) (q (w 0x3b408c85c504ca 0x6ac14886850c06 0x98c06b80810592 0x187c01181151682) (w 0x5e2025c04b015a 0xac424f828f19d2 0x3f40f78657165e 0x180c08c85c5165a))))) (q (q (q (q (w 0x3cc36e82b302d6 0xb2c16381a50c3e 0x3ea03fc1150096 0x162c4aa8657081a) (w 0x1b940198c1103c2 0xa543428ce9165e 0xb1c0d2807f1512 0x454362804b0596)) (q (w 0x8e07986dd0046 0x8c34b81270e9d 0x46c381404b8b8a 0x12c01186970c3e) (w 0x1b1410a404b8d8a 0x48430f404b8096 0x8c34b804b0b8a 0x179408f861e8097))) (q (q (w 0x8e01186970096 0x1b1446a831d144d 0x1fe151862e8097 0xcca01ac3070069) (w 0x24940bc408180c6 0x1fe24f807e81a3 0x35e3ed849f0a61 0x19ca06ec11d0bad)) (q (w 0x6ac04440df8066 0x159426d40e1834a 0x15b445a40f38ace 0x3fe19683e881f7) (w 0x19ca080c1e915a5 0xe82093c6870b22 0x2d120c4c4470c96 0x6640cd800300da)))) (q (q (q (w 0x6661b18536831b 0x81449441a7895e 0xb6c0b083ac8357 0x229c036804883d7) (w 0x10a2024c31512ca 0x111c1fd82ff027a 0x1a4a131c18907ba 0x49a132c6d90b22)) (q (w 0x72c2b684251796 0x2d22183c0570547 0xfb2196c98b0b22 0xa5c0a780ef0122) (w 0xc1c0f1806f065a 0x202c1fd826304ca 0xbe416a82d30e22 0x133c246803b062a))) (q (q (w 0x111c17f84af060a 0x12bc4b981890742 0xb4c16a82f90742 0x3dc09e403b8312) (w 0x157c1b1842912aa 0xe2c5508767072a 0x69c0c4830f05b2 0xee1d084470076)) (q (w 0x5340a5814f0659 0xfec31d854d12c6 0xec1d084af06c6 0x16442eb403b888e) (w 0x10bc07940918bce 0xf7c03c8d3881e7 0xb4416b848b170e 0x1e43884189906e)))))) (q (q (q (q (q (w 0xb6413e82f900f3 0x40421241a78966 0xfa40d7830d0906 0x242080c4871322) (w 0xe2c0bb84ed0cb2 0x62446a81a705a6 0x111c3bf83a10f7a 0x10a409b81150846)) (q (w 0x54c01a40918076 0x49c14d8bd70202 0xec09b81330ada 0x157c132891f091a) (w 0x1dfc2148aa1072a 0x111c211838b05a6 0x1e440540358742 0x52401a83df05f2))) (q (q (w 0x111c3bf83a1095e 0xec21481370846 0xd9401d40358122 0x1e63df868c8077) (w 0xec22383fb0069 0xee1c98652806b 0xda420d80351285 0x16443638a408123)) (q (w 0xdb4223854b0f86 0x40620d84210976 0x246080838b0121 0x13d4279843501c5) (w 0xd416b803a81c7 0x4064e7817c8077 0x2354093c3fb1029 0xcb20bec035088e)))) (q (q (q (w 0x6260ad815502b2 0x197a0d3c40b14e9 0x5f20d7c66f0b22 0xec2238189034e) (w 0x113407b829a82fb 0x244214803b07be 0x54422385611132 0xc140be844308f2)) (q (w 0x6bc05a83aa84c7 0x35403c87bd0fb2 0x63c0c2826307ae 0x111c221887708f2) (w 0xd41ce803b079a 0xc1404884290312 0x1b442c8869084c7 0x11cc3ac832c84fb))) (q (q (w 0x244131827d095a 0x98e22385611132 0x9f42b481b7035d 0xcb40f980351792) (w 0x111c44c8561034a 0x72c2b684b1084a 0x98c26784ad09ae 0x4443de41af8122)) (q (w 0x4540d7824b015a 0x61c0bf85850852 0xcb40f980351792 0x111c44c8561034a) (w 0x133c258842509ae 0x6be2b6809104c6 0xa8a0dbc86d0f79 0x7cc0d785911ab2))))) (q (q (q (q (w 0x12c40d28425065a 0x158413184cf09ae 0x111c01a856d1132 0x1ef20d2c2650122) (w 0x6be01a839d00c6 0x10a408a856d036d 0x179c46a80790122 0x122c0d7818912aa)) (q (w 0x15b42128447034a 0x175c59581b6835f 0x15b421281af0b22 0x2442148115006a) (w 0x122c46a807912aa 0x2460c48447034a 0xddc5d6841504f9 0xcb4281821d01c6))) (q (q (w 0x244258880b03c6 0x122c46a82d900f2 0xf342b381a5091a 0xd41ce84470076) (w 0x111c1fd817d0312 0x1e608f8cf08077 0x109a01dc03b0741 0x1a92048c40f0266)) (q (w 0x1d4c016417d80b6 0x69618c8942805b 0x16da0d7c3fb1719 0x116a0dbc5c70b22) (w 0xb42b687bd022a 0xe84223803b0312 0x7cc35283ee83e7 0xb420f834f0ad2)))) (q (q (q (w 0x6241d084470076 0x626223803b147e 0x16c0db8373147d 0xec22387bd0312) (w 0xd41ce403b8742 0x16408740358076 0x62601a81788077 0x6de019854702f1)) (q (w 0x5e20f9c11f0541 0x165c0bc424b8b16 0xfc0394263806a 0x5e2132c80502ca) (w 0x1c8c0bc427d8a1a 0x1aec2c48084852f 0x5dc00082010d7a 0x22c0004085822a))) (q (q (w 0x1aec52086b70b1e 0x45435883db18da 0x484346871701ea 0x2142dd81150c2a) (w 0x17e408c861481eb 0x3d604285bb01ea 0x3d42ed811d0c29 0x3612042c0850b76)) (q (w 0x1d2a07ac29f0806 0x1352013c0270176 0xbc2100c473095a 0x15040bc401b8036) (w 0xa8e2a0824a8543 0xd241a5830f1535 0xf741cd42f186b6 0xcb610a8767060f))))))) (q (q (q (q (q (q (w 0x24e4010891b05b1 0xa8a1cdc1b30276 0xcf423142a38932 0x2d6219ec1c71746) (w 0xe763b3840708e2 0x71c23182f70035 0x12c423981670402 0xbde22889d08037)) (q (w 0x251a07ac12f01e9 0x12940bc43a184a6 0xd8220dc5410757 0xfec33843618952) (w 0x1972217c66f0b12 0x79c49886451796 0xb64405860d0396 0x19940d988bf072a))) (q (q (w 0x122c33480350b0a 0x10bc2af858f0cd6 0x10d633785890ce2 0x16cc02e87270cb9) (w 0x72c0f381f50c8a 0xaac16244478cd2 0x157c21a8661088e 0x15b42b4848b085e)) (q (w 0x163c33585890ce2 0x19c451d80350cde 0x1832155c66f0b12 0xb2c2d9811519a2) (w 0x2cec0c783730cc2 0x17c42c284d109a6 0xa4c509865d027e 0x19c4155828f1772)))) (q (q (q (w 0x19bc2c785890cd6 0x1832217c56d006a 0x14bc00d8645197a 0x23cc1be837902ba) (w 0x4fc2f885650cca 0x9e44a186690cba 0x284c217848b0ab2 0xaac1478bb90526)) (q (w 0x163c2c4866b0ce2 0xf7a00dc0350cde 0x108c1c5880b11aa 0x161433289430036) (w 0x2ee41498a13182e 0x19ac2458035051e 0x19c421785590b1e 0x6e155866f0b12))) (q (q (w 0x2f9418684830c89 0x23541008185132a 0x22fc1b18ba31016 0x121c24585590036) (w 0x2ee45098669085e 0xaac14782930cba 0x163c2c4866b0ce2 0x16143378665006a)) (q (w 0xb6447f86528037 0x16141b68a428557 0x16cc66885f0885f 0x45409d81350c1a) (w 0x111e019865c886b 0x43a226c8d5117d 0x114601982cb022a 0x1614291815d08c5))))) (q (q (q (q (w 0x118e159818888b7 0xcc2241c2030851 0xbe452e4331869e 0x1c1a26dc3490696) (w 0xd2276c56d0162 0x9e4615454d9232 0xfa45c583ec8b77 0x18be29587928bb7)) (q (w 0x18de62f811b1101 0x169a31dc11f0221 0x19ca32cc0c10186 0x23ba352c68704a6) (w 0x1ac66518215060e 0x19b430f802313e5 0x1c1e1c08c3a8e07 0x15660d685590929))) (q (q (w 0x1c460a8848d1001 0x2b405a87370d71 0x162437147278d8a 0x6d62b881b48e6f) (w 0x18c0da826d0e99 0xabc3c441b58aca 0x22401b805484db 0x7540da4055810e)) (q (w 0x32dc1cb40878066 0x1a14019816b0dae 0x6d650286e28113 0x171430f802312b5) (w 0xde446a82d90676 0xabe07586a90d8a 0x15b4136808b0cd9 0xabc0be83ee8e97)))) (q (q (q (w 0xd3c2e2849d0e96 0x2e34211833b0dba 0x1aa436288d505b2 0x5f61bc861f07f6) (w 0xfec16b899d13c1 0x22c233866c855f 0x4d4075858f0c06 0x179421c83ef0dba)) (q (w 0x130402586e3034e 0x187c36282af07ae 0x5f41f4404b87f6 0x2502157c04b07f6) (w 0xfb2157c2af0096 0xfec02582af02fa 0x17940da861e8097 0x1ae41fd84270272))) (q (q (w 0x49a0bec3770096 0x250c025817d0716 0x39601480e48097 0x34da07fc2dd01fd) (w 0x2ec13b417d8a52 0x80e3768202836b 0x5e213bc2b10221 0x1cfc2df42af8c7a)) (q (w 0x119e01a86910c32 0x5e231ec5110c9d 0x150c369464f9a4e 0x794165474f8cfe) (w 0xc5456847598276 0x1e2600189768ef7 0x12dc02187e312ed 0x165c0458b3e8f27)))))) (q (q (q (q (q (w 0x1eee0bc87ad8ada 0x1ef61a683190695 0x16ac2e58d030bf1 0x5fc37e45ab8bd6) (w 0x2c6c32d417f8596 0x17de09a85f70c26 0x1bf6654858f1315 0x4ec3ea8c4d047a)) (q (w 0x1f0604587bf832e 0x65a3e1c5530871 0xb5c1ca83931206 0x5540cb87610f86) (w 0x109443580d68727 0x12dc2ce81ce81af 0x21ac29841cf84ba 0x3482298c1cf084a))) (q (q (w 0x18840768531143e 0x179c1c981350c0a 0x163c34385c71306 0xe4e0cb81550ad2) (w 0xb140c98b270b75 0x2ec40f081c3026a 0x1bc42c2825d02ca 0x1a0c2b2811d0162)) (q (w 0x260c2f1852d0d6e 0x170c1f28155032e 0x20bc16541658726 0x4d432d86008a63) (w 0x47402c85310b77 0xf4c212819507ca 0x260c2f18165039e 0x65c1c986830b86)))) (q (q (q (w 0x1eb40aa825d0792 0x5963e0808b0ad2 0x47402c85bb0d05 0x1b0c0cb89830bc6) (w 0x336414980591062 0x10942b48ca90b86 0x171a0e7c19703f6 0x35e0e7858f01ae)) (q (w 0x73e09a822703a1 0x35e1f287b501ad 0x179c091893f0c41 0x171c69086051306) (w 0x73c2c786870d8e 0x7460cb80d70a4e 0x1b0c0cb898304e9 0x18044c185e30246))) (q (q (w 0x73c0e886c30b86 0x65c06b852d0a4e 0x1f0404587ad0792 0x162432140d782ca) (w 0x196c2d541659316 0x7ee4ff80d683a3 0xd241a582e30451 0xbd2113c4af06c6)) (q (w 0x12bc1a5822706be 0x1cdc372422786c6 0x4440e8817a84eb 0x4e409a8c0902f7) (w 0x15c21281150276 0x74411c874483a3 0x14ac0458363044e 0x35c3d681fb0a5a))))) (q (q (q (q (w 0x7ee57e807083a3 0xd2c17d8d1308f1 0xd040d987ce844f 0x6cc0fd423987f6) (w 0xbec547876708f2 0x2c11382390e6a 0x8b4269848d000e 0xd8c29b859d02ba)) (q (w 0x2e12e8259095e 0xd8c00582c30871 0x7ee1b184388017 0x27fc2968c710abd) (w 0x23143e742278582 0x11e451c818517ae 0x122c68988d505b2 0x22fc113822d09a6))) (q (q (w 0x260c2ce81cf0ece 0x2c25783630a6e 0x176a005c1fb0276 0x1f3c2af80051156) (w 0x202c1ea82f90582 0x4ec1b184af083a 0x73c0fd800b0c96 0x35c25781d10b3a)) (q (w 0x45409d85f68017 0x2c33b87ad084a 0x1f1c6268c2883a3 0x2c06b81d10ea2) (w 0x89e2c486aa83a3 0x74435682398116 0x22dc132400b8016 0x2a9c5f08b1f100a)))) (q (q (q (w 0x1edc3ac82390d5a 0x2c25881e717f2 0x2bf403941d181ae 0x14ac0e3803f02ba) (w 0x167438883d90276 0x2c7c356848d0f8e 0x74412c825d0472 0x2c25881e717f2)) (q (w 0x8fc4ff41d181ae 0x96412e8b1f0fe6 0x8e625881e717f2 0xa0a11fcaa717c5) (w 0x12c40f38bf902a6 0x54c11f883482a7 0x356c1b184d3035a 0x2fe40e882390f6e))) (q (q (w 0x35c00581e70962 0x35e0fc86128017 0x15820a9c6e90b6d 0x100452541d1863a) (w 0x250c1c7881483f3 0x1abc5ac423994ea 0xfec46a8b8c847f 0x984121426586f2)) (q (w 0x22a0b4c0bb02d2 0x130461842438aca 0xb0e2138439072a 0x161a17dc4af12e5) (w 0x16c2e3434188ae 0xe0422c821a8727 0x15bc1d443d99586 0x14ec66244018162))))))))) (q (q (q (q (q (q (q (q (w 0x10041bb84f309f2 0x32dc293856f0aca 0x1d9c0b94457998e 0x86c0a382e905ca) (w 0x297c5ff876d0876 0x335465b8ac30702 0x12e412b845688b3 0x1eac6628bf718b6)) (q (w 0xf343b944578486 0x115c1c0845909e6 0x331412187ab04ae 0x32dc293856f0aca) (w 0xdf4279424397ee 0x9343e744578a02 0x86c1a08244849b 0x16d21a0ccb70a4e))) (q (q (w 0x154c4a144598f8a 0x240c21184e70983 0x10ec65b82d107ba 0x82c4a344e787f6) (w 0x12442b082790532 0x82e1fd843b05b2 0x82c1ee8b8d09cd 0x10ec2ba83fb065a)) (q (w 0x1eac130825b196a 0x115c1a0824f04be 0x90c6628cb70a4e 0x23b2105ccd5198e) (w 0x91c6878d17049e 0x15bc2b28b8f0c5e 0x149c27884f9198a 0x1c6212fccb70416)))) (q (q (q (w 0x108a130c56f0aca 0x9841e683a30662 0x33542b8806307f6 0x13c427c8cc5198e) (w 0x82c5618c5b0a4e 0x2b412f8425196e 0x36c12342618aea 0xfec2a987650846)) (q (w 0x2b413083319976 0x90c22b84f10882 0x32dc105852719aa 0x9845908cc684c3) (w 0xcc42ba825f084a 0x110466a84570486 0x32dc105852709e2 0x108c06a843884bf))) (q (q (w 0x116206accd507f6 0x154c5b88cbb0c5a 0x15d4130825f01aa 0x335422b8243198e) (w 0x149c10584f10882 0x4843d540d5996e 0x15945b8808b08b2 0x110406a81150872)) (q (w 0x331c22b820b09e2 0x35665b852719aa 0x12f41bb8b230001 0x335c65b870f0f02) (w 0xfec3bf8427079a 0xf44071420b99aa 0x335465b850106fa 0x90c1058cc68487))))) (q (q (q (q (w 0x33541fd842701aa 0x90e1bb89428417 0x97e2f985490bfd 0x335421c81150415) (w 0x4642db4261822a 0xcc624085f50c22 0x31da0d0c32b0341 0x14b438943418176)) (q (w 0xf763df80348747 0x34fa22bc2d71301 0x96c49b4481895a 0x124625b8a5684b7) (w 0x8b2273c0050c69 0xab41b0422d895e 0xa9615289f086c3 0x196a040c4ab0101))) (q (q (w 0xcc41e44f18066 0x5ce3ee81728a63 0x1ac2024c4b70091 0x2fe41014571826e) (w 0x15d629b89588407 0x2dd229bc5371049 0x37c00845ab8f3a 0x39e25880e68023)) (q (w 0x1ba20dec0330379 0x12b41ce42b18562 0x16ee01e8792873b 0x14f2126c0030499) (w 0x12bc48b45f78b1e 0x1abe25888948c6b 0x89211dc5930475 0x15ec2994225806a)))) (q (q (q (w 0x164e01987088a67 0x5e21d2c0330749 0xd415c45918b22 0x149418d46b18566) (w 0x18f62c7863c8637 0x1aca008c0350021 0x48423a46b38a52 0x16ee00185ba88eb)) (q (w 0x14ca112c0df0449 0x286433445338aee 0x1c2637485c08de3 0x82e66a820b0871) (w 0x25e2387c3fb19a9 0x335c3878cc704c2 0x4e425c867b01aa 0x82c66b8cc7016a))) (q (q (w 0x9861cf80d50ade 0x32ea1e7c3cf0801 0xf34211855308ea 0x2fdc09b84590752) (w 0xfec105877f079e 0x32dc2b7837706fa 0x335c66380b519aa 0x4de13087ab01aa)) (q (w 0xfa421183190981 0x140422083cd07f6 0x33541cf813701c6 0x38c27c853b196e) (w 0x15bc2b28253026e 0x9843d5839f196e 0x4de66280d519ae 0x1832105c4b31285)))))) (q (q (q (q (q (w 0x67421142619106 0xe043bc43cf917e 0x4292856f0aca 0x100665b80d5026e) (w 0x221c1898093028d 0x86c17280a91542 0x2b0c5ff876d078e 0x1ea466a831b0702)) (q (w 0x35409b80010a4a 0xb9620083cd196e 0xb9406a825319ad 0x5cc4fb83ec85cb) (w 0x82a18dc2950aae 0xfec1c084bd03a2 0x161c22a83cb0636 0x2b0c279821b0f56))) (q (q (w 0x149466a82e50702 0x32dc06a81370002 0x34e455740d5998a 0x26f457e82e90006) (w 0xcec58c41d182ea 0xb9609a84268417 0xfec1f683770cc5 0x3ac4048c9905ba)) (q (w 0x101411c855e8637 0x90c33143c7852a 0x19e433f83fb05ba 0xfec02542438656) (w 0xc6e18d84508097 0x2c6418d80f30c31 0xb0426282830ae6 0xb421182bf0276)))) (q (q (q (w 0x1dfc2838a090016 0xe2c2af855b051e 0x250c11c881506ee 0x69c121832b078e) (w 0xfec005808b1412 0x69c005832b0096 0xb7433a89428487 0x90c35a86cb07f6)) (q (w 0x69c504808b0ace 0x1142121c00b0656 0xc6e2fc861501da 0x90c3f280f30b61) (w 0x12c09c83771412 0xcac0d389430116 0x19e2025c3fb0016 0x159c20a40f38636))) (q (q (w 0x186450285de8487 0x12c29a80f30486 0x131414185730eaa 0x108c14782bf0582) (w 0x8e41c5855f0ab6 0x141c504808b024e 0x250c1bb877f039e 0x2c19581a707f6)) (q (w 0x49c1c5802d0272 0xfec3bf894304ca 0x12e0d3800b0656 0x1074604820b09e1) (w 0x60c3ae40f3822a 0x60c15e84d68307 0x3cc2158305085e 0x15b4212800b0ab2))))) (q (q (q (q (w 0x22c0cb82851702 0x9640f681648307 0x3cc0cb82c70592 0xa1434480f38306) (w 0x181c2b684250016 0x1b2416c8a9107fa 0x65c2c483f907ee 0x3ea0c1c08b07f6)) (q (w 0x13b435d40fb8b12 0x1a1c14280f2839f 0x1b1c30282d91522 0x15b400584250306) (w 0x65c1fc83fd07ee 0x1eda079c08b07f6 0x68c2ac8b4716a6 0x8fc5c08a2d106a))) (q (q (w 0x2fe41fc83f711fe 0x65c07984b103ce 0x3ea079c08b07f6 0x3ee08a81390276) (w 0x9d40ff837709c1 0x96456289970bb6 0x1aec27381351316 0x86c36c8b8f0656)) (q (w 0x171c36884ed1a42 0x4e42f38c090276 0x65c504800b01e6 0xa1423c84170116) (w 0x1b1c21188d507aa 0x171c27686bb026a 0x4e42f38c090276 0x22c0cb8a0901e6)))) (q (q (q (w 0x10841e041838016 0x34840c188f306da 0xcac50484ed0d76 0x179c36381970016) (w 0x171c0458c090272 0xcac15541838276 0xb5c48d84270016 0x22c0cb81831482)) (q (w 0x65a0c1c6c701e6 0x3ea0d1c08b1412 0x2e3421382d3141a 0x1624364800b0656) (w 0xf6c27685e881f7 0x1b244ec8a410d7a 0x82c1b985c88417 0x196c303420b8852))) (q (q (w 0x16c08a8689026a 0x3ec105813b0b92 0x162407981970346 0x22c2b6800b0306) (w 0x22c0c185890c46 0x1094031817a81f7 0x181407686868307 0x170a0d1cb270b1e)) (q (w 0x256c105c5c70b1e 0x22c2b6800b0346 0x68e09d8135022a 0x176c4a1879114e9) (w 0x171c13281ce8473 0x22c02581a70bce 0x86c11c81390efe 0x4d409d81a31412))))))) (q (q (q (q (q (q (w 0x2c19580f301f6 0xe045c78182839f 0x86c11c81cf0a4e 0x4d409d81a31412) (w 0x2c19581150272 0x3cc07d808b0ada 0x29041b486528307 0x9120d1c4390efe)) (q (w 0x156c293817f0a12 0x1e143c0825d1762 0xdd45d986fd0646 0x313448d81a307ba) (w 0xcac21c8769084e 0x3cc07d808b0016 0xf3460783a682ff 0xe041bb8b8d0c2a))) (q (q (w 0x86c02582390042 0x60c31083e51412 0x3ec3bf817f026a 0xcac045856701e6) (w 0x16242e3400b8016 0x1624344404b8b92 0x1c7c0bc408b8d0e 0x18142c7860081e7)) (q (w 0x1a0c2c7868681f7 0x60e09d872082ff 0x73e30c851d0c29 0x8e606180c10299) (w 0x1ca121c0af04ed 0x3572039c0050012 0x9843104245815e 0x976352865c84b3)))) (q (q (q (w 0x98634a82530dbd 0x22342f142658cd6 0x18740ed85ac8507 0xa2434442858c22) (w 0x2e52155c7eb0be6 0xc543be42bd8a06 0x126406f81888637 0x126c34843758d2a)) (q (w 0x151c33643a78d2a 0x2c00043c18cba 0x95c310417782ee 0xfd447c43c78b9a) (w 0xf7625782df10ea 0x186430e863d0c41 0x85418388fe87eb 0x297220ac6170803))) (q (q (w 0x2a646518215060e 0x4161838104882f 0x10765b883731291 0x103c048891b1145) (w 0x23541b2841c8123 0x207a20ec9e5177e 0x1264340442f851e 0x17ec3b344518d06)) (q (w 0x1f1c1054475881e 0x4642ff423d847a 0xac02a44c18b82 0xedc0bd402b83de) (w 0x197c09085b280ab 0x7be1a88baa82f7 0x1d8c1a580410d65 0x1a2a262c5290e1a))))) (q (q (q (q (w 0x145af40d781ae 0x13b602c84f089c3 0x14062bd81210075 0x1d6a030c41100c1) (w 0x1b3205cc0b9017a 0x1b4c365835f109e 0x170c090861c817b 0x5ec30644118d2a)) (q (w 0x16dc07a80dc82f7 0x16f407a40dd8d1e 0x37408f81210b52 0x140e2598a6e81bb) (w 0x2c283c5130d31 0xeaa29ac00b0d1a 0x151e34980350f5a 0x922abc00b0f56))) (q (q (w 0x1eb42ab84250ede 0x96005875b0656 0x155e259852b14d9 0x177a012c5350049) (w 0x1f6229ac5e10942 0x7c2acc98911ee 0x5c2ac457b868e 0x14ac28145598af6)) (q (w 0xc0b6833e8af7 0x1394369416d80de 0x93c218433f8cfe 0x16c600b885089cb) (w 0x248c0b485270425 0xb3430d4169800a 0xb3625b8c8a8427 0x16f6257859d196d)))) (q (q (q (w 0x2c2416c83e71445 0x8240b48cb487cf 0x12e22fcccb701aa 0x2fda25cc3cd0746) (w 0x1eac66385f918b2 0x16f46878cc50016 0x95c25c85f68bf3 0x2c3d5856f17ee)) (q (w 0x16f46878cc508da 0xb342fc842488db 0x5a423642cd8f5a 0xb340c5857b1a2e) (w 0x32dc06a8209196a 0x345c460850282d3 0x2fdc25c825708da 0x1eac293856f006a))) (q (q (w 0x62e65b8cc50016 0x39451084050155 0x139416980bb000a 0x13a422c8cc70242) (w 0x155c176847b172e 0x335410485270a06 0x10940ea816902a2 0x2c3d587ad02da)) (q (w 0x16f465b80d51a1e 0xa418540ab8316 0x1d9c1e7402985c6 0x32dc0ac8cd50052) (w 0x54405584770316 0x1d92072c5bd02d2 0x67407242cd81b6 0x5a40ac8cd5059a)))))) (q (q (q (q (q (w 0x3962de8cb70316 0xb3666a819d196d 0xa42ac830f07cd 0x11dc10d8527059a) (w 0x3942de80ab02a2 0x33540b481590316 0xc3c4aa4029996e 0x5640c580e50ab2)) (q (w 0x5640ce802902d2 0x16f465b8cd502d2 0x2ae06188fc8053 0xa4315820d01a9) (w 0x14242304029996e 0x3c406a8cd50412 0xc5400583e907de 0xa60148cb70e1e))) (q (q (w 0x1a3c30b811b0bf5 0x46e08d85ec81cb 0x39419885710249 0x1d6a0c5c00b02d3) (w 0xc1c385411b8236 0x826287857c833b 0x824166c4990bfd 0x211c21342098c0a)) (q (w 0x16940b542e38852 0x8ac29080010a36 0x744f642ed895a 0xc2e4de817514b2) (w 0xbb41e7c22b0e49 0x2de05b899285db 0x74657784b303a1 0x3614682910019)))) (q (q (q (w 0x262a1f3c52509c1 0x11861658839031e 0x126466280330495 0x1072125c6870db2) (w 0x14942c9441d8266 0x15240058699006a 0x188408680ad0db2 0xd4327800b0b2e)) (q (w 0x2c2cb86d10942 0xe4a236c6d90a92 0x167425b86ab083a 0x1a64363827f0c0a) (w 0x219c2cf43938016 0x3b430283811256 0xe4c087447781d6 0x11b400585970c42))) (q (q (w 0x14b4310821b08ee 0x11b613a81788727 0x244047804f1685 0x103c21489e516e2) (w 0x23e3a58596809f 0x129436b44778eea 0x32dc23b44b98cae 0xac225cc4b909c3)) (q (w 0x16423f44e5815e 0x13a6278860288ff 0x140e14f88ff1b09 0x109c0d181130db9) (w 0x11b4047816b07f6 0x195c1958cb70956 0x187a284c16b011e 0x4ec09a8c3909d2))))) (q (q (q (q (w 0x195c19580230a12 0x23c23f44e98d0a 0x8c005866d0cae 0x23c03b45098c3e) (w 0x1b5c2528077996e 0x341c146876a8ab3 0x27742ac8a2b15c6 0x19b42bc86030262)) (q (w 0x14242e2861f0016 0x13a435486850cae 0x12e44c182748263 0x1aa436281310bca) (w 0x120c3a2413189d2 0x122624484288907 0x12e2274c08f0571 0x2662098c131006a))) (q (q (w 0xae434b44b98962 0x59c0f1833c8a13 0x9cc27041e388e6 0x3f607e86dc867b) (w 0x156609887470d9d 0x1b740f181df165d 0x57436b82730932 0x4c20efc131096a)) (q (w 0x187c076828710aa 0x1a143728ce90c06 0x9d4047816b00fa 0x79c284407d99d2) (w 0x23c367849b0dba 0x4540e582870262 0x1b9413a860308ee 0x72c14384e883c7)))) (q (q (q (w 0x1aa4393850a850f 0x79c33686dd093a 0x78c14386970016 0x454098807d08ee) (w 0x187c67482750dca 0x13c203ec6850c06 0x45430f807d00ae 0x2a9c03ec6850c06)) (q (w 0x78e15f8131165e 0x342143c13905c5 0x2492068c08f02d6 0x1354357827305ee) (w 0x2c4a17bc1310962 0x18ba23bc151030a 0x15c38144e9842e 0x71c229834a8a13))) (q (q (w 0xc822b8c4d50adf 0x110c2ac4047808e 0x10b437145598d72 0x15ee48d8d44885b) (w 0x1f6147807d1071 0x80e10187530805 0x22615980350111 0x118c139836305ed)) (q (w 0x1b7465b808f02d6 0x5ac23140898112 0x15f665b82f7811e 0x78a1cbc3970db9) (w 0xb2c162813500fa 0x1f41278c5280fb 0x187c098815f02ce 0x1a5c005866d0ab2)))))))) (q (q (q (q (q (q (w 0x14240e3407d8112 0x1a5c2ac800b00fa 0x1f609884b50112 0x32dc047816b0225) (w 0x1b5c0f386dd0932 0x1382044c13100fa 0x78e0448113806a 0x1b940d389550c95)) (q (w 0x22434b86c50512 0x9cc36b84990dba 0x23c09e82b90c06 0x1a5c01a81cb0046) (w 0x126436e81e90112 0x1f409886d703c6 0x4bc0f985e48513 0x1a5c01a81cb0512))) (q (q (w 0x7ce30f807d0112 0x168c103824f13cd 0x28d426486e30f2e 0x14ac0b7873b0aae) (w 0x1b741b181f30cda 0x78c24c81df04e6 0x4c425a8023011e 0x1b5c0ae8559073e)) (q (w 0x7ce044869700fa 0x5ac1cb83631a15 0x32dc2ac839f011e 0x7cc04480350dae) (w 0x12d40b7852b146a 0xcf2144c13102ba 0x168a15cc089006a 0x1b7412d83630f2e)))) (q (q (q (w 0xa240f1849903be 0x5bc51a82b90aae 0xe7c09884b50a56 0x1f436b815d0ab2) (w 0x10a424a842c83c7 0x1b740ab836303f6 0x23c24c81df04e6 0x1b5c09884b50046)) (q (w 0x7cc044869700fa 0xd40bc81e30cda 0x23c0b58cb70112 0x1b9414785aa8047) (w 0x77436e8b2f11ca 0xbdc34b81e703c2 0x32dc09881cb0996 0x1a1203ec34f0dae))) (q (q (w 0x180c30f85e50caa 0x4e430f85e5015e 0x18f436e4089826a 0x1e3c59788910dc6) (w 0x20e401186cf011e 0x22423681310596 0x1f465b808f02d6 0x32dc047816b0312)) (q (w 0x226258857080fb 0x1354011847708f1 0x15f434b81e70962 0x1de03b807d0262) (w 0x49a03ec1391b01 0xfec21183d5075e 0xb4411580230262 0x3f2047c27505a6))))) (q (q (q (q (w 0x138403b808f06da 0x34203bc023124a 0xa400580350046 0x44a047c0770cda) (w 0x129c03b866d0016 0x8c367808f0d52 0xb4424585368047 0x2c6ad864880ef)) (q (w 0x16dc08e86e8811f 0x23c1d340d181be 0x12f206fc4bb093e 0xf542ee876711ae) (w 0x150428f40fd8bb2 0x12843d680fd0bd2 0x179c2ef85110bc2 0x14443d6879a81fb))) (q (q (w 0x137c2f441138bce 0x179c25085dd0c6a 0x44c2f141318bbe 0x3f40118cb70262) (w 0x23541ea85df0942 0x17842ee85d90f5a 0x17642a988d514c6 0x174a07ec3d10bba)) (q (w 0x174457482ad0016 0x2fdc0bc41138e8e 0x178425181130263 0xa04069415781fa) (w 0x2ac42eb85d101d6 0x174c1c0800b0e8e 0x55c28785150046 0x2fdc2ea85e10bce)))) (q (q (q (w 0xbf2069c3d50bba 0xf2c03a813d02a2 0x24c07b829b11d6 0x1e042b088990b9e) (w 0xc7c18e89f91562 0xe043a383130632 0x145401185d3097a 0x179c1e888d50a1e)) (q (w 0x23fc29480fd0656 0xacc0bc83d50bba 0x44c07e85e10946 0x1d606985e917ee) (w 0x2c2e985150651 0x128c2f380750bae 0x2fdc2ea80fd0bc2 0x163c4b785e280eb))) (q (q (w 0x1d629485e700ea 0xa8a069c1d50f31 0x128c09840f78a1e 0x163c28880fd0bc2) (w 0x1d42ef85e70bc6 0x147c2f441139832 0xcc2f385df0a22 0x128c03a85d517ee)) (q (w 0x14c2019c5e101fa 0x24e42e98b1b02c6 0x174419480350016 0xcc3b380770962) (w 0x23541ea85d517ee 0x3f42f084a30656 0x179c03a85df0a22 0x17741e8811311e6)))))) (q (q (q (q (q (w 0x174c13681788067 0x2f745a740758016 0x2c25881e71956 0x14442c4807481fb) (w 0x178425085410bce 0x106a03ac5e90bbe 0xa82089c5d115d2 0x177c28885e10942)) (q (w 0x4f62f485e70b12 0x4f41368ba9171d 0xe7c2f080750226 0x179c28885e90b12) (w 0xdec05b40758bbe 0x149445f8423171a 0x44e16983dc816f 0xd8c09ec2e90989))) (q (q (w 0x2e0447f4157895a 0xcc03a85dd0846 0x55c47f860a82d7 0x1774479803300ea) (w 0x1d60b5836906da 0x1d44f583fb016d 0x1d205bc0330bba 0x55e01985dd035e)) (q (w 0x101c45f82d70c15 0x1d6019807502ae 0x23fa0abc8dd0045 0x12642f0416b98aa) (w 0x6be20784268313 0xcc08a87170249 0x178c0c481b683bf 0x78e011803500ea)))) (q (q (q (w 0x178c2f482810475 0x174c2eb8c1900ea 0x145c2ef81df0a36 0x17420f9c02303c6) (w 0x130c235873b188e 0x178c0ed85cd006a 0x17840ae85d700ea 0x103c2d48423069e)) (q (w 0x96e01985dd083a 0x96c2e5827f0475 0x174c2ef81df03e6 0x78c2bb851b0a2e) (w 0x175c60c80750bc6 0x16940f1c5d50046 0x14cc0bc41f3896a 0x10dc1a785d9010e))) (q (q (w 0x115c2f383fb0846 0x77c60c81890bba 0xd42e685d503c6 0x7cc2e881d50066) (w 0x78e03a85e30bae 0x7540f189c90bd1 0x17542eb81f30ba2 0x77e03a85e303be)) (q (w 0xd40bc85110bcd 0x1d42f18c190312 0x6265fb81df0bbe 0x4f20efc95b0bb1) (w 0x6a42a9413d8966 0x4c20d4c0330bba 0x30640d485d9093a 0x145403a85e30b1e))))) (w 0x62400585d30bce 0x353 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(3,1026919682631073927),(5,1581239),(6,8412584596254762442899),(7,657604719695413264),(8,133056343572544),(9,1026938926702141647),(12,3947959048583220944913),(13,135801900900406),(16,133605428469966),(17,1982578),(18,7896138809285666750528),(19,6752269527285920596103),(20,13893034107),(21,4300385880692834866341770484220049),(22,1139543212178473120),(23,644073574545883183),(25,119311441264664),(26,1572993),(28,544755279439118145865691332752),(29,2287607951916737445905),(31,1071953480082833547),(35,71939498914707188896350347),(36,936862533691736203),(37,138548129832976),(39,76473413554704755757129873),(41,8929296115395498270889),(42,529885490529566479036698583054),(47,116010692018355),(48,1139544310683238557),(50,869298643206905886),(52,7600743172038122463310),(57,113259563843727),(58,132505580797976),(59,9335137999664549855437),(60,3210089288933306523673),(61,139100838895797),(62,1026935077941551257),(63,549504033309073455),(64,355825057190502431),(65,118761417474251),(66,14362001441),(67,304567404733485990960005644319),(68,72845455409661261185933454),(69,16912490554),(70,55011733179160525745291296),(71,127005874454574),(72,76473598022154288945668241),(77,1108019114163789971),(81,8154397743114857177230),(82,139104529907893),(84,73450766964290252902662348),(85,9076766473647598002311),(91,1094507215031828504),(92,7932964726946336424000),(94,623991300672316847839731482684),(100,117659959230615),(101,1040450275608510671),(103,76169447898685989836783768),(104,58033752292051645492305942),(105,34156102363165156679475231),(106,1458299),(107,927847086555775009),(110,8892195420977785741343),(111,864791741353287744),(112,7674696810111240904840),(113,1099011914104193202),(114,125906967560225),(115,72846377850447738093035690),(116,517946946456313882),(121,8486466114603583389758),(122,132506453254297),(123,4612231017211802509374),(125,131951865372700),(126,9298244508216112570520),(127,66498668206768152319230031),(128,105565331324985),(130,1026935074988433553),(131,117657945956491),(133,4722915988552020377655),(134,279240771163602966),(135,279240771163602958),(136,279240771163570190),(137,8892357582454437519499),(141,58034195383254618657267743),(146,105563586494497),(147,9335142490068829716684),(149,125354862911633),(152,5608386724038575636504),(155,11946385495),(158,1040450275608494287),(159,16980123805),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,76473450457222096489210063),(165,92918531571846),(166,95117554827398),(167,99515601338502),(169,475412498776554642663943692310),(171,118211057238130),(174,1982691),(176,117659959230487),(178,1135006073687965825),(180,113812339654689),(181,1094500068609417425),(182,113811735830663),(185,14765670539),(186,69823804979453883109982342),(187,1753174),(188,576527830432464958),(189,864791193677381665),(190,1040450275608486038),(191,16107184186),(193,132504104665233),(196,118210386133016),(197,113811735674913),(198,8781686124661678899371),(203,16913399937),(204,132507124932815),(205,11544125578),(206,1026939473034944657),(207,1026919682966642856),(208,16107036751),(209,9335137989768072773792),(210,990907380769865931),(211,139104463233229),(212,1040449725449568280),(213,4243142982560129671199),(215,139102717739165),(217,120960172171409),(218,824242854582894678),(219,576525631207882811),(221,1139544311690043599),(222,3947959048583220944910),(224,623994322433377999307495825440),(230,132505916407953),(231,126458199466014),(232,4990044759108702633033203361103974),(236,1080990919330291919),(239,510077237654262426539313528849),(245,64684873973262700233023570),(247,38689795687284129890050065),(252,1139543760994689229),(253,139104395845792),(256,1085494517749383337),(257,72846562308902716410429597),(259,9076626847213997572243),(260,5755947164180303822876),(261,131951060066320),(263,100067639189650),(264,133053122248883),(265,26391433429006),(266,125359090770065),(268,126457662595150),(269,1884387),(270,139102986346675),(274,864791192201445440),(275,113258355728462),(276,76171219038348335122047176),(278,132506722099376),(280,16108011631),(282,16242098295),(284,968374536809668746),(285,69822218100018308717183008),(286,9334921791143609901072),(287,72846562308897770487283881),(288,1024123),(289,2029353534884803715086),(290,2914833287466285522969),(293,68727530766449),(294,8781587041620982087819),(300,105565330546718),(302,105565330554937),(303,10469990428),(304,1080969471201845303),(305,105561304514670),(306,1080969475899916345),(309,139104060121269),(312,549472143847866410),(315,211686776753012750),(317,8486322008206566809616),(318,1112459484892872766),(321,594257162392063923203955114015),(322,1080969473349263390),(323,1026941675212644505),(325,15436726383),(331,7896026189056801882174),(335,132504641339545),(338,391848903789723673),(339,4353697344013394558998),(340,4612167936026263920666),(341,138548934615101),(343,8928800659505318387774),(344,211686776753012753),(346,4722659249834531618863),(350,1139544311152943261),(353,9335156016261948473504),(358,85769491177500),(359,563014832191553595),(369,1026941675212374169),(370,120960776151197),(371,3947959051882494025745),(373,596759038729620383174513614880),(374,16174211127),(376,71939609689769766873604238),(381,8892357580805170086086),(385,113262583472192),(387,13490135185),(389,40878588655869047449813396464051011752),(392,8412670174545636294795),(395,115462546604170),(397,1026934527917006987),(400,8781677113613797769358),(402,923341288442667156),(403,1085494518957400233),(404,576527830432464955),(406,139103522988177),(407,495439944778072078),(408,105563586428961),(409,4058639521273291726862),(410,1035941176878686272),(411,126456723071040),(412,16107815023),(413,118760746262673),(415,76170812646958381748576288),(416,824242854582894622),(417,12416606359),(418,1080990366620901488),(425,131956831346800),(426,648576623611994127),(429,1026937277300465809),(431,1135039611141693582),(432,463901001410535466),(440,869290946692645017),(442,8855301913587168927808),(452,118761215697041),(457,601708380260246861420756951072),(461,1094500068542128273),(462,9335137995816125046960),(464,4464404833902378016800),(465,972895730905047175),(466,4685689757393953524971057843757088),(467,1080990367291924544),(468,531473140380483606),(469,4722915986902551609391),(470,531472590289027094),(472,4243016880121228550169),(474,1085494517279613073),(475,85772108693537),(476,4722659249284775673885),(477,15436914807),(480,133053121781814),(483,83567246254110),(484,131955220815950),(487,15436013623),(489,16107184234),(492,9076892577183997157526),(498,16107184158),(499,8966153565948462940307),(506,1080990362593902622),(512,15302074513),(513,125359158263965),(516,1089988771125084306),(520,1080969473349779489),(521,1026941675011047577),(522,10268844062),(523,8412647638952427331729),(524,1139536064883138775),(525,4722929497701433720879),(526,125358755258513),(530,11677450286),(535,139101174407321),(536,4169256928722756698144),(537,134706416484532),(538,58337386136371662833541174),(540,16980246688),(546,8855301932278463569979),(547,12214329398),(548,2072805),(549,15368904759),(550,8892357585203753509068),(552,16107036730),(553,128106460790951),(555,139104530333909),(556,9664684048),(557,1112516666813104294),(559,62266210506134319320653866),(560,8597052029845300838520),(561,549504033107746878),(563,8486367044206531674159),(567,33248374904215516744073233),(570,139103053611036),(571,1071984816231407785),(573,131957033337000),(575,18740379557561637011660817),(576,1135039612752240809),(577,8892402614602420322464),(578,1135040160829710414),(580,1085498366040080544),(583,7084198277837396107289),(584,932356186829086859),(585,16241836151),(604,1085463728604979342),(606,133605428486346),(607,13825409135),(608,702640713820807199),(610,71939609635728220680216774),(613,15906513073),(621,71939498977782876071387278),(622,292751570045681678),(625,71938687118358557056229520),(626,2029353534884803715089),(627,1035946125621125267),(628,8523229028602338467990),(630,2176927487474480160785),(632,265729972281516046),(638,16241352734),(639,1040432681274695830),(640,4390617849359256207377),(641,132506453278873),(643,105561102934080),(645,265729972281516054),(666,126454038650904),(668,576523981403512894),(674,1007731),(675,864758206583799855),(678,101166680899713),(681,125358554357967),(683,1040455772629557383),(693,4722884457307113709630),(695,589329886303611442854819651726),(697,1425454),(698,9298244511517265076432),(700,265742616665235481),(701,72543666708153763378692240),(704,576529479699906619),(705,4722884455656503885871),(710,819740898450939932),(712,4501550554418610970686),(714,8855477611151603654824),(715,1572927),(716,13959930001),(717,80273610948638),(718,16309403831),(719,9298267032263778271442),(720,1035908187906162790),(722,16309403863),(723,1080944184179867760),(725,139104060244156),(727,16443482301),(728,1071971074416238727),(733,7896138809287613046923),(743,684627416971264024),(749,120960373194898),(758,702641815480746012),(759,1135039612752363721),(772,80273610948728),(786,292759816382890001),(787,819735405792378934),(788,131949650665584),(790,2914864804417272725521),(791,1040432131183337622),(792,1026941675279843481),(793,963869287847886934),(795,4722659249284775665693),(796,80273610948714),(797,2398355969803246813198),(799,391843406298734618),(800,1080949682677350433),(801,1135006073687965820),(803,4722915988552020713534),(805,139104395919567),(806,3210089283434741751825),(808,4353949547791886106646),(812,8855405529915917942896),(846,355820107844632593),(847,7896026202246511738904),(855,1085481871218172070),(856,292768064666468384),(857,8523368657784717525126),(885,1080969473349263407),(886,125359158403281),(887,1071970524325290126),(888,138550679920694),(889,833229156942012438),(890,131956831797359),(891,33247747651866065744683025),(892,4722659247634904252433),(893,932357836364963985),(894,1080962878159519873),(895,569485665818958317716733411342),(896,580990743364321294),(898,2287535890473804767246),(899,1035946125956661367),(900,43525240495119294282326038),(906,508942495779250208),(907,14496825501),(909,126458199482487),(910,131956831281259),(911,15436791927),(913,14362787959),(914,15436529783),(916,138554908508345),(917,101717040849042),(918,680079280008585230),(919,644050482989621270),(920,644048833722179606),(921,932341339932188702),(922,132505044336838),(924,125359090827418),(925,1044962122311065775),(926,15973671095),(927,4722659249833927499793),(928,114362699481241),(929,851266649557827642),(930,132505648357536),(931,15503909039),(932,963850593868234838),(934,4722659249834732945440),(935,138553901146214),(937,132505648308384),(938,132505177284623),(939,7084252354570109820987),(940,106115221545105),(941,864771402066083904),(943,125359158337743),(944,1139536064547512480),(945,1040449725382910154),(947,139103523545288),(948,1139531664957218976),(950,133605160050886),(952,4722915986902954262575),(955,4722915986900672561199),(957,71938724133443893072085126),(959,16980418780),(961,138552827412599),(963,113261912449102),(964,8781686124661678760075),(965,117659958960158),(966,869290946961080477),(968,133605830877331),(970,1044962122311327951),(971,64685206127272410331078795),(975,14362271802),(976,14362271774),(977,119309226680439),(978,7986405406),(979,131955220668446),(980,135256239546546),(981,12885909568),(982,63),(983,133053792837696),(984,105565331054656),(985,1089988770453708864),(986,16510476463),(988,2015343),(989,70376932425838),(990,1071970524526592142),(997,116009685147786),(999,71938761044959085263454342),(1001,589328375293915394503161200800),(1007,16107036702),(1009,1040432130981970062),(1011,126457662529566),(1012,13825335326),(1014,1035913683047817277),(1020,932356186829086862),(1024,8892402629997126615208),(1025,3209981192645638348817),(1027,133056343752823),(1028,126454307012635),(1030,16107552879),(1033,1040445877024571527),(1034,8929215041255417430220),(1035,396364600662482975),(1036,101717040799896),(1052,106115020226720),(1061,71939572733228475556675718),(1062,9335043399330544656560),(1065,4464503913093844484121),(1067,1071952929722843274),(1068,648584319253864473),(1069,1112485326369177738),(1070,126456119320699),(1075,139102315061402),(1076,8855473062466562695215),(1077,11677925419),(1079,35667111987164711735386134),(1082,1085492868750647503),(1087,9076888055991378296978),(1091,1139536064144818376),(1094,4353683833214512390169),(1095,4464643520833666670617),(1096,132503567720617),(1100,139104060407989),(1102,126456723005504),(1104,932341341543014539),(1106,8781438400290404548747),(1110,1035908187906162799),(1118,125358822776992),(1119,132505916866767),(1128,1085481323207377038),(1129,119309226336310),(1130,125358889951436),(1131,1026940026482188491),(1136,83570333638680),(1137,1108003719726309526),(1138,563012083009585200),(1139,1040449725315760270),(1148,1085485721589465289),(1151,15302631624),(1152,1026934525031293073),(1153,1139544862251253964),(1154,105565532823704),(1155,120958292803731),(1156,14094540954),(1160,626470203840285505689719734444),(1162,1026941675548270752),(1165,14765596832),(1171,133605160050838),(1174,4722659249284238778385),(1175,16980541628),(1177,98416760938634),(1178,3210012709596625584153),(1180,120960037953681),(1182,9076870067984033980582),(1185,120960373604556),(1190,609139647826946414360199872646),(1191,1085497268072095913),(1193,869298094524833945),(1194,125358889861273),(1195,40047821101525890471377577928273690649),(1200,138553901154415),(1202,1071971074416271499),(1207,16510755047),(1208,6715092272221681606670),(1214,12215238719),(1215,113261912383542),(1217,1139536063943418009),(1218,6420192101313167835270),(1223,1085473625686220960),(1224,132505043869835),(1229,15906521293),(1231,113812809629815),(1233,8966144558747664728211),(1234,806192165813674015),(1235,1108011416777506927),(1239,4501275802401184669725),(1240,508950193568473105),(1243,14295892128),(1245,16309403879),(1246,1040455773166624934),(1256,16510673103),(1258,1139544862251253969),(1260,1085492869287567520),(1261,1089992070465749194),(1265,644062579161038879),(1266,13758603409),(1267,4888650045273050160951217225138208),(1269,16309428455),(1273,391843406298734606),(1276,1040449725516931207),(1278,133605428011155),(1279,16510755023),(1294,139104060350652),(1296,139104597278893),(1298,126456051982423),(1300,1085494518957662409),(1301,1085473625686147217),(1303,1139544311555875029),(1308,14564368538),(1309,16980476092),(1311,16980312272),(1314,869296444452053046),(1330,103916064104594),(1332,131953610055734),(1339,69520872399639044158505094),(1341,16309346511),(1343,8117544791213314670744),(1344,13959954589),(1346,8966090515553747280019),(1347,120960171901073),(1350,7121294492848293650486),(1352,132506453778641),(1356,113813010899089),(1359,927841582420713487),(1362,71939498959764629204025483),(1373,98416425255046),(1374,9076892583233458716818),(1375,74357424376962983069401222),(1377,133605831139506),(1379,1094498968694866066),(1380,4612194960923368357905),(1384,8781438389294415822982),(1391,4169256924873861890073),(1392,4501523500931586908202),(1395,609139647826820308621220528262),(1400,126456051982451),(1403,16040878279),(1407,8523422700980447428758),(1408,4169459592354651783182),(1410,135255299866738),(1413,1026939476189118621),(1414,1026939476525047968),(1416,1049465171377447046),(1418,1035947225669755014),(1419,7600707110803429654554),(1421,113259361722383),(1427,131951865233435),(1428,134156727894231),(1432,1026942225639727261),(1435,98967590600734),(1436,98967590600762),(1437,1085497266461483177),(1444,864790096045736000),(1447,9298244511517264707756),(1451,1099011915781652655),(1452,8892402627797969436848),(1453,16510673071),(1454,1040449725315334291),(1457,106113676853264),(1462,4612194984014454849553),(1463,9298253519265872683186),(1464,125358554357905),(1467,14832697374),(1468,15436013598),(1470,130854300278953),(1472,138554640228553),(1473,7986896926),(1474,1085498917473812648),(1476,1103502869280702668),(1478,1085492869287575764),(1479,16510754991),(1486,131955220668463),(1488,16912441374),(1490,1071984816164249742),(1494,16309346479),(1501,125355064271002),(1502,8412706208841018761376),(1503,1026938926500774048),(1505,72542264296171569928200218),(1507,9076626847211648532614),(1510,125359158403287),(1511,941321049181347888),(1513,3209999211442194341917),(1515,10470252679),(1516,15435948090),(1522,1071987015254663334),(1528,4612231017210392829981),(1531,10201554968),(1532,132507124932784),(1540,16912490526),(1542,15435948062),(1546,106115221553305),(1547,106114684625049),(1548,10201063448),(1553,810742502202146832),(1554,98967590600810),(1555,1103507265045233832),(1557,549472143847800858),(1558,15435948079),(1561,481918149437243418),(1563,8892141388229699272872),(1566,963853886832238615),(1567,517946396499173398),(1568,100059182391339),(1569,8781442908838975299719),(1572,138554572234864),(1573,1035926881885814886),(1576,1094500068206264470),(1579,549472143847866394),(1584,133054732361806),(1585,4501275802401721540637),(1586,13825335343),(1589,1026942225639252121),(1592,1103501220080320664),(1596,6715425585332478287929),(1598,9076626847213930463347),(1599,74357719596934552620490887),(1601,126458199982199),(1609,810742502202245148),(1611,562985691509096480),(1613,1085498367919128721),(1617,118761148645521),(1618,1026939473034977425),(1621,9298244511517264814256),(1622,4612230989720387510304),(1629,13825433678),(1631,1071983169514365133),(1634,1007736),(1635,1007646),(1638,138548935065647),(1642,2064507),(1643,12214820918),(1644,131948911910955),(1651,1135006073687965819),(1653,117661569572942),(1654,131953610121328),(1659,963869287847886967),(1660,117658214129692),(1662,131955757604976),(1669,963884682889658520),(1671,16107135088),(1673,15503843511),(1681,15436013626),(1682,1022435325195247754),(1683,16242229367),(1685,990907380299702411),(1686,79172824096784),(1689,138546786983979),(1690,1080990362393010288),(1698,72543445311192783310225552),(1701,9297969755651815989363),(1704,1080990368768385136),(1705,1035945572509343772),(1709,15503646895),(1710,355810211233259542),(1712,117657408823312),(1718,138548666654744),(1719,138548129783824),(1721,4612194984014454841361),(1729,8892357585203887341721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2383728 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14542c78c190261 0x62400585d30bce 0x178c0d485df0936 0x126c09841a980ea) (w 0x163c60c813d0bbe 0x179c28a80750bc6 0xcc0d4800b0ba6 0x173407681df0312)) (q (w 0x4d409d85cb0b52 0x17540d4842b022a 0xce0198c190312 0x160203ac4a50bc1) (w 0x2b0c0114131894a 0x171c02d86aa8313 0x77e40184588353 0x8741078099120d))) (q (q (w 0x19a20f1c0d507f6 0x7ce01a800b0762 0x96e016841913b1 0x7ec01683fb0345) (w 0x9540f9861a8347 0x7ce01a800b0cd2 0x4d42ff85790c35 0x9b601a800b0cd2)) (q (w 0x2cc4f5886f0d95 0x8c136825b0002 0x15b42b3825503e6 0x1b0401a800b0cd2) (w 0xb43b38d828167 0x2cc2f08139053e 0x1a0443585891a66 0x1b5436081b1006a)))) (q (q (q (w 0x1b6c2c486d8805b 0xb425d83d28167 0x19f40d1817e805b 0x5920f9c02d032a) (w 0x1ab212dc15b02aa 0x162c3354227844e 0x9b601a800b0ce2 0xb40ca81f30115)) (q (w 0x188c2c5861c83e7 0x19ac2c7866e84e7 0x183a13ac0350016 0x4ec2ea85b508fe) (w 0x2c2b68c410272 0x4540168195006a 0x27ac011402d83e6 0x17a42c485e683e7))) (q (q (w 0x1972144c0350272 0x1c0214fc0350016 0x12bc1a542a18396 0x309a151c0571636) (w 0x7c40f6892f0882 0x85c0b242ad806a 0xae601a81ed03e2 0xbde33885890cdd)) (q (w 0x302402582b1015e 0xd400581150512 0xab415c82c70563 0xca156c03503ea) (w 0x15a437b42b9815e 0xab40cb42fd8ada 0x4ec37b820a8627 0xc7e01a856d0ad2))))) (q (q (q (q (w 0x61c37e86f70479 0xf9418f82c7042e 0xb401a856d0ad2 0x8f618982ad0396) (w 0xab6168848b0b55 0x85c01a800b0421 0xbf40eb82828423 0x159c1f282750416)) (q (w 0x4ec09c824f005a 0x2dc34f41d7806a 0x159c44686fe816f 0x1972141c56d0ad2) (w 0xd4005856d086a 0x2dc141866105a3 0x99c0c7822d1636 0x4ec10881d713d6))) (q (q (w 0xb1412782170272 0xb401a800b0592 0xbda05bc23d03fe 0x159c6048289111a) (w 0x6e20ebc0350016 0xaa108c56d0ad2 0xd45b884290816 0x1594138808a8057)) (q (w 0x2dc13c81ff005a 0xd400582f6842f 0x9c61fd83ec847b 0x85c5328099013a) (w 0x2de05b80350016 0x8a10bc56515c1 0x6b410b880116de 0x20e411e81650116)))) (q (q (q (w 0xd409c8c17182a 0x86c13c80b7005a 0x2dbc5a742838886 0x206410b818f0046) (w 0xd4005823d04ce 0x110c10d80b7005a 0x22c10bc21f04f2 0xac401a82cb0506)) (q (w 0x1b4c2c486d0843f 0xa2623080348507 0xa4417bc503019d 0x32ac01a800b0512) (w 0x87c14184ad17f2 0xd8c24142898b12 0xc4e4d78c0885fb 0x162414481350c0a))) (q (q (w 0x9e401680350aca 0xc4c30342898116 0xc4e01a8565026a 0xc7e02c811909e1) (w 0xc4c01a800b05ed 0xa440b242f78116 0x2fe414482f7051a 0x87c1418481095a)) (q (w 0x87e13c802d006a 0x120460b82170da5 0xacc14887430c86 0x87c09d82cb1072) (w 0x54414e4289806a 0x544281826682a3 0xb2c14480350016 0xd409d86c91072)))))) (q (q (q (q (q (w 0x4ec41c4151843e 0xc245c24289806a 0x6b40708c9b09ae 0xdcc01a813b02ca) (w 0x1a1a070c21f0512 0xb2c60b86d1042e 0x5442c4821f0276 0x38601a80e10902)) (q (w 0xd4164813b0561 0xb410840e181c2 0x12bc1b1834882a3 0x8461b08282835b) (w 0x84210bc4f70045 0x38411e802d0396 0x15b42b4846e8423 0x7d4025802d0396))) (q (q (w 0x136a10fc03501c2 0xd8c3a28429005e 0x844256821f044e 0xac412d80b30116) (w 0x3840e581f503da 0x90c309402f806a 0xfec017408b9636 0xa8c13b82128167)) (q (w 0x2354638816105f2 0x72c160848b0abe 0x22fc1168115099e 0x12bc4c183630366) (w 0xd43bf800b03f6 0x22c2ec40e1805e 0x10a408a81390276 0x22e01a800b0cc2)))) (q (q (q (w 0x45409c84e50bb1 0x184c01a800b0cc2 0xdcc2dc877f0346 0x2cc070808b8116) (w 0x2cc04540e1805e 0x14a44b7408b805e 0x7b645f877f0292 0x11cc003844f0f9d)) (q (w 0xa3c4ff852f095e 0xe2c071855f1442 0xc140f683df18e2 0x260c1b181b3117e) (w 0x2cc3bf80e10116 0xbc05b81b10016 0x213401a408b806a 0x38601682a0816f))) (q (q (w 0xb24162813904cd 0x2ce2071c0350016 0x666128c230032 0xd40e581f5014a) (w 0xbc0458a3b091a 0x38c052802e8367 0x2dc01740a58366 0x2de071802f07f6)) (q (w 0x108c46a8505024d 0x132c00c83fb125e 0x122c05b81cb03ea 0xbc01a843f091a) (w 0x66052808b0656 0x2de01a813b1455 0x10cc135845f0589 0x15b42b48a1d0aba))))) (q (q (q (q (w 0x2dc045832b005a 0x640528035005e 0x15944d78b368033 0xa4c1478c931672) (w 0xb400c8279052a 0x10a200cc035005e 0x18c02e875516c6 0x5401840a5806a)) (q (w 0x161c0c8836d08b6 0x186425684730402 0x18340dc815f02c6 0xb4005856d0ad2) (w 0xafc09d813903e2 0x640aa81a3014a 0x22c01780b3006a 0x9140198054802b))) (q (q (w 0x1564dd80228063 0x17c205bc56d0061 0x2dc14f85b3063e 0x4e409d80a5002a) (w 0xa5405981a3022a 0xbc04580350016 0xb2200ac01902aa 0x640f8808b05a2)) (q (w 0xd2059c015006a 0x18c01840b7931e 0xd409a813b0272 0x5405980b7022a) (w 0xc62b6808b0032 0x2d642458b890abd 0xcac239894f073a 0x1bfc01a81f102aa)))) (q (q (q (w 0xc4306802f0116 0xd40058019002a 0x2ce016856d0ad2 0x2cc11f84070149) (w 0x7c40aa808b055a 0xbc00c8015006a 0x58c58d81b8805f 0x12b416486190276)) (q (w 0x54018860d005e 0x22c195801903e2 0xd4005856d0ad2 0xc7c1054015805a) (w 0x4ec07d801987ca 0xb2400a817f027e 0x442017c0e1006a 0x9cc0eb8151045e))) (q (q (w 0xb14164824f022a 0x15b4017826d01c2 0x65a017c015006a 0x4ec00c4031802a) (w 0x1ce200cc015006a 0x30ac045c0eb07f6 0x1bf407d81550032 0xa54149828f02fe)) (q (w 0x159401782790062 0xb600a802d006a 0xd5c105805d0791 0x10a448880351272) (w 0x1dfc48d8769084e 0x540cb802d006a 0x3ec0bf801907f6 0x5401a8197027e))))))) (q (q (q (q (q (q (w 0xa4c14786fc802b 0x99c2a64019806a 0xb601a800b02ca 0x1222017c58f0bc5) (w 0x179a018c4c70992 0x1bcc165402f805e 0x29613a803500bb 0x96a059c1390a05)) (q (w 0x3b408640b782b2 0x3ec057850a81c3 0x9d4017817f07ca 0x45416280e31122) (w 0x109416481350272 0x1ec01a856d002a 0xf9203dc035058a 0xb1c09a80fb0af2))) (q (q (w 0x10bc01782750446 0x5fc0ee81e10dfa 0x54212807b03ce 0x1ee49780350ada) (w 0x62071c2b91879 0x5421281e703c2 0x49e01a807b0ada 0x82c1f2864d0791)) (q (w 0x1cc0e284b1027f 0x5462b68015084a 0x70c4508c430281 0x5421284b7031a) (w 0xd403d82930ada 0x2d6420f802082c7 0x4fc258847709aa 0x2eb4005800102c6)))) (q (q (q (w 0x109416581150eb2 0xd4093856d002a 0x2994561838702aa 0x86c03d800b070e) (w 0x15b400a8425175a 0x30dc00c413f806a 0xa4c2b68015084a 0x6601a807b051e)) (q (w 0x16bc48d8ac31a89 0x86c005872b16ae 0x109425b82bf175a 0xd403d856d002a) (w 0x66c0a8800082c7 0x48c0b18009070a 0xbc25b802b0416 0x22445be80fb08ae))) (q (q (w 0xa4c005813f057e 0x305c0aa807b052a 0x5421281270032 0x15ea017c0350ada) (w 0xac2d7834307ce 0x12dc27784f7157a 0x22445be84570b0a 0xa54149800b057e)) (q (w 0x2eb410d815500f6 0xd42b68015084a 0xf9407180e08057 0x1ec14a80e181f6) (w 0xbc01582cb022a 0x49c2b68019182e 0x7fc153402b806a 0x15545f284f502be))))) (q (q (q (q (w 0x11dc2d284d102c2 0x86c017802b0962 0x1ec0058567175a 0x542128019182e) (w 0xae09380350ada 0xbcc29780ad0789 0x57c6218167054e 0x2e3c1b6842117ca)) (q (w 0x11dc11684d509a2 0x109400585670962 0x1ec149856d002a 0x8c10281270032) (w 0x45407080350056 0x6460b807b052a 0xbe09380350ada 0x224405280e307c9))) (q (q (w 0x6460b802f0596 0xd42b68015084a 0xbe0158023024e 0x9e415f808b01d1) (w 0x640aa803500f6 0x22e0158023024e 0x14ba052c56d01c1 0x2e3c5f2816706f2)) (q (w 0x12c423b84d116b2 0x22c1658115014a 0x55460b802b005e 0x54212800b0032) (w 0xd403d82950ada 0x6c5c74019824e 0x5421280350016 0x6600c82750ada)))) (q (q (q (w 0x16c00dc0e30221 0x45433b860f0057 0x11dc16585b5045a 0x12c44488183182e) (w 0x197459c81e102fe 0x1ec149828f0032 0x15b400a84250016 0x45400d4019806a)) (q (w 0x15bc0188c0900ae 0x2c1b1822d1676 0x79c60b84b1047a 0x542128019032e) (w 0x302200dc0350ada 0x1d6408a804b0056 0x79c60b823d0596 0x15b400a8425032e))) (q (q (w 0x6400d8227006a 0x63c60b80fc8037 0x5421281e70036 0x640cb80350ada) (w 0x79c41c802c8037 0x542128019032e 0x6e00d80350ada 0x16c11383630111)) (q (w 0x65c0f3800b00ae 0x15b400a84250032 0x4ec0258111006a 0x8f4071801b022a) (w 0x2cc2b68019006a 0x640cb8035016e 0x8a00ac0191812 0x5414b4019975a)))))) (q (q (q (q (q (w 0xae00a81788037 0xb636884a10db1 0x1a6c34980f70d29 0xc61eb819c805f) (w 0x394198819d0249 0x2dc40824035822a 0xf6c19880e5022a 0x1dda01ac125006a)) (q (w 0x47c2d4404b802a 0x4842e6407b8b5a 0xa2a03dc07b0252 0x2644118408b8656) (w 0x34aa045c08b0d46 0x2a62052c3150806 0xaa436540b3862a 0xde444386d30cfe))) (q (q (w 0x2de18a82d30d7e 0xbd4070c365068d 0x19c00182d3016e 0x2ce0598425062a) (w 0x152405bc01501e5 0x22e365808b0cfe 0x1eea074c015036d 0x5408540f3802a)) (q (w 0x3f61c0802281f7 0x8a085c5270045 0x13cc01141238a4a 0x4a626c815c824f) (w 0x14ea09dc0150575 0x5429e413f802a 0x5761bd802282a3 0x8a0b1c37d0045)))) (q (q (q (w 0xe140114165870e 0x5e6275802282cf 0x15420bfc0150a9d 0x148c0114183802a) (w 0x63e1068022831b 0x1d320c8c015056d 0x13643d94197802a 0x6ce26c87ae8337)) (q (w 0x8a0dbc59f0045 0x28bc01141b98b3a 0x75e00a8328838b 0x20520eec76d0045) (w 0x13644ed41ed89b2 0x7d6542802283e3 0x8a100c9fd0045 0x1364573420b958e))) (q (q (w 0x84626c887e841b 0x14e2109c0151259 0x5415a421f802a 0x89e00a856a8447) (w 0x8a117cb290045 0x29ec011423d8b4a 0x90e55e8022847f 0x160a122cc510045)) (q (w 0x5437c425b802a 0x9ae00a873e84cf 0x201a11ac4d90469 0x54323426d89b2) (w 0x9d626c8d2684e7 0x42141c4d918c1 0x1e44011401189b2 0xa3e26c894c8513))))) (q (q (q (q (w 0x13f20d3c4d9034d 0x268c011429389b2 0x14e26c8052852f 0xe9204dc09b0045) (w 0x1364249429d802a 0x23600a808c853f 0x8a010c0210045 0x2a401142a1897a)) (q (w 0xa8e26c84848153 0x8a153c0150c6d 0x541dc42a98736 0xac600a841a855b) (w 0xabe26c8015055d 0xb0a0fcc4d903f1 0xf6401142b389b2 0xade3d48022856b))) (q (q (w 0x8a15cc4d90811 0x13641e042bb857a 0x9f600a827c857b 0x8a0f7c01503dd) (w 0x543b8406180c2 0xb0600a83aa857f 0x8a161c3930045 0x6ec01142c5924e)) (q (w 0x8e0b580228377 0x1a0a00ac0150261 0x15140154131888a 0x60e27c818282d7) (w 0x1a02168caf10055 0xaa17bc6770946 0x12942124305853e 0x87c2fe43098afe)))) (q (q (q (w 0x87c33f43138bfe 0x8c401543298d02 0x111c469802a8657 0xd0e406802a867b) (w 0x5aa0bfc48702fd 0xd8614f844711a6 0x197415e829f03ad 0xa8407e81a486d3)) (q (w 0xdb6332832c834b 0x174c2f881170c19 0x2442af437b86da 0x47c32f89e5052a) (w 0xdb42e9837b0c1a 0x2461fd81150cca 0xb1c4aa80d90649 0x47414a85d3084e))) (q (q (w 0x454332860d02f6 0xdb604885b307f6 0xdb42f881190c19 0x16ca048c0910b66) (w 0x45c08c85d3042a 0x8562f886650c1a 0x45433286ed0339 0x45c2e981190b66)) (q (w 0x16cc3328215020a 0x183408b85d30232 0x4aa082c1150be2 0x49a0cec1050cca) (w 0x1bc401542158132 0x19846b9866886db 0x191407a82870cd6 0x19941638a8d06e2)))))))) (q (q (q (q (q (q (q (w 0x4140488671022a 0x104a1bdc19d0b66 0x2914148810900a2 0x41408a866506f6) (w 0x76c472866880a3 0x3d4214866b069e 0x45433280510cbe 0x16cc08280910ce2)) (q (w 0xff40824051833a 0x45438b405180a2 0x2db43344109820a 0x42406c82cb0396) (w 0x1440488671022a 0x16cc07a866b02f6 0x19843328105033a 0x154c08a842881b3))) (q (q (w 0x41402880a70cca 0x1d04201410981b2 0x45433285530212 0x3640828051014e) (w 0x1074391833c80a3 0x24437881050cca 0x16cc08e860c8123 0x1c5c04880510ba6)) (q (w 0x3292028c115020a 0xb3c33840918266 0x29e32e866b11a6 0xa5432f81010321) (w 0x2dc4053806104f2 0x4ac223805106e6 0x2441b0841d0e46 0x1860998a810cca)))) (q (q (q (w 0x157c3b0891b18e1 0x1642048c135052a 0x1994048865f03c6 0xdb41fe87ad0cde) (w 0x1eb42c840918f5a 0x197c1b681e3014f 0xb9206cc7ad0cde 0x364082c135177a)) (q (w 0x246048866507fa 0x100c206835d177d 0x58206cc135020a 0x232082c0ad02fa) (w 0x22fc32f866b03b6 0x1842d9805105ca 0x2361fe88d30f5a 0xf0c262815d0aa5))) (q (q (w 0x235c3b141098966 0x267c08488d506ae 0x14343918725053e 0x236332808d0122) (w 0xb44048c4a10cd1 0x4262a28667088e 0xd84215812f0119 0x19143a38108826b)) (q (w 0x4261b486610956 0x3d408481610c59 0x16cc22380510cca 0x198424e866b00c2) (w 0x4d2030c60d06d2 0xda4534806106c6 0xb8c6358b0a80c3 0x1994046812f0213))))) (q (q (q (q (w 0x4d6616802a811b 0xaa0bdc4750ac5 0x94c61f419d8952 0x546235815083b7) (w 0x912168c45b08c9 0x82c0c4809b012a 0x82e332809b8246 0x25f2171c0510219)) (q (w 0xf2c05682e30032 0x82c091821b05de 0x3f430683ed01d6 0x2a7c42b864485c7) (w 0xad4199845500ae 0xb64187866105e6 0xb6c17c88d3072a 0x18341e582c5024e))) (q (q (w 0xb8c31380930132 0xa841f6830d008a 0x82c07e81230cca 0x1143328bcc808b) (w 0xb8e28585f0808b 0x1140ee8af70479 0x74457840458416 0x1a0a0e8c16b0a2e)) (q (w 0x13ec09f41dd893a 0xbbe25a8c7e8417 0x1a6a017c02f0d31 0x662179c2ab0eae) (w 0x126436041998b0a 0xcce2a086c085f3 0x5640aa864304fa 0x190a17cc2f902b6)))) (q (q (q (w 0x56c0ac81550666 0x9f425186c0867b 0xbe436181990d42 0x66622487ad067a) (w 0xaa13ec4a10d81 0x5ec36442f98a82 0xb5413c828104fe 0x308a0bdc43f0882)) (q (w 0x72c0e984d706e6 0x10f40ac815502b6 0xb560ea86c3087e 0x133c5fc837303ed) (w 0x10f40ac8155095a 0x56c63c41f7887e 0x1ee219ec15902aa 0x165c01583578332))) (q (q (w 0x11246a586c70a1e 0x56c21d8441045e 0x2742117c15902aa 0x269c13e86bf0332) (w 0xada1b4c22f0332 0x5540cc8d4b134a 0x2cdc015815b02b2 0x148419e83690892)) (q (w 0x18cc2cb8b490456 0x5540ad8159045e 0x9f613e802a867b 0x19f40bd85970d61) (w 0x5540ad81591692 0x312c28e827c82f7 0x5ec16a84250e76 0xcf4332844919ce)))))) (q (q (q (q (q (w 0x10f421d822f0c66 0x5640ad81551692 0x112c332417b8b2e 0x10ec13183bb0e76) (w 0xeec015422f887a 0x3940bd42638b2e 0x10a45e786c081cb 0x190c0bd81150d86)) (q (w 0x165c21282d50892 0x5640ad81551692 0x98c0fb80e507fa 0x190c1b48333045e) (w 0x5640ad81550892 0xadc02f8b0481cb 0x3a402fc19902b6 0xd5c072800b0cfa))) (q (q (w 0x55428d805e82ab 0x17e072800b0cca 0xc2430d40e5865a 0xa4606802a82ab) (w 0x11a0acc1cf0f5a 0x1ccc3f183410b76 0x17c0ac84b3012e 0x11c0b680c6808f)) (q (w 0xa40794047812e 0xac023815482b3 0x11e3d080290f5a 0x17c0898b771719) (w 0x5ee3d683f482b7 0x56c2a9813d0052 0xecc04b83a30b36 0x10c20adc05f008e)))) (q (q (q (w 0xd9403d8285078e 0xe3445f861d0846 0x2c30887ad02b6 0x11e02383b3017e) (w 0x17c089831105f5 0x19c1ad83468227 0x1d6c31d85ce82b7 0x1eb4070805700ce)) (q (w 0xe8c0058097015a 0x1cc2070c0bf0766 0x7f40e141998f5a 0x1f2c0a1814b0472) (w 0x2c04b84b700da 0x2c320a1c3b30746 0x109413b805f022a 0x2b43d682fb0286))) (q (q (w 0x15c02380e10766 0x40c198414380be 0xf401b8111022a 0x38400580ad0f5a) (w 0xe341c88057008e 0x1ec26e41438286 0x2b402b81430eb6 0xecc1d1800b012e)) (q (w 0x50e02380e1017e 0x2c3ad8625001d 0x16a412b85c683ef 0x1eb403d813b0c4a) (w 0x1bac05f8047015a 0x3442eb41fd8016 0x23443fc842503fa 0x2b43d680e10286))))) (q (q (q (q (w 0x34605f80470016 0x12dc212831503ed 0xc5400740e18f5a 0x2c3d681530c4a) (w 0x1ec24780328287 0x344005814302a7 0x11c1d983a3017e 0x10920a1c0ad012e)) (q (w 0x3843d681430ef6 0x11c1d983a301a2 0x1d6a070c0ad012e 0x38402b804109ba) (w 0x2c04b80ad02a6 0x2fc1d983a3008e 0x145c15f404181a2 0xd9c212815d0cb2))) (q (q (w 0x1eb41a58ad106b6 0xe8c35985a10052 0x38602f80970766 0x12bc21287150cb1) (w 0x47c39780e1096e 0x2b43d6875b0b9e 0xe8c023800b012e 0x93c02080bf0766)) (q (w 0x342020c0d1062a 0xefc0208bc7062a 0x10604b83b30746 0x1c7c0b681350849) (w 0xa404b87ad018e 0x1eb40ce40c78082 0x168428e802901a3 0x1eb43988ad081c3)))) (q (q (q (w 0x4d40708424826b 0x1eb406380bb036a 0x31e0238097015a 0x1eb40638497016d) (w 0xb62063c0410052 0x1ef4094893d02c6 0x5c25984690b62 0x11a40a380e180be)) (q (w 0x25c06384b30a56 0xd942cc40c78f96 0x3a09ac12500f6 0x4d405d811b1202) (w 0x25c01280c70242 0x17c02080470016 0x2ee02f8108804b 0xd32063c1150316))) (q (q (w 0x1fb423341098e62 0x154c126411b8d22 0x1244212811b0966 0x56a08dc05f0f5a) (w 0x147408d413580be 0xc5409a87ad0056 0x3c41fe83ee8237 0x58c17d880d0236)) (q (w 0x1040bb80290016 0x17c01283150922 0x3cc24b81088237 0x2b43d6811b0a32) (w 0x11c08380c70052 0x1040128177062a 0xc8425980b6804b 0xc5401487ad0332))))))) (q (q (q (q (q (q (w 0xeb2020c05f07c6 0xb6c1bb80410aee 0xff40c5404182ee 0xd408640418082) (w 0x1041f780eb01e2 0x10618a800b0f5a 0x2de212830906a9 0xef402380ad0081)) (q (w 0x33dc1d64041804a 0x53c0a687490296 0x7c02082db06ee 0x2b404b8025077a) (w 0x8c41b185b0804b 0x5ac0b14041892e 0x11e02f87ad0aa6 0xd1c1f0830f0c61))) (q (q (w 0x5c00f80c9008e 0x25c06680410e46 0xd0a020c05f004a 0xd8c23d8545174a) (w 0x204c22d818d06ba 0x1c8c02084b301c2 0x5c00f801d0f5a 0x760128097019a)) (q (w 0x19ca00fc7090c35 0xcaa020c2f30556 0x3642f640478f5a 0x44409081190eb6) (w 0x5c0358733001e 0x25c05687ad00ae 0xd2a063c05f003a 0xef425b80c70026)))) (q (q (q (w 0xd1a063c05f003a 0x17c1bc85530106 0x1c41b283888107 0x31c0418017018a) (w 0xef41d98025012e 0x74407e4017803a 0x125c01283bf0f5a 0x5c1de824d0436)) (q (w 0xe3400e83b3027a 0x4c00e83b30846 0x20a009c05f003a 0xef400b801300da) (w 0x2f2009c01d0766 0x5e3d6802b0a3a 0x762ad831d1205 0x15046b68adf0d25))) (q (q (w 0x960e08c490de2 0x83a038c7071905 0x20e06a8cd5043a 0xb6205ec05f0839) (w 0x17c3b340c580be 0x32602f87d2818f 0x154a066c05f1179 0x17c46a40e180be)) (q (w 0x42602f8914820f 0x1a088c05f12a9 0x17c4ec400780be 0x4f602f86ec8237) (w 0x2a920a1c05f0805 0x17c190414b80be 0x53e02f8afe829b 0x1d7a0a9c05f16e1))))) (q (q (q (q (w 0x17c43a415b80be 0x5b602f824482bb 0xbea095c05f0255 0x17c0a4418d80be) (w 0x66602f82968293 0x2a20cec05f11ad 0x17c47f40a980be 0x70602f8b30836b)) (q (w 0x2efa07ac05f01e9 0x17c15441d180be 0x7f602f8bba83ef 0xd6a0cfc05f033d) (w 0x17c548420f80be 0x8be02f82b2843b 0xbc211cc05f0635 0x17c20b424580be))) (q (q (w 0x9de02f830a84c7 0xa1a006c05f0019 0x17c281427d80be 0x13e02f804e850b) (w 0x10020ddc05f0375 0x17c018428780be 0x68e02f81a28063 0x8a101c05f0405)) (q (w 0x17c052402380be 0x1f602f807c814b 0x113206cc05f01b1 0x17c04d429780be) (w 0x17e02f8bcc8137 0x5f2154c21b0311 0xbe2065c0cb0026 0x9fc631417d8942)))) (q (q (q (w 0x32c09e87628567 0xafe1bc80c4856f 0x175c2db811d0c21 0x205c00042d580f6) (w 0x2d7216cc2db05d2 0x24e408342db8182 0xbce0d8834285e3 0x31f217cc30301e5)) (q (w 0x1eb41194207840e 0x5461e681508467 0xbee19c8b5d0461 0x30ca181c63f0d6d) (w 0x1a0c07586d519b2 0x1eb421280ef0262 0x91c12782a68263 0x24c085800b0d2a))) (q (q (w 0x1804341861d0132 0x18a4015424781de 0x91c28b82310f5a 0x18a419542478d9a) (w 0xc2e3d68247068a 0x3ac18180990551 0xc2c123866b0c3a 0x46414385c2848f)) (q (w 0xc2e300861d0c82 0x1ada123c0ef048e 0x203417d862f1786 0x187404c809301d6) (w 0xc2c0158311848e 0x1eb404c80d501de 0x3ca18dc00b19da 0x4c431780d519da)))))) (q (q (q (q (q (w 0x91c04c80930636 0x24e077830b0622 0x1adc1c18659029d 0xd1469a81988133) (w 0x19aa098c0931aa2 0x2428d85190132 0xc5a04cc1310126 0x24c004816513a2)) (q (w 0x26604c81310a1a 0x31402f81f5062d 0x5b404a81270732 0xfb448480090246) (w 0x2f4a04ac1650126 0x1a0c1fe86010616 0x24c098c3ed0c3a 0x25604a86b702ca))) (q (q (w 0x1a5409382810305 0x594005818f0216 0x25433541278dc2 0x1a0c6248126812b) (w 0x24c1f683f307f6 0xaba04ac165012a 0x68407941278f5a 0x25404c86a70c52)) (q (w 0x26417d802a829f 0x18a400280091576 0xcaa002c7ad012a 0x1eb404a86290132) (w 0x344c098866a82cb 0x24c0a781650d6e 0xd0a002c005013a 0x9f420841318f5a)))) (q (q (q (w 0x18741c186b713e6 0x1eb438285e282cb 0x187405a85c302ca 0x8c20b2c3830d6e) (w 0x1ae25b806b048a 0x5941fe830b13e5 0x1ac30e83830d6e 0xf840a6406b86fe)) (q (w 0xc040af82d082cb 0x314170834b046e 0x8c40b283ef061e 0x26403580570252) (w 0x2d425b837f012a 0xe0c35b80930c3a 0x87c366406b8f5a 0x1eb404a86d51a26))) (q (q (w 0x1eb438e802a82cb 0x264014862f0daa 0x3ca015c097013a 0x1a0c314820500d6) (w 0xac33580950132 0x26406a83428057 0xae3d6802b013a 0x2542a280990685)) (q (w 0x98461f406b8f5a 0x25e04a80ad0d06 0x2842f182510761 0x25434a8097013e) (w 0xac002861d0d06 0x30fc04a40978126 0x2842f180af0d06 0x24c0158005013e))))) (q (q (q (q (w 0x95436f409d8c3a 0x2842f1809d015f 0x140158093013e 0xae05785e2800b) (w 0x4b44a983710019 0x25c035824f0056 0x25400280ad187e 0x76418140058d06)) (q (w 0x2c9c0948545008e 0x26430e80050616 0x5943354005812a 0xe82002c14f000a) (w 0x4bc05d400d8f5a 0x74420584288057 0x24e3d6810c80d7 0x43a04ac7ad0275))) (q (q (w 0x1eb40c840978f5a 0x2763d682368133 0x255a04fc7ad1269 0x1eb44f340a18f5a) (w 0x4363d68b16815f 0x214a087c7ad044d 0x1eb412d412d8f5a 0x53e3d682728277)) (q (w 0x118a0b2c7ad0475 0x1eb401d41838f5a 0x6463d682b08077 0xb0207dc7ad01f5) (w 0x1eb410441998f5a 0x12e3d6804a8343 0x2ca045c7ad0115 0x1eb407b40b38f5a)))) (q (q (q (w 0x7463d6831281ef 0x5aa0fac7ad0609 0x1eb400d416b8f5a 0x8263d683288037) (w 0xba00fc7ad003d 0x1eb405b402f8f5a 0x5f63d6817c816f 0x3ca10fc7ad05e5)) (q (w 0x142d342278672 0x8de24b80f2800b 0x2aa06fc00b01bd 0x12740f740ab8a5a) (w 0x8ee290809c83df 0x33a122c51301e5 0x127407940cf8016 0x12cc6a880f2848f))) (q (q (w 0x170c1078965101a 0x3ac014861d0076 0x16fa107c5bb0ae6 0x17f404588690426) (w 0x3c4005867f0d22 0xd22045c5bb0ae6 0x147404584b301c2 0x58c01e8177062a)) (q (w 0x83c24f80f301fa 0x58c078800b006a 0xa407e85bb0ae6 0x12bc0ae83488117) (w 0x58c18a803d0116 0x3584276879e8117 0x84a107ccf90f42 0x1a042ff85c103a6))))))))) (q (q (q (q (q (q (q (q (w 0x15cc10780f30612 0x83e18f85f483a7 0x74c2db86110ce6 0x2c1708239006a) (w 0x6344c881570052 0x1b42b983f102c6 0x74e18a84af029a 0x8e633984f10be9)) (q (w 0x3466a980d10bf9 0x19fc254851d01e5 0x3460bb80d109e2 0x3440aa81cf01e5) (w 0x15d2068c573006a 0x74c58880d1080a 0x6340a6805700da 0x2c00184af02ba))) (q (q (w 0xfc40b181570052 0x3ca0c6c31507de 0x55c0bb80290a0e 0x2c34a80df062a) (w 0x12cc00b418d831a 0xfcc014814d092e 0xaac0da815702ee 0xfbc1fd818d07fa)) (q (w 0xb841264017862a 0x15c03680d10966 0xff407081b5002e 0xfc41f7815702c6) (w 0x5e014800b062a 0x3c42ed83fb036d 0x12cc10d82d30012 0x42c01e83150dde)))) (q (q (q (w 0x176c0da80170116 0x2400b80f10116 0x22e2878686802f 0x346014830901e5) (w 0x1cec01f84cd0691 0xfe257816f00da 0xfc340808b01a1 0x22e18a80170252)) (q (w 0x34618a803f01a1 0x1a4c140826b0c35 0x15cc00580d10db6 0xc5400b8129007e) (w 0x6442e0408b8116 0x15cc4c8808b0b92 0xc5400b8129007e 0x44c1c5814a807f))) (q (q (w 0x22e25782e90196 0x5c0458235007d 0x15cc6168158807f 0xe7c28c884b00da) (w 0x12bc00b83150006 0x34606e83308117 0x15cc06ecc2d01e5 0x6b20a5c06d0227)) (q (w 0xfc014814b062a 0xa3c02680488297 0x4c1bc80c502ba 0x14b400b8003014a) (w 0x15ca024c31511f2 0x1864404806d0a02 0x1241b183150692 0x52c28b86910b7e))))) (q (q (q (q (w 0x5c005808b02ee 0xfe01f84af1322 0x2c30881970c1d 0xec0cb85b48093) (w 0x2c375804901d6 0x19cc10785b68077 0xfc37580490076 0x1b4a01dc00b0082)) (q (w 0x34d428b85bf1592 0x8c4008820901e6 0xa401d85730fc6 0x10c005803f002e) (w 0x145c0594011807a 0x31411881d101e6 0x12dc37d87e30dde 0xfc00b8029062a))) (q (q (w 0xee01e804301d6 0x5dc473833f1a69 0xf418a85190a2e 0xfc00b80290262) (w 0x46008803b0ae6 0x1a4201dc0df059d 0xec28b819b11ce 0x4434a86730d36)) (q (w 0x2c01f8017062a 0x460058169007a 0x184430e8b8300fd 0x1a1c10986048077) (w 0x8e403f850f1a5a 0x12600b80290016 0x1a0c30082130b85 0x1bac01d80490d2a)))) (q (q (q (w 0x15c033806d0ae6 0x62c01f80170052 0x12dc0a6403b8016 0x13609381768093) (w 0x5c014831511ce 0x1fe01d803f101a 0x22e18a80090571 0xfc4052c0130419)) (q (w 0x5c18a80090006 0x22c06fc52d0167 0x124008801700fe 0x4618a80110076) (w 0x3c418a806d0091 0x3c406f403b8022 0x12413680f28093 0x12600b80290dea))) (q (q (w 0x44078808b002d 0x22e09481d880ff 0x4401d804900fe 0x6d2008c03f002e) (w 0xadc059403b91c6 0x2415c83ef0a5a 0xf0a01fc017062a 0x31c16f80a305fe)) (q (w 0x2941f4404987c6 0xc29688e70092 0x4400b83150012 0x240a024c03f007a) (w 0x7c41c781f9035a 0x5c024801107d2 0x1fe01f803d062a 0x1fc06382370ddd)))))) (q (q (q (q (q (w 0xf402481770a32 0x5c0148315007e 0x9d407940118022 0x53439e85ba802f) (w 0xc54008806d096e 0xcc413181248023 0x10c53b403f822a 0x1b418a88e70006)) (q (w 0xc5425b814d0022 0x22940a6404380da 0x10c425849108ba 0x12dc18a800300da) (w 0x2d432840438f6a 0xc541fb83ee8093 0x16413d823a80db 0x4dc4f980b503fe))) (q (q (w 0x40798ba10de2 0xfec1fe803b0662 0xfc41f780710026 0x3841a485850966) (w 0xc540d6880d00da 0x16602185730022 0x12cc038849702d5 0xc541f88011029a)) (q (w 0x2c5409e834680db 0x28e66a80f280ff 0xd1c03e81eb0001 0x1c40ad83f90076) (w 0x161425983770026 0xc540a683f107de 0x328a009c0590022 0x55c00183ef00fe)))) (q (q (q (w 0x4c036814d0966 0x94079403b862a 0xec08a83070676 0x10c4c8880d0ae6) (w 0x1fc0088001144a 0x55c00182f507de 0x58c09a814d0966 0xc54009806d07e2)) (q (w 0x4e18a83ef07f6 0x40c172839114fd 0x2ec1fe82d507d6 0x4c01b8067062a) (w 0xfe403e4025822a 0xde1db827d02b6 0x4c03380250662 0xc0948174804b))) (q (q (w 0x151406e80430022 0x55c28d80430ae6 0x440288315004a 0x2bc4616816a8007) (w 0xc540ab83ef056e 0x9600880430ae6 0x6c184897102a9 0xc00980570086)) (q (w 0xee01280110002 0xec66b81df198d 0x4c03380430ae6 0x4401280010006) (w 0xf8c04180f28007 0x26c3c485850486 0xc008800902d6 0x10c2b98c2d0436))))) (q (q (q (q (w 0x2bc404d8c828013 0x4410d80090027 0x9666381d68013 0xd9401b403b8c1e) (w 0x12cc1a480f1006a 0xc54001803d0012 0x183c0aa8024806f 0x239c02180110f16)) (q (w 0xc54001803d0012 0x10c0ae8130804b 0xc5400484b30692 0x5ca02cc003007a) (w 0x1bbc02c8163036a 0xc18a803d0966 0x239c39140598012 0xc18a8011007a))) (q (q (w 0x18fc66b40678012 0x4075806700b2 0xc54004801111ce 0x9401b8003007a) (w 0x197418481d680b3 0x3ac021863f0cd2 0x428c8025006e 0xf418a800911ce)) (q (w 0xc02c85450022 0x2661685728007 0x1b9a008c0fd07d9 0x25840794025829e) (w 0xf638f80f2806f 0x1752021c0d30ae5 0x16633b860f00f2 0x1762033cc6501e5)))) (q (q (q (w 0x308a036c6ab04aa 0x1802038c291051a 0x13a427f4079859a 0x1fe102888e80fb) (w 0x5aa041cd5b0ae5 0x2e7407940a58a36 0x2ee3d280f28167 0x45405e81e5019d)) (q (w 0x41c0638426819f 0x33c035836b06de 0x3ac0fe406b822a 0x9e40e181931856) (w 0x60414a8d6f0b6a 0x8dc03881e10596 0xa546b785c70a2a 0xc941fe803880e3))) (q (q (w 0x78461180398442 0x47403882c9058e 0x4543c6800b00a2 0x1c603583b70066) (w 0xb1c0f08039166d 0x46a01cc78d0592 0x3cc24b87a70406 0xa545d081e10f4a)) (q (w 0x364038803900ca 0x14408a806b076e 0xf5419d40398016 0x6d4178842680cb) (w 0xeda032c065022a 0x1882035c06507fa 0x1454059407190b2 0x2cc2a282a08167))))))) (q (q (q (q (q (q (w 0x46c083831900e2 0x36403584270852 0xe42b98065076e 0x2c02881150066) (w 0x1961eb87168073 0x1ae30381a10c01 0x171c2e48bf10b69 0x2fc430740718232)) (q (w 0x1ac03886210c46 0xf5c21383fb07e6 0x1ae08a803900ca 0x109c035821d0855) (w 0x1ae01c83d7022a 0xf5c2158023084d 0xc408a803900d6 0x142011c1150072))) (q (q (w 0x5140c4403181f6 0x852035c1470073 0x3ca038c12302ce 0x86c0db40b39a46) (w 0x49405e82d4818f 0x61c0cf40cf8046 0x33a069c1c70392 0xd2032c11500ca)) (q (w 0x1b9a011c0650046 0x4843ad40658496 0x3ca007c59b001e 0x2e3c2b940cf96f2) (w 0x59206ccc650672 0x14c2ca40dd8502 0x2760af809c80a7 0x13fa06fc45101e5)))) (q (q (q (w 0x126436d40d381a6 0x1f406940e18dc2 0x12e40d440d382de 0x5bc14e872d00ae) (w 0x40e011804c81f7 0x325a039c0730421 0x1cbc42b411984ae 0x2b403e41238f2e)) (q (w 0xa040bf82ea80fb 0x5443ca412589f6 0x22c11a41278196 0x40407182328117) (w 0x34e25a80d2826b 0x34a09bca6901e5 0x1ce0b7852b00e6 0x34e2f8858d0355))) (q (q (w 0x4f61fe850b0be9 0x52e08a81cd01a1 0x5360d382bf1285 0x14a0a7c1291452) (w 0x18c5804151896a 0x12d42b9415790d6 0x5760d982f882b7 0x182416d810f02ed)) (q (w 0x1b6400181290aae 0x5020b2c54503ea 0x155c00189bd05b6 0xd8412981268283) (w 0x2f1a0b3c50f0196 0x5a6295816f040e 0xbba0bac20b0d11 0x5c6037817110b6))))) (q (q (q (q (w 0x5fe36c84990dbd 0x49c5ae80b90201 0x2e60d986990006 0xc3c1ac89e30691) (w 0x60625981b8824f 0x6da0c3c063012d 0x841008173028e 0x8040b9806a828f)) (q (w 0x15ca035c0fd080a 0x9140bb418b8032 0x1c8c28a8044831b 0x1ec43d582f88323) (w 0x65e3d580f28327 0x1a7469681331999 0xa0407d857310d6 0x6d40a6811b0dce))) (q (q (w 0xa0c11a81291452 0x15ca07dc50f0d0e 0x1b7c0a8814d82ae 0x4a4287828301f6) (w 0x14ac3dc854501e6 0x7cc07dc54502ba 0xad4482824882a3 0x176c499829b0182)) (q (w 0x1ac44c856107ae 0x27e40b9899b0846 0x3f40d280111286 0x55a035c3fb0a56) (w 0x5dc6758cfd0a26 0x3ec00c857300d6 0x17c05440c182a2 0x92202fc3f707f2)))) (q (q (q (w 0x63c03882b50e52 0x51c0db85db1a4a 0x17c010801102e6 0x1c629580fd13f2) (w 0x1e7c67e80dd0f05 0x3ec0a880c100e2 0x7bc23e832e8153 0x164143845906a2)) (q (w 0x343c03180870d02 0x15cc0a880f31976 0x3ec035801902ee 0x16605480a30152) (w 0x1eac0c6806b00e1 0x3ec06c80590d32 0x275421c40598a56 0x18e1fd81a3045e))) (q (q (w 0x52c035cb810369 0x8d4031822700e3 0x16401181150a8a 0x3e40138006810f) (w 0xc8c00785610532 0x54c06283df01e2 0x246c0d782bb03fa 0x80401181150872)) (q (w 0x10a003c03507fa 0x1e7c67e86d90032 0x89a007c51319d6 0x214007802799aa) (w 0x52c01080070046 0x164043803507fa 0x1a542898246801f 0x335400786990d16)))))) (q (q (q (q (q (w 0xff40a58021000e 0x8c0428087006a 0x29c0b2400780b2 0x4a40a082350052) (w 0x16642ff400f800e 0x2c4285801f0043 0x3c25280750d02 0x14ac3da857302ee)) (q (w 0x7e4325811106c6 0x151c00381290282 0x4a40a082350052 0x1c29587b50ae6) (w 0x5043da82350262 0x1c09480290a56 0x9a403e8122801f 0xc0b7816901b6))) (q (q (w 0x4a40a083270aae 0x2e040da8429117e 0x1c1b184b3001e 0xf7c4c281ac803f) (w 0x10e00182d7061e 0x4a40a0823502b1 0x46436d4059800e 0x129403a86810db2)) (q (w 0x15cc021811100b2 0x4a40a08557003e 0x6d445f83630852 0x3e003800f1702) (w 0x3c349813b011d 0x1c094814102ee 0x22c0298130801f 0x4a401484b3001e)))) (q (q (q (w 0xa4081400f800e 0x18c0388053101a 0x12cc094800f022a 0x1e0038181000e) (w 0x1aa007c1bb0871 0x344bf401f87f6 0x9e40798043897e 0x250c0f6838f125e)) (q (w 0xa7c2a281a7029e 0x5aa00fc01f000e 0x10c0038053853e 0x7e003801f0082) (w 0x38c0798c3f05ed 0x7c03080f50202 0x89c003829f0a8a 0x7e0038545053e))) (q (q (w 0x1e8c162404183e6 0x3ac04980ad01c6 0x1c8c022805f0022 0x3ca00fc01f000e) (w 0x10419c800703c6 0xce400f80a3003e 0x7e00381930082 0x6ac34380a10ba9)) (q (w 0xf3408881770202 0x69c325829706c2 0xfec00f84b306c6 0x37a020c007053e) (w 0x104003829f03c6 0x19a4534810e8087 0x60c0ed817e80b3 0x5dc0218059016a))))) (q (q (q (q (w 0x4a414f804103b2 0x10600381e3003e 0x152021c19d0541 0x10600f84b30082) (w 0xa7c343825d02e9 0x2e040da88bf079a 0x156003801f0082 0xf5c0bb8bd301a5)) (q (w 0x154102829f026a 0x2e040da88bf06c2 0x166003801f0082 0x81402c80f50269) (w 0x6d445f836100aa 0xa7c020801f1702 0x335409b4055800e 0x154003829f0082))) (q (q (w 0x1a0c07b868880b3 0x154030c6870d02 0x94c032406b8082 0x1ac61f806584ca) (w 0x7640bb8059016a 0x1c094829f00aa 0x6a02ac041003e 0x7cc66a804514d2)) (q (w 0x6e003804100aa 0x10e065805f0085 0x60c0bf8cad01c1 0x6c021872301be) (w 0x10466a805503e6 0x4d200dc01f000e 0x7c0d3864b0222 0x197c33982050f62)))) (q (q (q (w 0x1eac1ba80070036 0x1c00d87b10d26 0x49c51c80c48083 0x1162598b81117e) (w 0x11434a84990449 0x4f428585f501de 0x1d6c05c8177016a 0x1a6c00a857302e2)) (q (w 0x7c00181290082 0x197c34987ab0ce6 0x8fc003801b0f62 0x30fc0304015803e) (w 0x21405a872300ca 0x1c400380510046 0xbc00a811500c6 0x5408a806300e2))) (q (q (w 0x78c00782268037 0xd41fe814b004e 0x45401187230036 0xb52003c007002a) (w 0x3e08a802b150e 0x5401a83fd000e 0x199a00ac017000f 0x3d42ef40178122)) (q (w 0x9c200dc8e10bfa 0x2c407583a906ee 0xa2c45f83cd013e 0x5dc29a801f87f6) (w 0x22fc03b81490222 0x125c14583fb06c6 0xdc0038275002a 0x13a013c00704ea)))))))) (q (q (q (q (q (q (w 0x52015c5bf0266 0x151400380270462 0x9c29f8014804f 0xbe29f8124802b) (w 0x9d4368817d0db1 0x3ca01bc027000e 0x10629f827517b2 0x125c1458363005d)) (q (w 0x1c01b8041002a 0x8c400a4027804e 0x52013c007004e 0x560138007113a) (w 0x2ca013c4b10ae5 0x246c685402f800e 0x39405e813302a6 0x42c5c74037881e))) (q (q (w 0x1014008803c8083 0x3b407586e70c0a 0x1b4c4338808808b 0x3ac38d851101fa) (w 0x1c017804501e6 0x3f41384045802a 0x202027c68901d6 0x15cc1fd83ef061a)) (q (w 0xb7434480eb0082 0x13c0bb80290cee 0x1c33f8015008a 0x3540bc801c809f) (w 0x13c13883fb07de 0x54022868901d6 0x76022868903c6 0x264097825717ed)))) (q (q (q (w 0xfbc1fd825f0212 0x331413883fb02c6 0x335413780ed01d6 0x7600e8045002a) (w 0x3ca022c63f02ed 0x3942df404f8e4a 0x61c10c40558bbe 0x42c5c7857301e6)) (q (w 0x3f4055803880b3 0xf401cc2890006 0x53202cc0590436 0x9e401540618586) (w 0x7fc1598c570bfa 0x25c02d821b0312 0xd4c10c80610a22 0xe2015c71f00b2))) (q (q (w 0xae38f802b0436 0xe610b81730289 0x1b4a015c02b01e5 0x1c017802b004a) (w 0x1c027801d002a 0x30c1fd8038804b 0xae10d80fd0216 0xe61fd80bd0bb5)) (q (w 0x5b455f803717ad 0x16d410d802b038a 0x3f4273809700b6 0xae01486770216) (w 0x43407282a517ed 0xae014802b02ee 0xe642e80fd0071 0x24c05880e517ed))))) (q (q (q (q (w 0x16c2e0803902ee 0xac2a48cbb012e 0x94014801d000e 0xae0128cd5002a) (w 0x86c66b809b0089 0x1c00e80250056 0x8a40d6401d802a 0x961b1835f095e)) (q (w 0xae00e8241005d 0xbe30283ff018d 0x3cc28883fd1011 0x42c07e8011005e) (w 0x1c076803d01d6 0xac2a180150a96 0x7fc1544011803a 0xf4140854318ae))) (q (q (w 0x1c01585430022 0x3ca008c01d002a 0x1c392801d0482 0x1c5ec40118022) (w 0xa2c008401d8022 0x44400d402b800e 0x5dc65f801f054e 0x5c04d864b04a6)) (q (w 0xac10d80090082 0x740168577092e 0x8c400a80070022 0x1c4b080070022) (w 0x3400b401b8022 0xc03788ad0512 0xb414580250012 0x4400a80070436)))) (q (q (q (w 0x7400d82810a96 0x2600880070462 0x2419b889d032d 0x8c01e4009800e) (w 0x460048007001b 0x3fa00ac0550e9d 0xdc1a780d702c6 0x21408a843901ca)) (q (w 0x5e01a83fd0046 0x116400b812b1ad9 0x4400a8545006a 0x1c0048121023e) (w 0x2401a83fd001e 0xff40a58230801f 0x24003800f006a 0x1c3d5800c801f))) (q (q (w 0x1222006c009001e 0x3441b3857303d2 0x125c1d383350952 0x4540078691001a) (w 0x15ca004c0070012 0x2c029400d8e8e 0x460f18cd4801f 0x7dc0758b1b012d)) (q (w 0x15cc07e805f07da 0x32ea00ac00f0032 0x5dc05a80f31aba 0x3c00c8573002a) (w 0x7dc4d885c6802b 0x3f402f83e9061a 0x6443c3872319da 0x3c005801505da)))))) (q (q (q (q (q (w 0x64466b804a802b 0x15cc00a866f0cc2 0x3e005800f0032 0x13200ac1390199) (w 0x29415e83610196 0x3a00bc00f0016 0x122007c017047e 0xb8a00bc85702be)) (q (w 0x234c00a808d020a 0x5dc4f980158016 0xd8c010401b801e 0x764068309016e) (w 0x15dc24b850b002e 0x3c00a80b50006 0x5600d817700ae 0x7200bc0190611))) (q (q (w 0x2d400c89f30a16 0x5400b800b0cd2 0x175200ac177001e 0x1abc09c815f025a) (w 0xc240f3836305fa 0x3c24b868108a2 0x1a1c0bb800b0cba 0x2d6c13b4015802a)) (q (w 0x4a44de8795030a 0x2c00a8529092e 0x5600a8043001e 0x27cc02b809d038d) (w 0x79c1028577092e 0x25fc6328573016a 0x3c17b83390016 0x4e41424017802a)))) (q (q (q (w 0x7603486aa8037 0xce200bc01702ed 0x77433b401f83e6 0x6c03f80328043) (w 0x15dc00586610d56 0x5400f80170672 0x12ac0064025801e 0x5400f8017004a)) (q (w 0x3c00a82f7001e 0x14842a28130801b 0x8c042800b00a2 0x1484074400f801a) (w 0x8c042800b00a2 0x214290816a802b 0x3400580510046 0x7e07781fc802f))) (q (q (w 0x130408b82870bc1 0x126431c801f00f2 0x3c08a8171000a 0x5c00681290006) (w 0x1600580308007 0xc00683390029 0x15140028686801f 0x34001800f0042)) (q (w 0x17bc0da84288007 0x1608a81a306c6 0xa8c036801d027d 0x68c290801b0d56) (w 0x15cc0f3805c801f 0x1400740178956 0x1440118085022a 0x45400a80170016))))) (q (q (q (w 0x2140058051016a 0x16001800d0046 0x16d42f983730b31 0x6c2ea811d022e) (w 0xe00680050006 0x21402885210261 0x2c008800d0046 0x3ca002c0030032)) (q (w 0xb64064400f8022 0x7ec4db85ef079a 0x14408a83630e8a 0x15cc03384ad0016) (w 0x8c04280510a42 0x2c0088005001a 0x5b2001c0030032 0x44023400581d6))) (q (w 0xc005821b0026 0x2240df80e6801b 0x2c0f386af045a 0x3408983630006) (w 0x44001821b0026 0x4c007400d8016 0x34145800b0436 0x38006)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14362787926),(1,1581087),(2,118207567249435),(3,15503720479),(4,1572895),(5,1581239),(17,1761313),(19,16175194158),(20,13893034107),(29,7919747102),(31,932350687727288353),(35,131956831371382),(51,113257885909039),(57,69823066965558152318287987),(61,83572547919905),(65,15503646766),(74,35737886392352),(81,16912400494),(82,7718420535),(83,549505682912428097),(87,596759038729620380975490334752),(93,67077591719966),(94,14429692049),(103,126452025376798),(116,64878904459323),(121,8188248174),(122,16174522521),(131,14564384972),(136,14564294809),(141,132505916858528),(148,1859699),(150,544983387358937113),(161,14832697501),(170,11677851678),(173,16040910894),(176,117659959230487),(179,571996610391686210433418420289),(189,131956831371294),(197,15503081518),(204,67078129016879),(209,16980517024),(220,15973408882),(222,3947959048583220944910),(224,121510599254173),(271,131949583581231),(273,292766964886405167),(280,16108011631),(286,15973671026),(300,105565330546718),(307,292764765259038737),(329,8255332382),(342,292766415130460189),(371,3947959051882494025745),(374,16174211127),(382,1085498365972971680),(474,1085494517279613073),(483,83567246254110),(487,15436013623),(522,10268844062),(553,128106460790951),(625,71938687118358557056229520),(674,1007731),(697,1425454),(855,1085481871218172070),(922,132505044336838),(937,132505648308384),(976,14362271774),(978,7986405406),(979,131955220668446),(1007,16107036702),(1011,126457662529566),(1012,13825335326),(1119,132505916866767),(1311,16980312272),(1421,113259361722383),(1467,14832697374),(1468,15436013598),(1486,131955220668463),(1542,15435948062),(1557,549472143847800858),(1567,517946396499173398),(1611,562985691509096480),(1635,1007646),(1669,963884682889658520),(1673,15503843511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2383728 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x360018cc70175 0x46c0e087530285 0x460b08c3e801f 0x15ca009c1e70ae5) (w 0x1abc2b9401582de 0x661da8572802f 0x15ca00dc1b102a9 0x1cc2b9401d807e)) (q (w 0x862718572803f 0x9600680030fbd 0x4b418e81070c29 0x2ddc2e68735117e) (w 0x11c409c815f08a6 0x134c26a82fd002e 0x1fa425283630026 0xc0058c0d0c36))) (q (q (w 0x1884012800d092e 0x2c001860d0006 0x2e12c8c968007 0x1ec1b980191a15) (w 0x3a2006c023022a 0x2430740138f4e 0x146c02340178006 0x1c3ef40198a8a)) (q (w 0x1e05280190006 0x8c400180090175 0x660018009198e 0x1e9410f80070315) (w 0x331c00c80030012 0x22003c0030012 0x2430840198006 0x44400840258006)))) (q (q (q (w 0x59c51f80af0916 0x2943f48c0d06c6 0x4a40038027004a 0x18841158259002e) (w 0x68a008c0030012 0x460038011022a 0x3032015c0a70c41 0x24663802b0316)) (q (w 0x1c01282ed0006 0x331c0cc40118022 0xc004802b8c36 0x46008800705da) (w 0xbe1e7802d8146 0xbc00180091819 0x148411e8000805f 0xbc256822b005a))) (q (q (w 0x188a000c0a5000e 0x24008822b0016 0x2e01280170006 0x343f480f50039) (w 0x2401780070c22 0x6c00580010006 0x600080030012 0x1e00080190c19)) (q (w 0x2e001800902f5 0xa4006cc0d019d 0x460018009000e 0x3600180090019) (w 0x1e0088d13000d 0xc0058009198d 0xc0048b788017 0x5e0c5800a8023))))) (q (q (q (q (w 0x2430780070025 0xea009c0170006 0x4c5ce80030012 0x143c0dc4013800e) (w 0x4c00086210c1a 0x2c0ad80030012 0x17ac13f82228017 0x5e20a80bd078e)) (q (w 0x186c00b8b1b0379 0x183c308861303aa 0x4c00387a10c3a 0x2e00580030012) (w 0xc0048cc70019 0x4e041860c801b 0x5e00080030012 0x1e8200cc0f50015))) (q (q (w 0x5c25580f3001e 0x184c005800d198e 0x3600380030012 0x32007c0010025) (w 0xa4c0dc400d8266 0x2c01380010c1a 0x2400387e701e6 0x99a008c0110006)) (q (w 0x2c00880f5078e 0x2400685ad0c22 0x7c0dc40138006 0x1c04a81cb0042) (w 0x2c25680030c22 0xf1c000860d002a 0x4c00686110032 0x186a005c0030012)))) (q (q (w 0x1c309860f05ce 0x342d686110016 0x42005c0030012 0x360018009001e) (w 0x19a007c3c70559 0x146154007800e 0x1e8430d80bf032a 0x183431080070a1e)) (q (w 0x18442f5827f0002 0xc0048cc70c1e 0x2c2f5800d001e 0xc00486110c1e) (w 0x8c3d0802a8003 0xc004800d0002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h93 h95 h97 h109 h111 h112 h117 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2383728 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1236,(R u109 Z2363 109),Z3957⟩,⟨Z401,Z1504,(R Z2722 u181 181),(R (R Z4060 u93 93) u117 117)⟩,⟨Z718,(R u98 Z1837 98),Z2997,Z718⟩,⟨(R u82 Z998 82),(R u109 Z2102 109),(R u63 Z3246 63),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1328 82),(R u112 Z2479 112),(R (R Z3979 u79 79) u124 124)⟩,⟨Z486,(R u63 Z1560 63),(R u63 Z2817 63),Z4107⟩,⟨Z785,(R u98 Z1942 98),(R u63 Z3037 63),Z785⟩,⟨(R u82 Z1107 82),Z2175,Z3756,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1387,(R u98 (R u82 Z2587 82) 98),(R Z4014 u124 124)⟩,⟨Z554,Z1646,(R Z2883 u184 184),(R Z4144 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1997,(R u63 Z3126 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),Z2216,(R Z3913 u117 117),(R Z1176 u95 95)⟩⟩,⟨⟨Z317,Z1428,Z2642,Z4038⟩,⟨Z613,Z1778,(R Z2938 u185 185),Z4164⟩,⟨Z922,Z2044,(R (R Z3227 u125 125) u128 128),Z922⟩,⟨Z1213,(R u109 Z2307 109),(R Z3935 u117 117),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,(R u112 Z2368 112),(R Z3962 u79 79)⟩,⟨Z405,Z1516,Z2755,(R Z4064 u93 93)⟩,⟨Z723,(R u98 Z1841 98),(R Z3015 u124 124),Z723⟩,⟨(R u82 Z1008 82),(R Z2114 u97 97),(R u63 Z3265 63),(R u82 Z1008 82)⟩⟩,⟨⟨Z176,Z1337,(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z3985 u93 93)⟩,⟨(R Z509 u66 66),(R u63 Z1568 63),(R u63 Z2824 63),Z4111⟩,⟨Z794,(R u98 Z1950 98),(R u127 Z3061 127),Z794⟩,⟨(R u82 Z1115 82),(R Z2193 u171 171),Z3895,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,Z1391,(R Z2616 u179 179),Z4019⟩,⟨(R Z561 u79 79),(R (R Z1656 u95 95) u128 128),Z2898,Z4152⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2008 u111 111),(R u63 Z3139 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1181 u95 95),(R Z2221 u111 111),Z3917,(R Z1181 u95 95)⟩⟩,⟨⟨Z333,(R Z1446 u124 124),Z2646,(R Z4045 u117 117)⟩,⟨Z617,Z1789,Z2947,Z617⟩,⟨Z951,(R u112 Z2051 112),(R u63 Z3234 63),Z951⟩,⟨Z1218,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3939,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1283 u93 93),Z2374,(R Z3966 u79 79)⟩,⟨(R u65 Z441 65),Z1540,Z2799,Z4073⟩,⟨(R Z749 u143 143),Z1882,(R u63 Z3023 63),(R Z749 u143 143)⟩,⟨Z1021,(R u98 Z2152 98),(R u63 Z3271 63),Z1021⟩⟩,⟨⟨(R Z189 u66 66),(R Z1363 u155 155),Z2512,Z3995⟩,⟨Z519,(R u63 Z1573 63),(R u127 Z2841 127),Z4117⟩,⟨Z817,(R Z1983 u167 167),Z3073,Z817⟩,⟨Z1129,Z2199,Z3900,Z1129⟩⟩,⟨⟨Z293,Z1400,Z2629,Z4028⟩,⟨Z594,(R u98 Z1735 98),(R Z2907 u128 128),(R Z4156 u124 124)⟩,⟨(R u82 Z906 82),Z2021,(R Z3200 u190 190),(R u82 Z906 82)⟩,⟨Z1189,(R u112 Z2250 112),Z3922,Z1189⟩⟩,⟨⟨(R Z347 u79 79),(R Z1469 u157 157),Z2679,Z4049⟩,⟨(R u109 Z653 109),(R Z1794 u97 97),(R Z2960 u125 125),(R u109 Z653 109)⟩,⟨Z962,Z2056,(R u63 Z3238 63),Z962⟩,⟨Z1226,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3944,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1319 82),(R u63 Z2402 63),(R Z3975 u79 79)⟩,⟨(R u65 Z449 65),Z1546,(R u63 Z2808 63),(R Z4077 u124 124)⟩,⟨Z779,(R u98 Z1932 98),(R u63 Z3030 63),Z779⟩,⟨(R (R Z1071 u93 93) u117 117),(R u98 Z2160 98),Z3488,(R (R Z1071 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1369,(R u34 (R u18 Z2551 18) 34),Z4006⟩,⟨Z542,(R Z1630 u160 160),(R Z2855 u117 117),Z4121⟩,⟨(R u112 Z822 112),Z1988,(R Z3093 u188 188),(R u112 Z822 112)⟩,⟨(R Z1155 u151 151),Z2206,Z3906,(R Z1155 u151 151)⟩⟩,⟨⟨Z308,Z1421,Z2636,(R Z4032 u124 124)⟩,⟨Z607,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,(R (R Z4160 u117 117) u124 124)⟩,⟨(R u82 Z912 82),Z2040,Z3223,(R u82 Z912 82)⟩,⟨Z1201,Z2258,Z3928,Z1201⟩⟩,⟨⟨Z387,Z1500,(R Z2697 u124 124),(R Z4054 u93 93)⟩,⟨Z703,(R u98 Z1827 98),Z2965,Z703⟩,⟨Z966,(R u109 Z2091 109),(R u63 Z3242 63),Z966⟩,⟨Z1230,(R u112 (R u109 Z2357 109) 112),Z3950,Z1230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,(R u109 Z2364 109),Z3958⟩,⟨Z402,Z1507,(R Z2724 u181 181),(R Z4061 u93 93)⟩,⟨Z719,(R u98 Z1838 98),Z2998,Z719⟩,⟨(R u82 Z999 82),(R u109 Z2103 109),(R (R u63 Z3247 63) u191 191),(R u82 Z999 82)⟩⟩,⟨⟨Z139,(R u82 Z1329 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R Z3980 u79 79)⟩,⟨Z489,(R u63 Z1562 63),(R u63 Z2820 63),Z4108⟩,⟨Z788,(R u98 Z1943 98),(R u127 Z3055 127),Z788⟩,⟨(R u82 Z1109 82),Z2179,Z3765,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1388 u95 95),Z2594,Z4016⟩,⟨Z558,Z1649,(R Z2884 u184 184),Z4146⟩,⟨(R u82 (R u65 Z862 65) 82),Z2000,(R u63 Z3128 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1177 u95 95),(R Z2217 u111 111),Z3914,(R Z1177 u95 95)⟩⟩,⟨⟨Z320,Z1432,Z2643,Z4039⟩,⟨Z614,Z1779,Z2941,(R Z4165 u124 124)⟩,⟨Z935,(R u112 Z2045 112),(R Z3229 u128 128),Z935⟩,⟨Z1215,(R u109 Z2309 109),Z3936,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1271,(R u112 Z2369 112),(R Z3963 u79 79)⟩,⟨(R u65 Z434 65),Z1519,Z2793,Z4067⟩,⟨(R Z745 u143 143),Z1850,(R Z3017 u124 124),(R Z745 u143 143)⟩,⟨(R u82 Z1009 82),(R u98 Z2145 98),(R u63 Z3266 63),(R u82 Z1009 82)⟩⟩,⟨⟨Z186,Z1341,(R (R u112 (R Z2486 u111 111) 112) u128 128),(R Z3986 u93 93)⟩,⟨(R Z510 u66 66),(R u63 Z1569 63),(R u63 Z2826 63),(R Z4112 u124 124)⟩,⟨Z814,Z1958,(R u127 Z3062 127),Z814⟩,⟨(R u82 Z1119 82),(R Z2195 u171 171),Z3896,(R u82 Z1119 82)⟩⟩,⟨⟨Z275,(R Z1392 u95 95),(R Z2619 u179 179),Z4022⟩,⟨(R Z563 u79 79),(R (R Z1657 u95 95) u128 128),Z2901,(R Z4153 u117 117)⟩,⟨(R u82 Z901 82),(R Z2009 u111 111),Z3177,(R u82 Z901 82)⟩,⟨Z1182,(R Z2222 u111 111),Z3918,Z1182⟩⟩,⟨⟨Z336,Z1452,Z2647,Z4046⟩,⟨Z618,Z1790,Z2948,Z618⟩,⟨Z952,(R u112 Z2052 112),(R u63 Z3235 63),Z952⟩,⟨Z1222,(R (R u109 Z2324 109) u111 111),(R Z3940 u79 79),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1286 u93 93),Z2375,(R Z3969 u79 79)⟩,⟨(R u65 Z443 65),Z1541,(R Z2802 u117 117),(R Z4074 u117 117)⟩,⟨(R Z750 u143 143),(R u109 Z1887 109),(R u63 Z3024 63),(R Z750 u143 143)⟩,⟨Z1023,(R u98 Z2154 98),(R u63 Z3273 63),Z1023⟩⟩,⟨⟨(R Z190 u66 66),(R Z1364 u155 155),(R (R Z2537 u97 97) u117 117),Z3996⟩,⟨Z522,Z1606,(R u127 Z2849 127),Z4118⟩,⟨(R u112 Z818 112),(R Z1984 u167 167),Z3080,(R u112 Z818 112)⟩,⟨(R Z1151 u151 151),Z2200,Z3901,(R Z1151 u151 151)⟩⟩,⟨⟨(R Z296 u66 66),Z1401,Z2630,(R Z4029 u117 117)⟩,⟨Z596,(R u98 Z1736 98),(R Z2909 u128 128),Z4157⟩,⟨(R u82 Z907 82),Z2027,(R Z3201 u190 190),(R u82 Z907 82)⟩,⟨Z1190,Z2253,Z3923,Z1190⟩⟩,⟨⟨(R Z348 u79 79),(R Z1470 u157 157),Z2680,(R Z4050 u93 93)⟩,⟨(R (R Z665 u79 79) u93 93),(R Z1795 u97 97),(R Z2961 u125 125),(R (R Z665 u79 79) u93 93)⟩,⟨Z963,(R u112 Z2057 112),(R u63 Z3239 63),Z963⟩,⟨Z1227,Z2329,(R Z3945 u93 93),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1322 82),(R u112 Z2472 112),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u65 Z450 65),(R Z1547 u93 93),(R u63 Z2811 63),Z4078⟩,⟨Z780,(R u98 Z1936 98),(R u63 Z3031 63),Z780⟩,⟨(R (R Z1074 u93 93) u117 117),(R u98 Z2161 98),Z3495,(R (R Z1074 u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z227 65),Z1370,(R u98 (R u82 Z2577 82) 98),(R Z4008 u117 117)⟩,⟨Z546,(R Z1631 u160 160),Z2859,(R Z4122 u124 124)⟩,⟨(R u112 Z823 112),Z1990,(R Z3094 u188 188),(R u112 Z823 112)⟩,⟨Z1161,Z2210,Z3907,Z1161⟩⟩,⟨⟨Z309,Z1423,Z2639,Z4033⟩,⟨Z610,Z1746,(R Z2933 u185 185),(R Z4161 u117 117)⟩,⟨(R u82 Z914 82),Z2041,(R (R Z3224 u125 125) u128 128),(R u82 Z914 82)⟩,⟨Z1202,(R u112 Z2262 112),Z3929,Z1202⟩⟩,⟨⟨Z388,Z1501,(R Z2699 u124 124),(R Z4057 u93 93)⟩,⟨Z705,(R u98 Z1828 98),Z2966,Z705⟩,⟨Z967,Z2093,(R u63 Z3243 63),Z967⟩,⟨Z1231,(R u112 (R u109 Z2358 109) 112),Z3954,Z1231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1248,(R u109 Z2365 109),(R Z3959 u124 124)⟩,⟨Z403,Z1509,(R Z2726 u181 181),(R Z4062 u93 93)⟩,⟨Z720,(R u98 Z1839 98),Z3010,Z720⟩,⟨(R u82 Z1000 82),Z2106,(R u127 Z3257 127),(R u82 Z1000 82)⟩⟩,⟨⟨Z172,(R u82 Z1331 82),(R u112 (R Z2483 u111 111) 112),Z3982⟩,⟨Z497,(R u63 Z1563 63),(R u63 Z2821 63),(R Z4109 u117 117)⟩,⟨Z789,(R u98 Z1944 98),(R u127 Z3056 127),Z789⟩,⟨(R u82 Z1113 82),Z2183,Z3774,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1389 u95 95),Z2596,Z4017⟩,⟨(R Z559 u79 79),(R (R Z1654 u95 95) u128 128),Z2888,Z4148⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2005 u111 111),(R u63 Z3135 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1179 u95 95),(R Z2218 u111 111),Z3915,(R Z1179 u95 95)⟩⟩,⟨⟨Z329,Z1437,Z2644,Z4043⟩,⟨Z615,Z1780,Z2942,Z4166⟩,⟨Z948,(R u112 Z2046 112),(R u63 Z3232 63),Z948⟩,⟨Z1216,(R u109 Z2311 109),Z3937,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,(R u112 Z2370 112),(R Z3964 u79 79)⟩,⟨(R u65 Z437 65),Z1538,Z2794,Z4068⟩,⟨(R Z747 u143 143),Z1852,Z3018,(R Z747 u143 143)⟩,⟨(R u82 Z1010 82),(R u98 Z2148 98),(R u63 Z3268 63),(R u82 Z1010 82)⟩⟩,⟨⟨Z187,Z1343,Z2488,Z3988⟩,⟨Z512,(R u63 Z1571 63),(R u127 Z2837 127),Z4113⟩,⟨Z815,(R Z1979 u167 167),(R u127 Z3063 127),Z815⟩,⟨(R u82 Z1120 82),(R Z2196 u171 171),(R Z3897 u79 79),(R u82 Z1120 82)⟩⟩,⟨⟨Z282,(R Z1393 u95 95),Z2623,Z4023⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1669 1) 34),Z2904,Z4154⟩,⟨(R u82 Z902 82),(R Z2010 u111 111),(R Z3198 u190 190),(R u82 Z902 82)⟩,⟨Z1184,Z2223,(R Z3919 u79 79),Z1184⟩⟩,⟨⟨Z342,Z1456,Z2652,Z4047⟩,⟨Z621,Z1791,Z2958,Z621⟩,⟨Z960,(R u112 Z2054 112),(R u63 Z3236 63),Z960⟩,⟨Z1223,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3942,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1287 u93 93),(R u63 Z2399 63),(R Z3970 u79 79)⟩,⟨(R u65 Z446 65),Z1542,(R Z2804 u117 117),Z4075⟩,⟨Z777,(R u109 Z1893 109),(R u63 Z3025 63),Z777⟩,⟨Z1038,(R u98 Z2157 98),Z3325,Z1038⟩⟩,⟨⟨(R Z191 u66 66),(R Z1366 u155 155),(R Z2538 u97 97),Z4004⟩,⟨Z531,(R Z1628 u160 160),(R u127 Z2850 127),(R Z4119 u117 117)⟩,⟨(R u112 Z819 112),Z1985,Z3083,(R u112 Z819 112)⟩,⟨(R Z1153 u151 151),Z2204,(R Z3902 u93 93),(R Z1153 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1404,Z2632,Z4030⟩,⟨Z598,(R u98 Z1737 98),(R Z2910 u128 128),(R Z4158 u117 117)⟩,⟨(R u82 Z909 82),Z2030,Z3221,(R u82 Z909 82)⟩,⟨Z1191,(R u112 Z2254 112),(R Z3924 u93 93),Z1191⟩⟩,⟨⟨(R Z352 u79 79),(R Z1471 u157 157),Z2692,(R Z4051 u93 93)⟩,⟨Z671,(R Z1796 u97 97),(R Z2963 u125 125),Z671⟩,⟨Z964,Z2060,(R u63 Z3240 63),Z964⟩,⟨Z1228,Z2348,Z3946,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R u112 Z2474 112),(R Z3977 u79 79)⟩,⟨(R u65 Z452 65),(R Z1551 u93 93),(R u63 Z2814 63),Z4081⟩,⟨Z782,(R u98 Z1937 98),(R u63 Z3035 63),Z782⟩,⟨Z1076,Z2166,Z3496,Z1076⟩⟩,⟨⟨(R u65 Z231 65),Z1375,(R u98 (R u82 Z2583 82) 98),Z4010⟩,⟨Z547,Z1643,(R Z2880 u184 184),Z4123⟩,⟨(R Z824 u79 79),Z1991,(R Z3096 u188 188),(R Z824 u79 79)⟩,⟨Z1162,Z2211,Z3911,Z1162⟩⟩,⟨⟨Z310,Z1425,Z2640,(R Z4034 u93 93)⟩,⟨Z611,Z1763,(R Z2934 u185 185),Z4162⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2042 112),(R (R Z3225 u125 125) u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,(R u112 Z2267 112),Z3933,Z1210⟩⟩,⟨⟨Z392,Z1502,Z2708,(R Z4058 u93 93)⟩,⟨Z706,(R u98 Z1829 98),Z2977,Z706⟩,⟨Z969,(R u109 Z2096 109),(R u63 Z3244 63),Z969⟩,⟨Z1234,(R u112 (R u109 Z2359 109) 112),Z3955,Z1234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1264,(R u112 Z2367 112),Z3960⟩,⟨Z404,Z1510,Z2753,(R (R Z4063 u93 93) u124 124)⟩,⟨Z722,(R u98 Z1840 98),(R Z3013 u124 124),Z722⟩,⟨(R u82 Z1007 82),(R u109 Z2109 109),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨Z175,(R u82 Z1332 82),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3984⟩,⟨Z498,(R u63 Z1566 63),(R u63 Z2823 63),Z4110⟩,⟨Z791,(R u98 Z1948 98),(R u127 Z3057 127),Z791⟩,⟨(R u82 Z1114 82),(R Z2191 u171 171),Z3866,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1390 u95 95),(R Z2615 u179 179),(R Z4018 u93 93)⟩,⟨(R Z560 u79 79),(R (R Z1655 u95 95) u128 128),Z2897,(R Z4150 u124 124)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2006 u111 111),(R u63 Z3137 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1180 u95 95),(R Z2219 u111 111),(R Z3916 u124 124),(R Z1180 u95 95)⟩⟩,⟨⟨Z330,(R Z1444 u124 124),Z2645,Z4044⟩,⟨Z616,Z1781,Z2946,(R Z4167 u124 124)⟩,⟨Z950,Z2047,(R u63 Z3233 63),Z950⟩,⟨Z1217,(R u109 Z2320 109),(R Z3938 u124 124),Z1217⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1282 u93 93),(R u112 Z2371 112),(R (R Z3965 u79 79) u93 93)⟩,⟨(R u65 Z440 65),Z1539,Z2795,Z4072⟩,⟨(R Z748 u143 143),(R u109 Z1880 109),(R u63 Z3019 63),(R Z748 u143 143)⟩,⟨(R u82 Z1011 82),(R u98 Z2151 98),(R u63 Z3269 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R Z188 u66 66),Z1355,Z2499,Z3994⟩,⟨Z518,(R u63 Z1572 63),(R u127 Z2840 127),Z4116⟩,⟨(R u112 Z816 112),(R Z1982 u167 167),(R Z3068 u124 124),(R u112 Z816 112)⟩,⟨(R u82 Z1121 82),Z2198,Z3899,(R u82 Z1121 82)⟩⟩,⟨⟨Z287,Z1394,Z2628,Z4027⟩,⟨Z592,(R u34 (R Z1729 u2 2) 34),(R Z2906 u128 128),Z4155⟩,⟨(R u82 Z903 82),Z2011,(R Z3199 u190 190),(R u82 Z903 82)⟩,⟨Z1187,Z2233,Z3921,Z1187⟩⟩,⟨⟨Z345,Z1457,Z2665,(R Z4048 u124 124)⟩,⟨(R u109 Z651 109),Z1792,(R Z2959 u125 125),(R u109 Z651 109)⟩,⟨Z961,(R u112 Z2055 112),(R u63 Z3237 63),Z961⟩,⟨Z1225,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3943,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R u63 Z2401 63),(R Z3974 u79 79)⟩,⟨(R u65 Z447 65),Z1545,Z2806,Z4076⟩,⟨Z778,(R (R Z1901 u97 97) u117 117),(R u63 Z3029 63),Z778⟩,⟨Z1052,(R u98 Z2158 98),Z3328,Z1052⟩⟩,⟨⟨(R u65 Z221 65),(R Z1367 u155 155),(R (R Z2539 u97 97) u117 117),Z4005⟩,⟨Z541,(R Z1629 u160 160),(R u127 Z2852 127),Z4120⟩,⟨(R u112 Z821 112),Z1987,(R Z3092 u188 188),(R u112 Z821 112)⟩,⟨(R Z1154 u151 151),Z2205,Z3903,(R Z1154 u151 151)⟩⟩,⟨⟨Z300,Z1413,Z2633,Z4031⟩,⟨Z599,(R u98 Z1739 98),(R Z2911 u128 128),(R Z4159 u117 117)⟩,⟨(R u82 Z910 82),(R u112 Z2039 112),Z3222,(R u82 Z910 82)⟩,⟨Z1192,(R u112 Z2256 112),Z3925,Z1192⟩⟩,⟨⟨Z383,(R Z1473 u157 157),(R Z2695 u124 124),(R Z4053 u93 93)⟩,⟨Z700,(R u98 Z1826 98),(R Z2964 u125 125),Z700⟩,⟨Z965,Z2064,(R u63 Z3241 63),Z965⟩,⟨Z1229,(R u112 (R u109 Z2356 109) 112),Z3949,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1325 82),(R u112 Z2476 112),(R Z3978 u79 79)⟩,⟨Z455,(R u63 Z1557 63),(R u63 Z2815 63),Z4103⟩,⟨Z783,(R u98 Z1938 98),(R u63 Z3036 63),Z783⟩,⟨(R u82 Z1103 82),Z2170,Z3639,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1376,(R u98 (R u82 Z2586 82) 98),Z4012⟩,⟨Z548,Z1644,(R Z2881 u184 184),Z4142⟩,⟨(R u18 (R u1 Z840 1) 18),Z1994,(R u63 Z3125 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,Z2212,Z3912,Z1167⟩⟩,⟨⟨Z314,Z1426,Z2641,Z4035⟩,⟨Z612,Z1777,(R Z2935 u185 185),(R Z4163 u124 124)⟩,⟨Z917,Z2043,(R (R Z3226 u125 125) u128 128),Z917⟩,⟨Z1212,(R Z2273 u124 124),Z3934,Z1212⟩⟩,⟨⟨Z400,Z1503,(R Z2721 u181 181),(R Z4059 u93 93)⟩,⟨Z716,(R u98 Z1836 98),Z2978,Z716⟩,⟨(R u82 Z997 82),(R u109 Z2097 109),(R u63 Z3245 63),(R u82 Z997 82)⟩,⟨Z1235,(R u109 Z2362 109),(R Z3956 u117 117),Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
