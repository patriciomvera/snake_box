import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 548875) (lf 3825541159) (lf 15772278987) (lf 7986896983)) (node (lf 43433863553039) (lf 35737416622125) (lf 16309199059) (lf 3293509)) (node (lf 118207768879239) (lf 64874944446486) (lf 15101198496) (lf 286750)) (node (lf 18144022470673) (lf 7084401006900703232156) (lf 132507057873069) (lf 128655746220096))) (node (node (lf 10134560903) (lf 32438747488267) (lf 44535523106831) (lf 136905574121656)) (node (lf 44532435656719) (lf 132503030849705) (lf 1761367) (lf 3219847)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 4353927054535982596134) (lf 12482723875)) (node (lf 53328528744465) (lf 12953460897) (lf 7449927727) (lf 126457662455886))) (node (node (lf 110511187435657) (lf 4094009387) (lf 53331750412305) (lf 974959)) (node (lf 1812127763) (lf 7717953587) (lf 66526426882073) (lf 136349106503696)) (node (lf 10537361547) (lf 549472143847866394) (lf 136905372803303) (lf 16241279011)) (node (lf 1008911880453030032) (lf 98531217785703672605851654) (lf 4501537042520553046098) (lf 136354475212896))) (node (node (lf 13624270987) (lf 61026184060943) (lf 123709085556881) (lf 3350935)) (node (lf 99516339658901) (lf 12685058227) (lf 6510338079) (lf 133051108442136)) (node (lf 720662262378037388) (lf 35738221977629) (lf 67627146371115) (lf 12482797626)) (node (lf 98967590600866) (lf 5436416071) (lf 16712114419) (lf 98967590600866)))) (node (node (node (lf 1335431) (lf 12416524455) (lf 1053955576194228362) (lf 974935)) (node (lf 25840603750407) (lf 62125695688745) (lf 14430134419) (lf 3342675)) (node (lf 117657878806662) (lf 8120639541) (lf 106994141352965631956762658) (lf 12885426206)) (node (lf 35736342749209) (lf 12886425774) (lf 16175177901) (lf 13825065027))) (node (node (lf 11208351879) (lf 102816082665643) (lf 4058707078566841499662) (lf 16443613373)) (node (lf 97316510998665) (lf 132504104607917) (lf 4353854988144777674774) (lf 10939924496)) (node (lf 828750302635278472) (lf 1116998273120764072) (lf 128108608643239) (lf 548899)) (node (lf 106113677893785) (lf 614467) (lf 62129856716849) (lf 136353267253326))) (node (node (lf 900812294652502150) (lf 11611234445) (lf 62128917192721) (lf 8658034801)) (node (lf 10134659219) (lf 102816485367955) (lf 66526963769369) (lf 10939990040)) (node (lf 837755303000948874) (lf 12685107371) (lf 136904835915945) (lf 102266258800686)) (node (lf 811043) (lf 113812943986823) (lf 134706483716307) (lf 16241279077))) (node (node (lf 86321394720907) (lf 495422350444281894) (lf 132505178546321) (lf 3309861)) (node (lf 954862087519248530) (lf 12416622741) (lf 1843297) (lf 95667980976156)) (node (lf 846764701413179532) (lf 103916399665309) (lf 4501501008774590709802) (lf 12483076154)) (node (lf 3154436103) (lf 15638012103) (lf 16443662517) (lf 3154436103)))) (node (node (node (lf 89070240874630) (lf 11879653513) (lf 15906480331) (lf 4722911483303528562744)) (node (lf 113809185431691) (lf 62126769446957) (lf 5973385299) (lf 3309923)) (node (lf 3246879176145877778452) (lf 8120639529) (lf 133056343859362) (lf 15033171998)) (node (lf 53330676293663) (lf 576496490458316832) (lf 7584211051) (lf 15435874371))) (node (node (lf 13356032135) (lf 129205167055019) (lf 114363102478534) (lf 1933500)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 118211594469526) (lf 9664225296)) (node (lf 17044376608779) (lf 67624059232307) (lf 127558852821158) (lf 14362632278)) (node (lf 123708011454621) (lf 1679561) (lf 132506990739664) (lf 128657222615126))) (node (node (lf 5033287691) (lf 15906250925) (lf 114912858316945) (lf 8657969217)) (node (lf 12013723795) (lf 837768498751226002) (lf 1720474) (lf 10201096216)) (node (lf 88521223397517) (lf 12550824091) (lf 132506789159081) (lf 117659421818926)) (node (lf 1859747) (lf 127008023109831) (lf 134156727894194) (lf 133056342933606))) (node (node (lf 112710479126669) (lf 11879702699) (lf 8855378520966094717072) (lf 3309863)) (node (lf 5838675991) (lf 3825623079) (lf 4722803383716721393696) (lf 113260167282716)) (node (lf 17044242358287) (lf 12685107357) (lf 129207851638955) (lf 133053390143546)) (node (lf 127005338443943) (lf 15638012041) (lf 136905641074869) (lf 127005338443943)))) (node (node (node (lf 4764852231) (lf 15637749897) (lf 15906480269) (lf 16712106216)) (node (lf 113811198697611) (lf 97318524526737) (lf 16443416787) (lf 3277173)) (node (lf 101715631349911) (lf 106115288703129) (lf 958565) (lf 16107044894)) (node (lf 35736342732817) (lf 12953559217) (lf 7449960551) (lf 16643981379))) (node (node (lf 110510650499207) (lf 8633859947400709554314) (lf 113813011087502) (lf 1056863)) (node (lf 7674638256168252850312) (lf 8855234388183685070992) (lf 66526426882133) (lf 126453501706256)) (node (lf 10404098780955983101962) (lf 67623924949035) (lf 1908841) (lf 15704342563)) (node (lf 123708011454609) (lf 1630279) (lf 1990771) (lf 126458870415456))) (node (node (lf 11476770955) (lf 8707709976289488486540) (lf 132506252353743) (lf 3195139)) (node (lf 14161436819) (lf 3825639475) (lf 53332555767837) (lf 10201374744)) (node (lf 103914386186381) (lf 1548349) (lf 1117020816129196200) (lf 131953073193006)) (node (lf 1482915) (lf 963883583378350214) (lf 2007157) (lf 136355146301546))) (node (node (lf 1171471) (lf 11745452199) (lf 12470512450370236071954) (lf 3309881)) (node (lf 5838725143) (lf 3422871575) (lf 15101198496) (lf 128653330300956)) (node (lf 423355959239426062) (lf 12953559213) (lf 129207784521898) (lf 117660629778496)) (node (lf 1035923583082487970) (lf 129206509478091) (lf 8121147495) (lf 1035923583082487970))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825606697) (lf 13893197963) (lf 974963)) (node (lf 25840603750411) (lf 26941189365777) (lf 14295916691) (lf 3342661)) (node (lf 83573018345606) (lf 64874541793302) (lf 1859683) (lf 1335326)) (node (lf 35736342749213) (lf 1581243) (lf 15906726093) (lf 131954281152576))) (node (node (lf 11208302727) (lf 58827831894059) (lf 61028331806735) (lf 8255332459)) (node (lf 2951695242168969052172) (lf 106114751783057) (lf 52232641470487) (lf 83572547584016)) (node (lf 720660063086346376) (lf 136902151184537) (lf 4353927054535982366758) (lf 12483584058)) (node (lf 53330676293657) (lf 106115557171361) (lf 7449731119) (lf 128656685744206))) (node (node (lf 110512261177481) (lf 4094042157) (lf 62127843434513) (lf 974943)) (node (lf 5570224147) (lf 3959840787) (lf 66526963769429) (lf 85772107743256)) (node (lf 12550643867) (lf 549472143847800858) (lf 132506789404873) (lf 16241680498)) (node (lf 319523) (lf 98531217821732469624815622) (lf 4501537042520553046066) (lf 15435874405))) (node (node (lf 11476885643) (lf 25841409253391) (lf 132505178579089) (lf 3162391)) (node (lf 117108525703317) (lf 12148170901) (lf 6376054863) (lf 136349643374616)) (node (lf 846764701413228692) (lf 35738221912093) (lf 4501501009324950700106) (lf 113262180548666)) (node (lf 1368103) (lf 7047094345) (lf 136905641320661) (lf 1368103)))) (node (node (node (lf 1204363) (lf 11342766217) (lf 6241755211) (lf 2039929)) (node (lf 43432789794823) (lf 35737416622097) (lf 133605092909203) (lf 3318163)) (node (lf 1253401) (lf 4362543145) (lf 106994141370980030466244642) (lf 548894)) (node (lf 53328528793625) (lf 1581121) (lf 132507057627309) (lf 14362001475))) (node (node (lf 13355835527) (lf 129204361732267) (lf 4058707078566841466894) (lf 1999084)) (node (lf 114908697043081) (lf 132503030833297) (lf 4353854987594686316566) (lf 95667175669776)) (node (lf 828750302635262088) (lf 1116994424494424216) (lf 128108608413863) (lf 13825064995)) (node (lf 123705863938201) (lf 680003) (lf 132507057856721) (lf 123159664394326))) (node (node (lf 1138699) (lf 15906218155) (lf 101553901283135817486237712) (lf 8658034785)) (node (lf 10403094675) (lf 133603213615283) (lf 14161633435) (lf 95667712540696)) (node (lf 1286173) (lf 12685107355) (lf 128108608430249) (lf 105564793733166)) (node (lf 1368227) (lf 127008023060679) (lf 134706483716275) (lf 16643981413))) (node (node (lf 95117487743115) (lf 495422350444281870) (lf 132506252353681) (lf 3326245)) (node (lf 1237015) (lf 16443187381) (lf 53332555800609) (lf 102265050841116)) (node (lf 18144022454295) (lf 12685107381) (lf 130307900334283) (lf 126456320278586)) (node (lf 6912598055) (lf 13490512009) (lf 134706483601589) (lf 6912598055)))) (node (node (node (lf 1105927) (lf 15637815465) (lf 13758980237) (lf 4722911483303528431672)) (node (lf 96216999387271) (lf 35737416572945) (lf 6241820755) (lf 3342691)) (node (lf 3246879176145877778440) (lf 8120639513) (lf 133056612294818) (lf 827422)) (node (lf 18143888220177) (lf 576496490458251296) (lf 7584211047) (lf 15704342595))) (node (node (lf 7305658333200028598407) (lf 129204361715851) (lf 936862535504150670) (lf 1056891)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 14430126230) (lf 113259361976336)) (node (lf 32437673631771) (lf 67624059232299) (lf 1044962122311188646) (lf 15033172003)) (node (lf 106113677861009) (lf 1745097) (lf 132506990739632) (lf 131955757547606))) (node (node (lf 2885902347) (lf 12684992653) (lf 123709085573321) (lf 8657838145)) (node (lf 14161207443) (lf 1089973376486105250) (lf 1654938) (lf 113259898847256)) (node (lf 103914654638235) (lf 12550758555) (lf 136904835670185) (lf 123156980039726)) (node (lf 10773348927599370633250) (lf 118211393151111) (lf 134156727763122) (lf 136354877866086))) (node (node (lf 112711552966797) (lf 97318524510351) (lf 8855446076609772716176) (lf 3162411)) (node (lf 2080563219) (lf 3825623063) (lf 4722803383716721328160) (lf 117658213859356)) (node (lf 144132232251097102) (lf 106115557138589) (lf 129758144512202) (lf 136351925076026)) (node (lf 127004935774343) (lf 1044949476249747592) (lf 16443416757) (lf 127004935774343)))) (node (node (node (lf 2617434119) (lf 8560118009301034123400) (lf 1062963875027697804) (lf 136905574121656)) (node (lf 113811198697607) (lf 132503030849709) (lf 14295916693) (lf 3342709)) (node (lf 101715094462601) (lf 136902151184565) (lf 1892455) (lf 16241279006)) (node (lf 53328528777233) (lf 12953559201) (lf 7449960527) (lf 117661569302606))) (node (node (lf 92919001325703) (lf 8633913990596238000266) (lf 1712209) (lf 1007735)) (node (lf 7674638256168252833928) (lf 8855301943827363070096) (lf 53332287348809) (lf 128652524994576)) (node (lf 102814874558611) (lf 67623924949019) (lf 66528037642343) (lf 15704809578)) (node (lf 864779649611399312) (lf 47834058006599) (lf 67627817787443) (lf 128657893703776))) (node (node (lf 13624254603) (lf 1433647) (lf 123709085573265) (lf 3227907)) (node (lf 7748434236364146507923) (lf 4094107701) (lf 53332555702301) (lf 126454038577176)) (node (lf 103914654638221) (lf 35738222026805) (lf 1117024664621220008) (lf 133052584837166)) (node (lf 1417385) (lf 1035941177416278150) (lf 66528306159669) (lf 133057014022256))) (node (node (lf 17043571204103) (lf 11745452175) (lf 14430150867) (lf 3350935)) (node (lf 5838659591) (lf 7986274327) (lf 1843360) (lf 131951865233436)) (node (lf 423355409148067854) (lf 12953559197) (lf 1941613) (lf 123158187999296)) (node (lf 1035920284480454790) (lf 113813212455051) (lf 8121147479) (lf 1035920284480454790))))) (node (node (node (node (lf 1138823) (lf 7046897705) (lf 129206509461643) (lf 7986798679)) (node (lf 43432789794827) (lf 62125695688749) (lf 133604958691475) (lf 3342663)) (node (lf 117657945956498) (lf 1515577) (lf 63229100089443) (lf 11677319198)) (node (lf 53328528793629) (lf 1581231) (lf 15906726061) (lf 133053792796736))) (node (node (lf 13355786375) (lf 90068884478223274941366282) (lf 61028197523471) (lf 8255332411)) (node (lf 97316511015053) (lf 132503030849681) (lf 4353854988144777773126) (lf 85771570872336)) (node (lf 828750302635278484) (lf 136901614182553) (lf 4353927053985891008550) (lf 12885426211)) (node (lf 53330676293649) (lf 869298094524989600) (lf 1974385) (lf 131955220676686))) (node (node (lf 110512261243017) (lf 11879686315) (lf 62128917192777) (lf 909407)) (node (lf 3422773267) (lf 7718002739) (lf 53332287332377) (lf 10200793112)) (node (lf 12550627475) (lf 549471593488007194) (lf 132506789404841) (lf 16643981347)) (node (lf 352291) (lf 118211393167559) (lf 4501537042520552914994) (lf 15704342629))) (node (node (lf 13624369291) (lf 61026049810471) (lf 132506252353737) (lf 3244315)) (node (lf 117110136348821) (lf 16443154611) (lf 6376054815) (lf 10469228572)) (node (lf 846764701413228684) (lf 106115557187741) (lf 4501501009324950700074) (lf 117660227125306)) (node (lf 3154452519) (lf 5436416009) (lf 136905641320629) (lf 3154452519)))) (node (node (node (lf 1335435) (lf 15637749927) (lf 6241787981) (lf 66528440164409)) (node (lf 43433863667727) (lf 62126769446959) (lf 16309182611) (lf 3162467)) (node (lf 31338296188951) (lf 4362543129) (lf 133606435250403) (lf 13825064990)) (node (lf 35736342749201) (lf 35738222010417) (lf 15906480301) (lf 15033172035))) (node (node (lf 11208417415) (lf 102815948431499) (lf 4058707078016750108686) (lf 16376496316)) (node (lf 114910844559501) (lf 106114751733905) (lf 118211661586583) (lf 102264245534736)) (node (lf 1269787) (lf 1531963) (lf 127008828350631) (lf 13825761358)) (node (lf 106113677893777) (lf 811075) (lf 132507057856689) (lf 14362124374))) (node (node (lf 1812062219) (lf 12685025453) (lf 123709085573325) (lf 8658034753)) (node (lf 14161191059) (lf 133602810945683) (lf 1720522) (lf 102264782405656)) (node (lf 33537051025421) (lf 103916399648939) (lf 136905372803273) (lf 11677491246)) (node (lf 1400995) (lf 118210990497927) (lf 134706483585203) (lf 128658296356966))) (node (node (lf 95118293049483) (lf 495422350444249102) (lf 8855446076609906966728) (lf 3162407)) (node (lf 2080579607) (lf 16443220149) (lf 53332287299617) (lf 105563585773596)) (node (lf 18144022454287) (lf 103916399599773) (lf 130307900334251) (lf 128655343566906)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 16712114389) (lf 88859811084653856798556166)))) (node (node (node (lf 1543626759) (lf 12416524425) (lf 15906513101) (lf 4722911483302723125304)) (node (lf 113809185431687) (lf 62126769446953) (lf 7852433491) (lf 3309929)) (node (lf 84122774184073) (lf 66524816023577) (lf 827491) (lf 15435874334)) (node (lf 35736342732825) (lf 576496490189815840) (lf 7584211023) (lf 16107044931))) (node (node (lf 84122371432583) (lf 129205167022219) (lf 114363102478478) (lf 1056887)) (node (lf 7674638247921714299016) (lf 7084346957107568115856) (lf 14430027926) (lf 117657408552976)) (node (lf 32437673615379) (lf 67624059232283) (lf 127558852591782) (lf 15033720928)) (node (lf 123705863905425) (lf 1745101) (lf 132506990543024) (lf 133055269191766))) (node (node (lf 5033385995) (lf 15906349229) (lf 132505178595529) (lf 3162371)) (node (lf 12013756563) (lf 1089970077883973778) (lf 14094516378) (lf 117657945423896)) (node (lf 86322065875085) (lf 102816351084699) (lf 1117024664621465768) (lf 126455514972206)) (node (lf 1384611) (lf 127007486173319) (lf 1099011914909499570) (lf 131957099724906))) (node (node (lf 918828891648401546) (lf 11879702695) (lf 1728595) (lf 3309867)) (node (lf 5838659603) (lf 7986421799) (lf 4722803383716452892704) (lf 123155772080156)) (node (lf 423355959239458838) (lf 12953559221) (lf 129758144512170) (lf 12885450816)) (node (lf 127005338427527) (lf 1663051) (lf 1117027414004367540) (lf 127005338427527)))) (node (node (node (lf 4764917767) (lf 1400875) (lf 1695823) (lf 16712106168)) (node (lf 783705509597364358) (lf 106114751783081) (lf 16443416725) (lf 3252619)) (node (lf 101715094446217) (lf 136901614280857) (lf 61029808365607) (lf 16643981342)) (node (lf 53330676293661) (lf 12953526449) (lf 7449960495) (lf 123159127523406))) (node (node (lf 110511187370119) (lf 1417261) (lf 62127843434573) (lf 1007727)) (node (lf 1204243) (lf 1466419) (lf 66526963769431) (lf 131951059927056)) (node (lf 10537361555) (lf 270248416591036442) (lf 66527500754985) (lf 16107044899)) (node (lf 1008911880453062808) (lf 56630687948871) (lf 64329148424243) (lf 131956428636256))) (node (node (lf 10403045515) (lf 26941189349415) (lf 132505178595473) (lf 3293443)) (node (lf 86321931657363) (lf 7852236853) (lf 6510338135) (lf 128653061865496)) (node (lf 103914386137229) (lf 35738222026797) (lf 1925227) (lf 136351119769646)) (node (lf 1482921) (lf 1035945575462789254) (lf 13724904574675183108148) (lf 136355548954736))) (node (node (lf 25840603766799) (lf 792729753094504590) (lf 133605092925651) (lf 3178821)) (node (lf 84023517438318590189256710) (lf 64874944544806) (lf 15101198496) (lf 133051376877596)) (node (lf 1318945) (lf 12685058205) (lf 16175177963) (lf 12885729344)) (node (lf 1384489) (lf 15772262603) (lf 991351) (lf 1384489))))) (node (node (node (node (lf 1204359) (lf 11879653543) (lf 15772246155) (lf 974951)) (node (lf 43433863536651) (lf 35737416622121) (lf 16309215443) (lf 3211601)) (node (lf 117657945956486) (lf 4362543157) (lf 106993846205060452603936802) (lf 12482723870)) (node (lf 18144022437905) (lf 1532079) (lf 16175177933) (lf 136352327729216))) (node (node (lf 10134610055) (lf 90068884532266470469812234) (lf 4058707078566841499718) (lf 8255266875)) (node (lf 114909770817679) (lf 106114751766673) (lf 4353854988144777773078) (lf 9663922192)) (node (lf 828746454143238280) (lf 864792845361676440) (lf 128108608643271) (lf 12886237248)) (node (lf 88521223381137) (lf 581699) (lf 62129856913457) (lf 133054732320846))) (node (node (lf 900812294115631238) (lf 12684992683) (lf 53331750363153) (lf 576527830432464990)) (node (lf 5570256915) (lf 92487031319405306755432466) (lf 53332287234073) (lf 10200834072)) (node (lf 12550627467) (lf 12685107379) (lf 136904835915977) (lf 16644333688)) (node (lf 417827) (lf 127007486189767) (lf 4501537041969656250418) (lf 16107044965))) (node (node (lf 13624500363) (lf 61026049777679) (lf 123709085524113) (lf 3178789)) (node (lf 954862087250813074) (lf 12685090997) (lf 6375989279) (lf 10940022812)) (node (lf 846763051944411276) (lf 12953559227) (lf 4501501009324950503466) (lf 123157785346106)) (node (lf 6912548903) (lf 14027399367) (lf 16443662549) (lf 6912548903)))) (node (node (node (lf 1335443) (lf 12416589993) (lf 14027432139) (lf 4722911483303528562776)) (node (lf 96216999387275) (lf 62125695688721) (lf 1089988771796639890) (lf 3260771)) (node (lf 48930482233367) (lf 8120705081) (lf 128658297348258) (lf 14362001438)) (node (lf 53328528793617) (lf 576496490458316848) (lf 1080994218401956012) (lf 827459))) (node (node (lf 13355901063) (lf 129205167038635) (lf 114912858300615) (lf 1999036)) (node (lf 114910844690577) (lf 132504104607913) (lf 14430126278) (lf 105562780467216)) (node (lf 17044376608787) (lf 33539064487979) (lf 127558852821190) (lf 14362001443)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 132507057660081) (lf 126458199326806))) (node (node (lf 2885804043) (lf 11879686285) (lf 132505178595533) (lf 8657969249)) (node (lf 10403111059) (lf 133603213598867) (lf 14094516378) (lf 105563317338136)) (node (lf 51131384569883) (lf 103916399648923) (lf 136905372803241) (lf 113261375242286)) (node (lf 1466531) (lf 127007083520135) (lf 134156727894226) (lf 131956831289446))) (node (node (lf 95118293082253) (lf 495421800352890894) (lf 8265082710607389065360) (lf 3211559)) (node (lf 47830836387863) (lf 16443154581) (lf 4722803383716721393744) (lf 10469531676)) (node (lf 18144022421519) (lf 12685107373) (lf 130307900137643) (lf 131953878499386)) (node (lf 96218610196615) (lf 14027399305) (lf 16712114357) (lf 96218610196615)))) (node (node (node (lf 2617368583) (lf 15637881001) (lf 14027432077) (lf 136905641238713)) (node (lf 113811198713999) (lf 62126769446929) (lf 6241820693) (lf 3285391)) (node (lf 101715094462613) (lf 94300641436780481642561560) (lf 860261) (lf 15704342558)) (node (lf 53328528777241) (lf 12953559225) (lf 7584210991) (lf 16241279043))) (node (node (lf 92918464454791) (lf 6862972516324592599178) (lf 114363102445710) (lf 1056879)) (node (lf 7674638256168252850316) (lf 8855301943827497320616) (lf 118211594469526) (lf 123154966773776)) (node (lf 32437673615371) (lf 32439015923739) (lf 127008761233574) (lf 15436374118)) (node (lf 123708011454617) (lf 14228750536) (lf 132506722107568) (lf 136353804124246))) (node (node (lf 10403029131) (lf 15906218125) (lf 114912858284177) (lf 3187075)) (node (lf 14161240211) (lf 1482805) (lf 14094516378) (lf 123155503644696)) (node (lf 103914386186389) (lf 846779546229620890) (lf 1080992019110232232) (lf 128654538260526)) (node (lf 1417379) (lf 127008023044231) (lf 133605831098546) (lf 133056611369066))) (node (node (lf 918828892453707914) (lf 97318524477583) (lf 63227757748243) (lf 3309875)) (node (lf 2080563207) (lf 7986421783) (lf 1843408) (lf 126454307012636)) (node (lf 423355959239458830) (lf 106115557073053) (lf 129758144315562) (lf 113262583201856)) (node (lf 783718705347707014) (lf 13893214411) (lf 8121147507) (lf 783718705347707014)))) (node (node (node (lf 9597689991) (lf 32438747504683) (lf 61028331806791) (lf 16712007864)) (node (lf 927820697673220230) (lf 97318524493969) (lf 134154714497172) (lf 3187075)) (node (lf 101715631349897) (lf 106115288604825) (lf 4353927054535982596166) (lf 11678277678)) (node (lf 35736342700049) (lf 12953526433) (lf 7449927759) (lf 13825253454))) (node (node (lf 92919001391241) (lf 3288703019) (lf 62128917192783) (lf 1007711)) (node (lf 1812111379) (lf 3959857203) (lf 53332287348761) (lf 133050571571216)) (node (lf 102814874558603) (lf 549472143847866410) (lf 108807456308923179341512744) (lf 16107462768)) (node (lf 1008911880453062800) (lf 47834057990151) (lf 63228563054643) (lf 133055940280416))) (node (node (lf 11476787339) (lf 26941189316623) (lf 132506252353741) (lf 3326211)) (node (lf 117108257235091) (lf 12416622771) (lf 6510338127) (lf 131951596797976)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 61030076801067) (lf 105565599039546)) (node (lf 1482925) (lf 1646665) (lf 13724918087123332661300) (lf 136355683172466))) (node (node (lf 43432789811215) (lf 1450033) (lf 118211795902611) (lf 3195205)) (node (lf 118207768879251) (lf 64874944544790) (lf 15101198496) (lf 136349911810076)) (node (lf 18144022470681) (lf 12684992669) (lf 132507057873101) (lf 126456722931776)) (node (lf 3288670247) (lf 13758980235) (lf 7986896999) (lf 3288670247))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d2a3f0c487095d 0x1aba3f1c28f052e 0x1f8e3f186ab051a 0x10fc2ca84df084d) (w 0x164c2ca87a08fcb 0x10e41f384348fcf 0x1fae2fc851e8fd3 0x1fb63e785970ea9)) (q (w 0x1fb42c985a10eb1 0x1fbe03e826a8fdb 0x14923f8c28b0729 0x14ec3e047f383d6) (w 0x17c04e47f58f72 0x1fe622884348fef 0x14ba3fdc2970729 0x17e430747fd8a1a))) (q (q (w 0xc541ca47ff8a76 0x200e18786129003 0x20160c884e109e9 0xbf2403c5930c8d) (w 0x10042664809861e 0x2036106855a9017 0x42407c027086d 0xf141e983b707f6)) (q (w 0x114422b83b687f7 0x204e1dc84a49023 0x13d240ac1eb04d1 0xa341ca48178876) (w 0x206e1af86fa9033 0x184a40ec3b9086d 0x40425a481f860a 0x17e42fd87ae9043)))) (q (q (q (w 0x16442cc87ce9047 0x1f4c30287b6904b 0x17ec3a848239046 0x17f43db48278eba) (w 0x181c3e948298c12 0x88c135482b8bfa 0x6440c686b6905b 0x20c625e84f4905f)) (q (w 0x20ce0e782cf0021 0x9a241ac45b086d 0xf9c25a4837851a 0x20ee29d85229073) (w 0x62c41ec0ed02f1 0x210616f82d0907f 0x1be2421c57d0b61 0x592422c6f10802))) (q (q (w 0x17842e9484786f6 0x212e2be85729093 0x21361bd83710ebd 0x1c12427c54d0c31) (w 0x1cc40084851870a 0x21561bd870890a7 0x215e38886530e11 0x216636786530dad)) (q (w 0x216e09e81410021 0x21763af86530ecd 0x216e0a1872310b5 0x4242fc7270021) (w 0x1c8c00848618e6a 0x218e1e884308e47 0xeda432c3f709a5 0x21a63bb8867889a))))) (q (q (q (q (w 0x21ae38684e50f35 0x21b638484e50ef1 0x21ac27384e30e1d 0x21be2fe87a890d7) (w 0x1c3a438c6090ef1 0xc3c3db48738c12 0x165c13648758ef2 0x1dec18787c090ef)) (q (w 0x1eac2fd87c090f3 0x1cc639881e090f7 0x21f63b285fb0ee5 0x1c3243fc5fd0e39) (w 0x14fa440c7190b2a 0x19aa29fc5970b42 0x134a330c1d30cc2 0x34c268466b8806))) (q (q (w 0x22162f0861c9107 0x221e27284dd0e21 0x22263c385f70f09 0x1f02445c5fd0f0d) (w 0x17842e8488d8bfa 0x22462868574911f 0x224e384864d0e39 0x15341db845f09ed)) (q (w 0x225630e861f0bda 0x186244bc3c5086d 0x19443c348998bc2 0x15043d7489b8c92) (w 0x192c38e489d8f66 0x193c3e0489f8e22 0x161c2da48a18c92 0x1dec32587869147)))) (q (q (q (w 0x194c32687c0914b 0x151429a48a5914a 0x5e438248a783e2 0x1c1427287509153) (w 0x10c4030809c9157 0x139c38248ad886e 0x100c26648af8e9e 0x1c642c887169163)) (q (w 0x1c542cf870c9167 0x1c342cd8716916b 0x1bf41af8770916f 0x22ee2d187769173) (w 0x22f638e84e70f51 0x22fe38e84e50f6d 0x1eba38fc71f0021 0x42460c79b0b3e))) (q (q (w 0x1384387472d8e5a 0x1c52443c8870f56 0x1c5a461c7b909c2 0x231e38d88c58a0a) (w 0x1efc464c5050f75 0x1c0a465c8c709c2 0x1f4a39ac73509c2 0x12ca466c7b90c96)) (q (w 0x8342db48cf88fe 0xfb42ac48d1840e 0x1f52469c5b50b66 0x1bda46ac5990b26) (w 0x235e3b587150266 0x22843de864b0fb9 0x1f542ce87589143 0x165c2c8875691b3)))))) (q (q (q (q (q (w 0x12f43ae48d991b2 0x16743dd48db8ea2 0x150c1f948dd8ea6 0x91c12a857691bf) (w 0x238e1ea843691c3 0xcaa472c2230685 0x1fc2195c1db03be 0xb141a048e78c72)) (q (w 0x16402f80b091d3 0x23b623d84b091d7 0xca60ed81df0651 0x184a477c20f0569) (w 0x11ec1db48f18992 0x23d61e9843891e7 0x10da47bc21707e5 0xb1418148f98876))) (q (q (w 0x23f634f865491f7 0x23fe0e980030cce 0xbfa480c5390c21 0x128e31f85c50946) (w 0x240e3ec830f0f01 0x195632b86550005 0x23c232bc3e707b9 0xbc21b48f18626)) (q (w 0x241e162833e920b 0xc02484c3130601 0x195c21a490b861a 0x21d41c846578872) (w 0x243e15e82fe921b 0x1b8a488c27f0729 0x7e2489c30d061e 0x88c3ae41f98396)))) (q (q (q (w 0xc3c3a549158ee6 0x24660f58300922f 0xeda48dc3130c25 0x7ac137491d88aa) (w 0x14460e88510923f 0x248603180650af1 0x11ba491c4010871 0x24962d985b507da)) (q (w 0x249e02f80610af1 0xa3c494c1eb04d9 0x24b618783949257 0x170a497c57d0ae9) (w 0x138438649318bb2 0x139c388493389be 0x1004499c9330f3a 0x24de2ec862a926b))) (q (q (w 0xbf249cc35f0721 0x15f4315493b858a 0x1b1427086d6927b 0x25061478268927f) (w 0x171a4a1c30f0e11 0xa3c1354945858a 0x51424484d6928f 0x1cd639a80109293)) (q (w 0xc4c4a5c0ed05fd 0x253e07f84b0929b 0x1d9a4a8c2c505fd 0x15ec49b4953928a) (w 0x138438249558b82 0x51426849578ea6 0x1eec270871692b3 0x18c4176862a92b7))))) (q (q (q (q (w 0x257e23a85c692bb 0x123a4b0c4810999 0xab405849638932 0x259e22a843692cb) (w 0x18c24b4c5af0b1d 0x150c2d8496b8af6 0x25be0f1853292db 0x16c24b8c3590725)) (q (w 0x116427b49738af6 0x25de20084d692eb 0x1af24bcc6390ff5 0x96c14687590516) (w 0x25f6189878692f7 0x135a4bfc3c50969 0xf4421c4981890e 0x1ddc22988689307))) (q (q (w 0x261602e843490d3 0x12c24c3c53b0c21 0x10c24c4c02d0062 0x33c259498b878a) (w 0x263e24484ae931b 0x26463bb8869086d 0x156215dc1df0575 0x15662d885b50426)) (q (w 0x1c224c9c24d0701 0x12da4cac77709ce 0xf9c1db499787a6 0x266627b84b5081e) (w 0x1dec3bc84b308f6 0x12d24cdc4df09c6 0x1c9c23d848907f6 0x21b44cd87770966)))) (q (q (q (w 0x1dec270870887f7 0x266e25a886c8e4f 0x217c43680d70965 0xfec21a802b00ba) (w 0xfec26989951336 0x266e040826a87f7 0x139c434847b0965 0x1c9c1fd870910da)) (q (w 0x26760f5852087f7 0x12ba4cfc3f70865 0x2686067885f005e 0x13424d1c42f095d) (w 0x13324d2c3fb1342 0x26964d284d100ca 0x139c3bb88690865 0x269e032805d0e12))) (q (q (w 0x26524aac9550ac5 0x1c9c4d384d30806 0x269423d83fb095a 0x9c2738990932b) (w 0x11ec4ca885f0e12 0x1c9c4d284ad01a6 0xb7c19343fb87f6 0x187410b85568e4f)) (q (w 0xfec43649918c32 0x219e229886687f7 0x19f2364c6c90021 0x19f61d7800311fa) (w 0x21b615f82c311fd 0x23f6036837702bd 0xeda0eac1d50021 0xfb41db499588ca))))))) (q (q (q (q (q (q (w 0x269e147826c934b 0xeda4d4c1eb0605 0x112427a40438086 0x26b624384b29357) (w 0x13424d7c3fd09a5 0xd7c1c949b18902 0x26d631983909367 0x18624dbc4010861)) (q (w 0x85c30e49b98aa6 0x18fc0ba49bb8c32 0x23c62fe88f0937b 0x26fe06a834f0291) (w 0x270627280ef02e9 0x191a296c52d0a21 0xf9c29a49c38bee 0x14342e749c587da))) (q (q (w 0x272612a862a938f 0x134426680650811 0xb942e685f49397 0x273e3268390939b) (w 0x274627d81af08e1 0x274e1da83b309ee 0x27562b483370b8d 0x10a24ebc2af0b65)) (q (w 0x1224ecc595087e 0x8544edc02507d6 0x27762a085b6842b 0x5da4cac45f1329) (w 0x4cc0ba49df80fe 0x14ec264861493c3 0x1a8c0c086c293c7 0x2dc00f804893cb)))) (q (q (q (w 0xf4425b401f8176 0x2616032898493cf 0xe524f4c5a30c8d 0x160c2b949eb8fc6) (w 0x12a24f7c3f913db 0x1fc0bc49f181e2 0x27d607c84a893e7 0x191a4fbc0f902e9)) (q (w 0xdc437449f98b3e 0x1a0e34183ae93f7 0x173a4fec0350241 0x1ffc3ac49ff8bce) (w 0x28060be81748fff 0x1fb43f5c53b0fd5 0x1d2a501c7550eb2 0x10ec2794a0590a2))) (q (q (w 0x28260db84fa940f 0x27fa505c5ab0c31 0x1ffc3aa4a0d8ad6 0x12bc01784b28fff) (w 0x284603f842a941f 0x284e21a802b0861 0x10e250ac43b09dd 0x285e4cb83d3004e)) (q (w 0x246a506ca0d0999 0xf6c257491b8982 0x284c1ee43db941e 0x63c2794a198862) (w 0x287620a84f69437 0x283450fc583076d 0x28860c88704941b 0x13c2511c481143d))))) (q (q (q (q (w 0x82430f4a2591b6 0xf62513c5490a62 0x28a629785310062 0x14da515c3d50a6d) (w 0x2832406c52f101a 0x150430c4a0d9446 0x28b601484369447 0x245c18981b70d95)) (q (w 0x28c62f0862a945f 0x28ce0c781a51409 0x13c251ac0ed02e9 0x28cc3554a37830a) (w 0x28ee01a80b29473 0xeba51ec3fd0999 0x140c2e746818d02 0x6541c84a3f8bb2))) (q (q (w 0x17e4324860e9483 0x28f41db4a438a76 0x62c0d18a04948b 0x29261c9874a948f) (w 0x63c3a582b30d55 0x3e417f4a4b8322 0x293e0a384d6949b 0x2912528c3bd0fc9)) (q (w 0x28343154a458bce 0x18aa522ca4514a7 0x167c28f4a558bce 0x29660c2817494af) (w 0xd361a68247046d 0x12ba52dc40f09ed 0x15042d84a5d87a2 0x29863ff875c94bf)))) (q (q (q (w 0x1d72531c30d0729 0x143a532ca310c92 0x72c0fb450f83a2 0x144e0e8851283ef) (w 0x8da16ac1cf05a9 0x73411d4237839a 0x8e60e682388477 0xb4a0fdc1cb03f5)) (q (w 0x73c16842d3839e 0x21060e7884085a3 0x8921a6c1cf0699 0x14642ee4225838a) (w 0x201632988048bbb 0x89a1e1c3a70785 0x14642ef4227838a 0xb1e0e382c68bbf))) (q (q (w 0x7b223cc3ab08f1 0xe9c1e041ed8386 0x14260e485088783 0x142a283c1c90a0d) (w 0x138441f450b8392 0x14fe28b853e907f 0x23c2467c0ff119d 0x193c4d548f18c96)) (q (w 0x128e30184a29357 0x13d2533c4dd0951 0x139c4ef4a6989be 0x29ae270817493bf) (w 0x278a4fac60913e9 0x12fc4f849e38c96 0x29b6304864693e3 0xa454c8af1151)))))) (q (q (q (q (q (w 0x197c001465d8cba 0x196632c80028cbf 0x74a001c65b0005 0x19a40e9465b8cce) (w 0xebe33f83ae83a7 0x198a333c69f0d19 0x1a7c33646638d3e 0x19b634f86728cd3)) (q (w 0xeba32cc6a10cb1 0x1a7400143af8d42 0x19ce34b868e8007 0x1a0232ec68b0cb9) (w 0x19ec32f467f8d16 0x72e0e580108cbf 0x420ecc1d90021 0x73400841d183a2))) (q (q (w 0x73e0e78010839b 0x420ebc1d70021 0x1cdc008467b8e06 0x1a2e3a180108d03) (w 0x42346c73f0021 0x1d1c008468f8dce 0x1a7639d80108d2f 0x782008c6a90021)) (q (w 0x340f040098012 0x3e00781e0801b 0x141a0f0c3ad0a11 0xeb42854507875a) (w 0x78628a81e08a13 0x1422283c5150a0d 0x12644e645098a2a 0x1a7e20a89688a17)))) (q (q (q (w 0x27da350c5fd1011 0x137c4ec46a989ca 0x1c0e2cb88368dcf 0x277a39bc5fd1299) (w 0x13944fa473b831e 0x1d0e2fc89e28e7f 0x18aa3a3c60913e1 0x29141db88098932)) (q (w 0x296c2b94969941a 0x29144b48a0d0b92 0x10d402f871e939b 0x27364e68a5293b3) (w 0x18ba4f1c5990c8d 0x27c6326874b0736 0xedc4fac48113fd 0x294e4e6850f13ff))) (q (q (w 0x296e0068009039d 0x19da537c5870ab1 0x3e425346778cba 0x277c3824a718e0a) (w 0x1aac269874f025a 0x5f4230840f089a 0x294e52984fb09ee 0x105422f8a650eb1)) (q (w 0x27ac3a54a6589ee 0x174424c85d693d7 0x29d646c864694e7 0x1c1253bc59b0c8d) (w 0xee42134a7982ee 0x29f618a839094f7 0x18bc53fc2e105a1 0x1344540c35101aa))))) (q (q (q (q (w 0x2a0e1db85e70ba6 0x18bc542c2550b1d 0x12045414a878c56 0x178c5114a83876e) (w 0xefc1dd867c9513 0x2a2e23e8a5c8777 0x13f2546c3d50e3d 0x11d44094a8f835e)) (q (w 0x244648885b49523 0x1c7a549c65f0d11 0x2a56006800f0012 0x191a54bca1d1461) (w 0xd9c3184a998bfa 0x2a7607c81789537 0x1ba40c08a9f80fe 0x191a550c1430e0a))) (q (q (w 0x3e44284aa38c4e 0x2a9e5518748954b 0x1aac4e687571542 0x1d3c2438751104e) (w 0x113426684d311b2 0x2734230840f08be 0x1342550c4f71506 0x2aae0968aa988ea)) (q (w 0x2ab607789c1094e 0x121c557c40f0999 0x2a5c5504ab189ee 0xfdc4574a979506) (w 0x2a5c4558487099a 0x27c427d4a839506 0x179c4e68a8693e3 0x27c43ae49cd876e)))) (q (q (q (w 0xedc2f389cd1512 0x2a0c5328a531506 0x27c628285c0939b 0x191a529c5950c8d) (w 0xc8454a4a658c06 0x3bc2534a838636 0x2a8624c862e952f 0x1c12559c3710c5d)) (q (w 0x1b2c2608a97952e 0x2ade07584b4956b 0x1c1255cc5d90b81 0x18438f4abb93e6) (w 0x2afe23a84a4957b 0x12a440ec0791039 0x1d5c3118a749583 0x18ba561c5f71016))) (q (q (w 0x2b0c24c8ac592e2 0x6d43a587e308e2 0xedc26086cb036e 0x5f43ac89cd0eb6) (w 0x283c067871e958f 0x13440328ac98966 0x2b3623d8acb899a 0x2ab43654acf876e)) (q (w 0x17dc23881b50e0a 0x2b1c0be89cd0eb6 0x13ec27b8acf0ea2 0x2b463118646955b) (w 0x6dc3a587e31589 0x2b163ac845b02fa 0x12645628a970d95 0x2b1c5568ac308ea)))))))) (q (q (q (q (q (q (q (w 0x13ec27b8acf0ea2 0x27343ad85f7076e 0x2ab61828394952f 0x132c4c28a130e3d) (w 0x2a5e54b875c9587 0x1d3a55ac1b71569 0x1aac382817d153e 0x13dc27d897508d6)) (q (w 0x2b165668750953f 0x2a5e1db8a97153e 0x22aa54fc6250c8d 0x22ae1db8a97159a) (w 0x1d6254bc37b02c5 0xb9c54a4ac794a6 0x18ac3178585159f 0x2b4e2f689bb0c3a))) (q (q (w 0x22aa56ac0ef02f1 0x2a1256bc3b715a6 0x17b4315862f1416 0x2b5c1db88ab09ee) (w 0x2a16556861c9157 0x134256bc5ed150d 0x4b42694ad9825a 0x2b762f6862a95b7)) (q (w 0x12ca56fc12d0d51 0x29dc3ab4ae188ea 0x2b8e176863094ef 0x39a572c2ed0be9) (w 0x2b9e0b481650196 0x18c225bc02b096d 0x18aa572c62b15ca 0x641e14ae98b0e)))) (q (q (q (w 0x2bb60f1853095d7 0x1d2c577c37b0c61 0x2bc60c281910dd2 0x4a2579c5030b8d) (w 0xaac54a4af58432 0x1b2a57cc2b115ef 0x150c2974afb8346 0x25ca57fc3cb15fb)) (q (w 0xf2c29749738a72 0x2c0e1e584b49603 0x16c2582c50d15fd 0x16ca583c3e907ce) (w 0x12ca584c5b507da 0x2bac2134b0b88fa 0xf5c4104aeb8852 0x2c3e15985b6961b))) (q (q (w 0x173a588c50d0ae5 0x14d2589c5e708fa 0x17a42e84b158796 0x16cc57c846e962f) (w 0x2b941d983b50b62 0x1764176860f0a72 0x2be63ae86310c56 0x109c02880150cbd)) (q (w 0x6745024b198856 0x2c643444a05830a 0x129425480c308f2 0x28342a187fc9633) (w 0x2c7620884089637 0xedc2a28b070ff9 0xbb42f383fd152a 0x18ac4488b11048e))))) (q (q (q (q (w 0x2be258fc57d0c62 0x2c145224af98afa 0xff42b94b05890e 0x2b345724b218afe) (w 0xdcc0064b238afa 0x2b2e2438aca964b 0x166c3ac8b230ead 0x151457b4b278b2a)) (q (w 0x166c57c875695ef 0x16e43ac84e9083a 0x2ca615983a495f3 0x294c3ae8af91385) (w 0xff44b44af9904e 0x1ff458d85431622 0x29142be8b069637 0x1d543ab8b1b1522))) (q (q (w 0x1d643a8859f0b36 0x2be43ad882714a6 0x2c9a413c8270c8e 0x166c3aa8757160a) (w 0x294c32387590b3e 0x6441c84827904e 0x1d742fe88269523 0x2be610381f6904f)) (q (w 0x29da582c247046d 0x2b2c41388db1646 0x17f4563882711b6 0x205c48848278eba) (w 0x1d2c48b87050322 0x18943a4857d0706 0x1c1258dc6230eae 0x101c2694805900a)))) (q (q (q (w 0x10fc4024b27828e 0x1d7446d8b1b0eb2 0x18943a483830e96 0x1d2a58dc8270eb6) (w 0xb42402c383100a 0x173c06a8b2b85ca 0x2cb628685d709a2 0x18ec596847514e1)) (q (w 0x2c7c3ac843f100a 0x2c6c46d8751104e 0x14dc1f48530963f 0x2cbe1a58630965b) (w 0x2cba598c43f09e9 0x134426689cb0822 0x1d5c3138749083a 0x29c258fc827163e))) (q (q (w 0x11d446d87510c76 0x1c12538cb1f104e 0x1f943ac4a37946e 0x2c241cc8388963f) (w 0x291458f857d0c62 0x189c3ab84cd07ea 0x2c7e3aa83bd0e92 0x1ba4382818513ed)) (q (w 0x2c7c268812d0286 0x209c3a88b1b14e2 0x2c6e033823893ef 0x2afc4fb4b1f8496) (w 0x18ec5388755077a 0x27de46d8751104e 0x10fc31288050e91 0x188c3ab8b230eb2)))))) (q (q (q (q (q (w 0x201641389f70eb6 0x1c7c0808a7b0961 0x1344266814507ea 0x2c9c5918759087e) (w 0x29ee1eb84b494e3 0x160c1db83cd0969 0x18943a48b270e3e 0x2c8e3ad86230eae)) (q (w 0x2b92599c3cd076d 0x11ec38f81011646 0x13243658a710912 0x1d243ab8b27100a) (w 0x1d743ad86250c46 0x2b2c4fb88270c7a 0x2c1c257480593ee 0x4cc52c48278afa))) (q (q (w 0x17a416585d093ef 0x40407f871e94b3 0x134c06b848e94e3 0xed41fe8a3d1647) (w 0x2cde4ca84f6966b 0x22aa59cc99509f9 0x2cee27b846508be 0x2b1c59ec8050ea6)) (q (w 0x2b860758ae0967f 0x2d0640284fb0ea5 0x1d5c46c86231385 0x1d6c57285830b0e) (w 0x2b924e1c3b50eba 0x270c4554b438b0e 0xe524e1c8050ea6 0x28be3a587e3145e)))) (q (q (q (w 0x5f440287530eba 0x294c31287490706 0x2cec27b875908ce 0x2d043ae875b0bee) (w 0x270e4e188050ea6 0x35c5a2c40909a5 0x2d1e4e5848f0016 0x3a25a4c5430a21)) (q (w 0x2d2e094812b0192 0x2cfa5a6c36f1529 0x1c1259fc75d0bfa 0x1ff43aa83bd1422) (w 0x10ec59e87590b2a 0x119c35583e707da 0x20143a989c3139a 0x11d455a8a2e9423))) (q (q (w 0x13dc2338a111396 0x27341d8875d083a 0x5f440287531386 0x18ec59e87591682) (w 0x2b2c3a84805967e 0xe42402c9c3100a 0x10fc27949c3860a 0x1d542ff89f8939b)) (q (w 0x2846107861e93f3 0x16cc2f7824d152a 0x15f449e85410c62 0x275c13f8a48945f) (w 0xedc54a854d1612 0x17bc1ac83fd048e 0x18c42b985750bda 0x8da524c57d127a))))) (q (q (q (q (w 0x101c1238a0513f6 0x15f431885730aea 0x2ad601881f693f7 0x134c23a83f512a9) (w 0x2ad4297495589a2 0x2cf65138ab58a62 0xeda59fc57f0ae5 0x18c11b4b418a9a)) (q (w 0x2d462a3852e969f 0x263a580c5471601 0x101c1db871f0796 0x2b64354498f87fa) (w 0x2d3a5a9c47515b3 0x15fc2d84b4f86a6 0x2d5e099834296ab 0x13325acc20f1529))) (q (q (w 0xb429a4b239646 0xedc53d83d70a8e 0x18c24c7c3fd131e 0x2b1a5adc58511c2) (w 0x1d6c3018805145e 0x2b1e50f8630945f 0x15e24fdc9fb1491 0x187a524cb5b169e)) (q (w 0x28bc4fc4b4f8646 0x4f426849f98eb6 0x27e64fc8a76945f 0x27e253bc5411679) (w 0x27b24fcc75b0c06 0xdbc31849ed87fa 0xdac3174b5d8b0a 0x1c7a5b0c5ef16bf)))) (q (q (q (w 0xf5c59384d3028a 0xee43a38751131e 0xc9410486cb0a6a 0x2d8454a85490c3e) (w 0x263e4028ad316ba 0x2c8a4fdc9fb1009 0x1d5c5698a5107ea 0x14444fd87590ea2)) (q (w 0x1d4c3ab898f0eaa 0xb524fdc749100a 0x2d8e26883570912 0x15bc5b184cb1591) (w 0x1d243118757164e 0x134a564c75b0c4a 0x18a45644a499492 0x18c41a485749593))) (q (q (w 0x18943a48a491592 0x26ec3ad86230eae 0x2d745b08a9513f6 0x1d5c4c78511100a) (w 0x1d6c31287490c46 0x299a4c7c9f90ea6 0x160c59749fb81de 0x2a0c4f54ac9935e)) (q (w 0x1d6427d817d060a 0x18943a48b5d1676 0x22ac40284f708ce 0x27e43118757166a) (w 0xfb430f898f0eb6 0x188c3ab8b351156 0x20143ad89f909ee 0x3ac55d49eb931e))))))) (q (q (q (q (q (q (w 0x22ac23388390d56 0x13dc0be89eb1592 0x188c3a4875709f6 0x263c3ad89f90c4a) (w 0x27ae1bf8630931f 0x28442d949f98b0a 0x4a2508c57d0a9e 0x2bec3a54abb807e)) (q (w 0xecc1da88aa95f7 0xc9407886ca9157 0x2d8e4ca88429677 0x2d961be837f1529) (w 0x16d25aac99516a9 0x181c3aa4b678876 0x2dae24685d696d3 0x1ba41bc819d0e95))) (q (q (w 0x2db61738b65152a 0x29aa5b7c4110999 0xc7457d4b7181d6 0x2c257dca951506) (w 0x16045ac4b7380de 0x18b25acc5b10b6e 0x2bec5b68b758b12 0x2d361738b4c95f7)) (q (w 0x2db61db85871461 0x28c43178255159d 0x263c2f089bb0c3a 0x14345804805900a) (w 0x23642a08754931f 0x14ba567c7570b32 0x1e453c4b7787a2 0x2de61fb8b2294f3)))) (q (q (q (w 0x8da5bdc3f9076d 0x17c430e4b7d8496 0xf4c40784b48be3 0x2dfe2f68990901f) (w 0xecc5bf4b81876e 0x16645bb875496ff 0x2e0e3ab8513159e 0x1c7a5c2c499076d)) (q (w 0xeda5c3c0950122 0x16143164b898bda 0x1aac50d87049717 0x10c421c843b170e) (w 0x286e402874f0802 0x286c3ab8b8315a1 0x1d4452e83d10912 0x20143a7875b0c06))) (q (q (w 0x2e365698b229707 0x2e325c7c4991015 0x1284402874f0802 0x29925c1c7531706) (w 0x2e1a532c7570c46 0x10d459184cd0906 0x2b5e56b83b6971b 0x2b5c5bcc3b516f1)) (q (w 0x144c59e85470a82 0x29945678b3c9723 0x29963ad8b830a26 0x1444567c4011491) (w 0x2e0e56e83b6967b 0x2e4e3ab862313c5 0x180c5328755167a 0x29963ad88050e9e))))) (q (q (q (q (w 0x218c4078abd086d 0x940934abd87a2 0x29e259ec3dd005e 0x34c25a4a79825a) (w 0x2af652e83d1157a 0x2e561db858315c9 0x15e45cbc05f0869 0x122450d4b99880a)) (q (w 0x20143a783d114ba 0x286c2888a489437 0x286e402874f0802 0x13c45198b8d0d55) (w 0x2854524c8050e9e 0x20143a7840111b6 0x1ba25c6c75314ca 0x286c5c64a37946e))) (q (q (w 0x29c43654a1b8ea6 0x2cfa538c4c9096a 0x29e42694b3f87f2 0x35c5614b8d8802) (w 0x100440584d31587 0x201455e874e9737 0x10ec2778752973b 0x140fb4b9d973a)) (q (w 0x14dc1068b9d14e2 0x1d743a983d116ee 0x1d3c50d851314ca 0xa40fb4b9d900a) (w 0x14bc21b8b9f841a 0x37c06d4ba18a6e 0x20145d0874e81b7 0x134409e8a369743)))) (q (q (q (w 0xf1c38f83b70906 0xfdc2018ba107aa 0x144c402874f1492 0x16ac49b860e946f) (w 0x28da307c5f70a72 0x1d4c5ce88db142a 0x1d5249bca1b14ca 0x1d5c311893713c6)) (q (w 0x29943ae85f71436 0xdd454a49378eb6 0xa5433049e386f2 0x79c2904a158522) (w 0xdec31741e78a7a 0xf14522453d8dd2 0x291424283b69437 0x28de1ea83c70e3e))) (q (q (w 0x1c7a524ca210e95 0x2a2c1db4a658792 0x2af4355845108ae 0x10545614a8b9466) (w 0x2e861c18a48973b 0x14f60c2853d0711 0x13c42f08ba10e0a 0x2e8e49b87530eba)) (q (w 0xf1c3fe83ed0861 0x143420089ed12d2 0x61451786e8974b 0x2e9e5c3848d0e0a) (w 0x174c5d4c0d509a1 0xedc38f85e70902 0xf541e3840307ee 0x1aac5d38437086a)))))) (q (q (q (q (q (w 0x13c4277843b0892 0x1d643a988050e9e 0x28fc5014bab926e 0x10dc1dc8abf0ffe) (w 0x10ec22486ab174e 0x20143a784f109de 0x1d443aa85f90eb2 0x1d4c5d18bab1596)) (q (w 0x2a2c2794449926e 0x10d2277cabd0876 0x13ce5c3871f080a 0x11f43ffc5e30b9d) (w 0x286e50d84ae947f 0x115c21b83c909e5 0x11444b444f3970e 0x10045c384f3086a))) (q (q (w 0xfa41f689b689e7 0x20143a78ba51322 0x1d7449b85e10c32 0x2014277874e92d3) (w 0x1d445b489370ea6 0x2d3431744ef8c12 0x187432386270e92 0x1d7449b85e11376)) (q (w 0x13bc4b488d90eae 0x1fe61fc87f889df 0x13bc3058acb11b5 0x112649b87530892) (w 0x2762277c44f1239 0xedc2bb844f101e 0x286c245847d141a 0x25a622a898a923b)))) (q (q (q (w 0x2d624c5c48b0965 0x276630c861f0bca 0x1c7c2a684051239 0x286c245880f13b2) (w 0x247650d847d09de 0x16da4ecc0d11081 0x282c5184a1b841e 0x2bec2784a8b8bc2)) (q (w 0x2bee2f0861d1376 0x2d662da824d0c59 0xedc16f8587152a 0x24742878b130ba2) (w 0x153451189bb0c3a 0x247654585e10c32 0xc7454a858916b1 0x24743a884bf0d96))) (q (q (w 0x18744dd8a8b15f6 0x24dc3a9875d0bc2 0x2476402874f0892 0x10dc38f80290a6d) (w 0x2e641db8a37090a 0x1216522850d167e 0x5e251bc54513ad 0x29164288aa51582)) (q (w 0x10c40308a7109e1 0x20143a78a71886e 0x143c58983b69517 0x15645068aa58b0e) (w 0x20143a78a8b07a2 0x1562503ca070c16 0x2892242c57d090a 0x253a503c60b140e))))) (q (q (q (q (w 0x253e21b8b870916 0x253c1e88aa50ab1 0x10da4a7c45d090a 0x2a9622e8a8b974e) (w 0x16d42ac85e915ed 0x11742c38ae90b62 0xb86170862e9583 0x16dc2c482b1152a)) (q (w 0x174c2e785270b62 0x2afc2e7850f0bce 0xee456083b70bce 0x253c3a888db154a) (w 0x1aac22e85fd090a 0x281c5238a330d96 0x1216402874f0c16 0x121422a83c514e1))) (q (q (w 0x174a4a7c8050e9e 0x2a5438f85e9059a 0x14d42c488d10052 0x2892503c5430b62) (w 0x2c224a7c60b129e 0x11545454a258afa 0xfa45878a4894e3 0x253c51986ab14e2)) (q (w 0x112448e848508aa 0x24dc3a988050e9e 0x17541a784d08893 0x12162f384810c5e) (w 0x10e22eac60114e9 0x13d43a9491d87aa 0x20143a78b9b0876 0x253e2468a2e926f)))) (q (q (q (w 0x11542a18a2d0a69 0x120438f83b707aa 0x134c268840307ee 0x12d40698a5c945b) (w 0x81c29a4a3387a2 0x29c624c8a5c9493 0x29d606b80cf13cd 0x2d0a545c5d90b89)) (q (w 0xc9430f4aa5876a 0x10e2560c549157f 0x1d3c1e88401171a 0x26240fb4af7900a) (w 0x219453c84389313 0x262423d83b707ee 0x2af410683ed07a2 0x2bdc2898b770a6e))) (q (q (w 0x2626402874f07a2 0x24dc5918ad311b5 0x20143a787530802 0xf1c5a84abd9312) (w 0x10bc46881f695ef 0x1504297853107aa 0x175257dcaf715ae 0x1d4455e87570c46)) (q (w 0x13422eac75b1312 0x2c3e23a8a7994f2 0x14bc587860f086d 0xfdc57d875d0eb6) (w 0x2af42898475099a 0x1756402874f0baa 0x1d443008a450711 0x1334217875b1312))))))))) (q (q (q (q (q (q (q (q (w 0x17541ea871f028a 0x1d3c23a84d11162 0x2e7c29745d5900a 0x10dc55e85130a6e) (w 0x180440988050e9e 0x17543ad89890ea2 0x236a2eac753102e 0x262455e85d51722)) (q (w 0x1756402874f0ea6 0x20143a78acf1725 0x17543aa85ff0a22 0x10541db45d58eb6) (w 0x17642f08a608c1f 0x262656585d49027 0x163c4328b9d16dd 0x28c4522c62f04aa))) (q (q (w 0x18aa530cba50bc2 0x1332522cba5148a 0x2af61fb88651586 0x1aac5c3848d14f1) (w 0xedc1e384371356 0x1d3c2ea8753157a 0x29142f38817100a 0x1d3c2ea87530eb2)) (q (w 0x35453f4817900a 0x291626885d30696 0xedc51684551585 0x161c5228481091a) (w 0x281a516c62b0c5e 0x10dc29784030b92 0xedc1e385430862 0x179c27785e7157a)))) (q (q (q (w 0x20143a78817145a 0x288c53048178baa 0x1d3c40b88db0bc2 0x26242ea8753100a) (w 0x17441a38aa6902f 0x1664287862f0eae 0x18142ea89370eae 0x205c3aa89890ea2)) (q (w 0xe0c48b8612940f 0x166432386270e92 0x1d4430289370eae 0x176440b87551312) (w 0x175450385e10eba 0x245e1e48436902f 0xc8c5a682550701 0x1b2c3178b65063a))) (q (q (w 0x178451889bb0c3a 0x236e3a888db097e 0xd3c3a486270681 0xaf42c78865025a) (w 0x18bc2e8835904aa 0x1d5c402874f0c56 0x236c40b434f9026 0x17563a985d51312)) (q (w 0x204e1db8483145d 0x10d421b84031519 0x2cc1088b64902f 0x26140348165016e) (w 0x28341bf858e91b7 0xedc2f3862b0c5e 0x205a49bc45108ae 0x204e21b83c71026))))) (q (q (q (q (w 0x255456b813d14c9 0x17fc2828a030eba 0xee431188130eaa 0x10dc46d875711b2) (w 0x17540be8b9b157a 0x163a4c4c8050e9e 0x14f40b48b8f04ae 0x5f4428837b15e2)) (q (w 0x291c36583b701c6 0x262422884570712 0x1754402874f1742 0x37454b453d8ea6) (w 0x28845c3874b027a 0x1b2c0be853d1313 0x1d3c3a985d5148e 0x143c1a7453d900a))) (q (q (w 0x2e9c49b881709e6 0x13ac29e875b129e 0x281437488050e9e 0xd3e3a984490baa) (w 0x141428f89730ac5 0xfd41dc87550b32 0x1d5c21a84371026 0x1126402874f1736)) (q (w 0x291c365817d1311 0x2e2275ca050dd2 0x1c7c01a87051496 0x2da4224875b129e) (w 0x189c27588db1026 0x1d245cd8abd0eae 0x5f41a78ba108ba 0x20143a78a470d96)))) (q (q (q (w 0x1d4c2ea8a050dd2 0xd3e2ea87531472 0x12ba224cad50e09 0x13da275c3c50916) (w 0xdcc0af44f390ce 0x11260be84488a3f 0x1d3c1a788ab09e5 0x17bc30e434f900a)) (q (w 0x18bc2c38b888a7b 0x15342a789e30c62 0x2a542f786208bab 0x16dc2c482af1506) (w 0x194c3a585d50b62 0x193c3ac864b0eba 0x1c7e1cf861e8dd3 0x17843ad82c51295))) (q (q (w 0x18643a483050d96 0x21441c1861f169e 0x17a431747498c6a 0x20162f4862c8eaf) (w 0x26542f685ab0c55 0x204e4ca85ed0c32 0x18bc310832113c5 0x3ac17f48178baa)) (q (w 0x236e27b87529157 0x1d2249bc34f0dd2 0x1d64329874b0baa 0x17563a9834f0c9e) (w 0x1b2c0be80ed1151 0x1d3c382807f036e 0x19443a581b90d56 0x17541a784fb0eb2)))))) (q (q (q (q (q (w 0x2a5459d84aa8e93 0x18841de847505ce 0x16242d587551396 0x288c317893d0ea2) (w 0x11942f68acd1706 0x17543a4899508be 0x24dc3a7834f0c6a 0x6dc22486ca88cb)) (q (w 0x1d2c27d870500fe 0x11ac355874f0c9a 0x1d4c49b86490eb2 0xd3c232875d0c96) (w 0x1d4c3ac8995158a 0x11943ae864b0c92 0x205a224c34f126e 0x113c22a83b70bda))) (q (q (w 0x193c374874b0eb2 0x175646d84658ca6 0x114c22c8ad315ad 0x1d4c2ea844d10ce) (w 0x25d43ac446588ca 0x1d7432586490ea6 0xd3e1a7844908ca 0x1d2224c5030a41)) (q (w 0x143440644138826 0xb406981ca88cb 0x1aae1e984b48bab 0x15e2374c21d04d5) (w 0x132c21c47498a1a 0x1d4e14683928e97 0x1d5609a81370cbd 0x1d6614082870cb5)))) (q (q (q (w 0x2a7a3aec4631145 0x86430f48178bfe 0x2be210ac9db042a 0x10e213bc02904ee) (w 0xd641a148a38132 0x14b62dc852c9153 0x236e26980d70999 0x14c249bc37d0c5d)) (q (w 0x15ec5b3497383e2 0x278e2208a689313 0x276a501c45b09f9 0x276e05980b70422) (w 0x2ec10c83f1003d 0x9341288630940b 0x283610681fa940f 0x288616585e50ba1))) (q (q (w 0xeda516c24d0b69 0x29164328a39878e 0x251a523c4891319 0x10542bb8719043a) (w 0x255c1db8513089e 0x11ec41c85370d4e 0xa404a809b090e 0x17439a8a17004e)) (q (w 0x218c1e8843900f2 0x24cc443864514ea 0x20e4307494789c2 0x1b9250bc9b70ae6) (w 0x1aac4434a4b8336 0x22a43184a619266 0x11ec2664a658c7e 0x268c44383b714d3))))) (q (q (q (q (w 0x221c1db847b1266 0x29e6499845108ae 0x15ec541c2230ac9 0x19140a3841b0e0e) (w 0x24421a441b8c7e 0x10ca546ca791266 0x135a219c3d3012a 0x2a5e4438489131a)) (q (w 0x10cc54b8a8d0e69 0x10ce53c8933110e 0x2a361e98095086d 0x29e45468a470e69) (w 0x24cc2198403110e 0x2a3439a848909a2 0x24cc219840314f2 0x78c29b4433910e))) (q (q (w 0x190c3228954948f 0x12bc44349558c7e 0xf4c4c6873494f3 0x298253cc4d114f2) (w 0x10545cc4a61804e 0xf4c1e28735076e 0x24d44998573110e 0x9c02f8734952f)) (q (w 0x15e454b8a170872 0x1224243847b0a22 0x24cc4438935099a 0x1cd402e84d280bf) (w 0x24cc21c8a61142f 0x186254fc8870912 0x14e42904aa79572 0x106c20a8a64957b)))) (q (q (q (w 0x1c1c1118057025a 0x232c4ad84d3028e 0x1cd428d805f090e 0xf141db848907a6) (w 0x221c23d8933153e 0x9340fd827c8837 0x17bc532c38103b6 0x18ac5728631070a)) (q (w 0x106c4ab8985082a 0x18c02e81470282 0xf1439a83b709a6 0x146c4998a9f07a6) (w 0x221c23d84870912 0x1c6c4aa895a8837 0x146c02f84871196 0x17e443841b0996))) (q (q (w 0x24cc44388b114f1 0x1c5202fc05f0837 0x221c499805f14ba 0x78c4d3871892ab) (w 0x2644e2896912ae 0x1e44328735076e 0x218c21c894714c2 0x10cc35387110c8a)) (q (w 0x24cc02f871507a2 0x221c4aa847b0912 0xedc2ea8b2c8867 0x24d41fb84030a26) (w 0x121c23d84b50866 0x17c38a83d112aa 0x12d202fc8871266 0x15a2219c4af0baa))))))) (q (q (q (q (q (q (w 0xa6c46949478446 0x9c50b495583b6 0x12244adc4b50872 0x269e49988870836) (w 0x18fc3218ab90c55 0x106c24387bf08ea 0x232c02f84e1110e 0xf444618511152e)) (q (w 0x12244998415134e 0x106c23d83b7090e 0x285c21a49a7910e 0x122449989a7101e) (w 0x256a4d3c8870836 0x122449989a7078a 0x239a4adc8870836 0xe0c4ab83fb061a))) (q (q (w 0x115c35b8187070e 0x100c39a8821127e 0x11ec1db83c50912 0x256c1fb84e10836) (w 0x254c02f88871266 0x1efc23a863f0c86 0x10cc4e288c31196 0x11ec1fb83b7078a)) (q (w 0x17c27089330806 0x24d4443841b090e 0x100c39a880f12b6 0x106c244893312b6) (w 0x103c237405f910e 0x1cd618682fe8837 0x173a443c0d1039d 0x175a461c5d71656)))) (q (q (q (w 0xb942eb48cb890e 0x23fa473c4870b9e 0xb442eb49338482 0x1cd2473c48711ce) (w 0x78c18147358c86 0x14dc10681f6926b 0xf4425a493f8a5e 0x255e11187ba92a7)) (q (w 0x1ada4adc1991365 0x255c3b349a788a2 0x26ce24183b692af 0x251250bc3ed0c3d) (w 0xf2c49f4a618a06 0x15e45be857294f3 0x2a7e58183b6952f 0x14da55cc2c50e45))) (q (q (w 0x21d41ca4ac387a2 0x2b2e1e583b6958b 0x15e2566c3d1127d 0xa3c3564acf8802) (w 0x2bc6336865a95a7 0x9a257cc28d14c5 0x145447f4afb84fe 0x7ac2914b03875a)) (q (w 0x7ac2828520961f 0x2cee1e885349657 0x12d24bfc97f076d 0x2041364b4387d2) (w 0xb9c1d18326969b 0xcfa1d1c61d1376 0xe441fd4b518446 0xa4015853696cb))))) (q (q (q (q (w 0x2da618982fc96cf 0x1ee25bec3f50acd 0xf244b34b8783d6 0x2e264d883b692cf) (w 0x14c25c6caa109a1 0x3c44844b918a82 0x2e4e14583929213 0x2e6e31f864313e1)) (q (w 0x18725cecb7f10cd 0x15342d84b9f8bda 0x16141b7862c9743 0x26ec42082df14b6) (w 0x17442e780d90c3a 0x10442bc4ba38bc2 0x2343534ba58aea 0x1f43594ba78102))) (q (q (w 0x2cc25d5cba70e1a 0x2340bc4b318c9e 0x2ebe146826c975b 0x2ec607c8609094d) (w 0x1dec384818f0d5d 0x1c3409986f09767 0x4cc37d4bb58ec6 0x15d25dbc76f0e32)) (q (w 0xa343bb4bb98b02 0x1ddc04687089777 0x34004868a977b 0x340048722977f) (w 0x3433d4bc1801e 0x217a5e1c00f0012 0x2f16004800d001e 0x14da5e3cb2d07b1)))) (q (q (q (w 0xef43bc4bc98a1a 0x14342984bcb8efe 0x2f3e2c48954979b 0x8ac5e8c5850ae9) (w 0x2f563a1878297a7 0x16ca5ebc9950b6d 0x1a4c0f04bd98afa 0x2f76285862e97b7)) (q (w 0x15925efc5e10c59 0x283c08145658a06 0x119c1db4be18966 0x16ac236446188c2) (w 0x2f0a5f1c41507da 0x2ee25f2c2a10536 0x5042694be78456 0x16ca5f5c40717d3))) (q (q (w 0x25433d4bed841e 0xf9c4684bef8122 0x2fc62a885310a5e 0x2fce15582b11785) (w 0xe925fac0410245 0xe525fbc209040e 0x29c42774bf98ca6 0x15f4571893c94e3)) (q (w 0x2fee2a085b295c7 0x2c225fec5890c61 0x2ffe2c48bfd049a 0x9ac1118b5b0e2d) (w 0x168c1b787070836 0x1a9c1458bab0e1a 0x2ffc31883790e12 0x224c4ad4c018b12)))))) (q (q (q (q (q (w 0x30044ca862b0bda 0x1a9c1b787070516 0xde4384837f0dca 0x13424adc5890c62) (w 0x18404f80070292 0x2ee4470852904fa 0x16cc1bf836f048e 0x255424c8631049a)) (q (w 0x1c1431589950bda 0x12644e5858912b6 0x16244ca845f0c56 0xc3409586c4813f) (w 0x3a40a48005008e 0x76c0ef84d311b6 0x194c1da8391060a 0x1c4423781bf0836))) (q (q (w 0x6641b78359013e 0x1c241bf86e50d4e 0x16245ff863106f2 0x29c4418870e813f) (w 0x2e0c315871d11a6 0x1c4402f844f0876 0x1164388865308b2 0x76c3538199013e)) (q (w 0x1c241bf86e5049a 0x16245ff863106f2 0x11be0328148813f 0x233c418c4cd09a2) (w 0x12f4264870f0d8a 0x18ac24c871d09ea 0xedc0ce86531706 0x11ac231805f0e22)))) (q (q (q (w 0xde43728709013e 0x2ffc318836f06fe 0x18b204fc5890876 0x191a470c5ef06d6) (w 0x17bc30c495b8ca6 0x2ee6329839094e3 0x1c3a5ffc8c70b85 0x12fc2e08475095e)) (q (w 0xedc27a88c707ce 0x14c42c3843b0e2a 0x194c0d185b30b6e 0x180c59b805f0e22) (w 0x144c38486c50c46 0xc84192820f0e36 0x17642f085ed0412 0x28444dd861f0e2e))) (q (q (w 0x231e5b08bc30a9e 0x14c438a82c517fd 0x284430f85130412 0x1c6c31285d90a9e) (w 0x180c46387070bc2 0x231e4dd85e10e36 0x17bc5ffc2e70c5d 0x300e2be862c9803)) (q (w 0x30062f78c010c39 0x231e4638c059786 0xeda603c3210c35 0x50c2684c0988d2) (w 0x2c44033834c9817 0x14345d1434d9122 0x303e2a48530981b 0x27fc1fc85831621))))) (q (q (q (q (w 0xf62608c50d078e 0x7c45968c138966 0x30442868bc3046e 0xfa46094c1580ce) (w 0x30540ed822b156a 0x1c06c82cd01a2 0xb42609cc110a1a 0xedc24085cf0bd6)) (q (w 0x304c33d83cf07fa 0x2e222f5c0670a1a 0x20cc1aa83cf07fa 0xeda1aac0670bd6) (w 0x123433d45eb87fa 0x175c53985eb079e 0xd56286806706aa 0x17ae24684070cf5))) (q (q (w 0x16c05a8ba70859 0x19ea5d3c3f5124e 0x7c43828ba71752 0x16144408bc3040e) (w 0x173c2eb82e50afa 0xfac596886b0bd6 0xee41f383cb079e 0xd542ba8c110e1a)) (q (w 0xd545d289ff0a1a 0x143458943558a1a 0x2c444fa8a1e974f 0x2d24fac50d06aa) (w 0x9bc1348bab04fe 0x8cc02c87050b46 0x15e410e870d124e 0x30441f583e706aa)))) (q (q (q (w 0x14344fa8b2d03c6 0x175c06a84d480b3 0xf3c02c867b091a 0x166286835513ea) (w 0x17a1aac0d905a1 0x8cc49f44d589ee 0x27d602c850d000a 0xb2c33d81f5046d)) (q (w 0x17a42e785d101b2 0x8341258bc3143f 0x1643fe850d0a6e 0x77c50f4ba993ea) (w 0x27d402c850d0a6e 0xb44003893e943f 0x8bc1158b6b1823 0x14dc1068a1f1786))) (q (q (w 0x2dae02c87fd0a1a 0x1a9a04fc09f0b69 0x19ec5b380b51282 0x2dac2cb83ed07e2) (w 0x178404f87190ab6 0x8bc3828c110ba2 0x2f0c12282490456 0x8744fa8ba9143e)) (q (w 0x143429b820d03c6 0x1b12124c0590ffa 0x24fc016812716d2 0x250629b81e304b6) (w 0x250438281f50bd5 0xaf416f82e310fe 0xfc42f485cf0ba2 0x161438e855b1786)))))))) (q (q (q (q (q (q (q (w 0x14dc1068c0d0afa 0x15d42bc80590ffa 0x10d202cc50d0492 0x25c21a42498802) (w 0x130436642e388b6 0xfb42ad45eb8ee6 0x12f426086d68e0b 0x1b8c25f87c09283)) (q (w 0x132436a49419282 0x132436249f58f56 0xecc1da8470943f 0x25044fa87b688e3) (w 0x1b4c25f879a93eb 0x12bc1f483da96d3 0x1eec25f86dc96d7 0xddc1b98bc29753))) (q (q (w 0x15c20c80749823 0x304e0b181690c62 0x305615782a91785 0x305e22c846b1755) (w 0x3066190831b1785 0x1c5460dc0590e35 0x28d60bf8a34983b 0x20bc35381a50e21)) (q (w 0x307e2f48936905f 0x1da610c5830c61 0x8742bb4c2380b6 0x309e20a8576984b) (w 0x4aa614c1330681 0x17cc49b4c2b81c2 0x30be2f983b6985b 0x1a7a416c59d1059)))) (q (q (q (w 0x16c209469f84a2 0x20be4178bb28827 0x2e8252dc00f14b5 0x13945d84ba188aa) (w 0x79e2fe81e69763 0x2cc254ec4e51539 0x7245814b3189be 0x273632789cc9607)) (q (w 0x1d1a541c6271505 0x12fc4fd44dd89ba 0x246e304891a8e8f 0x29f24fdc64f14a5) (w 0x139456a4a538c96 0x2b5627184a494fb 0x27525d9c64b09e9 0x193448849d58c4a))) (q (q (w 0x2a9e3018aa69863 0x4160828007020d 0x2a0a083c4df1399 0x194457c49cd8b3a) (w 0x137e26f89fa9507 0x20624fdc1a314a5 0x18045684a538ca2 0x12de01384b695a3)) (q (w 0x2be600280070291 0xb8a619c46109f1 0x164c3f54c358802 0x30de20084d28fd7) (w 0xc6018852b1419 0x15bc033824b0475 0x30e634985088a57 0x1bb261dc3bd15a9))))) (q (q (q (q (w 0x2cb42ad4c3d832e 0x6e43534c3f8a62 0x19c11b4c418e22 0x8da621c5750ae6) (w 0x22445888067048a 0x26c04c867a988b 0x1f4429d87de988f 0x3400786969893)) (q (w 0x2f1c29b4c4b8012 0x142028656978f 0x27e2c4809e989b 0x40a627c4990965) (w 0xfc40244c51819e 0x314e20c80768093 0x74262ac57d1535 0x315e004800d001e))) (q (q (w 0x1e9a62cc00f0395 0x171a62dc6bf0886 0x26c48e4c5d8a0a 0x317e2438a0e923b) (w 0x4c6098812f0cbd 0x1a9a527c407149d 0xef43864c61851e 0x2c661de8b1898c7)) (q (w 0x1c5a50cc4011431 0x187a632c71b00b2 0x31a61908c678a92 0x186c603831b18ad) (w 0x2e6e2ec8b9a980f 0xd124e4c9c90c5d 0x1a72635c4d3025a 0x31b6007800d0012)))) (q (q (q (w 0x31be00780090399 0x34638c0090e59 0x7ac3d04c73801e 0x186c31485b298eb) (w 0x31e62a7861e98ef 0xedc63dc5870c61 0x267263fc5ed18fb 0x26762ce85050c0e)) (q (w 0x161c640cb9f076d 0x187c2a68c7f0c5a 0x16b62d6861a98ff 0x320e2d0859d0f99) (w 0x2ad2642c5051399 0x18945a84c878a82 0xe1454a4c89858a 0x24bc6368c89152b))) (q (q (w 0x7341b38bc106b2 0x315c52d888f177e 0xde4007800d0012 0x186a644cc7f06ea) (w 0x189c1a14c8b8bc2 0x23a631288e8991b 0x31da647c463076d 0x31fc64482af0a9e)) (q (w 0x31fe30b862c98ef 0x18ba644c39718ed 0x32266448c770c2e 0xc8418d85891529) (w 0xe0c5e04c9198ee 0x96c55a8681190a 0x223c3458c891922 0x296c007800918da)))))) (q (q (q (q (q (w 0x15f42c48c57001a 0x31dc190831b0af6 0x181c0f5893a9913 0x223c5df83831782) (w 0x315c18281cf0d02 0x2463b831b0642 0x3463b83210636 0x3c63b831b0642)) (q (w 0x321c63b83210636 0xc6c1908c5704b6 0xc8418d8a9518ee 0x185c5ba4a9598ee) (w 0xde41548c770b66 0x1db254acc89152a 0x1f4263bc6250c46 0x3b436a4c898c0e))) (q (q (w 0x180c17f4c9181f2 0x244304c93858a 0x1d264ac00d001e 0x15e0b4816300ae) (w 0x1d9264bc6031275 0x3266366870701de 0x326e0c3818b0d6d 0x1a0264ec00d0021)) (q (w 0x327e006800f0012 0x2efa650c64b0c8d 0x15ec5be4bbf801e 0x328e0f587d296fb) (w 0x1f82652c45d0b6d 0x121c2684ca787ce 0x32ae273842c9953 0xc02656c3e709ed)))) (q (q (q (w 0x13c4994caf81f2 0xe92658c26d04d2 0x4cc51a4cb3860a 0x32d62848520946b) (w 0x6241c84cb78d26 0xb0c1814cb9861a 0x229265ec0c11977 0x2343ce4cbf8bde)) (q (w 0x168c046826c9983 0x331603e81789987 0xeda663c5410c3d 0x18243da4af795ee) (w 0x1f8c3c14cc98c06 0x7ac3e647e392f6 0x1e8a4bdc26d105a 0xada665c5a30b3a))) (q (q (w 0x19343ee42b7841e 0x62438a4ccd8ca2 0xc946394ccf8db6 0x3442594cd1863a) (w 0xef42cf842a99a7 0x1ec42c887b299ab 0x1c3a66bc9f90b12 0x13c1134cd980fa)) (q (w 0x3376203857899b7 0x336e1348cdb04d9 0x1d4266fc21f04d1 0x7d45154ce1851a) (w 0xc4418486609457 0x339609d885299c7 0x922673c359071d 0x1e421b4ce9812e))))) (q (q (q (q (w 0x33b6246895899d7 0x7b2677c09511c5 0x2242334c65b0cd2 0x100446d4cf18456) (w 0x2d9e5b38bc699e7 0x284a67ac4030ba9 0x100c21a4cf78802 0x195267dc09119f3)) (q (w 0x9fc4964cfd826e 0x1edc43a89ce99ff 0x303e0f88c0e9a03 0x15da681ccb90da9) (w 0x341e2bf8d0587f2 0x21aa684c3fd0aed 0x13ec3d54d0b8802 0x13ea686c17d0322))) (q (q (w 0x4cc3798d0f8362 0x179418d861c9a23 0x34560f186a09a27 0x9f268bc0f70ca9) (w 0xbdc1c84d19843a 0xdf41bf873085ef 0x322c2a787b29a37 0xe4c1828875052e)) (q (w 0x2f6268ec7790722 0x16146784d1f8a8a 0x16442c987b10f5e 0x21d2678cbfd0f66) (w 0x2402690c305110a 0x226c68e49018bb2 0xa7c3d98c8b0d6a 0x346c1508213041e)))) (q (q (q (w 0x1d5c3984d1d86b2 0x349614d82a11a47 0x9fc31785e11589 0x34943d987790ca2) (w 0x14345964d1d9a3a 0x261c692c7af03e2 0x24b2693c583076e 0x194c1c94d298c9a)) (q (w 0x23c43db4d2b8f56 0x1eac36a85d90bc2 0x5d419a864691e3 0x2f642cc87b09a5b) (w 0x8343d785930f66 0x1e468c4d2f83e2 0x191431e81770686 0x18dc1c887789a33))) (q (q (w 0x27143d74d319a42 0x1ec42a885990b6e 0x34ce2c3857d076e 0x164c3d88d25158d) (w 0x34bc69987b30b22 0x18c42f385e90e62 0xd64678ccf10c5e 0x6ac27d4d259a62)) (q (w 0xd645dc87aa9a63 0x2ee669087791a62 0x1cc2690c64d0c8d 0x15f44fc87b31a4e) (w 0x17c69086270f62 0x20a443a8d310c9a 0x17842f385e90f6e 0x1de431786310bb2))))))) (q (q (q (q (q (q (w 0x1d9468e8d251772 0x347668d8d229773 0x1ecc690c6510729 0x9fc5038d1d0542) (w 0xd6465c4d1d861a 0x33c636a863719e2 0x32e41ac88f10c5d 0x23c636a87ab0ca6)) (q (w 0x348e1ac8d030e1d 0x1edc692c5e11375 0x348e68d8d230c9a 0x340e6488d2d1a05) (w 0x193468184f310d5 0x17842f387b71052 0x33c44788d230c5e 0x1d9436a870f1a3a))) (q (q (w 0x3402478c7791772 0xd7c4864bb98bc2 0x23c43bc87650de6 0xb9c30e87b70c9a) (w 0x18bc31582550702 0xd7c5dc88f10ef2 0x1d9447886f30ef2 0x24362af85c291e3)) (q (w 0x34c413f8d2b0ef1 0x177e24a85de9773 0x1cc42c889f90f61 0x1ebc2988213113a) (w 0x147628181e30a3a 0x4dc1a2804f02ed 0xc0c07980f71606 0x189466485c30a3a)))) (q (q (q (w 0x17642f787b5058a 0xe5443a830b0c5e 0xd6c1ae835904fe 0x1de43d5865300be) (w 0x17c3d586530c8e 0x1de43da86251992 0x14766648646809f 0x13a581c7b50c4a)) (q (w 0x17a027c70f1a62 0x34c43d54cf19a62 0x13c5dc4d038ca6 0x141c28d88c0809f) (w 0x19743d886910802 0x5e42e380f70abe 0x9f4268807908ea 0x4d409b8adb043a))) (q (q (w 0x1e2c68c833f025a 0xb143128cc90e5e 0x18bc68d8d2f0f6a 0xd0455585c48abf) (w 0x33242af85d90c4a 0x157e3b287b5058a 0x21d41ca85a70c21 0x169e31b87790f6e)) (q (w 0x254400d81ff0cd1 0xd6c1ae82c50d42 0x1ecc2be87b10b32 0x1edc43a85a7072a) (w 0x1ed4664872f0f5a 0x176431887790c6e 0x1eba0ffc3590c5e 0x34cc3d985931582))))) (q (q (q (q (w 0x17bc2f687311a5e 0x18bc3188cd703fe 0x96c3b2855f06b2 0x157e1928c7883ff) (w 0x13c0ff8d031605 0x1c3c3bc876519e2 0x1a4c283404f91e2 0x169e235850083ff)) (q (w 0x1bcc334c35f1851 0x18943878779009e 0x1d9447887b5058a 0x230651a86f2809f) (w 0x25463da8cc912a1 0x2542555c1f504f9 0x1b54648830d11e2 0x1c3c3bc8765009e))) (q (q (w 0x13e3bc870f1a1a 0x18ba478c5d91279 0x18943da49518bc2 0x2c0e1bc873095b7) (w 0x1ec43da858517bd 0x13a5dcc6270c4a 0x1684323404f870a 0x13c1c44c298c0e)) (q (w 0x1494111850898f3 0x3f400a801d04de 0xb0c3ac86670cc6 0xbf4180893b057e) (w 0x32f41a040fd83d6 0x15ec4e646638586 0x335e2a3861e997b 0xc02678c1e11399)))) (q (q (q (w 0x79417e4d039922 0x346e1598ca49a33 0x329268cc3111a31 0x33f268ec7b3113a) (w 0x13fa67ec65b026a 0x4cc4744d238362 0x345e0798d169a4f 0x21b2695c1b91405)) (q (w 0x87c11081e903ca 0x34be69586b49a5b 0x21b432f8c3903cd 0x194c54841e78586) (w 0x27ec07e838e9873 0x30e42d086070ca6 0x1cbc3d687b710ea 0x2d4207ec7790f56))) (q (q (w 0x223c699c7b1057a 0x14e429085031746 0x16840f585e10c36 0x2f643d94d358c0e) (w 0x194c02f8c289a6f 0x15f45184c298f56 0x221269cc28d0f66 0x34e41c78d3b860a)) (q (w 0x189c31287b10f6a 0x1d443b280fd1852 0x1eac3bc8653009e 0x18c41a68a7281fb) (w 0x143462285b509de 0x1ecc3d8879b0afa 0x1d442cb859d0b46 0x2a44387434d809e)))))) (q (q (q (q (q (w 0xe3a548c7ab0ca6 0x21d4548425d84ba 0x2cb44ff4c298ef2 0x161c1db49ff83c6) (w 0x2a4669d8a90988b 0x186469cc5ed09dd 0x22743cd857d14be 0x1ebc2cb85a30f66)) (q (w 0x170c2ef85c6913b 0x1984333869b0a0e 0x177e18583070cb6 0x87c2ef825d05f9) (w 0x33241628b51067e 0x1cbc3d68a910f6a 0x194c02787510eca 0x1ed212ec60b0f56))) (q (q (w 0x189c31287b1181a 0x3f43d78c2904ba 0x14c207ec7790eca 0x97628685d11202) (w 0x1ec42efc57d0c61 0x191c2cb859d0f66 0x194c02f804f0ea2 0x1de407e83590f56)) (q (w 0x7ac350469b9052 0x143468a8b2c9203 0x160c1db89010f5e 0x1ed431786310bce) (w 0x189c31283310f62 0x13c3a887b70d36 0x1de43b280fd06b2 0x17142ec862e8d37)))) (q (q (q (w 0x88400a865d0186 0xe340e9826904da 0xb1449d83030616 0x16840f589510f6a) (w 0x1cbc3d6878b0c0e 0x30e1ad835d06b2 0xe362ce889d0f61 0x15602a896b0acd)) (q (w 0x2544664838d0c8d 0x1eac329805f0186 0x17843da40c386b2 0x1a6c06186250c5e) (w 0x1d943bc80fd06b2 0x1c3a061c04f0ea2 0x4cc38740fd82e2 0x22761bd869b8de6))) (q (q (w 0x22741d281a90d35 0xc0418283130daa 0x9a4137827f01fa 0x7ac2d08343113b) (w 0x14e429d8d369277 0x74136852304fe 0x2f62548c5a1002a 0x643d9826d04fe)) (q (w 0x148429285390a76 0xc0467186930a12 0x88410f81e71522 0x1eb43c587b11276) (w 0x79e0f585a10e5e 0x2276111889d1919 0x87c1848a9111fd 0x346417e83030442))))) (q (q (q (q (w 0x1cbc3d6878b067e 0xb140f3430983d6 0x198c44e87b10612 0x2c0a0f3c5a103d6) (w 0x28dc318830986ea 0x16743d987b10afa 0x30c02787510b2e 0x7844b589cc8cc7)) (q (w 0xdec02a865d0d22 0x9741a187b10d36 0xaf416182f11a5a 0x16e439787ad0f16) (w 0x1560f481e30f5e 0x74c28385db0b85 0x198c32342c38d22 0x1d443b281e70f5e))) (q (q (w 0x20a4061805f009e 0xbc63d587b70c96 0x16d45848a55191d 0xa0c3d986b50afa) (w 0x1c3a141c27f050a 0xabc5ec45078106 0x176e29c853b0f66 0xc24398857d1009)) (q (w 0x176e29d85db0f66 0x130c33986990bb9 0x148430886150a12 0xaa45ec44c38c96) (w 0x14e429d85db0f66 0x7ac26187b68bb7 0x22438744c3857e 0x9a4283828310da)))) (q (q (q (w 0x1cbc3d6878b04de 0x130c0f587b70622 0x1ec43da85db0672 0x20a431e86270c4a) (w 0x13c3a887ab0186 0xbf219cc7b70eca 0x13c3a881eb1052 0x32da19cc2f10672)) (q (w 0x9a414184c399c6 0x1ed43d8872f0f5a 0x87c261428383d6 0x7ac2ed83390506) (w 0x13c3a8872f0f5a 0x18f441487b70186 0x18943da86270f62 0x21b2141c76505e2))) (q (q (w 0x18c54b4015802a 0x1e6c200874909a6 0xce62868751011a 0x1ecc261c6e70f35) (w 0x1d2449783f50802 0x18f43d5826f043a 0x1ed431387b10a1a 0xce43a885078c4a)) (q (w 0x1ed414187af0e1e 0x1d9431387b10c4a 0x27b44ff804f05e2 0x1ed414187af0a1a) (w 0xbc431386250f62 0x161428742838eca 0x1cc415e8bdf111e 0xc6c19082fd0612)))))))))) (q (w 0x7ac28d8d35060a 0x100426142f18c0e 0x1ec410e857907ea 0x2d4419f830301fa) (w 0x1ed428882c511d2 0x146c30381eb05e2 0x178ca950f66 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,16616688732437629484914168896940007434),(15,515043509127709532471063355532),(24,15637995687),(33,954875282531164297),(36,1049431082355728518),(39,117660227854422),(42,1489745817163833956769879486893786057810808104597141708839),(43,61662153550824910076674192),(44,133606435250206),(47,1835103),(79,132502963724318),(97,1008923977161588822),(109,64383048328715367900954771),(126,963817601069408271),(130,14362542231),(131,508960090381475872),(152,123615100178952994481725446),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,194621209362531),(243,35560763694393948318140309730018943023),(246,10847144907794660253702),(251,95668787273862),(252,126455515512999),(253,126455112851590),(255,224307486441571),(266,136902553567369),(274,10994736874783114616842),(275,10994736881380184383498),(283,837765199746654346),(284,1053937981860438154),(285,1053944578930204810),(292,129206576603278),(302,4929207435327853913051375099363384),(315,11879637135),(321,9150593984536695717948),(347,8855301948225745174700),(349,8855301946026721869968),(353,4504916608005210337898718026106932679644872738),(355,11289920815357093109778),(360,102266662445202),(361,133053390684339),(362,133052988022930),(368,16376045747),(369,1013423729169260689),(376,41376562282342419203722927394941001775),(379,4722902446963456999447),(388,963876435814318166),(404,136352328261805),(405,136351858401432),(412,4929207435329182168721961152405519),(422,8966158068996992000086),(423,11677712430),(426,116010960453811),(454,9187442380057355141167),(465,1121530460318736536),(471,14499591248083033849922),(477,16617114724944771795730637837180223498),(480,12027736546106405347334),(481,12027736550504451858438),(493,1035946125889749192),(509,12885680192),(521,111611974123661),(525,8265082710607321956496),(537,118210788909194),(548,8375353294700285845542),(560,123709286916241),(562,74962367014719950362837190),(567,914332989407846546),(568,1080981022584717456),(572,1522279351851835410),(578,133605831123131),(593,4280162591290404831282),(603,118211594018951),(618,1704031),(622,53332152991769),(623,549504033309335631),(629,1094492920844198035),(631,132505379938511),(633,15101231311),(643,4685791280263205354061769952509966),(644,194621209395299),(645,136355885244595),(647,15705358563),(648,16242229475),(649,16242262243),(654,8929187972372612628574),(655,58337349238422802915295372),(661,130305752514731),(662,124807925784691),(670,16711614645),(671,13282155690358707970088),(684,9150670557827942711496),(687,136905372278937),(690,8375371309099063795754),(723,132506251952273),(726,9187577559523492561073),(746,116009685147786),(749,601709891380672897868259713110),(751,16175161532),(757,9150422813659485626426),(760,136903493353653),(775,130306356682952),(810,14351864145614343323654),(811,8486466158039661658246),(812,14499438098204019736582),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,8523404686030571167830),(819,3187043),(820,4501298320399858393117),(821,13892796555),(822,3186987),(827,11326598117525976858630),(829,80273610948638),(830,2028448957264014187361744988487686),(831,14942313105852063088706),(832,1035908187906162790),(833,15052993570294320398402),(837,1089951383434608754),(838,1080944184179867760),(839,702641815480746012),(843,1116972981198831736),(846,1053922586415644778),(847,130307833077937),(848,66524815966246),(852,47830903545882),(853,118211392749703),(868,684627416971264024),(883,508960089509019662),(884,770176012641493006),(897,508942495175229478),(898,1117024664621293736),(911,136904768495777),(913,837749804301860922),(915,864792845294567576),(918,927821796849270862),(920,963869287847886934),(922,427877702083747862),(923,66523809177625),(925,436892596644823057),(927,48384350666783),(929,4464621029226963206169),(931,4353868498392762802201),(932,1094503917571096746),(933,950373334117474446),(937,4722875425365692899360),(938,123615100291544634567647238),(939,16308994229),(940,117269494144196338226946082),(942,132504909906065),(1008,16309215430),(1009,8855301942176215605295),(1010,508960089509019718),(1011,126457662546031),(1012,113813011112078),(1013,544997684231815238),(1014,131956831797359),(1015,4058499894839557218321),(1016,4722659247634904252433),(1017,4353927053985891008559),(1018,9150621011627119288416),(1019,783720353071489158),(1020,1058459725644046478),(1021,4722875425365424341009),(1022,1094503917638443206),(1023,1121529913046376658),(1024,4722911454161906434073),(1025,4722911483303528431681),(1026,133606502006965),(1027,4722915986902954598494),(1028,15839437011),(1029,15772303567),(1030,9150666051479267770566),(1031,118211460325511),(1032,116562259992721),(1033,136905372737745),(1034,495452587081195562),(1035,4722884457306845331515),(1036,4722875425365424463904),(1037,8855139778499468304443),(1038,114363101405199),(1039,6825871834553210798168),(1040,118210788794503),(1041,136354878636151),(1042,131956831281259),(1043,1085496717242679497),(1044,16644751479),(1045,16644882551),(1046,481917598943272974),(1047,123158188392481),(1048,115461204443282),(1049,1094477525801844870),(1050,1013423728900579470),(1051,4169459592354651783206),(1052,118211527385238),(1053,36574359983911165934223398),(1054,423355959239450638),(1055,53328394526734),(1056,102266997989522),(1057,132506923630800),(1058,914316493377355804),(1059,869282699550081164),(1060,136905506832562),(1061,132506923581642),(1062,103914385440826),(1063,136905574195401),(1064,12952387614),(1065,963850593868234838),(1066,103914385440798),(1067,123158188269598),(1068,1008911879848861720),(1069,86322065752122),(1070,1008911882130563130),(1071,864771402066083904),(1072,1008886590141939808),(1073,1040449725382910154),(1074,13893214362),(1075,123709286916303),(1076,8301989711202151415872),(1077,14362984543),(1078,2028404386283890317982686632820742),(1079,136353267245134),(1080,117660630048832),(1081,14362271774),(1082,1117010368217661497),(1083,508933149326360590),(1084,1117015865775882297),(1085,1117015867252465760),(1086,1117010367815278650),(1087,16643973150),(1088,131955220668446),(1089,10336002195),(1090,16712097976),(1091,98416425255046),(1092,1117025761380720704),(1093,136352327721024),(1094,136354475204704),(1095,136905506963634),(1096,1094504467595583658),(1097,136352327802910),(1098,136905372737720),(1099,968388282987126926),(1100,16712098024),(1101,136352327802993),(1103,136354475286558),(1104,136355549806721),(1105,932356186829086859),(1106,136354475802753),(1107,1085494517078286505),(1108,851247403742085146),(1109,83021047201842),(1110,7674777888649368436870),(1111,113261375381550),(1112,14094557323),(1113,131957099716638),(1114,126457662529566),(1115,128656685785118),(1116,8929061886975671803965),(1117,927847083804196911),(1118,136353267253343),(1119,136353804124255),(1120,64683287156919306159382553),(1121,1094498968359354514),(1122,1053905541636317214),(1123,136905372303390),(1124,8634085096041432768608),(1125,133605831139506),(1126,1117019166458519654),(1127,118211795427475),(1128,132505111175335),(1129,9150670557827942449320),(1130,131957099716711),(1131,1035930179346415643),(1132,131957100232815),(1133,1654931),(1134,1053965469784858720),(1135,8892371089404626256008),(1136,136905036882101),(1137,1040445877024571527),(1138,4501487472134567878682),(1139,1094498968694898834),(1140,63225945612314),(1141,6494024117452704669832),(1142,118211795796118),(1143,7084382987553988771984),(1144,16175161461),(1145,118211661627592),(1146,968387732895285383),(1147,7674750867052342616200),(1148,113812742193233),(1149,531487981908049942),(1150,58337054090517623562469515),(1152,544992184123146287),(1153,1117021363334103097),(1154,936862532081139847),(1155,549502380484812842),(1156,545000431936651289),(1157,531460492707962902),(1158,302093037177474018723880124459),(1159,98414209990678),(1160,72846488431803294284185632),(1161,136349642924089),(1162,9150422825756194070571),(1163,936862535436583047),(1164,531481384637030422),(1165,576527280542244889),(1166,1040445326933483655),(1167,495452587014045710),(1168,129207784136843),(1169,129206509420686),(1170,72846488503903778604712080),(1171,129207784038539),(1172,495452587081195534),(1173,4169459613245372506126),(1174,576527277119373344),(1175,132506923581610),(1176,9039454100151123853362),(1177,16616688737389691836617105506075492358),(1178,91817140174870),(1179,16376045725),(1180,4722659249284775673885),(1182,16376537323),(1183,1040455772025503878),(1184,1117015863091470423),(1185,105561236906014),(1186,4501537041969656250427),(1187,36876296263881447094837295),(1188,118211057508499),(1189,531455545710993433),(1190,545000429453565977),(1191,16308740243),(1192,16712097980),(1193,127008023109782),(1194,9150670557827942441133),(1195,8634085135073625366571),(1196,14094393491),(1197,4501537039220810170433),(1198,1933493),(1199,7785075503138874343474),(1200,16309199050),(1201,1103514963975757970),(1202,58336906516558436010918024),(1203,1085481323139809415),(1204,1085485721589465289),(1205,1540205),(1206,1085497268072218825),(1207,1044962122311188519),(1208,851250702679670816),(1209,1044962122311000233),(1210,16175079631),(1211,129206710821018),(1212,4169392038360845123601),(1213,70730646445158110939439118),(1214,1116998264999583769),(1215,968390482010407062),(1216,133605092835482),(1217,1040449725315760270),(1218,114363102093451),(1219,38690090871222506590363704),(1220,132502963200081),(1221,133605092409491),(1222,118211594117267),(1223,9187573052624927908041),(1224,1121530463741853896),(1225,7084401006900703273116),(1226,132506252378321),(1227,968389382498336903),(1228,1013428127887089814),(1229,4058639506978097152017),(1230,517972787999858735),(1231,936862535705477262),(1232,64987511301573626892992576),(1233,968389382633021643),(1234,128107333427404),(1235,8265082711157211136016),(1236,531481384234377238),(1237,4169401061505165950993),(1238,16309215382),(1239,15772262554),(1240,16309199002),(1241,116012168577171),(1242,553978492321464352),(1243,129206576603334),(1244,136905573867689),(1245,16712106153),(1246,553960348433203222),(1247,851278746333962378),(1248,391830761847865369),(1249,833236304170287136),(1250,127007620407462),(1251,1099011915513651410),(1252,1999021),(1253,128656954998988),(1255,544971293066723360),(1256,72543851153076505290539165),(1257,1080987619922919581),(1258,2393609092689340831520927024373787),(1259,1085497268139204777),(1260,102266997989527),(1261,62871485144761566481203340),(1262,1121528813870252208),(1263,355801964828901393),(1264,3468253615829677219862),(1265,4722803380417313636369),(1266,5756068777307792465944),(1267,1040449725517127830),(1268,4722915986901679333423),(1269,15839109277),(1270,15772434637),(1271,129207784562893),(1272,36876591452328371157786706),(1273,3468343687822224572433),(1274,1117015867252736089),(1275,3579091721102299471894),(1276,15772000413),(1277,544988885588344857),(1278,55616491349509745386070151),(1280,725131219133743126),(1281,123708950970513),(1282,70427603630808318149271692),(1283,1450157),(1284,15101075609),(1285,1121530463809020113),(1286,128108541042822),(1287,14430126215),(1288,136905372819625),(1289,114363102478471),(1290,123616834470152191827386402),(1291,136903225057464),(1292,8671005660219488985288),(1293,1085495067505270953),(1294,15906644173),(1295,684613670324084766),(1296,1121529913046163637),(1297,136905574195431),(1298,132506923376816),(1299,136904701657257),(1300,8560329705974331457736),(1301,1040455772629491847),(1302,1085497266528559277),(1303,14094147731),(1304,16712098028),(1305,127008023109779),(1306,423370802646458393),(1307,1085497268072095913),(1308,1040448076048335047),(1309,62870046267194771252543623),(1310,15772303565),(1311,1121529913046393045),(1312,4722659249834531463193),(1313,544999334170386520),(1314,1040448076048294042),(1315,127008761233447),(1316,1044962120431968425),(1317,702614870398582801),(1318,531472588544032799),(1319,129206710657163),(1320,4169428084752130891850),(1321,508942495779250208),(1322,16309387477),(1323,4353900032388126859334),(1324,133605830910133),(1325,98968060395688),(1326,127008023134415),(1327,1121528814205984976),(1328,8375371313497579864123),(1329,576496489652813849),(1330,38219199569457789008807764962986541190),(1331,4353868498943659786262),(1332,14430150858),(1333,436866758121570326),(1334,576527829895462999),(1335,9150670554527931408584),(1336,16712007861),(1337,133605831123122),(1338,1040449725315375251),(1339,1121528813870399662),(1340,8523413693780588871814),(1341,127008022642823),(1342,391830761847857166),(1343,103916332540050),(1344,16376029339),(1345,508942495175147545),(1346,9187577497389541752864),(1347,134156526633164),(1348,1121529914053157077),(1349,9039454100151123722290),(1350,968388282986668167),(1351,123709018054801),(1353,12507189738243388162054),(1354,16712081601),(1355,8670987639222433071242),(1356,576527830633791582),(1357,15839273147),(1358,47830903545870),(1359,1040449725651320982),(1360,14295916732),(1361,4722897968105995878459),(1362,136355684163789),(1363,9187523450898834276434),(1364,1261651),(1365,8523188491806907154567),(1366,833236304170188832),(1367,14094573773),(1368,133605764030669),(1369,16376094877),(1370,1044962122310992040),(1371,14430027799),(1372,6862846396840845140019),(1373,6789163015433339715729),(1374,8596714223584733315110),(1375,136904768299161),(1376,136904701190297),(1377,1040455773166624934),(1378,614082944101024231350946103328),(1379,129206844981436),(1380,15772262587),(1381,1040449725651321031),(1382,8523413693780991524998),(1383,129207784562858),(1384,4722884457307113766999),(1385,6862837375892594237487),(1386,4353827965996922167366),(1387,1121528264315732168),(1388,115454559649823),(1389,1089988765822926907),(1390,16712040661),(1391,85217989885983),(1392,14429085719),(1393,16175161525),(1394,136355684122836),(1395,64080005226082965445083276),(1396,16376537293),(1397,6612337908430164117279736798462024),(1398,127558852821031),(1399,15839273117),(1400,11031603344631304355874),(1401,8375371313497579864114),(1402,8597011493599558443158),(1403,9187519004480322003148),(1404,102265051635847),(1405,797197610338566182),(1406,1085494518957547718),(1407,1085494518957662409),(1408,1121523315976626377),(1410,851282595832750218),(1411,132506990485703),(1412,132506990485680),(1413,133605092925590),(1414,127008022667399),(1415,4353927054535982366767),(1416,1094504467595583690),(1417,133605831139541),(1418,1044962121573015718),(1419,133605830860978),(1420,1315899153751596976281043015183084563701710882),(1421,1053953924913266859),(1422,1067481768373346442),(1423,1067481768171782315),(1424,132506923581645),(1425,133055269994698),(1426,7121294487350735511691),(1427,15772115083),(1428,8892199941622528737425),(1429,35667554925223303713710127),(1430,127008761258150),(1431,15839223963),(1432,508960090113040416),(1433,968390481809039495),(1434,133056679297229),(1435,16175079636),(1436,132506252378272),(1437,1044962121573064870),(1438,69521130735134064464044180),(1439,1085496717980852429),(1440,1121528814004502732),(1441,128107534688406),(1442,1053955576193826954),(1443,8929278091650200617164),(1444,1090003616613032137),(1445,64079857652130375701569672),(1446,4058639506978097119249),(1447,136904768495769),(1448,4501487472134567903279),(1449,47834326106143),(1450,8892389116998885998797),(1451,4501275802401184669725),(1452,1099010816068944045),(1453,15772237997),(1454,15772115117),(1455,16376094901),(1456,16711639221),(1457,1085496718383653076),(1458,7084126237287600554016),(1459,8523413693231168536719),(1460,7896134288640320413774),(1461,1049465171444646094),(1462,1121529914053001416),(1463,15906521293),(1464,680096872194629658),(1465,53199119357155448965939336),(1466,134156593365165),(1467,1044962122311327951),(1468,133055269953741),(1469,1058462474557808840),(1470,8744670988740275822634),(1471,136905305669845),(1472,1121528264047296712),(1473,136905037021384),(1474,134704336044232),(1475,1035951066040360999),(1476,133604354621594),(1477,134156190711981),(1478,14295728282),(1479,134705946730703),(1480,1121528813870399654),(1481,4722659249833927507985),(1482,1117025764267163848),(1483,936862535503929483),(1484,1058470171206344843),(1485,9039422568905612976210),(1486,9187559539076864024783),(1487,16711852216),(1488,1121528814205788361),(1489,136905507037410),(1490,129207784546474),(1491,1094503917571203285),(1492,8634085116382599127127),(1493,113259361722383),(1494,3468343696068628963350),(1495,4169459592354651750414),(1496,48384350765087),(1497,4464548966684519170080),(1498,927843788289327131),(1499,1080966175620202523),(1500,75263528324246059770101819),(1501,7600923311624432263215),(1502,927847080649941007),(1503,1089970077414260850),(1504,837768498281513018),(1505,98967590600734),(1506,864790096045736000),(1507,8523413693231168536710),(1508,1094503917571063974),(1509,8486466149785069477952),(1510,1094503917638443174),(1511,1117025214175502509),(1512,129207784284330),(1513,129207784300717),(1514,594269251760900024081905549337),(1515,1085495068646342832),(1516,132506923630768),(1517,224308023312483),(1518,136353603354803),(1519,136905507045564),(1520,118211594092690),(1521,1067481219825541326),(1522,1085466478122491934),(1523,1085496717980590253),(1524,13557276811),(1525,15771869323),(1526,1085497268139139241),(1527,932325396946477086),(1528,1085494518957547689),(1529,1085466478122246174),(1530,7416311777694326096017),(1531,869298093518282912),(1532,436884901741330464),(1533,1121528814205984944),(1534,16174776493),(1535,16376078517),(1536,2039989),(1537,134156593750204),(1538,136900741759006),(1539,9187577554575019221164),(1540,1085484072456257681),(1541,14094393501),(1542,136905507037415),(1543,1121523315976298665),(1544,869298643206905886),(1545,6936750478822166659216),(1546,1085473625149415454),(1547,1085491219280551951),(1548,1121502422503882782),(1549,129208119345182),(1550,129200267509790),(1551,16308936861),(1552,15772262588),(1553,918845935957803149),(1554,129758144315435),(1555,1058460825156141226),(1557,6789217058629136621704),(1558,14295670941),(1559,134703866249397),(1560,72846488431799445993488416),(1561,123709286514833),(1562,1058469621383159953),(1563,15772278938),(1564,436884902009831455),(1565,4353895520541424107599),(1566,7084252339176946802713),(1567,9150666051479267508390),(1568,869283245211238416),(1569,8707921672960638042284),(1570,132507057684680),(1571,932341339932188702),(1572,9150675058121249792105),(1573,1116991675178483832),(1574,8671005660219421343883),(1575,134704604553366),(1576,85222352937094),(1577,1067447680156934282),(1578,132506923311291),(1579,124806650757288),(1580,6641602578041531351174),(1581,8929151952371149840465),(1582,36876591447820373215297586),(1583,16309215367),(1584,648580472037040158),(1585,927798153926205470),(1586,127001244287006),(1587,136904701313193),(1588,136904701386921),(1589,909794198897967146),(1590,1053941280395296874),(1591,810742502403670154),(1592,62266321312731442619433038),(1593,927840490828922958),(1594,1035941169227751463),(1595,128655343706227),(1596,117660630597718),(1597,16174915772),(1598,132505379864764),(1599,1121526065225236665),(1600,136902889504952),(1601,128658296397871),(1602,4243237584543737667631),(1603,9187564043226314031272),(1604,133056342974578),(1605,136905507012792),(1606,481918149437243418),(1608,117657944973335),(1609,63225878478870),(1610,1008905284121591904),(1611,63225878478886),(1612,963872585039691799),(1613,1008885483583037465),(1614,54408008319304680359378960),(1615,1035926881885814886),(1616,4501550554418611232862),(1617,1117019159478525991),(1618,1085495067438088337),(1619,133605092892873),(1620,16309215386),(1621,4058639521273291726862),(1622,15101141191),(1623,531472588543934495),(1624,1226677109833320969141501487879933566155636742),(1625,869298093987987513),(1626,876497215332080969235118743590),(1628,576496490458112025),(1629,531457194173054995),(1630,1067411942136045615),(1631,1103505066894467201),(1632,8265069139324829949967),(1633,355810761995763743),(1634,3468199572634148716561),(1635,136905372786872),(1636,16242098295),(1637,128656685785135),(1638,136355549028417),(1639,1035911484024561697),(1640,9187406391946964574286),(1641,118211594313875),(1642,3800452665383265624078),(1643,136904701452472),(1644,963817602411536399),(1645,737845512785097024938428432422),(1646,129207784259723),(1647,4058549434985549766694),(1648,7895990152011029422129),(1649,15089981642828732006434),(1650,64684431138816591129526358),(1651,851250702679736368),(1652,1058460275534323857),(1653,114363102445583),(1654,16308986003),(1655,1040445877024596103),(1656,106994141379991078212952111),(1657,15772278931),(1658,950373334453117079),(1659,129206576603271),(1660,114363101986955),(1661,114363102011531),(1662,16616688732437931716369072554770653190),(1663,797207510909460512),(1664,74961296887308968337571872),(1665,7895891075565992853535),(1666,1062978718568915114),(1667,1085496716705767594),(1668,129758144340138),(1669,129206979223647),(1670,963817603619627039),(1671,15101075613),(1672,68009973429028449807491099),(1673,136905506693301),(1675,14351864145615215845386),(1676,545000429453697065),(1677,1085495067438227601),(1678,616558824733213519332892262486),(1679,1085496718316142761),(1680,508942495779258400),(1681,123709018349725),(1682,16712097961),(1683,517946946456117277),(1684,66524815949856),(1685,123708951240849),(1687,8301998717301961703440),(1688,15100780697),(1689,579420622521391216139222605871),(1692,1121531013564604623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc24261c549180d 0x32f45ef45dd86f2 0x1ebc44785030bba 0x34ca2eec7b10bc2) (w 0x13c3a88765181a 0xbc43d78c0d0bba 0x13c3a887ab0186 0x17c28e82830eca)) (q (w 0x193c02787510b2e 0x30c1418a950f66 0x20c32e42f18f56 0x2ee4398451d8112) (w 0x177618d83210612 0x7ac2ee8abd1915 0x2e8c60685030f5e 0x189c31287b10f6a))) (q (q (w 0x1ecc2cb82f10c76 0x1d443b28283152a 0x337a141c0c3009e 0x176c65a42f18486) (w 0x1eda2edc5b90aba 0x193c32346739942 0x19cc54a87b30d23 0x13c3a886070b42)) (q (w 0x1a6606187ab00be 0x1a643d786630ce5 0x198e02f87ab1052 0xedc339c5e70c5d) (w 0xa0c1ac89508d37 0x17c348489d8cc6 0x13c3a88699071a 0x30c3318a950f66)))) (q (q (q (w 0x2274664438d8f56 0x1a4c2ed438d871a 0x7ac17882fd19c6 0x1ed43d8872f0f5a) (w 0x78c596869a85e3 0x27b438783390a0e 0x1d4417887af0a1a 0x18f41ac80c3009e)) (q (w 0x1ec414183310c76 0xe3431287b50c4e 0x177444242838eca 0x18943da82830f6e) (w 0x30e3b280c3071a 0x52141c57d0b69 0x88c646826f009a 0x1ad423582830f62))) (q (q (w 0xa2c14382810f66 0x1a84180827f051a 0x1cbc3d6878b071e 0xbc60f585a10c9a) (w 0x1ecc35a846b0505 0xcc613f828d0516 0x19343d88339871e 0x16841988268871b)) (q (w 0x14414380148663 0x159c134826f0602 0x15ec19887b1002b 0x1eb43c5832f0c62) (w 0xd640f585a10e5e 0x7ac35082f106ba 0xbc6326833880a3 0x11ac2da857b0029))))) (q (q (q (q (w 0xa2c14087b30d6a 0x88c1c7827f051a 0x1eb43c582f10f62 0x1ed41a6864d0e5e) (w 0x21d402887af058a 0x30c3db88290ef2 0xbc63b2804f0ea2 0x16d2198c64d04b9)) (q (w 0x199c23581e1197a 0xa2c3ac87b30d6a 0x1ec41c7827f051a 0x1ed417881e30662) (w 0x1eb415e82c5057e 0x1443d7864d0e5e 0x1edc414877910ea 0x1d9402787510186))) (q (q (w 0xbc45a8838c85e3 0x30c3db877910ea 0xbc63b2804f0ea2 0xedc2a58cad0ff9) (w 0x1ebc4fc85830e62 0x1edc414887500a2 0x179c318804f0ea2 0xd7c379862f0bd2)) (q (w 0xbc41ac80c30ef2 0xcc63b282c50f6a 0x1cbc3d6878b0029 0x196c3338cf0802b) (w 0xcc43d8801503ca 0x1ed41a686310af6 0x1cbc3d682c5065e 0x20a443a80510f5e)))) (q (q (q (w 0xd6402787510f6e 0x1d94178835b06ba 0x1c3a00ac0c30ef2 0x13ec0d580519922) (w 0x1bcc00a882905fe 0x1de443a82f106be 0x1eba00ac0c30eca 0x13c3a885a1069a)) (q (w 0xd0c07e830085e3 0xa0c52a899481fb 0x3f4137432f8afa 0x7ac12e87ae81fb) (w 0x142198c7b503c6 0x18a43988bf7036e 0x224458b85d10b0a 0x1ebc180850d04ba))) (q (q (w 0x79e19887b503ce 0xabc18488050e61 0x9762be832f0552 0xcc407e821d03cd) (w 0x79e16282bd0f62 0x1ed207ec22301f9 0x3f40f582c500aa 0x34441a1405583ce)) (q (w 0x9743d882230e1e 0x1ed402a86490f66 0x28246484055858a 0x179c27940fd8e1e) (w 0x1ed4323886b0c5e 0x79e162805506b2 0x6dc31785e71671 0x20a4681870e84bb)))))) (q (q (q (q (q (w 0x16da12ec35904ba 0xedc3988543055e 0x161c2f385e9132a 0x1ebc318862f0b12) (w 0x19243d9825d03d6 0x1edc02a835903ce 0x15616287b51052 0x79e1898a090da9)) (q (w 0xb143da82f100aa 0x30c02787510eca 0xbfa02ac0150f6e 0x1edc06181e701fa) (w 0x5602a80151052 0x24c202acd170cb5 0x21ac4f440fd8a06 0xc2431741e78f36))) (q (q (w 0x5444285e10642 0x61c0b9401598f2 0x32440f38d2f00fa 0x1c3c6888a090daa) (w 0x324450084fa82e7 0x34440b986391412 0x31e400a8cc90e1e 0x30c02787510eca)) (q (w 0x6c446086d4802b 0x5431f84fb036e 0x1c3c3b280c318f2 0x15e403184d2802b) (w 0x30e2008a97009f 0x5ce12282510aed 0x16d42db858b1681 0xbc62318c0884bb)))) (q (q (q (w 0xaac398425d84ba 0xb9c31643098562 0x2c845c1432f85d6 0xce62fb87b48663) (w 0x16da1a6c46912d9 0x18ba1c6c54308d2 0x6d427f45078bde 0xa3468e86b48a97)) (q (w 0x176e2a883b68b17 0x13ea2eeca1709ed 0x23543e64663836a 0xc3c1c84667904a) (w 0x1f5c2cd87a68d23 0x17ec30087de8d33 0xb1e33b82c68d37 0x24b233bc07f1539))) (q (q (w 0x151465246a18516 0x22462ce8ad0904b 0x12aa44ec4751761 0xb1a460c3a70756) (w 0xe52062c1c7018a 0x1fca149c30b0526 0x16445a42c7877a 0x18245264059916e)) (q (w 0x23fe2a9861e91ab 0x9345fd4931876e 0x23454e493b84aa 0xd3c5de8178939b) (w 0x168c3ce49e98e12 0x280603e86a493ff 0x29362cd85910f49 0x1e82548c3f1008d))))) (q (q (q (q (w 0x14d2568c5a30b42 0xc344da4b038a92 0x153c15885b69683 0x1c41db4bb988ba) (w 0x244c4be86ce980f 0x324407886c492fb 0x346374c098942 0x31be18e861c9853)) (q (w 0x160c6824c798bde 0x2dee5bd8572991b 0x296a494c5a11251 0x2062647c2ab0562) (w 0x188c3d34ca1861e 0x2ef454e4cad8f46 0x266e145899a996b 0x32de2d185970f49))) (q (q (w 0x16da65ec30f0d81 0x1c2266fc3b70aa2 0x15bc58e4cb5996a 0x101c2bb4b1d80ce) (w 0x33c61588d1e99c7 0x340e065849d01d1 0x341626d84d90d05 0x34463d586530ef1)) (q (w 0x2c3a68ac3591385 0x319438a4b0f877a 0x34b62fe86fe9a3b 0x2fe2697c20104d1) (w 0x194c40c4bf98322 0x339609f8ce49033 0x2c2699c06f02c9 0x3c64e4d35807e)))) (q (q (q (w 0xb9452d4c9d8012 0x1fb428688d89a6f 0x34f62c28ad69a77 0x58269fc37f1a65) (w 0xdf40b14d4181c6 0x4f43964d4381c2 0x24543ec4d458282 0xbd617a8cc2922b)) (q (w 0x16da6a3c1eb1985 0x328c6614d498a8a 0x35361878bf89a97 0x353e2c2837f17bd) (w 0x32826a8c0e10249 0xac44124ca18c9a 0x354e21d8d48904b 0x1d4a6aac02d0251))) (q (q (w 0xfc0904d578ca2 0x240648087149ab3 0x1a926adc6230e35 0x1eda6aec19d034a) (w 0x307219cc69b0672 0x187234dc6070c06 0x185260ec31d0bca 0x357e329830f097a)) (q (w 0x1cc2163c609058d 0xc3c37f4d6186d2 0x359618787a89ac7 0x1eba6b3c30f1895) (w 0x1a3a6b4c6090c0e 0x35ae0068009001e 0x35b61bf837d1781 0x34004800f0d19))))))) (q (q (q (q (q (q (w 0x35c612880b09adf 0x2dea6b9c32518ad 0x24c25bdc3b70b06 0x222c323493196fe) (w 0x186e2f2861a9aeb 0x4a26bbc1850dd9 0x18943af43eb87d6 0x35ee1228c289af3)) (q (w 0x3400786030d15 0x180c38d4d7d8012 0x32263018c889aff 0x31b26c0c1850dd5) (w 0x1f5a6c1cbc10c4e 0x361663b87710c4e 0x361e3da86230f61 0x2ff26c4c0f90605))) (q (q (w 0x2a543ec4d8b86f2 0x189c3d14d8d8faa 0x261c3b94d8f8ec6 0x29aa4c3c76b0ede) (w 0x12f45334d918266 0xdd462b4d93877a 0x17f46254d9586f2 0x360a6cbc319063e)) (q (w 0x1f626ccc37906ea 0x1c1a6cdc7730c4e 0x1a926cec7170c4e 0x1c626cfc185031e) (w 0x4cc4ef4c6198c2 0x1dbc11187d49b43 0x7740ef82b89b47 0x367c52586a69b4b)))) (q (q (q (w 0x1d8c04687069497 0x369e41687069b3f 0x1c6a569cad30edd 0x17f43b94da98c4a) (w 0x36b60c086f49b57 0x1b3a6d7c40703a9 0x1b126d8c1910316 0x1f726d9c1910346)) (q (w 0x181c36d4db58bfa 0x36e61be8bc49b6f 0x36ee0c581850d85 0x36ec36281970dc9) (w 0x36ee2be8a36832f 0x29f26decbb502e9 0x356c38b4dbf811a 0x370626487729ab7))) (q (q (w 0x1b326e1c07d0d59 0xacc6b74dc19b82 0x6843624dc5854e 0x62c35141a1831e) (w 0xe920d0c1a10d4e 0x2efa6e3c1ad054e 0x1f453e4dc986e6 0x372e2008a9694fb)) (q (w 0x36546e6ca5b111d 0x17844a889c906ea 0x36f65d68dbc9b9f 0x37463ea86270edd) (w 0x29aa6e9c57d1885 0xddc6e34dd5825a 0x1dac2fc87729b8f 0x17dc2fc87d09baf))))) (q (q (q (q (w 0x2c961bb8b249bb3 0x218a6edc5ff0fbd 0x2ddc3828a5d19ea 0x376c3e94863987e) (w 0x2462c4cf59bb2 0xde45c54c59801a 0x376624c89ca9717 0x18bc31885f50b1a)) (q (w 0x37762c286309bb7 0x313c2fa4ddf86f2 0x37860d68162989f 0x378e0d48b250749) (w 0x15e26f2cadb0ec9 0x12fc3d94de7839a 0x2ea43d84de98dbe 0x12610c80489753))) (q (q (w 0x340a629c25718a5 0x96c3f14d0385de 0x365e1918d968fc7 0x35b26e2c2ad1b89) (w 0x138c66a4d6d86e2 0x138627089f699ab 0x32ba4fbc3671b31 0x17f468c4caf8c12)) (q (w 0x357e2fe8d5e9a33 0x2422163c59f058d 0x189c5a849098bfa 0x36660d384fa96a3) (w 0x2e4a4cdc5a31335 0x6346624deb831a 0x2c3e2cf8b0e998b 0x9aa6f6c64b0c25)))) (q (q (q (w 0x71c4364def8b46 0x2eb62738bac90db 0x31aa6f8c5f90c29 0x17dc1614c6b8c4a) (w 0x138e2718b188587 0x1a8258cc5e7150d 0x181458746a18c9a 0x25ee641897a961f)) (q (w 0x138a12ec2ab04b9 0xed45a244e38c0a 0x30a25a2c4d1091e 0x2a946174df38496) (w 0x318c38a4c2f8c5e 0x1b0426086a298c7 0x1afc31286ac9beb 0x37e631286cc9bef))) (q (q (w 0x189c3664dfb8dc2 0x17ac3b24dfd8dba 0x37fe0c386a48bd7 0x1bea4f2c9e50d89) (w 0x3252700c71902fe 0xdcc1d24e0386e6 0x27940bf8dfe9c0b 0x381e460878a9bff)) (q (w 0x38263d884c10db9 0x382e3b284bd0ecd 0x1f9c3e7859f0f49 0x1f5c2cc87d08fcf) (w 0x1ee42cf879c9c1b 0x384646d868a9c1f 0x1c42521c4bd1485 0x36b652586b71b5a)))))) (q (q (q (q (q (w 0x384e3b685990ed5 0x1b7a70ac07d0d75 0x5fc37a4e019c02 0x2ade1dc8ab69c2f) (w 0x9ce2bb82730869 0x2b0c4a9820d10c5 0x4b44ef420d96ee 0x386624384cc90c7)) (q (w 0x2eac38b8c611b4d 0x386e0758bac9b4f 0x1a9a70ec59b0f41 0x37fc4f286e50326) (w 0x1ef42c987b893cb 0x36a66d487069bff 0x387e5e08625177d 0x38863b386250f7d))) (q (q (w 0x1f6c711c6250edd 0x1ecc25e87bc9c4b 0x18943b94e278fba 0x382a715c7df1c53) (w 0x388471584bd15b6 0x382e705877295b7 0x1b143518da10d85 0x366c3138e089b43)) (q (w 0x189c3dd45eb8bd6 0xe92716c7671c13 0x164c3e94e2f855a 0xc545294e318fba) (w 0x36c46d987089c67 0x2e40ad80b49b63 0x38d618a8dec82b7 0x38de1e28865076d)))) (q (q (q (w 0x1836323860d14a5 0x38e606e81a70241 0x33726bbcd770e11 0x11f42e94cdd8466) (w 0x38f61dc883a9c77 0x16a627a85a90729 0x38fe3c086230f09 0x191a720c6250ec5)) (q (w 0x64437245a98b52 0x35de6bb8e43833a 0x39163bb81910e19 0x391e3bf81910e29) (w 0x392642f81910cf5 0x392e3bf85990f01 0x2e5a726c1bf0245 0xfc05a4b9780ce))) (q (q (w 0x1a042cc869c9c9f 0x29be53783b69ca3 0x374c497824717f9 0x7440e6892e9ca7) (w 0x25562c089549cab 0x395e49782471ba5 0x393e35f8e4f0dc1 0x39663b5859f0ec5)) (q (w 0x1dda170c2e505c1 0x38743e64bcb9796 0x1b7431186e09c3b 0x1f4431187cc9cb7) (w 0x397e27784309cbb 0x38742cc859f0f45 0x1c542cc87169c3b 0x19402e86569cc3))))) (q (q (q (q (w 0x399617383809cc7 0x35e06a80d70bad 0x3574376819b0d5d 0x33ee22e8cfa8337) (w 0x18ba6aec48110cd 0x18c2733c9c90702 0x39a602f83b7143a 0x248c54b83d50a21)) (q (w 0x18ba735c0050802 0x28745724e6d82a6 0x12d423d8b329cdf 0x38cc3624b33941e) (w 0x139c3d04e718e32 0x6243694e738e2a 0x1c6427387a49ceb 0x39e611187d69cef))) (q (q (w 0x39ee36284e70da5 0x39f633d84e70e59 0x219a71dc5e71c75 0x139433d4e7f9616) (w 0x139438a485390a6 0x139438c4e818f5e 0x258c5434e838f66 0x21ac5bc88b11d0b)) (q (w 0x268c2664e878016 0x77c12a8dda9347 0x272c23d8ae50b1e 0xffc2664ddb9cde) (w 0x3a2627387a69cdf 0x3a2e38b84e70f45 0x48a744ce890e35 0x51c2694e8d8936)))) (q (q (q (w 0x26142694e8f87fe 0x74456149858806 0x28ce1e88a330866 0x39f4748c48912b1) (w 0x139c3834e939d1e 0x39bc4e54e958ec6 0x1acc27386a69cdf 0x3a5e20384cc89cf)) (q (w 0x11ec4334e999396 0x1d9427287069d37 0x2abe55789ca8ecb 0x18aa6edcddb00bd) (w 0x2c041db8a1d1516 0xb1402f863f0c86 0x3ac1828c929517 0x2a2c62e8e729d3b))) (q (q (w 0x18fc32182c51bb6 0x11d42898e8b1d12 0x21ac557847b132a 0x134a31fc4d500be) (w 0xedc2078a1d165e 0x2a2e435805f1602 0x404192803b024d 0xdbc68181bb0012)) (q (w 0x26442698a9b06e2 0x103c50e8e931cd2 0x13ec23089950762 0x2d8402f886b09aa) (w 0xfb45cd86189323 0x2a2c7398991076e 0x3a2431f8e951bb6 0x265423a85131d16)))))))) (q (q (q (q (q (q (q (w 0x13544358aaf08f6 0x33c73e463f80be 0x12cc4c8c4d11d32 0x117c4ca847b141e) (w 0x2642545c86b00be 0x21ac50784b3147a 0x28746128c6a9323 0xfea51ec05f081e)) (q (w 0xc4c1878e7b036e 0x3ac6494b9b80be 0x22f45ca8b9b1072 0x3a2402f886b09f6) (w 0x20e474e8a16917b 0xb1445e8a3d076e 0x13544c8847b1d12 0x24aa45ec86b0c7e))) (q (q (w 0x14d44578e731756 0xfb41f385d5070e 0x2b2473e83b71666 0x139c45e8e95164e) (w 0x39dc244847b08c2 0x135431f8a8b1322 0x139e435805f0c8a 0x18bc1ac836716c9)) (q (w 0x190c31c86110bb2 0x18fe0768c928c73 0x3a6c27389a309a9 0x190e273805f09aa) (w 0x114c266842f1019 0x17c26a84590a26 0x1394353464589ce 0x1cd436248af8d6a)))) (q (q (q (w 0x6c40d583fb1812 0xfea39ac4e500be 0xc4c18786c51412 0x32c24f85d90946) (w 0x1c6c16287350292 0x219c00a876509ca 0x190c26a84fb117e 0x32e26884e700be)) (q (w 0x128e1fd830f12f1 0x14ec1fd830f0c71 0x32c3228e810706 0x11347438a870932) (w 0x5f445f88671d06 0x190c26a845909f6 0x1c6a065c4e700be 0x543b284e511d2))) (q (q (w 0xd9c25143fb825a 0x134c317835907f6 0x5f40658d0b171e 0x116474188bf09f6) (w 0x116c32188af10ce 0x32e02f84e709aa 0x134c1ac834b07f5 0x2b5c2f68d0b0c5e)) (q (w 0x113432188670196 0x139c26a845908a6 0x268c55740cb80be 0xfee065848709aa) (w 0x261446d8a1310a5 0x3024028445390d6 0x113458c886680a3 0x1354251c459089b))))) (q (q (q (q (w 0x32c02f83fb10d6 0x121c405899087f7 0x114a26ac3fb0196 0x21ac685880b1aba) (w 0x32c02f83fb09aa 0x32e07589e680bf 0x234413a802303ed 0x150c2db853507e6)) (q (w 0x18744ec85d287f7 0x12044e544538966 0x75461f44d5876a 0x93c03b44e58396) (w 0xe52127c0b30172 0x2b2c3f044e79226 0x26ec39385d08c73 0x15ac21846438c3a))) (q (q (w 0x19161f384ae8863 0x248a393c0cd01cd 0xba4074473587aa 0x1baa3b2c1230252) (w 0x191a429c6cd032a 0x16543ea464780be 0x24a43b5486b949a 0xac01384b4915f)) (q (w 0x6340c186a4917b 0x1ab407689f2917f 0x5f40d581af0d9a 0x17c6ba491380be) (w 0x25e654c87c09257 0x68436b8c9b0e21 0x2646722879c8343 0x268e3dd81910f01)))) (q (q (q (w 0x1e743bb81a50d65 0x27664d18716834b 0x1bb4367817f0e11 0x2a2e0c486c2947b) (w 0x1f62278c05f09e1 0x166c3c04a998bfa 0x181c3dc4aaf8eee 0x1ddc2cf877e9667)) (q (w 0x332c1c2834e96cb 0x17e43bf4b9b80be 0x21ac3d14c258f0e 0x137c3ea486b949a) (w 0x317630387a0949b 0x173a64dc6070f99 0x28ea685c6190a4e 0x60c5454a3b917a))) (q (q (w 0x3576233854a9517 0x1ddc386818d0d65 0x1ddc32687a89aeb 0x226c66687829bb7) (w 0x20861e688209137 0x1dec37a81830e21 0x3442eb4ccd9aee 0x1eea6bbc4b31186)) (q (w 0x5d2722c79d0b36 0xa941c6417580be 0x37407f81229cd3 0x256e02f895a9ce7) (w 0x5d253cca79076d 0x10fc38c4e7781d6 0x194c3c14e7b8e1a 0xdd41d24e7d8c9e)))))) (q (q (q (q (q (w 0x1e7432587a89d03 0x32543258c4a9d07 0x3a2627086f89d0f 0x3a2e38e86490e31) (w 0x88c48a864b0f75 0x3a4e02f832d069e 0x1e0a74ac0ed02e9 0x130c287481b9036)) (q (w 0x1b140ca86e49d3b 0x9aa51eca3d1516 0x201a545cbab0fc6 0x5fc74a480780be) (w 0x28e0a680a29d3f 0x2f820a6c1eb0d71 0x17c4bc4cd399a6 0x5de02f817692f3))) (q (q (w 0x3a8615582b11781 0x14da581c1f11605 0x5da751c3d703ea 0x6344ef4ea5825a) (w 0x20de63a88369d4f 0x1ab2754c1eb0f9d 0x45c0af4eab93be 0x3abe04681769d5b)) (q (w 0x20f24f9c05f13e5 0x1f8c5a6483d80be 0x3b45d64b4d8d5e 0x1b940cc86a69d63) (w 0x3ad652987a49d67 0x1c7275bce1b0969 0x1b7275cc7c10322 0x373275dc7171d62)))) (q (q (q (w 0x375c4c34dcd98ae 0x22fe45f8eb2930f 0x375e2fe86030fbd 0x3ace3d4859b0fb1) (w 0x1e475ec1e304f9 0xe540bc830104fe 0x17c0bc4ebf80be 0x129602f84a482f3)) (q (w 0x5ea27ac05f09e9 0x17c254417b80be 0x12ae02f84aa8953 0x10a2253c05f094d) (w 0x17c215442980be 0x109e02f84268857 0x26aa216c05f0859 0x17c4f049ab80be))) (q (q (w 0x29b602f8a6c93c3 0x205a575c05f15d5 0x17c1a7481780be 0x2ece02f8bb2869f) (w 0x28d2551c05f1545 0x17c4484a3580be 0x27a602f89e89123 0x3312460c05f1181)) (q (w 0x17c6de4cc580be 0x381e02f8e069b7b 0x18322d4c05f0b51 0x2a543ed405f80be) (w 0x204c27b460d8c9e 0x17c618d85f09027 0x604760c13302ed 0x3b1623a84a49d87))))) (q (q (q (q (w 0x12a2078c0f10951 0x11d42534ec78772 0x3b2e02881789d93 0x213e2f0884f16d9) (w 0x12aa5b6c3bd0859 0x5cc2da4ecd88ea 0xef425541738b02 0x3b4607581789d9f)) (q (w 0x3b4e3cd88d50e19 0x133476ac3f50851 0x3b661de84a89daf 0x5e276dc385069d) (w 0x336435a4edd80fa 0x3b7e48f871499b3 0x100428984331585 0x33240028ee187a2))) (q (q (w 0x100c5194ee39912 0x3b8e7718cc91912 0x28ca770c4031dc1 0x30dc2894ee5917a) (w 0x3b94451805d159a 0xf447718983117a 0x10aa771cc891992 0xbd45294ee58772)) (q (w 0xbec5d64ee7851a 0x1afc1478ee984da 0x3b8c3d3808d0c82 0x2343208ee89dd7) (w 0xbb41bc8d7c9dd3 0x6cc774827f074a 0x31a477187a71dd6 0xc8c66387db0c3a)))) (q (q (q (w 0x33f2774cdd71912 0xb5c135817b043e 0x35f417d81e503d2 0x1f2413f82a704da) (w 0x23432087410f2e 0x1bf217dcee30f4e 0x13ec6e387bf030a 0xbec1d282ed1afa)) (q (w 0x5f430e83830ee2 0xc8c6348d7f1dd2 0x1efa17dcdd71912 0xbec35f818f09f6) (w 0x3b6c6bf8ee902fa 0x8a6114825885f7 0x1bf445c82f713c1 0x1dc217bc7710c6a))) (q (q (w 0xe1c17b4cfd870e 0x3bae55b842a9dd3 0x582776c9f30d7d 0xe1c1a74eef80d2) (w 0x163449d86309de3 0x17bc2f68d7d076e 0x3bce6448dd71446 0x35f41bf836f05ed)) (q (w 0xbb6318862b05da 0x322456082fb0f0a 0x163469e42f79bae 0x31e46be8ef305ee) (w 0xbde6eb8c891582 0x2c04289858505d9 0x35f417d878505ee 0x33246448ac118f2))))))) (q (q (q (q (q (q (w 0xd643a942ed9bae 0xbb6176871a85ef 0x1efc35f8d990df9 0x35fc0c8818d0306) (w 0xbb617d878505da 0x1e9c27d81af1dd9 0x1b840c480ed1dc6 0x1b840c48ee905da)) (q (w 0x2eb43ad42fb85da 0x3b8c3d382fb1a7b 0xbb4370818901da 0x3b8c5d687a685f7) (w 0xbb4370818901da 0x3ba62f68a229afb 0x2fec2db8415076e 0x375c2a08e69054a))) (q (q (w 0x32246bf8d7d069e 0x131426386829913 0x1a0e1ad8cfc898b 0x18d41ca4cfd942a) (w 0x32e2779c1891cd3 0x18d43a084c519fa 0x1efc7798d7d069e 0xbb4370830d05f6)) (q (w 0x2baa262c7c90f2e 0x190434281070816 0x1a0c65c440b887e 0x28546be834f0c6a) (w 0x1d0430481890816 0xbec3df87db1de6 0x1e9c17686e1061a 0x13143e486071dc6)))) (q (q (q (w 0x1b8417d87bf098e 0x10fc27a87db05da 0x1e9c31a8c890fb6 0xbb437081891dc6) (w 0xbee6bf82fb0f7e 0x3bb2205c2eb064d 0x3b8c3d3818905f6 0xbb43708d7f01da)) (q (w 0x13160c3817885f7 0x23476d44c780fe 0xe1469e46838f0a 0x3b477187a702fa) (w 0xbec3c282ed0dc2 0x20fc3df4aeb9afe 0x1e9c57584fb0d06 0xbec17686e11dc6))) (q (q (w 0x4b40ba42ed9afe 0x1a0e03c817885f7 0x1d6a575ca530eb5 0x24421b4c898fe2) (w 0x11ec20883b699fb 0x4b407584b309a6 0x2c269ec17702f2 0x15345c24d7d837a)) (q (w 0x10aa5c2c61f0c3a 0x103c2364d7f811a 0x3bb65a185569dc7 0x124e24980c70cf9) (w 0x2fe24b80bf0cf9 0x14c00d82011265 0x5dc136826b0182 0x279a00dc2db02f2))))) (q (q (q (q (w 0x6c1c940c18912 0x16245df401b872a 0x19f62c48a2c892f 0x94652f825113b9) (w 0x13d2499c9530f69 0x18ec320863500be 0x28b6046801a80bf 0x1f6c779c5970c8d)) (q (w 0x1e9c2d186469deb 0x3be60c8871a9def 0xdcc0ac8965177d 0xbb4779496586ee) (w 0x371c1568bbe9df7 0x45408b80e10162 0x3bf618c8bbe822b 0xa9c77fc2ad0256))) (q (q (w 0x3bfa780c1150162 0x3bfe37e815500de 0xe9477ec31f1df9 0x2594780806f1dfe) (w 0x50434580270042 0x1afc3708785019e 0xfc09549658dfa 0xe941b9815d177e)) (q (w 0x2efa77fc06f1dfa 0x3bfc15680a91856 0x3bfe37e806f1dfa 0xdcc5df82ad1a69) (w 0x3bfc08a815f06ee 0xdec1d241158dfa 0x147a77fcefd1a6b 0x2941568bbf01c2)))) (q (q (q (w 0x3ab46e340a59dfe 0x454052806f06ee 0x1b8435f86fd12ca 0x1c6c0c5818f030a) (w 0x29677c878502fa 0x456037837702c9 0x3bf40708abb177d 0xfc6e4451f822a)) (q (w 0x3bf428f812102be 0x38bc5df451f822a 0x259677e80e102ba 0xfc0548e05177d) (w 0x3bf428f89650242 0x61435f86fd022a 0x1e140be871b031e 0x37c208ac0a51df2))) (q (q (w 0x14d425e87d11892 0x22f401580290f6a 0x2ec02e87050d16 0xc1408e80dd0162) (w 0x5ea28fc7df0fb6 0xbc405d470580f2 0x5a408e80e30a3e 0x371c19187df0c96)) (q (w 0x76c153806f06ee 0x55c6ac8bbe8a3f 0x2efa4b2cefd06e6 0x25941d282ad1aa2) (w 0x1afc37e851f1dfa 0x1e140be818f030a 0x1c6c08a80a51df2 0x1b840c5871a814b)))))) (q (q (q (q (q (w 0x2340bd40a5814a 0x147e0be84fa822b 0x191a052c0a50f7e 0x2aee3d389658b2a) (w 0x1e12624c6511de5 0x3abc3d34d518706 0x11ec4f683b69ab3 0x2346554dc9899a)) (q (w 0x37c652987da9957 0x18f414680a51459 0x1f243cb87410c66 0x38be41f871a9c0b) (w 0x1f7a756c09b0d15 0x109a306c64b0c1a 0x61c3674ef98876 0x11a42318b829dff))) (q (q (w 0x3c064f986ae88d3 0x117c5aa854514dd 0x2d8a5aac3b1076a 0x18cc2e04b638bb6) (w 0x231c38e4f038c6a 0x2d402d8c529e0b 0x194c64a4f07886a 0x32fc5038f09978a)) (q (w 0x225430f861d0a9e 0x3c2e4ba88a4912b 0x162430c8cbf1e11 0x3c22786cba10a9a) (w 0x3c341db8587065e 0x3c2c44a8975041e 0x161c2d8861716b2 0x25d41078f0d076e)))) (q (q (q (w 0x2256785889509de 0x16dc2da854d1889 0x225678584ef112a 0x39f43de86510ef5) (w 0x2254622c4f316b3 0x4641d1862e912b 0x17b427d89530c3a 0xe8e44d8b5916fe)) (q (w 0xb9c78485890c55 0x17b430e89bb12ea 0x18bc44a83a31e16 0x22541d18f0b0bda) (w 0x2256785889a8747 0x39f63dc86530efd 0x3c2e192831d1851 0x3c3e3dd86530f01))) (q (q (w 0x235250dc54f1435 0x19445e24f11858a 0xb143b74f139ade 0x3c5e1738f129e2b) (w 0xb9c78489751e25 0x18bc4dd861d1392 0x286c30f4f198bda 0xfdc1db854d1e1a)) (q (w 0x25d4277884f1646 0x311678c8c451e32 0x3c363df86530f09 0xe8e1d18c451129) (w 0x1c2244ac5051e05 0x1eca622c7190ca2 0x1e72781c7790ca2 0x3c661d187770ca6))))) (q (q (q (q (w 0x1e9278dc0790851 0x3c761d187770ca2 0x10a278fc1af09f5 0x18dc23086af00fe) (w 0x2d6427b83f50876 0x18744dd8f169e43 0x3c842f68b8d1392 0x5d278bc4d31136)) (q (w 0x4b45ac84fb02fa 0x3c0e78180f91e2e 0x11ec23089df0d5d 0x13ec0be84f7099a) (w 0x3c0c78b812d16b2 0x132c4d084b29e43 0x3c5c7818f2100ca 0xdbc78949a1988a))) (q (q (w 0x3c0e44d8b610c5e 0x3b52431c86309a5 0x18dc622886300fe 0x1af427d817d0876) (w 0x19445ac84f708c2 0x3c0c73248639342 0x18bc4e4861d1376 0xe8c43189d30bda)) (q (w 0x1862431cb591136 0x2686511889b96d6 0x272a5acc97d1925 0x2252622c5870afa) (w 0x2bfc30c8e7d0bb2 0x3c3478783b3091e 0x2c45288990a26 0xe8c2be85870812)))) (q (q (q (w 0x22564f88f0e8813 0x1aba4f8c99514bd 0x3a92781c6c10c9a 0x229427d889302fa) (w 0x3c5e76a84d29e27 0x13dc21d86371e26 0x11ac27b4f13914a 0x224c789807f1e06)) (q (w 0x28a2449c863114a 0x194c35748a58a82 0x17b45054f038d6e 0x12645ff8b849e27) (w 0x162462283b71e12 0x16dc2da854d0a9e 0x3c0c152875d0746 0x215c046834f00fe))) (q (q (w 0x2e1643188931026 0x2e142348f1305e1 0x204c42b807f1e06 0x215c54e88631126) (w 0xcc62be8330970b 0x2ffe4e489bb1e11 0x39f4282884b1e1d 0xb1442e838714ee)) (q (w 0x18cc2e085c50a06 0x3c0e44988630c6a 0x18bc30e82e717fd 0x28442828f0e97ff) (w 0xdbc53b8f091cfa 0x140c4498863070e 0xbfc57085c49e1f 0x11d44ac8be08b8b))))))))) (q (q (q (q (q (q (q (q (w 0x3c3c78485c1064a 0x1714162885d06de 0x176431a8633060a 0x2ffc2f08f0d0bde) (w 0x17164498b851a22 0x144419884751129 0x331c2a68b6b1cfa 0xe8c31a86330c3e)) (q (w 0x178478685d910c6 0x224c5c28d1117fe 0x11d42048f0290bb 0x18c42c38c45076e) (w 0x3c3442e86170b8a 0x2ffc2ec85ed0bc2 0x102644988630746 0x1dea2e2c58913d5))) (q (q (w 0x216430bcdb10312 0x32fc49b485790ae 0x171442b855f1e12 0x224c4318409199a) (w 0x102644988631026 0x22645138a110a25 0x2b7459b48138a9e 0x216677489f090af)) (q (w 0xe8c6ed88571e31 0x17b450584091e3a 0xe8c6ed84f7166e 0xe8e2048f1d1e32) (w 0x69414d87f10e9d 0x97442c8bfb0d66 0xe8c3bb8c730b12 0x288c2f788131dd2)))) (q (q (q (w 0x2bda0d2ccc7060a 0x94452f8c570b0e 0x204c2f781a509de 0x191a0d2ca231dd2) (w 0x188c2ff825d8746 0x2efc64f8e510813 0x3c006800918da 0x18642c48a1b0bde)) (q (w 0x226442185b10c3e 0x188c2ff86468b63 0x327c728888f177e 0x340048a5b18da) (w 0x16242be8c57001e 0x204e2d8854f0746 0x296c4478409177d 0x24bc728869d18ae))) (q (q (w 0x340048c29193e 0x16c42a78c57001e 0x16c603e81768813 0x191a42bc97b115d) (w 0x281c2da48599b0a 0x102660088130812 0x1342409cba11705 0x694204485d85f6)) (q (w 0x113c50588128813 0x1882204c4091a72 0x1eea409c54f17da 0x2f9c3a748638b32) (w 0x191a449ce1d15a2 0xcc465648958c4a 0x2dd41b782d0915f 0x174463c8cd101b2))))) (q (q (q (q (w 0x22142f086430b9e 0x317432346438812 0x25ee1d181a50812 0x15f44f5ca310a21) (w 0x10240d2897b1c3a 0xcbc2a6862093e3 0x15f44098c730662 0x153c1508bd8865f)) (q (w 0x224c19785ef18e6 0x3874568874f13e2 0xcbe0d2840912f6 0x8c43a78c7504d1) (w 0x2894312827f0ec6 0x24bc45787a7043a 0x15f44f5863d1746 0x153619781a50812))) (q (q (w 0x153428786431959 0x6960d28409065e 0x288410b89c918e5 0x363c44288990bc2) (w 0x1d3a197c50f195a 0x18f410e8231106e 0x1e9c2ba86250ec6 0x2e8c0d287a50eee)) (q (w 0x6245314231865e 0x334447f8c728c43 0xa3431086d318f2 0xe1c5bf874f076e) (w 0x1d8c4f687a50e1a 0x16145d187a70c4a 0x8c43bb81a50746 0xb9c4a84231865e)))) (q (q (q (w 0x85c288858518ae 0x144444288991462 0x1d8a118c32f0462 0x30343d38625070e) (w 0xcbc1c38d8e865f 0x27245b08c72865f 0x363c44c85e10a92 0x2d743b14643995a)) (q (w 0x190c60687a70c4a 0x15ac59148138462 0xa341d18ce70c62 0xeda41bc7770f4a) (w 0x14d441b83cb1592 0x187c2f683050412 0x31cc2a48a271376 0x18943b18b611026))) (q (q (w 0x1d3c3218c0d0f4e 0x8c60d28231065e 0xcbe51483e70a5d 0x2d02321cd650eed) (w 0xa5c694474f8312 0x20de0c186f09027 0x224e0e281c90ad1 0x5da457c45d0b69)) (q (w 0x1c3a47fc70f19b2 0xe0c00a497b9a1a 0x25ee4bd877913d7 0x39dc4bd89c30241) (w 0xe8c3bc87310076 0xd941b6836902ae 0x4b4387897b06b2 0x25ec73b436599ca)))))) (q (q (q (q (q (w 0x3bc24f8c12d0e1e 0x48a47fc97b11fe 0x1e447f80b102aa 0x4b4387897b02ee) (w 0x83c00a8ce50076 0x1e40bb48ff93e2 0x27c447f81289417 0x23fe00a8ce50076)) (q (w 0x3840aa8d710e61 0x5d403c80eb0246 0x27c6096897b02ee 0x2e40aa80270245) (w 0x1eca508c0350176 0x27c43874a1b99c2 0x54672803511fe 0x2dc4556812893e3))) (q (q (w 0x339401a812d12f6 0x36643d580150e1e 0x286a531c7790746 0x1cc405d822905e2) (w 0xd407180e102aa 0x48a0aac27f19ca 0x27c4531815516e2 0x4b4387897b0ef2)) (q (w 0x339401a88ff06ca 0xe0c6cc87ab002a 0x32843d94155802a 0xd961b68d608453) (w 0x48a47fc1a702a9 0x1e4387897b1da2 0x8a6178822893e3 0x83c05d87510f6e)))) (q (q (q (w 0x4a4034808f064a 0x1de44bd810903aa 0x37407180150706 0x286e0d3803f13e2) (w 0x8a405d83f3180d 0xc9410782170f6e 0x9c01587510252 0x27c40718a1b0126)) (q (w 0x1de401f81a712f6 0x2ea114c0150706 0x21d2231c07108c6 0x1de44bd8a530c3e) (w 0x58a4f8c2130ea2 0x4ac182839106b2 0xe8c01f81a712f6 0x23fc00a83830ef2))) (q (q (w 0xedc1f3803291ff 0x2c4034807103aa 0x69c08b820f0412 0x286e06e80e3007e) (w 0x2c410d80711349 0x269414f89f0934b 0x286c0948109005a 0xe0c0d382f10f66)) (q (w 0x38c114803f002a 0xfca4d2c8ff01ba 0x4a40ea83b7005e 0x83c109806900e2) (w 0x3744d280b90166 0x69c11488ff01c6 0xe1c00a40b3807e 0x2cc1b28d328453))))) (q (q (q (q (w 0x23fe0d38155002a 0x23fc39880e102c5 0x55400a80b306ca 0x18243d840b3834e) (w 0xd96293861882ab 0x162e13f828b0b15 0x162c2f0897b1509 0x332430388290c6a)) (q (w 0xe1c1a783830ef2 0x2a24178458b802a 0x9fc14589dd0d6a 0x23fc17a8e6891ff) (w 0x162c3cd8ee70f66 0xe1c3878779069e 0x35a44bd80150706 0x186a17accc91052))) (q (q (w 0x102c30f458b8636 0xbd4323440b8c32 0x23fe2ec8dec8c37 0x18824d2c97b1589) (w 0x25ec52949f1851a 0x74c1b187529437 0x5d2531c64f0a3a 0xc1c531812f01e6)) (q (w 0x2cc3798a1b0616 0x1eb43bc89f10daa 0x193c4bd878b0e5e 0xe0c3a8870f19b2) (w 0x116c2a540b3802a 0x27c43cd86d50a97 0x1de466c870f011a 0x2cc3d583830746)))) (q (q (q (w 0x24a2059c751002a 0xe0c3a88779051a 0x1eda059c0b3002a 0xfdc51c46d59942) (w 0x1eae4088435086e 0x1e6c3d58b9f0da9 0x1d444bd8079011a 0x1de438780b30f5e)) (q (w 0x25ec76540b393d6 0x2cc00d46d58e1e 0x25ec3c5872f0f5a 0xa341d1870f0b2e) (w 0x2ce3a889eb0ef2 0x6a51cc0d905a9 0x1de414680b319b2 0x1eb438789eb0746))) (q (q (w 0x165c4bd878b0e5e 0x286c3a840b38ea2 0x1de2059c0b3060a 0x2ce00a80b30706) (w 0x219a397c5910c8d 0x1eb627b862f0bda 0x2ce00a83870165 0x49a50dc1b909f5)) (q (w 0x1b5424e83d9005e 0x103c66c83b7085e 0x210c18489c50a6a 0x347c1038211041e) (w 0x1ecc49e81dd0a8a 0x2d7428942078166 0xf661b586308613 0x144c2be83090e62))))))) (q (q (q (q (q (q (w 0x8a43a88577040e 0x144c2be80150a22 0x1eca103c0b30f66 0xd24184c0b30bbe) (w 0x177c289442f802a 0x1cc41b583088dab 0x10bc1034309802a 0xc4c6f642078a26)) (q (w 0x298e18789ce885f 0x1872542c6a10d69 0x2a262f6862f1a2a 0x8a43a882f503cd) (w 0x186c2ce87b10802 0x1ec442582290ea2 0x2cc3d9861b0b3a 0x79e10382290ea2))) (q (q (w 0x266c35a84691a01 0x3154318877906b2 0x15f43a8897b002a 0x1e6c10e80b30f66) (w 0x24bc2be85730802 0x2cc3d981e71b0e 0xc220f3c2070452 0xa0c421822f0426)) (q (w 0x81c05987b3125e 0x16b44704309802a 0x188c30d45ad8bde 0x9dc21b461b8f6a) (w 0xc243d842778a66 0x1de230dc1e70c36 0x1ebc4f58a77134a 0x16dc13f861b0b42)))) (q (q (q (w 0x8a43a880b30f66 0x2442103c1e7040e 0x1674323461b92f6 0x15f43d88d870f37) (w 0x1de443a861b0ea2 0x15040f3822905ea 0x27ac05987b3040e 0x1ed459587b08c37)) (q (w 0x186c3d783090b42 0xbd40f382070a72 0xe8a0f3c2290ea2 0x540f382078706) (w 0x24441788a8483cf 0xbc42db422992f6 0x1a841ca86b504fe 0xbd61db855112f6))) (q (q (w 0xc1443a854f1915 0x27ac0f380b30f66 0x1edc43a82288613 0x16245ba8bdf0bce) (w 0x79c05987b306de 0x1d444f587790746 0x13422a8c015070e 0x134a30dc5cd06a2)) (q (w 0xbd2350c3571636 0x1edc43a82290b0e 0x17a42f085e70e62 0xe8c0f380b30f66) (w 0xe1c3a889eb0ef2 0x2ce3178551002a 0xdac39883090721 0x1de42a880b306b2))))) (q (q (q (q (w 0x544bd89eb0746 0x79e2d088148167 0x121c16a4229843a 0xe2c12e42f58912) (w 0x154605481688613 0x35ba35ac1831271 0x1d7a398c36b06de 0x191a3a8c773061e)) (q (w 0x9723d7c3a31166 0x32843ef47b78b3a 0x162446948158f0a 0x180c323487583b6) (w 0x3c626080f091c3 0xea41d685630f25 0xedc2088ae48ac7 0x2e5c1e2868b119e))) (q (q (w 0x2162488c435086e 0x2044467868b0466 0x9fc370827d1222 0x29417683950e86) (w 0x1e141878387012e 0xe141d181e30fbe 0x24463a186e090b3 0x19aa4cdc6ab0202)) (q (w 0x30e24d2c175025a 0x269468b865b06b6 0x2044467868b0096 0x2943a087c90f2e) (w 0xe1c3b883850f0a 0x38f421b49a58e36 0x21643a186e1134a 0xa54148809705da)))) (q (q (q (w 0x164c052830f072a 0xe143c287df0746 0x21661248d848e87 0x25c176845b0c8e) (w 0x26961c283a3070e 0x164c4d287430f7d 0x164c4d287bf1336 0xe143c287df061e)) (q (w 0x15c40758ebe8e87 0x8344c189530a26 0x1f7c18787430fa2 0xe8c04b80a505da) (w 0x169438d83850f0a 0x25c77089828e87 0x26965bf88109337 0x10d42d283f71701))) (q (q (w 0x266c4d28437078a 0x169604b85a50e86 0x2e5c125856f0475 0xf44506824b84fa) (w 0x10d421b85b70b6a 0x1f6c22e82a5151a 0x169604b83870b4a 0x2dc02481b30711)) (q (w 0x2bec3a1cca5016a 0x16c1a785a103d6 0x1f442d283d3086a 0x9724cdc43707a2) (w 0x12405c49a585da 0x1dc1db81ad119e 0x22bc3a1841104ae 0x1a2c4d282b30b6e)))))) (q (q (q (q (q (w 0x21641e283d3086a 0x1f442d2834f0b42 0x266a024c43707a2 0x14440248b991cf2) (w 0xd3c3b8843707a2 0x16844d240498b4a 0x8541ce80b88e87 0xedc467861f0e3e)) (q (w 0x148c3ef853907ee 0x16841dc82ed1076 0x7ac1e98cf90d16 0x216402487db0e86) (w 0x16941a78435078a 0x12621b83d10fa2 0x12a4255849108f1 0x1b8450487be842b))) (q (q (w 0x2a543ef84c1097a 0x169625e84f0873b 0x15d217bc2f70c61 0x134a3a1c631048e) (w 0x1cbc3eb42fb85f6 0xbb407c82fb0802 0xe2c1d1871b014a 0xe8c1768aba8e5f)) (q (w 0x1cbe397883b8716 0x3ab24cdc38b1349 0xf4446d89831146 0x1d6c3eb87d10802) (w 0x266c2cb85910b26 0x1cbe41d872f0f6a 0x1aa441dc12d186d 0x10dc018824a93d7)))) (q (q (q (w 0x25c65288af086a 0x1eda018c45d054a 0x149c421424b8716 0x11746e589b70a22) (w 0x1f5a3dbccfb0062 0xc41a787b70496 0x92e39787db05da 0xc141878cc70fbd)) (q (w 0x3ac07c8932941b 0xc2470681791267 0x2a1638d80a505da 0x2b0c1dc82150f69) (w 0x283418081e30a6e 0x5d409a87550d12 0x29417687410f2e 0xc24706871b1266))) (q (q (w 0x1c6c1768a8500f6 0x1cbc3b885130fb6 0x15e203dc24b0d7e 0x233c34584050466) (w 0x2cfc25a83c5076e 0x1ed437085110d56 0x1aa407580ed1266 0x1d6c38d80a502ea)) (q (w 0x5dc41d871b00fa 0x1ec38d80a51076 0x1cbc3ed824b0d7e 0x92e2888e5280f7) (w 0xe42355c3590bbd 0x177c2888359141a 0xe8c052827b125e 0x28341ca4a858716))))) (q (q (q (q (w 0xe8c0528bd904fe 0x33fc3ef4a0d8716 0x2834294854104fa 0xe8c052892f0a22) (w 0x14441984a0d8716 0xcc6512857d17f6 0xd6419886910fbd 0x29450682710bbe)) (q (w 0x1f6c542838b0746 0xd3c2d1899a941b 0x191a4cdc7a7141a 0x1cbc03d899b0d32) (w 0x1ee176838b0746 0x2d441ac8d3d0c61 0x9bc0f182f9165a 0x247c07c87d10f6a))) (q (q (w 0x2342d180a5175a 0x157428982230e36 0x177217cc385069e 0xfaa2eec4fb073e) (w 0x6a425a83b71dfa 0x12cc37e847b13f2 0x5dc0968133135e 0x3b407c86e10f6a)) (q (w 0x2340528bad01d6 0x1f5c1c2834f0e36 0x28d437042f985f2 0x343c37e871b1412) (w 0xfae3b8807b0f0a 0x18341c28ef5069d 0x1ec3c283eb0f7e 0xe7439f43eb85da)))) (q (q (q (w 0x12421b87b50772 0x1e403e86bf08ba 0x1e9c1c2834f0e36 0x1ec3c2877105f2) (w 0x203c345404987d6 0x122427784d30806 0x3e43da84b308f6 0x294096817901d6)) (q (w 0xfac02481770e36 0x1ec3c282f90f4e 0x1263b8871b014a 0x1ee2778b8f1279) (w 0x2164509827b0fed 0x10042bb87b700f6 0xbe60248d850afa 0xe4a1cec63d04d5))) (q (q (w 0x18cc046839d0666 0xa6c4ae8bbe8667 0x1c6c05283330eb6 0xbe43d3857d0ee2) (w 0x210c141821304fe 0x30ba1cec0491b0a 0xe647298bbf1692 0x1e141c28a951b16)) (q (w 0xa0c4218213073a 0x3aba1cec0491b0a 0x18f421443eb814a 0xe143ad8da9011a) (w 0x18363ed843f0092 0xfd4269812d07d5 0xe143ad8da90c1a 0xac708460d8092)))))))) (q (q (q (q (q (q (q (w 0x26dc1248401130a 0x1246c2860d0f4e 0x11cc01489c48c1b 0x32342888e6b012a) (w 0x361411b8a970d16 0x24cc53546998092 0x29434c89210a22 0x236c30684e91b52)) (q (w 0xe14269812d16b6 0x4b46ac80491b0a 0x1d6c6d480a509a6 0x10a234cc049070a) (w 0xfd420087a7011a 0x18f4306843b0d32 0x36141c2875b1b52 0x10046ac460d8092))) (q (q (w 0xfac3ad4699814a 0x1f40bd472f870a 0x116c49986bf0f6f 0x144439787a70492) (w 0x236c0a4892100ba 0x1bf4099869909a6 0x36a430687bf1a1e 0x36143b883850eb6)) (q (w 0x28dc6ca460d8092 0x15f472986310a22 0x1246c283850c1a 0x23413e875a8c1b) (w 0x12641238ed700f2 0x24f45718ae5177e 0x16cc68f85290c62 0x10ec3d3857d0662)))) (q (q (q (w 0xa6c5718e1e8a53 0x9fc199875b0542 0x36146d48771014a 0x1e9c30687850092) (w 0x2b8c614469985f2 0x14a44978e5317ce 0x36a431e86991a3e 0xe7417c80491b0a)) (q (w 0x18c41ac869085f3 0x18cc05283310fbe 0x36142be860d0f0a 0x9c46e943318092) (w 0x14444978331048a 0x9160248d8505f2 0x1d6c19980c30f4d 0x36146d480a50ee2))) (q (q (w 0x9fc30687850092 0x21402a817485f3 0xd741ad830b00ab 0xe4c1ca8429066a) (w 0x1bf2198c63d0c66 0x1b840d780ed13c2 0x316c3df866309fa 0xcc421d839d887e)) (q (w 0x15e41fa84010f4e 0x1d0413f82f904e2 0x36a405287c90f2e 0x9143ed860d0f0a) (w 0x9c63b880491b0a 0xbe63d380a50739 0x1f243cb87410661 0x1246d4860d0f0a))))) (q (q (q (q (w 0x5da198c771014a 0xd741ad830b00aa 0x1d041c98395066a 0x18cc05287c90f2e) (w 0x12430687851b52 0x28ba02ac7a70ee2 0xdc02181d50932 0x18ac1c08e1f02b6)) (q (w 0x15d413d863112ba 0x337413889ed0c1a 0x10e0248d8517a6 0xdc05a81510171) (w 0x134c46d81490d16 0x24443e8415184e2 0x30fc1db8821061e 0x17bc2f989630fbe))) (q (q (w 0x1a2c78f89370f7e 0x134c26688db0292 0x9e413d8151177e 0x1f6c30687850ade) (w 0x2f4c66e89ed048a 0x10e02180491b0a 0xc340ba83351369 0x30b41db415181da)) (q (w 0x2e41058041177e 0x9f40a886e1034e 0x54631e8f1b014a 0xedc2ad88cf1451) (w 0x2efc29e81cb03f6 0x393c08f80230082 0x1e413e80b7016a 0x308c65c86e10852)))) (q (q (q (w 0x9c431e86331172 0xfd45e98cdd0f4e 0x27b417c80430af2 0xa5c35f87711b52) (w 0xa343ad80491b0a 0x1e1412287db00aa 0x15e41fa81510c1a 0x1d6c17c8bd30086)) (q (w 0x15414b828d0d7e 0x1f6c30687851b52 0x1246c289ed048a 0x10e3d382710ee2) (w 0x1ed202ac43b1e35 0x15413e843314a2 0x2f8c1f3852f0fa2 0x18f478f87bf08da))) (q (q (w 0x1561fa87a70fb6 0xf9c2198d890f69 0x9f4436846d03c6 0x1e4042808b0cc6) (w 0x22e465c84290dc2 0xbb43e4879700aa 0x27b46d4863d0c66 0xa4466e82710ee2)) (q (w 0xcc414b86bf052a 0x1e9c021843b07ea 0x15d43c282450fb6 0x12430683891b0a) (w 0xfbc4e1821a80ab 0xe0478f846d07da 0x18c44ae83591c3e 0x1afc02a856f04f2)))))) (q (q (q (q (q (w 0x2941fa8331052e 0x9143ed87850c66 0x10ec3d3827113da 0x18341c48bd30086) (w 0xca02ac0491b0a 0x2941f383ef1cee 0x11b208fc4d3025a 0x524345811f13a2)) (q (w 0x1246d484d311b6 0x15e413c827b048a 0x18341c48cdd00aa 0x10c0248d8513da) (w 0x15614683328087 0xbea027c401009d 0x37243da811f81f2 0x13c54b827b0fd2))) (q (q (w 0x29402184010af2 0x10e0248d851b52 0x36a4052893305f5 0x361420080430a22) (w 0x19d411241518092 0x3cc436865d067a 0x5dc0ba80850116 0x2943e487970e82)) (q (w 0x1a2a0adc2950522 0x2fac09e856d1556 0x56c1ac88b90c62 0x14446c28627025a) (w 0x1e9c02a875b0086 0x1e1412287db02a2 0x1240528da90c1a 0x134a0fdc27f0ee2)))) (q (q (q (w 0x36141ac86310ad6 0x387a10dc0430092 0x15ac13e895d03e2 0x1bf44fc84d30ae2) (w 0x7ec10d815b0266 0x10c2888d850c4e 0x5443d380550eb6 0x18343c282450fb6)) (q (w 0x1dc402480a51b52 0x2a743da415b84fe 0x29426881f18912 0x23c04981d100f2) (w 0x1d6c14b86bf02b6 0x1f6c0a887a700aa 0x36a43068785048a 0x10c3b88049014a))) (q (q (w 0x36a40ad80791d4a 0xe4a02ac049014a 0x1e14319813d1172 0x15402480a50c1a) (w 0x5460528392811f 0x13344b18e7714f5 0x18c40a0856b0d16 0x5441ac88b90c5e)) (q (w 0x3614319812d011e 0x18343c280430a22 0x15402480a51b52 0x10c10d83928087) (w 0x18cc306878500aa 0x220a021c049014a 0xe0c3064049819e 0x23e04686e680ab))))) (q (q (q (q (w 0x134c49e840113a5 0x126431783711b0a 0x56e01e812682a3 0x11b20fdc1a717e9) (w 0x84c421421b93a6 0x370471a42258506 0x39424f42459bf6 0xd3c14f8e1f0be6)) (q (w 0x10a403f808d1bee 0x202c1fa8763087e 0x1dbc2c2863d099a 0x36a45508d850afa) (w 0x39631880430c4a 0x2e3c2be821b09ed 0x394710862f0c62 0x9f2072cd85076a))) (q (q (w 0x37ea049c09303de 0x2cc40be818b1422 0x36a456d873b1bee 0x4b442d8e21141e) (w 0x13443b1821b13a6 0xed424c8b8f0bda 0x18bc6c2857d0ede 0x361456380e50c62)) (q (w 0x1daa072c0430c4a 0x2b541dc83bd101a 0x26ec6f28adb0ec6 0x11ec0a884010ad6) (w 0x18ec26884d308ea 0x127a0a8cd850afa 0x48a10dc1510996 0x26f46fd80eb0076)))) (q (q (q (w 0x379471081911382 0x86c266847b09f6 0x216c0ab81531b52 0x21343148151025a) (w 0x4ac6fd41519ada 0xdc4e78305062a 0x202c3b1873b1bee 0xde71581911b0a)) (q (w 0x202401b84fb1c41 0x216c0ab81531b52 0x35b44268359025a 0xde1da81511706) (w 0x54401b880909a1 0xde021862501ca 0x86410b81010241 0x32e41eb85351bf6))) (q (q (w 0x8dc0f789ed0a22 0x54c59185771b52 0x26bc1fe885b02ae 0x35b401b83b70b06) (w 0x3941ac837f109a 0x10c3128d850c66 0x3962a98abe806f 0x2b94072874f1bf5)) (q (w 0x208424741518766 0xda0f7c3b30e46 0x35b4426835902a2 0x5466d480430c4a) (w 0x58c03a81a70489 0x1d6715863b02ce 0x56a0a8c1510c61 0x4b442d8a6b01d6))))))) (q (q (q (q (w 0xec46d4819100ea 0x304c2a88c2a80eb 0x1d43af81a9074a 0x36144fc8d311c42) (w 0x18a42ec80430c4a 0x17d417782eb02a2 0x1fa203ac0370766 0x3704217415b8802)) (q (w 0x176402186250c76 0x59e03a8dfb1c56 0x37dc3af82971001 0x13ec0d7817d0362) (w 0x1d46fd81671c42 0x15f43b786331c56 0x54402186251b0a 0x1d8c4898da880eb))) (q (q (w 0x1c8a0b3c4fb0f5a 0x134c244856f0126 0xd3c74a812d09a2 0x1d7c0e08395051a) (w 0x187c1828321041e 0x62c2be876f0c66 0x289c3b540938c4a 0x2c8c3a3856b077a)) (q (w 0x18ec04981c19bca 0x59c7108dfb0aa6 0xecc4fc85ef1c3e 0x54401b862900ea) (w 0x24e02186251b0a 0x2c8c3f488bd10b5 0x86e1d9840109a6 0x13440b1848901cd)))) (q (q (q (w 0x7040c58e95025a 0x36144fc8e1f0c76 0x1d8c0498dfb0c4a 0x17bc0b38e210436) (w 0xdc31480750766 0x10c3128d8502a2 0x17bc70f80e51b52 0x361401b89f900ea)) (q (w 0x3792049c62f00eb 0x4b442d88210d52 0x21346988e210322 0x2b6c24481ee81cf) (w 0x39420087631662 0x64407384d109a6 0x21346b68d311c42 0x15f43b780370126))) (w 0x10c3128d8502a2 0x6f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820694),(13,174242850776866923983668606799832529756174),(15,515043509127709532471063355532),(24,1085481322133446801),(27,73146874982629748421648415),(33,16241868914),(36,1237139),(39,129207784562827),(40,14362542103),(42,16241926258),(43,61662153550824910076674192),(44,133604488110110),(47,299617459219596615550576746528),(58,9039994569492622557307),(61,132506923442383),(71,4169401053257889341471),(79,132502963724318),(81,198088844175441529287697637390),(82,16241279009),(89,1753174),(95,16617236399593237087901235419493253126),(96,1040449725315334291),(97,1058470171139063982),(98,282270278373146871828672757766),(101,1040449725517127703),(107,133605830647955),(109,64383048328715367900954771),(114,136902687924377),(120,545000431936913433),(126,9039926980311222476850),(130,14362542231),(131,508960090381475872),(138,355810211166109718),(143,111056513138719),(152,123615100178952994481725446),(166,1035907082286850064),(170,128657222721642),(173,129206509445262),(185,1085496716772851885),(186,17594266632214),(187,17594266632206),(188,17594266599438),(189,17044175241230),(203,85772108308513),(205,864776900026572833),(208,123155504037921),(210,136905372467278),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,194621209362531),(243,56628070441002),(246,10847144907794660253702),(248,73147797274775990034489358),(251,95668787273862),(252,126455515512999),(253,7416298266895443984529),(255,224307486441571),(259,1532033),(262,9150666051479267893455),(266,102158585702495751690698770),(274,132506923434153),(275,10994736881380184383498),(276,94015156781103),(280,1121509569798824014),(283,837765199746654346),(284,1053937981860438154),(285,1053944578930204810),(292,129206576603278),(293,8929309628393672097966),(295,515044717463179285298995609736),(296,1121528813870252205),(302,105561304514670),(313,71335294263840300300902575),(315,70126220951338424833982641),(321,132506923434160),(329,576496489183051793),(347,8855301948225745174700),(349,8855301946026721869968),(353,549916578125628597215060713394414268252194),(355,463924643528040495),(360,102266662445202),(361,133053390684339),(362,133052988022930),(368,1482931),(369,1013423729169260689),(374,16241320050),(376,132505379938449),(378,118211661430963),(379,8707439725669981216800),(388,67078129041473),(404,136352328261805),(405,136351858401432),(407,8560329705974331482318),(412,136355683942519),(422,1085497268072161425),(423,1425454),(426,116010960453811),(434,1121530463137849543),(454,1085494517279621265),(465,1572993),(471,14499591248083033849922),(477,16617114724944771795730637837180223498),(480,12027736546106405347334),(481,12027736550504451858438),(492,15839223989),(493,1035946125889749192),(501,8928737585466806886426),(509,1085494517749588166),(516,1121528812259508302),(517,1121523863450353816),(521,111611974123661),(525,8265082710607321956496),(531,495439944778072134),(532,495439944778072078),(533,495439944778039310),(534,495439394686681102),(536,8744815161659289624774),(537,118210788909194),(548,8375353294700285845542),(550,8966198612391372660943),(553,9187577560621528006842),(560,123709286916241),(561,72845344589573134576918664),(562,74962367014719950362837190),(564,1121528814205804689),(567,914332989407846546),(568,1080981022584717456),(572,1522279351851835410),(578,133605831123131),(585,16617236416925606785221221818539524102),(587,8929309629489828135026),(593,1094503367412687055),(594,531473140380483654),(595,531473140380483606),(596,531473140380385302),(597,531472590289027094),(603,118211594018951),(609,75264635322574957832405161),(610,139625333820366862),(611,355801414670401553),(618,133606367994062),(622,53332152991769),(623,549504033309335631),(624,436881601528569878),(625,18943730260033700543557558457627852834),(626,74962256293718157952106630),(627,9150269678076404564000),(629,1094492920844198035),(631,132505379938511),(632,576514084792107040),(633,15101231311),(634,576514084523606048),(643,16711647413),(644,194621209395299),(645,136355885244595),(647,15705358563),(648,16242229475),(649,16242262243),(654,122406174417886809864421391),(655,1843233),(661,130305752514731),(662,124807925784691),(670,16711614645),(671,13282155690358707970088),(677,123708950913169),(678,1121528814138556494),(684,9150670557827942711496),(687,136905372278937),(689,1053909390396850243),(690,8375371309099063795754),(709,1121529913448865973),(722,4722911471757045719072),(723,132506251952273),(724,2596450522304480526742089292513312),(726,9187564019034239705265),(728,211686776753045521),(738,16174653597),(746,116009685147786),(749,1085495617529675945),(750,136904298799297),(751,16175161532),(757,74962034856206089942163545),(760,136903493427381),(775,130306356682952),(779,8265006119715432816665),(781,134706483388595),(784,576496489652805657),(796,1094501717474181324),(799,517946396498976793),(801,1117005970171084857),(802,118211594559689),(803,70376932425838),(810,14351864145614343323654),(811,8486466158039661658246),(812,14499438098204019736582),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,15100747921),(819,131957100691567),(820,4501298320399858393117),(821,13892796555),(822,3186987),(825,16309199036),(827,391856600438267921),(829,80273610948638),(830,132505111339181),(831,14942313105852063088706),(832,1035908187906162790),(833,78617229123606),(837,1089951383434608754),(838,1080944184179867760),(839,702641815480746012),(840,576527277119471648),(843,1116972981198831736),(845,15771557918),(846,1053922586415644778),(847,130307833077937),(848,70729097265498520043225242),(852,47830903545882),(853,16175161405),(858,4722659249284775665693),(868,684627416971264024),(874,133057082056892),(884,770176012641493006),(897,508942495175229478),(898,78617161973782),(911,136904768495777),(913,837749804301860922),(915,954879131560116373),(918,927821796849270862),(920,1080967826968477808),(922,1058472919917772935),(923,66523809177625),(927,48384350666783),(929,129758144512173),(932,1094503917571096746),(933,950373334117474446),(935,553978492321259545),(936,1116998273186873401),(937,4722875425365692899360),(938,123615100291544634567647238),(939,16308994229),(940,117269494144196338226946082),(942,132504909906065),(946,64078972100324597892792456),(973,576527830432440367),(981,1040448076047851662),(983,8855491103254693986334),(987,211686226661654545),(1008,16309215430),(1009,1080969473349263407),(1010,508960089509019718),(1011,131956832059503),(1012,113813011112078),(1013,544997684231815238),(1014,131956831797359),(1015,4058499894839557218321),(1016,4722659247634904252433),(1017,4353927053985891008559),(1018,9150621011627119288416),(1020,1058459725644046478),(1021,4722875425365424341009),(1022,1094503917638443206),(1023,1121529913046376658),(1025,4722911483303528431681),(1026,133606502006965),(1027,576527830432489575),(1029,15772303567),(1030,9150666051479267770566),(1032,116562259992721),(1033,544997681681137681),(1034,74962329904992492456370208),(1035,576523981604839483),(1036,4169401045560099987488),(1037,8855301932278463569979),(1038,114363101405199),(1039,6825871834553210798168),(1040,118210990121095),(1041,136354878636151),(1042,1085494517682217105),(1043,1085496717242679497),(1044,16644751479),(1045,16644882551),(1046,481917598943272974),(1047,123158188392481),(1048,115461204443282),(1049,1094477525801844870),(1050,1013423728900579470),(1051,7600761162795520892959),(1052,118211527385238),(1053,15772278811),(1054,17594266624014),(1055,53328394526734),(1056,102266997989522),(1057,132506923630800),(1058,914316493377355804),(1059,869282699550081164),(1060,136905506832562),(1061,132506923581642),(1062,103914385440826),(1063,136905507086548),(1064,12952387614),(1065,6862891440529069260833),(1066,103914385440798),(1067,8634112156668168364046),(1069,86322065752122),(1070,115450868654102),(1071,864771402066083904),(1072,1008886590141939808),(1073,1053965465556934752),(1074,13893214362),(1075,123709286916303),(1076,8301989711202151415872),(1077,131957100494959),(1078,247607957310045204831870730246),(1079,136353267245134),(1080,117660630048832),(1081,14362271774),(1082,1117025214175510701),(1083,508933149326360590),(1084,1117015865775882297),(1085,1117015867252465760),(1086,1117010367815278650),(1087,16643973150),(1088,131955220668446),(1089,10336002195),(1090,16712097976),(1091,98416425255046),(1092,1117025761380720704),(1093,136352327721024),(1094,136354475204704),(1095,136905506963634),(1096,576523981403381807),(1097,549499634859982883),(1098,576525631207882811),(1099,968388282987126926),(1100,16712098024),(1101,9187577553474702426318),(1102,116004383023135),(1103,136354475286558),(1104,136355549806721),(1105,932356186829086859),(1106,75264524642109967228846280),(1107,1085494517078286505),(1108,851247403742085146),(1109,83021047201842),(1110,7674777888649368436870),(1111,1085497266461343889),(1112,14094557323),(1113,131957099716638),(1114,126457662529566),(1115,128656685785118),(1117,927847083804196911),(1118,14429577351),(1119,85771571175457),(1120,64877025058838),(1121,1094498968359354514),(1122,1053905541636317214),(1123,136905372303390),(1124,8634085096041432768608),(1125,133605831139506),(1126,1117019166458519654),(1128,132505111175335),(1129,9150670557827942449320),(1130,47832514314271),(1131,1035930179346415643),(1132,131957100232815),(1133,1654931),(1134,1053965469784858720),(1135,8892371089404626256008),(1136,70376932401262),(1137,1040445877024571527),(1138,4501487472134567878682),(1139,1094498968694898834),(1140,63225945612314),(1141,6494024117452704669832),(1142,118211795796118),(1143,7084382987553988771984),(1144,16175161461),(1145,118211661627592),(1146,968387732895285383),(1147,7674750867052342616200),(1148,113812742193233),(1149,531487981908049942),(1150,58337054090517623562469515),(1151,9039449596550288441400),(1152,8486047245198789304350),(1153,1117021363334103097),(1154,936862532081139847),(1155,549502380484812842),(1156,66526292262937),(1157,531460492707962902),(1158,302093037177474018723880124459),(1159,98414209990678),(1161,68008940267284168001929247),(1162,9150639005139001606187),(1163,936862535436583047),(1164,531481384637030422),(1165,576527280542244889),(1166,1040445326933483655),(1167,495452587014045710),(1169,129206509420686),(1170,72846488503903778604712080),(1171,129207784038539),(1172,56628070440974),(1173,9150449822065325097024),(1174,576527277119373344),(1175,132506923581610),(1176,9187559539075454533801),(1177,8929264576996449706007),(1178,91817140174870),(1179,16376045725),(1180,4722659249284775673885),(1181,1121528813870096557),(1182,16376537323),(1183,1040455772025503878),(1184,1117015863091470423),(1185,105561236906014),(1186,4501537041969656250427),(1187,36876296263881447094837295),(1188,118211057508499),(1189,531455545710993433),(1190,545000429453565977),(1191,16308740243),(1192,16712097980),(1193,127008023109782),(1194,9150670557278186627245),(1195,8634085135073625366571),(1196,14094393491),(1197,549504033108009025),(1198,1933493),(1199,7785075503138874343474),(1200,16309199050),(1201,1103514963975757970),(1202,576527830432489551),(1203,1085481323139809415),(1204,1085485721589465289),(1205,1540205),(1206,1085497268072218825),(1207,1044962122311188519),(1208,851250702679670816),(1209,1044962122311000233),(1210,16175079631),(1211,129206710821018),(1212,9150593937253400952928),(1213,14362001441),(1214,136352327991353),(1215,968390482010407062),(1216,133605092835482),(1217,1040449725315760270),(1219,614090803521065507914061922360),(1220,132502963200081),(1221,133605092409491),(1222,118211594117267),(1223,9187573052624927908041),(1224,1008919579114192929),(1225,7084401006900703273116),(1226,132506252378321),(1227,968389382498336903),(1228,1013428127887089814),(1230,517972787999858735),(1231,936862535705477262),(1232,9187577559522016379086),(1233,8634085138372831223839),(1234,1089976671128141934),(1235,8265082711157211136016),(1236,531481384234377238),(1237,508960090112655377),(1238,16309215382),(1239,15772262554),(1240,16309199002),(1241,116012168577171),(1242,553978492321464352),(1243,129206576603334),(1244,136905573867689),(1245,16712106153),(1247,851278746333962378),(1250,127007620407462),(1251,1099011915513651410),(1252,1999021),(1253,128656954998988),(1254,391856601444909087),(1255,544971293066723360),(1258,2393609092689340831520927024373787),(1259,1085497268139204777),(1260,1053965470992777249),(1261,62871485144761566481203340),(1262,1121528813870252208),(1263,355801964828901393),(1264,265729972281516054),(1265,4722803380417313636369),(1266,85772108693537),(1267,1040449725517127830),(1268,7600923345158597246998),(1269,1058459717724274719),(1270,15772434637),(1271,129207784562893),(1272,4722875425364820353049),(1273,355801964828868625),(1274,1117015867252736089),(1275,1053948428361728123),(1276,15772000413),(1277,544988885588344857),(1278,55616491349509745386070151),(1279,1008919573678522415),(1280,5756032695184325312527),(1281,123708950970513),(1282,70427603630808318149271692),(1283,1450157),(1284,15101075609),(1285,78617229123610),(1287,14430126215),(1288,515036254982446491992696430727),(1289,114363102478471),(1290,123616834470152191827386402),(1291,136903225057464),(1292,8671005660219488985288),(1293,15101075601),(1294,15906644173),(1295,684613670324084766),(1296,1121529913046163637),(1297,136905574195431),(1298,132506923376816),(1299,136904701657257),(1301,1040455772629491847),(1302,174242850776899110727548675399889912594463),(1303,14094147731),(1304,16712098028),(1305,1040449725315235974),(1306,32437673631769),(1307,1085497268072095913),(1308,133055068405939),(1309,64987437370481044064665735),(1310,105563586494497),(1311,1121529913046393045),(1312,4722659249834531463193),(1313,4464634545523806445655),(1314,1040448076048294042),(1315,127008761233447),(1316,1044962120431968425),(1317,85771571437601),(1318,72544182802608279392100431),(1319,129206710657163),(1321,508942495779250208),(1322,16309387477),(1323,4353900032388126859334),(1324,133605830910133),(1325,98968060395688),(1326,127008023134415),(1327,1121528814205984976),(1328,8375371313497579864123),(1329,66524816048160),(1330,38219199569457789008807764962986541190),(1331,4353868498943659786262),(1332,14430150858),(1333,436866758121570326),(1334,70376932360279),(1335,9150670554528199868616),(1336,16712007861),(1337,133605831123122),(1338,1040449725315375251),(1339,1121528813870399662),(1340,69823804979456633365446790),(1341,127008022642823),(1342,3209945155602215018513),(1343,103916332540050),(1344,16376029339),(1345,508942495175147545),(1347,134156526633164),(1348,1121513413794078752),(1349,72543150100206419492331562),(1350,968388282986668167),(1351,123709018054801),(1352,1049431081818857606),(1353,12507189738243388162054),(1354,16712081601),(1355,8670987639222433071242),(1356,136355146293354),(1357,15839273147),(1358,47830903545870),(1359,1040449725651320982),(1361,576525630872313915),(1362,136355684163789),(1363,9187523450898834276434),(1364,1261651),(1367,1053955575388168256),(1368,133605764030669),(1369,16376094877),(1370,1044962122310992040),(1371,14428987415),(1372,6862846396840845140019),(1374,8596714223584733315110),(1376,136904701190297),(1377,1040455773166624934),(1379,129206844981436),(1380,15772262587),(1381,1040449725651321031),(1382,8523413693780991524998),(1383,129207784562858),(1384,126457662529583),(1385,8855274904080005603375),(1386,4353827965996922167366),(1387,1121528264315732168),(1388,115454559649823),(1391,85217989885983),(1393,16175161525),(1394,136355684122836),(1395,64080005226082965445083276),(1396,16376537293),(1397,73146432067095200283426848),(1398,127558852821031),(1399,15839273117),(1400,11031603344631304355874),(1401,8375371313497579864114),(1402,8597011493599558443158),(1404,102265051635847),(1406,1085494518957547718),(1407,1085494518957662409),(1408,1121523315976626377),(1409,1121523314097250473),(1410,851282595832750218),(1411,132506990485703),(1412,132506990485680),(1413,133605092925590),(1414,127008022667399),(1415,468430991934480431),(1416,1094504467595583690),(1417,133605831139541),(1418,1044962121573015718),(1419,133605830860978),(1420,1094506666551582924),(1422,130305953980587),(1423,1067481768171782315),(1424,132506923581645),(1425,133055269994698),(1426,869298643206905995),(1427,15772115083),(1428,8892199941622528737425),(1430,127008761258150),(1431,15839223963),(1432,508960090113040416),(1433,126458870554720),(1434,133056679297229),(1435,16175079636),(1436,132506252378272),(1437,1044962121573064870),(1438,69521130735134064464044180),(1441,128107534688406),(1442,73148646126795141430788234),(1443,8929278091650200617164),(1445,64079857652130375701569672),(1446,594269252609481766774331793446),(1447,136904768495769),(1448,481918149437308975),(1449,47834326106143),(1450,9150670557277851328681),(1451,4501275802401184669725),(1452,9150449835258994450454),(1453,15772237997),(1454,15772115117),(1455,16376094901),(1456,16711639221),(1457,8892389113149722820777),(1458,1035941176878686272),(1459,8523413693231168536719),(1460,7896134288640320413774),(1461,1049465171444646094),(1462,4058747614811778531342),(1463,15906521293),(1464,680096872194629658),(1465,53199119357155448965939336),(1467,1044962122311327951),(1468,133055269953741),(1469,1058470171474780360),(1470,8744670988740275822634),(1471,136905305669845),(1473,136905037021384),(1475,1035951066040360999),(1476,133604354621594),(1477,134156190752941),(1478,14295728282),(1479,134705946730703),(1480,1121528813870399654),(1481,4722659249833927507985),(1482,1117025764267163848),(1483,114363102224523),(1485,128656686456943),(1486,9187559539076864024783),(1487,16711852216),(1489,136905507037410),(1490,129207784546474),(1491,1094503917571203285),(1492,8634085150470546735193),(1493,113259361722383),(1494,355810211233259542),(1495,4169459592354651750414),(1496,48384350765087),(1497,544988887132012576),(1498,927843788289327131),(1499,1080966175620202523),(1500,1121528812259319953),(1501,7600923311624432263215),(1502,927847080649941007),(1503,1089970077414260850),(1504,837768498281513018),(1505,98967590600734),(1506,864790096045736000),(1507,8523413693231168536710),(1508,1094503917571063974),(1509,8486466157489234174016),(1510,1094503917638443174),(1511,1117025214175502509),(1512,129207784284330),(1513,129207784300717),(1514,594269251760900024081905549337),(1515,1085495068646342832),(1517,224308023312483),(1518,136353603354803),(1519,136905507045564),(1520,118211594092690),(1522,1085466478122491934),(1524,13557276811),(1525,15771869323),(1527,932325396946477086),(1528,1085494518957547689),(1529,1085466478122246174),(1531,869298093518282912),(1532,436884901741330463),(1533,1121528814205984944),(1534,16174776493),(1536,2039989),(1537,134156593750204),(1538,136900741759006),(1540,10201260055),(1541,14094393501),(1542,136905507037415),(1543,1121523315976298665),(1544,869298643206905886),(1545,6936750478822166659216),(1546,1085473625149415454),(1547,1085491219280551951),(1548,1121502422503882782),(1549,129208119345182),(1550,136905506594969),(1551,16308936861),(1552,15772262588),(1554,1117019164310954048),(1555,1058460825156141226),(1556,98967590625448),(1557,6789217058629136621704),(1559,9150675064174335721653),(1560,72846488431799445993488416),(1561,123709286514833),(1562,1058469621383159953),(1563,15772278938),(1565,4353895520541424107599),(1566,7084252339176946802713),(1567,9150666051479267508390),(1568,869283245211238416),(1569,8707921672960638042284),(1570,132507057668302),(1571,932341339932188702),(1572,549504033309073455),(1573,1116991675178483832),(1574,8671005660219421343883),(1575,9150688575523980214422),(1576,85222352937094),(1577,130302598029450),(1579,124806650757288),(1580,98967590600871),(1582,126457662595150),(1583,16309215367),(1584,1080943078694838302),(1585,1035941169831927838),(1586,127001244287006),(1587,136904701313193),(1588,136904701386921),(1589,909790350607269930),(1590,1053941280395296874),(1591,136905573703833),(1592,62266321312731442619433038),(1593,927840490828922958),(1594,1035941169227751463),(1595,128655343706227),(1596,16711590041),(1597,16174915772),(1598,132505379864764),(1599,1121526065225236665),(1600,136902889504952),(1601,128658296397871),(1602,4243237584543737667631),(1603,9187564043226314031272),(1604,599215572010157218385327554577),(1607,1085466478256726161),(1608,117657944973335),(1609,63225878478870),(1610,1008905284121591904),(1611,63225878478886),(1612,963872585039691799),(1613,128658296463466),(1614,810742502202146832),(1615,1035926881885814886),(1616,544997681681260576),(1617,1117019159478525991),(1619,133605092892873),(1620,16309215386),(1621,4058639521273291857951),(1622,1089999766509543502),(1623,47832514215967),(1624,1226677109833320969141501487879933566155636742),(1625,869298093987987513),(1626,7600923297329841561632),(1627,131955220668463),(1628,576496490458112025),(1629,531457194173054995),(1630,1116971876787626000),(1632,8265069139324829949967),(1633,355810761995763743),(1634,292759816382890001),(1635,136905372786872),(1637,128656685785135),(1638,123158188490785),(1639,1035911484024561697),(1641,118211594313880),(1642,463918595744325646),(1643,136904701452472),(1644,963849490866233359),(1645,737845512785097024938428432422),(1646,129207784300683),(1647,8892285521011907362985),(1649,129758144053387),(1652,1058460275534323857),(1653,114363102445583),(1654,16308986003),(1655,1040445877024596103),(1656,1085496718316085393),(1657,15772278931),(1658,136355684073591),(1659,129206576603271),(1661,132505043869835),(1662,936862535235281035),(1665,134700644655253),(1666,123314123386407213708361757),(1667,1085496716705767594),(1668,129758144340138),(1669,9187577560622601748679),(1671,15101075613),(1673,136905506693301),(1675,14351864145615215845386),(1676,66523809308713),(1677,1085495067438227601),(1678,62679277158430),(1679,1085496718316142761),(1680,508942495779258400),(1681,123709018349725),(1682,16712097961),(1683,517946946456117277),(1684,66524815949856),(1685,123708951240849),(1686,136349911801884),(1687,4058540427786295001129),(1688,15100780697),(1690,869295894964732061),(1691,134702188298408),(1692,1121531013564604623),(1693,1094506666081501295),(1695,779210707002671249),(1696,7859033637662647066764),(1697,815239504021635225),(1698,927827845304074318),(1699,463914195550068767),(1700,1085494517749383337),(1701,74961886858856304440893471),(1702,544988885588246559),(1703,1121529913650028701),(1704,133053457252416),(1705,1085494515601842257),(1706,6789154008234084860039),(1707,508942496047685664),(1709,133056611442718),(1710,123708548259985),(1711,544992736026746945),(1713,1116978473857392668),(1714,1117005962520567865),(1715,9150395803062139101241),(1716,15436791927),(1717,810742502202245148),(1719,1080962878159519856),(1721,9187500967539676381337),(1722,927847086018904097),(1723,1094498968695095482),(1724,864793391291850816),(1725,98967926169768),(1726,4543735173391551892811294102880392),(1727,4058644027621698297887),(1728,6862891410292029530143),(1729,8633913994994351669371),(1730,133056611958907),(1731,1089999767046414422),(1733,16174817453),(1734,1053948423730757738),(1735,1053955574985613390),(1736,3578934080271934529558),(1737,36574359938868021761269782),(1738,124807523311784),(1739,869296444452053111),(1740,123705595469969),(1741,1117021362931589240),(1742,128655343706142),(1743,927843781712404495),(1744,47153715423730726527565848),(1745,8855491099955487432747),(1746,1080963428250927248),(1747,72544183180948034036293662),(1748,133053390217246),(1749,136351925067834),(1750,123155772473377),(1751,1058457524204880006),(1752,105563317608481),(1753,83569393803297),(1754,136355548946544),(1755,126454038716440),(1756,7084400999203316408384),(1757,1085496718316282025),(1758,62266542601536204991356950),(1759,3210089279036695240729),(1761,6862837345655286128655),(1762,869293696008462448),(1763,869295894763380881),(1765,8670987641971212140682),(1766,1121529909959033000),(1767,136905506693288),(1768,1080992565912625264),(1769,8892389113697733558444),(1770,698111270704111638),(1771,16644980855),(1772,1103510565862097100),(1774,15772123309),(1775,15772164269),(1776,7121289975503831335057),(1777,58337459990950886725853323),(1778,1089988770051088470),(1779,8670987639219748421766),(1780,8855401009271242760281),(1781,4722659249833927499793),(1782,4464643554371925901368),(1783,355810761995796494),(1784,73148867037286541061120032),(1785,130304208887976),(1786,9150269686874108518416),(1787,1089973374069727248),(1788,837753101829955608),(1789,1089973374606598168),(1790,1053944577587634200),(1791,1080990369439408224),(1792,1080949682677350433),(1793,67706967192906584519057504),(1794,599200157689443801897040732191),(1795,117655663566870),(1796,1053965466362183739),(1797,9150593984536695742522),(1799,1035951073422860384),(1800,1089982169760186482),(1801,1053968769125048378),(1802,8633724803119682150415),(1803,8264843959342521901081),(1804,16309215434),(1805,680086977596620831),(1806,128658297176175),(1807,8929061900173704495227),(1808,1089994267609227360),(1809,1080966173405634672),(1810,1090003063702249584),(1811,9150666047630171045977),(1812,1116994970424639603),(1814,1053965470590263392),(1815,1089933788496207886),(1816,1117024664419237999),(1817,4464621008332886638617),(1819,968390482010366106),(1820,55616380669045303061651592),(1821,133605092925618),(1823,1089999765570019392),(1824,927843786075037774),(1825,85768417058849),(1826,1053965471932342368),(1827,1035933474257379361),(1828,7084207325725359611937),(1829,1053968769527701568),(1830,554655171795265149568866713736),(1833,1085496717980680366),(1834,1085496712611577990),(1835,8892389113697934983342),(1836,1035941176476033082),(1837,1089999762885664792),(1838,1089999768120156262),(1839,1085484072322023622),(1840,128658296397854),(1841,8486466158036507517062),(1842,7084401006901038776476),(1843,1098983874678390940),(1845,73148682988747097684164743),(1846,134151224402075),(1847,128656954998923),(1848,72541157532047450380173342),(1849,7932820613957418115208),(1850,7600743148397011410975),(1851,83015275634714),(1853,1080977166776803358),(1855,8966131047950527881366),(1856,869295895300407456),(1857,1117015866715676750),(1858,73148867577800420365009042),(1859,9150593965844059193473),(1860,70727916309041694875312150),(1861,136355549028382),(1862,7859263322892843270280),(1863,13758849163),(1864,14429937811),(1865,74962034901235487602073643),(1866,17594266632217),(1867,15772303499),(1868,115462547013771),(1869,1013428127820030159),(1870,75264635336085756714516649),(1871,17044376600601),(1872,8892168412026620747834),(1873,1040455773166362759),(1874,85214298890254),(1875,355820106770759697),(1876,1080990361922691111),(1877,56220363630189743521914906),(1879,355810211233259546),(1880,355810211233259545),(1881,1117021364273741935),(1882,72543149586752627638919200),(1883,7932991707855190229023),(1884,1117015860943790113),(1885,8633760831918848729120),(1886,792729753094307879),(1887,3549842618942379305518527974465558),(1888,265729972281516046),(1889,265729422391386126),(1890,950324398467506246),(1891,896281202939060246),(1892,950324398467506198),(1894,950324398400258070),(1895,4353895519991332724758),(1896,83015275634702),(1897,963883575189897266),(1898,914291202865094670),(1899,945816400256688142),(1900,4353895520541424082966),(1901,1581102),(1902,211686776753012753),(1903,8485997695706746568718),(1905,8855446076609906958536),(1906,896276804355612686),(1907,35969712453515984150724639),(1908,136905372786901),(1909,7932595391639884849166),(1910,8855486620552029077654),(1911,5903665253400882323595),(1912,1531950),(1913,576527830432489519),(1915,73147612721771263837487151),(1916,941312800562167878),(1917,8928800659505587036207),(1919,7084234306634415071249),(1920,58033752359614985818857494),(1922,132502694854686),(1923,586846450401634976841080094856),(1925,1121498023584948377),(1928,517961789863297055),(1930,1080966172868739123),(1931,693614821123940366),(1935,15100780689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18941ac874f1099 0x18bc01b8dfb0086 0x13f201bcda900ea 0x18cc51640758356) (w 0x1f400d40938c7a 0x5465d6834e81cf 0x252a0b3c63312e1 0x4ec0af41c1861a)) (q (w 0x18cc2dd891a83df 0x18ec076890a8437 0x9c625e84f4848b 0x2ea13cc28d0125) (w 0xa6c52d42918366 0x1c64327871085f3 0xcc63f6864685f7 0x1c543dc818b0db5))) (q (q (w 0x1b5c30b87108667 0x23243dc433d9b62 0xd7655484a686b7 0x1c221cec40f184d) (w 0x1ef2217c719051a 0x8645a545299bd2 0x15b65dd87a48aa3 0x3bba2b8cbad0f49)) (q (w 0x5f4666882f027e 0x183604687148b77 0x1c4234cc3ed1dc5 0x17e440346e782ea) (w 0x3a4c32587668e5f 0x2a54741473b922a 0x6be0d78c328e8f 0x398a3a7c08d1de1)))) (q (q (q (w 0x103c21b47ad800a 0x29f437947f78872 0x1bce37286a50d86 0x20066b786491895) (w 0x3362379cec10de5 0x3262403c07d1bea 0x1b02379c1790de6 0x1c32404c6b70c96)) (q (w 0x38cc3d4480f9cea 0x22e61c38d8490b3 0x2f5a464c2e105a9 0x283c05945db8bb6) (w 0x22c4096868b0d52 0x29426889591396 0x233e6c28d5b154a 0x25a41e68eb71959))) (q (q (w 0x51c26581d912c6 0x1a841db85f5028a 0x2ff4467850b0932 0x2a94052834f0c5e) (w 0x142e6c288b91ab6 0xd641b386911c7d 0x2946c286330a16 0x20f472d450b8fbe)) (q (w 0x34e41788bab01ca 0xedc052854f0b6e 0x18c42c3862f0bda 0x22e41a7850b1ab6) (w 0x142c5b08631092e 0x2a241db44979b0a 0x16cc20a86291372 0xdbc5df854f0b6e))))) (q (q (q (q (w 0x2a5471f8b61092e 0x361431980a50a16 0x69654a81a4892f 0x69453b8d471cb9) (w 0x125c13f834f0a26 0x18cc496450b9172 0x1f7c24b827f014a 0x1c6c6c28d510a16)) (q (w 0x142e0a3868a892f 0x3e437088210165 0x2940bc454f81da 0x204421b454f8a9e) (w 0x1f465686bf0792 0xecc2a78079011a 0x2cb21e4cd851de2 0xf2438d41f583ea))) (q (q (w 0x4b41f58d5a8793 0x145bc8cad168a 0x3a1426843eb800e 0xfac6ad8adf000e) (w 0x125c6c388b9069e 0xf4c4cf43eb814a 0x1f465686bf1022 0x5dc1da8079011a)) (q (w 0x4b46ad83eb014a 0x11ec507454f869e 0xfac1e4854f076e 0x2a6c7028e3e8a9f) (w 0xedc4328411195a 0x153c26884d308f6 0x1f6c6c2834f1ab6 0xe1c1f583c9092e)))) (q (q (q (w 0x51428543c99b0a 0x142e06c84d087d7 0x36141e4868b07d6 0xd5c28e86e88a9f) (w 0x18f411e836f03a6 0xd5a11ec3070616 0x1d0411e823902ce 0xfac05287c90f2e)) (q (w 0x1f6c146825b1b0a 0xf2434580bd092e 0x125c3ed80a514a6 0x2b5a05ecd5b0a9e) (w 0x8b41ab41679d1e 0x394006423d86de 0x356c4f886e118f2 0x2f40b387db0c66))) (q (q (w 0x8f20b3cd85092e 0x2c0b381df05aa 0x36141e483eb017a 0x125c3ed838b102a) (w 0x3bc46c28d51014a 0x17b431740bd9b0a 0x28e03f80a282cf 0x290211ec47b09a1)) (q (w 0x38fc1ac8633061a 0x36141b886f906ce 0x1eea1e4c0bd0c46 0x273c0be819d09f6) (w 0x38fc1ac87d9061e 0x36141b886f906ce 0x31b224bc0bd0c46 0x36141b5836f0abe)))))) (q (q (q (q (q (w 0x2f431183c90dba 0x1d4c3ea4497892e 0x67445c834f092e 0xd9c71f83590c66) (w 0x188c6c283710df2 0x18cc5c94497817a 0x13ec35d817d1de2 0xd6424b87bb0cc6)) (q (w 0x1b746c283671c7e 0xf2605e86230792 0x272a24bc6330d21 0x153e230845b08f6) (w 0x157e25883d31395 0x1a4623d8821076d 0x153c0dd81010abe 0x50c1c58a1d09ee))) (q (q (w 0x18c40a281470d3a 0x188c1e484fb1b0a 0x1aa46c3454f817a 0x60c096854f0abf) (w 0x2f431181430df2 0x157a2a7cd851ab6 0x50c37c8183025a 0x2f43118d851ab6)) (q (w 0x102620e84088abf 0x3ac03c874b0961 0x60c096817502ee 0xf4c6ad81430df2) (w 0x36140a281470d3a 0x12c605e86230abe 0x20841c38ebb069d 0x188c23d83b71b0a)))) (q (q (q (w 0x12c46568c45017a 0x60c0a281470d3a 0xf243188d5b0df2 0x2f43118d850286) (w 0xe46be44b18abe 0x283c23d83b71042 0xd3c2d886bb117a 0x12c42c78387140e)) (q (w 0x51434e812d0716 0x314c6ad86f90306 0x50c0a383c90c62 0x2f4311854f1b0a) (w 0x9e465644b18abe 0x1f141c38a13069e 0x51c34e87930e72 0x50c37c8183028a))) (q (q (w 0x1f5420884151ab6 0x361431884b10b0e 0x9e605e86230792 0x10461ab8387163d) (w 0x134c20880d91191 0x361413c863109a2 0xe0c3c042798792 0x361405e862304f2)) (q (w 0x9e65298718817b 0xf263af86270f01 0x5425e8e091c15 0x18ec25344b18c16) (w 0x2f22afc0ef0a9f 0x12042e94623910a 0x33f445646a18bce 0x64431387668dd3))))) (q (q (q (q (w 0x1aea39cc3c91346 0x272a3a5c6ad0c4e 0x1a8405e475390ce 0x1054427858e902b) (w 0x178451886a11392 0x63c6ce484f817a 0x2a1c17888ad8e96 0x207c1d248b9882a)) (q (w 0x17643148d9d0e72 0x329c05984bd1172 0x18cc20a869f076e 0x38b40be80bd0c76) (w 0xc7c5a5481f9b36 0x27dc1bd8dfd1173 0x38b40be87390316 0x18cc48d8dfc9193))) (q (q (w 0x5f44fb837b1172 0xf221f7c3b707de 0x2cc25e83ef1006 0x18ec31983b7194e) (w 0x18c44ae8e2d017a 0x27da1f7c62b0bb2 0x367439c88c9007e 0x366c319891b1bfa)) (q (w 0x103c70c80b3115a 0x18c431585d907de 0x38b405e881f12ba 0x13ec42788151b36) (w 0x189c37c43ef82fa 0x6146ce48038dd6 0xab418f83a4903f 0xa4408e8168909f)))) (q (q (q (w 0x360c15382571b8e 0x18c431785e9109e 0x3672148c0bd06f6 0x13a40be82910e72) (w 0xa46456881f1006 0xa446fe818b1b39 0xa4427e8e2c8523 0x134a148c17d07de)) (q (w 0xdc40a186310822 0x10461c18ccc87df 0x1bb438481810d5d 0x13ec2084739917e) (w 0xa46148817d07de 0x173a208c60305d9 0x42c30b48038bc2 0x1d1e3a383a28c2f))) (q (q (w 0x2c6240fc1b3109d 0x168c6bf484f876a 0x22e62d18caa915b 0x3a6245fc8b11cdd) (w 0x62441e48b19162 0x233e2d0891e9193 0x2842488c6010951 0x181c4d44915834e)) (q (w 0x24863028ed89237 0x1532328c65113e1 0x32dc545454d952a 0x1ba600286e8925b) (w 0x124a4a5c6490c29 0x194c2d444938756 0x194e1d1892a8b53 0x191a271c59f09c5))))))) (q (q (q (q (q (q (w 0xe8c1c9464d8c9a 0x1924397492b8716 0x25660c689f28e5f 0x16b24b4c5a31699) (w 0xc64004431d863a 0x3e42a745ad863e 0x326064810892e3 0x288a4c2cedd0d75)) (q (w 0x12f42a7499b8bc2 0x1e4c31387608a9f 0x143c4e484c2933f 0x2f444785e11b9e) (w 0x174c18988fe8987 0x12fc05e863b1b36 0x26ac6e849a388ea 0x26ae15789a98e96))) (q (q (w 0x2ec24dcc1eb1211 0x268e3058d9d1346 0x18ec25e88ff0c5d 0xe5c18284fb1c5a) (w 0x23fc2618d9a91ff 0x2f444e85d291ff 0x23fc3118d9b097a 0x26f627d8e2d1b3a)) (q (w 0x33c1db80450241 0x13344188d0307ee 0x2eb46c7889d09a2 0xe141a789f706f6) (w 0x1166ce80f9097a 0x26a24d5c81f1355 0x26ac6c182a70552 0x2f42f48045074a)))) (q (q (q (w 0x268c6fe4045897a 0x366c25e89bd008a 0x38b435088ff0c46 0xe0c14880bd09f6) (w 0x12f45a98970808b 0x130c6cd8d9d0522 0xa4456c46238706 0x3b241c18d9d11ff)) (q (w 0x188c71681b70bd6 0xe0c6ce80f90986 0x116250863b008a 0x363a261c4c10abd) (w 0x1d2c27b886712b2 0x13ec2618dfd036a 0x11d4240854f1c5a 0xf246ce80f9017a))) (q (q (w 0x103c3a9454f808a 0x179c25884cd09ee 0x2f4250854f0ba6 0x153c2e985d90c26) (w 0x2f431d8633061e 0x360a258c0450792 0x18bc51882e704aa 0x366c2f088851376)) (q (w 0x315a258c0bd0962 0x18bc2a7c36f06d6 0x223c2f089bb0abf 0xe322f5c4b1017a) (w 0xd3c6f586c10562 0x12041db8a87070e 0x188e2a783590a1e 0x1f741c9828d1de1))))) (q (q (q (q (w 0x18bc1ac862315d2 0xa4405e86330ba2 0x1c7402287870962 0x51c33543938bd6) (w 0x204466286c08c47 0x9c04a8e4c8e97 0xedc4fa803d122e 0x1d2c50983f709ee)) (q (w 0xfbc07486230d2e 0x120424680f90942 0xe4c1c3834f0bd2 0x17ac38e80450f0e) (w 0xd3a074c0bd0962 0x3a43d44393939a 0x17ac38e83870726 0x1c72074c4b10522))) (q (q (w 0x17ac07484751762 0x212447f871c81d3 0x272a074c0bd01d2 0x2dbc59743938762) (w 0x174c2f383b709a2 0x5422f5c0bd0962 0x188e07c8151870e 0xe4e20e83930bd5)) (q (w 0x17ae25882910c45 0x2eac49685610851 0xe1c353834f0886 0x1c6459887110cc6) (w 0x157a2b0c41d0c7a 0xe3429782b10b92 0x30c42c383b70a86 0x278c353455f85e2)))) (q (q (q (w 0x158459b87110abe 0x302425283b918c6 0x107431d8633094e 0x1296384848108ea) (w 0x198c38c87fb0d4d 0x12f43628711166e 0x1c2438b84a50982 0x11414886330bd6)) (q (w 0xe4c24080e90962 0xac400444a5817a 0x3a418784a48abf 0x17ae25e8bb08ac3) (w 0x3e478086630ef6 0x12944be89430ac2 0x114148839308ea 0x13da1c9c0e90c16))) (q (q (w 0x2d4a226c975089a 0x1dea252cbb10522 0x1ddc25284bd089a 0xe4c0748045017a) (w 0x188e14b8d208ac3 0x389c48b88110d6e 0xa4454e807912ce 0x182c25e804510f2)) (q (w 0x100c43084a101d2 0x13442698b890902 0x12c4676856110ca 0x3a425e80bd089a) (w 0x1e923a5c29115be 0x13544ca86b30c46 0x1b4c6b284f70cc6 0x130425e874b0f3a)))))) (q (q (q (q (q (w 0x3a43058291017a 0x129625285610726 0x112a260c12d1415 0x285433086870526) (w 0x13642068d05075e 0x1a9c3ae87188527 0xf7c2238445076e 0x1c042d284f50526)) (q (w 0x9fc25e87130e16 0x90c1c9881506c2 0x1c243198391072a 0x11407484a51286) (w 0x113438840458522 0x1c341f786e5008a 0x12c405e8393094a 0xffc06781d0808b))) (q (q (w 0x143c31c84d1099a 0x121c4658c5f0966 0x2f402280b31c76 0xa464088a8c81d3) (w 0x75a149c34b09a1 0x183c21a434b917a 0x234429a43938fd2 0xfbe040826e875f)) (q (w 0x1dca222c3f51df1 0x2edc32486ff0266 0x1b0432486bc888f 0x12961ba87568897) (w 0x12c637f86490df5 0x15863b786490ee5 0x1742d2c06109a5 0x188e2f18d0a8c1f)))) (q (q (q (w 0x19860cb8e170dad 0x1dca343c2e114b5 0x175a3a5c6cd062a 0x312167c48b059e) (w 0x3ae43c3475385b2 0x23464a1871c902b 0x23fe3c1830f0fb9 0x1dfc3c38bd50d9d)) (q (w 0x294c3de49178ef6 0x250e738871c925b 0x1daa4b8c0ed14d5 0x95451849a38c0e) (w 0xa5c353425592a2 0x3fc71c49a98e32 0x1c244688d209357 0x27066608710937b))) (q (q (w 0x21663d288590da5 0x1c644dec28d1379 0x273e0df81289387 0x1e924e8ca830da5) (w 0xbe24e9c719011a 0x167c3e942f98542 0xd1c31749e38f52 0x12bc1f383b70bce)) (q (w 0x258443349f189ee 0x15e24b0c9b70802 0x9722b9c5731be6 0x1dfa12ec7830b22) (w 0xe024fbc7830b26 0x281e1738e1f0642 0x18c12380370701 0x26bc2bb863112ba))))) (q (q (q (q (w 0x283605e83fd0b06 0xde05e8beb006d 0x160c3188b050aed 0x2834031838507fa) (w 0xff42c18577135e 0x281c30e4a0d817a 0x2e0c2f681670b0a 0xdc50680bd076e)) (q (w 0x2f45e88e1e9423 0x91c3184a138a22 0x387c2c28a13142b 0x2f450885470aa6) (w 0x161450a4a119802 0x2f46008e1f1427 0x1d7c0ce82f6942b 0x13dc3188e2106f2))) (q (q (w 0x1bac05e85850c66 0xf9c01b80430c4a 0x16145068b831c4a 0xbde05e8c011c3e) (w 0x10cc003848f1061 0xd3c17b853503ee 0x2e0c1d98a11006e 0x28542bb8407141a)) (q (w 0x2f46008e1f0b0a 0x10cc6578de485ef 0x3afa219c53503c6 0x10cc1e58de501f2) (w 0xe146d4875f0306 0x10c31286eb05ee 0x284401b863b0c66 0x15dc2038a0d1706)))) (q (q (q (w 0x300470f8585142a 0x14442ba42f7817a 0x387c2c282f7142a 0xbde18280bd1802) (w 0x10ce3af86250f09 0xbde50882f70c3d 0x236c26980630291 0x1e441e4a158ade)) (q (w 0xd3a41ec27d1b52 0x37da40cc83d1032 0x388427b84670ff6 0x214a233c6331032) (w 0x1fee01b80a50c4a 0x2f43188a1508cd 0x83c10483051c4a 0x281c0b383b71bf6))) (q (q (w 0x1fec506803703b6 0xbdc19283210866 0x18c217bca110c3e 0x15f45c18b091326) (w 0xdc60082f7152a 0x69217bc0bd141a 0x66435b41a5883a 0x66e0cd86f50ef6)) (q (w 0x10ce31d863d0a45 0x119e3c1843f0eed 0x175a291c43f0edd 0x134444380cf03a2) (w 0x121c50784070966 0x349417b47fb9c32 0x373417388849033 0xbdc12a89511032)))))))) (q (q (q (q (q (q (q (w 0x206629d894a85ef 0x20f625e8c5f0029 0x7ba429c3850679 0x16443b641ef81ba) (w 0xba4091494b8ede 0xd7c3bb42e98252 0x27943794a078de2 0x28461578d488de7)) (q (w 0x28562be8a5516c5 0x3732514c59b18d9 0xa8468f4a2d9a4a 0x1af40c6801a9483) (w 0x1f1c3ca83a30fc6 0x2f2a528c7830e7a 0x3b4a232c3b908ca 0x203c3bb4a7d8c86))) (q (q (w 0x1b0433187c0901f 0x6540cc819d0dc6 0x88404388ce8333 0x3d607a8cba810f) (w 0xb2e05e82cb01d1 0x81610282010a41 0x20ba3a1c5850e85 0x3732542c17d1672)) (q (w 0x25444428d2505ce 0x35e28680d69513 0x79a0cac1950de9 0xe1c3af4a8b8446) (w 0x1b3c4be80ed1926 0x20c1f280be9537 0x44c0888301002e 0x13c4206883f02ea)))) (q (q (q (w 0x1dd43be83a309ea 0x13a430b84c90e4a 0x1b3c54d834f01da 0x217a05fc97d0f0e) (w 0x129a088c0ff0202 0x19d41134113897a 0x185e04d834e87cb 0x2a7233ac487096d)) (q (w 0x19d43bc870900f2 0x2a8676086ec9537 0x2aa627c843b19a9 0x1dfc3bc89610eee) (w 0x33524b0c17d1792 0x2f2c07c84a909da 0x1dec41780950eee 0x1de43028a9b12c2))) (q (q (w 0x2f243bf87090cea 0xa603c80290056 0x134402e813d10bd 0x2fac42f402b8052) (w 0xae014802b091a 0x1342276cec10ebd 0xa42d2885f091a 0x5f45548ccc8b4b)) (q (w 0x1c2403c877709da 0x12340a2880b0dda 0xac2d2805d10be 0x3e449a402b8052) (w 0x175c4388bc7057a 0x217c24680d712ee 0xac3bf850d124e 0xae38480290942))))) (q (q (q (q (w 0x217c250c0cf1359 0x1de401485a500ba 0x13ec19e40298056 0x1684292402b82fa) (w 0x95454444ed83d6 0x169610c8a908a4b 0x1e0c35e818d0e31 0x1abc6988efe8ceb)) (q (w 0x63469886a28ef3 0x228a3bcc7790312 0x21c651983d1080a 0x329c243841b0999) (w 0xe8c1388786924f 0x25861e48646926b 0x2582519c4811015 0x12f45d949618746))) (q (q (w 0x39e14580e69513 0x2a4635e807d0e31 0x15da482c0271209 0x3632202c405172e) (w 0x333254dc3a30c96 0x2aae39c8a3d0a96 0x312215dc1dd0575 0x85c61f405f80be)) (q (w 0x8642ad4aad8a62 0x14ec6af4abb87e2 0x316462b8b90957f 0x180c4cd82ec958b) (w 0x2b7610e834495b7 0x182405984871aed 0x2b86196860305da 0x128624384a109a1)))) (q (q (q (w 0x22fc2508c5f0d2d 0x17f430480b3090e 0x2b8430182ed0a1a 0x178c22944a195b6) (w 0x2b6e1db845388fa 0x5cc2da8273046d 0x113c68383f90afe 0x180c29282ec82e7)) (q (w 0xf6a11bc4a11056 0x2dac44c42738c8a 0x182405984871056 0x143a1edc60305da) (w 0xf6c2438d771016 0xbb430480b3065a 0xd9425743db8c06 0xdcc1bb800e86cb))) (q (q (w 0xedc31184ae87f3 0x188e1c380428943 0x3b72322c9770179 0x1e6c3eb4ae181da) (w 0xc540d18aea95ef 0x38ba575c0550f0a 0x2bee05e824900f2 0x2c162008cf71c21)) (q (w 0x117467d8afb15ee 0x1541d1875b05da 0x300a57bcaeb0fb6 0x37b44fd85d906b2) (w 0x1e9c2d189a5017a 0x132457587db15ee 0x1b843ad82ed062a 0xe5218ac0550f0a)))))) (q (q (q (q (q (w 0xc3441f824504be 0x68c1d1875b0e36 0x91637080550f0a 0x1541d18efb0eb5) (w 0x3bdc02a840893f7 0x1541d1875b05da 0x9144fd87db0fbe 0xdbc5fe4245862a)) (q (w 0x27ee02a89a4862b 0x1fc402a830d0f09 0x1e1437081a30746 0x91435f875b00aa) (w 0x67c1d18c88848b 0x1543c286e10d7e 0x1543c286e1061a 0x2941d183948fe3))) (q (q (w 0xa0a575c0550f0a 0x1efc2358aeb04fe 0x1d6c6f887f1048a 0xc3402a8785014a) (w 0x91602a87850dc2 0x1f5c2ce80bd1349 0x91602a875b048a 0x1e1438d89331989)) (q (w 0x1afc2d087d100aa 0x1d6c2d187a70a96 0x39c38d46e1848a 0x1e143a087970f92) (w 0x6d435f80550746 0x1b84052824509f6 0x24c3d341b58eb6 0x15470287848127)))) (q (q (q (w 0xbc49146e18eb6 0x204401a80951d1a 0x202c46d8b050d16 0x2f42008245164e) (w 0x1a2c0f886448fe3 0x24cc27041f187d6 0x1efc3b880c30a22 0x1b843d380bd036a)) (q (w 0x2cf41828bf88d17 0x202c1ea83d30936 0x248c61b83b707d6 0x6d43df815b0ff2) (w 0x1543c2828d048a 0x1b843d380bd0eb6 0x2440f843eb8d16 0x1a2c1f58079012a))) (q (q (w 0x24605286e10f4e 0x9140d387f1006d 0x1d0404886fd0126 0xa3405287c90f2e) (w 0x191c3ad80550f0a 0xe8c3ad82ed0b2e 0x24cc3e8409180aa 0x1d6c2d187a70b42)) (q (w 0x1d6c052826102f2 0x15045388bbe8127 0x1e9c22e8bb904a2 0x1d6c2d087d10b46) (w 0x69c6a687de834f 0x1543c287bf0126 0x24e04887db036a 0x394c49783d91af5))))) (q (q (q (q (w 0x144414182250afa 0x1f6c04989fb017a 0xdac61741a78122 0xaac5df896d0086) (w 0x69c14182250afa 0x1f6c04989fb017a 0x1ed2021c60b0122 0x1efc1d1847b04e2)) (q (w 0x10ec0da8055014a 0x2443ed804305e2 0x3a9476a84d6834f 0x1e9c04681a7036b) (w 0x1d6c021843b08ba 0x24c04887db014a 0xaac18e8bbe8087 0x15f42348283044a))) (q (q (w 0x2f402187df05ee 0x2443ed809313f6 0x4b42d84043848a 0x168c3d3840109a6) (w 0x1f243cb874101ce 0x1e1405283a30eb6 0x24602186bf00aa 0x1d043eb859d01cd)) (q (w 0xe8c3ad87c90f2e 0x1afc02a8785014a 0x188c38d80910086 0xf4c04d84388087) (w 0x84c52440558802 0xe2c1d18cb88123 0x1c2419e8bac8127 0x134c1fa89d4814b)))) (q (q (q (w 0x1a8a0d3c4d108ea 0x34416841f19e3e 0x11f417084b313e2 0x13dc59b845f1c76) (w 0x94623d8ed6848b 0x12cc50780cf0d91 0x117c23d823d1162 0x10a138c4f7166e)) (q (w 0x21c436942ab8a4a 0x165436e86db069e 0xbb62c885930b2e 0x283c751847514c1) (w 0x165c17686db069e 0x9c436f88950b26 0x10c30180430746 0x7c218ec6cd1bf6))) (q (q (w 0x1b143678a3d031a 0xd3c2868ea283e3 0x165c17686dd0db6 0xc72176c5910b26) (w 0x2e9c42743d98a4a 0x118440986a287d7 0x7c436784f707d6 0x1b8c13886df063a)) (q (w 0x1fec6fe41f187b2 0xe8c6db864687b3 0x7c413886df05da 0x2a1a0f8c31d07b2) (w 0x1d3c12842ed8932 0x116c23086d30b2a 0x7c436282710dbe 0x3bc2128c4f70876))))))) (q (q (q (q (q (q (w 0x165c77840e781ce 0x147c07386a2863b 0x1b6436886c704a2 0xc7436286cf0746) (w 0x39e13886df03e2 0x7c603f8eeb13e5 0x39a128c48704e5 0x6e46d042738706)) (q (w 0x1b4c27d8d0f02fa 0xc7613986cd01ce 0x9c418e8b9d09ed 0xfae23d8a5c87b3) (w 0xc7427b886707b2 0xf661f58866863b 0x39c1388a1b08e1 0x5f40f886c487d7))) (q (q (w 0xfac23086a309f6 0xf6436985950876 0x39fa1ecc2710dbe 0x1b144f0825101d6) (w 0x1b340be81b10d86 0x13ec07383d904e6 0x94440b804284a3 0x1b341ec86db0b26)) (q (w 0x9c436f864904e6 0x94627b831d0dc6 0x276a138cbc90085 0x9ce22887f700e2) (w 0x1b5a18ecba30085 0x50442343d99b66 0x253c5f043eb80d2 0x10a22fc411090e)))) (q (q (q (w 0x2a5436f44699196 0x11c6325864f0dc6 0x1b4a305c6270f35 0x2a5c06183f5011e) (w 0x37ec36585c30a06 0x1b7c3fd8043058a 0x11c430586dd0afa 0xdec318862f0bb2)) (q (w 0x19840d083eb08be 0xe0c36586cd0d8a 0xf6436786d7070a 0x11c436b408f82fa) (w 0x1c744dc871487d7 0x4cc6e1445f8d8a 0x5e4500817502f2 0x368c327895688e3))) (q (q (w 0x182e1a7873b152a 0xb44285c0d50a15 0x2a6a311c0e905c2 0x2a541d1468b8c9e) (w 0x1be451a87168d7f 0x1a2c3dd83a30362 0x1b0e34587bb09f6 0x1db43618a090db9)) (q (w 0xe0c34587bb0746 0x182c1d146c38746 0xe0c27d860b84b6 0x246464f46c78746) (w 0x1ab457087068d93 0x182c0db81b90d9a 0x1b0c11183a3040e 0xe8a305c6c702fa))))) (q (q (q (q (w 0x14e44ce43eb87d6 0x1a2e34587ba8d87 0x1a1a363c0f9113d 0x1b2e1d182a9055e) (w 0x112a36cc0ed04a1 0xe8c31b81b90fde 0x1bf627d88a08dc3 0x18bc17282d312a2)) (q (w 0xe8c36583830742 0x1b7c39b87dc8743 0x6e4370844b051e 0xe8c74584fb036e) (w 0x161c2ed8d36851f 0xa3c4ca85b50b12 0xb4c31782bd0bce 0xe8c1c183a10c16))) (q (q (w 0xa3c172862e851f 0x141c29282d2851f 0xa3e1d18383051e 0xb962bd85650b9d) (w 0xb442f08bdf01b2 0x18cc450850705a6 0x1a2c1d183830c6e 0x1b2e2bd85648bb7)) (q (w 0x18dc31982e50c59 0x2332172c2d101b2 0x34dc07c8bf11236 0x2c2425985890166) (w 0xb942e585e7076e 0x227c34583a1057a 0xa3c30585db152a 0xe0c16880d901a2)))) (q (q (q (w 0x176c63d82e10746 0x2332147c28f0c16 0xb8416942e58d86 0xa3e1d18383051e) (w 0xe8c1c1850b14fd 0x6e4352428f851e 0x1d9c32587728743 0x172e31b891e8a17)) (q (w 0x10d22edc07d1d85 0x175c021462d88b2 0x1b4c57086b28baf 0x13ec0be81b70372) (w 0x192e4ba83a30e1a 0xedc1ba85f30c5d 0x2a542c485871d0e 0x93474346c38746))) (q (q (w 0x2a5431885b512ba 0x144c13b46e18746 0x150c1e384a50b6e 0x1b842c486c31d0e) (w 0x1b0e1d18a951422 0x1b0c370c91f1199 0xe8c54a860b0c6e 0x3a1a38dc64b0e8e)) (q (w 0x18dc370473792ba 0x227c404807d0c16 0x1b8632583a3152a 0xe8c54a8a370e6d) (w 0xb1457683028e6f 0x2cc1c180f90a16 0x362c39b85ab16ee 0x1b8431a80430a26)))))) (q (q (q (q (q (w 0x227c404807d0e36 0x192c3a383a3152a 0xa3c38d84ef0d42 0x2a5444f880900fa) (w 0x1b8632587470746 0x10c64286c31199 0x15ec22e868b094a 0xacc45783830a16)) (q (w 0xe8c54a864b0e8e 0x6b478346c38dc2 0x86438d80790172 0x11742c486c31d0e) (w 0x1b841598d1b115e 0x192c3a383a3152a 0xde41ba8e868433 0x9dc2db464b8746))) (q (q (w 0x275c51b82e484ef 0x2022172c3a3152a 0x7ac31b82f107de 0xb940218a7307df) (w 0x28dc28788cd0b6a 0x86454a828f0c16 0xb961d182af0d16 0x182c53983ef19bd)) (q (w 0xabc54a8219051e 0x143c17285870746 0x23444f43ef8a36 0x18a42b285d08b6f) (w 0xa3c30586370c66 0x1596172857b0d16 0x159e31b86330acd 0x2cc363817d02f1)))) (q (q (q (w 0xedc4e28ca717ee 0xa3c2db86a1113e 0x352417285870432 0xabc54a83ef119a) (w 0x3b92172c5650746 0x3524297843b0c6e 0x16dc2e588cd0a8a 0x182c15782e50a26)) (q (w 0xb961d18a950432 0xe0c28582c518d5 0x3a1c1d184a50086 0x182c2b383f50b12) (w 0xb941d18a950d16 0xe8c54a864b0c62 0xb94325896b05ca 0x2cda172c3a3152a))) (q (q (w 0x16243ab8c5714e6 0xfbe172828f0c62 0x327c55a85ab09ed 0x96c5e1808d0b96) (w 0x144c17282190c16 0x2cda1f7c58907de 0xfbc172862f0be6 0x2d5c5e143ef8c62)) (q (w 0xdd46b58bc10c66 0xd641b3837b06f2 0xfbe1d1860b07de 0x20460b8c4109f9) (w 0x20627483a3011a 0xb941d1839b09f5 0x3ac412886f289fb 0x6c40db817d0706))))) (q (q (q (q (w 0x23427d83a30372 0x18ba285c21905ca 0x28dc5eb85871bb2 0xe8c157841d0a8a) (w 0x13f428582191dbe 0x182c31b82e507de 0x20617282190102 0x86674585db0895)) (q (w 0xb963b7864f0ecd 0xfbe37d864f0de9 0x11d428185bf0bad 0x35bc3278c9489fb) (w 0xe8c0dc82188a17 0x141a10cc0811142 0x193c548450786ea 0x14be17d807d0d6e))) (q (q (w 0xe8c15382ad0a15 0x159648382e48a8b 0x159e3dc864f0f9d 0xbec0d6852f02f1) (w 0x16ae0be80810746 0x3b42d58a3507dd 0xe8c1c182e505f6 0x14bc76045ab8102)) (q (w 0x6a40d983ef87de 0xbec0be85ab07d6 0x2041d1838305ca 0x1514297826a8b57) (w 0x141c305863704fe 0xfaa297c0810746 0xe9418283230c7e 0xb9402185ab0a5e)))) (q (q (q (w 0x2041d182fb0706 0x223c3658bde8a5f 0x182c31b86330a5e 0x287456b452f851e) (w 0x14bc2a2c6310bba 0x1512297c0810746 0xe8c297868b0102 0x15161d1839b0a5f)) (q (w 0x223c2f08e9d1b99 0x15942a284fa8b57 0x182c31985ab0086 0xde41ac8081051e) (w 0xe8c297836706ea 0x6c410c84b0851f 0x20414786fc8433 0x81c2b088a10432))) (q (q (w 0x2061d18081051e 0xe8c1bc83751001 0x8660c38ae0840f 0xa3e28c85150b85) (w 0x2b1a28ac5dd076d 0xe6c5cf871f0a8e 0xe8c04084fb073e 0x14444f685148a33)) (q (w 0x14641cf8b9f0a4a 0x145627d83a30102 0x6c42ef84471d29 0x2041d183a502fa) (w 0x111c175862e888f 0x111e1d18375065a 0x111c1c185df0ac1 0x111e1d183750102))))))))) (q (q (q (q (q (q (q (q (w 0x1b7a28cc5df1d15 0x1b8c2ef85258c92 0x14540408519088e 0x2021bac3a306ea) (w 0x286c6d2444795c6 0xe8c1ba825b088e 0x111e1c18c4286eb 0x2041ba8ddd1001)) (q (w 0x374a103c515040e 0x96c1d18c570706 0xde42ef452f8102 0x2041d182070a5e) (w 0x86428c420786ea 0x1b8a10cc0810a2a 0x286c22543758a4a 0x81c6dd83750432))) (q (q (w 0x86628a83a30102 0x112c0c98ae11d15 0x8641bd84b106ea 0x2041038dbb0a2a) (w 0x64e1d18a1b0746 0x3a2c1c18a350ac1 0x343c25842198746 0x86628a83a30432)) (q (w 0x177c50a83670495 0x8641ba424b96aa 0x145410381930496 0x64e040825b0746) (w 0x64e0c98a090745 0x18a428582130749 0x64c04083a30b0a 0xdec2a8850a840f)))) (q (q (q (w 0x17b4103863106f2 0x2d3c30e86bf0bde 0x81e1d183230326 0x64c17283ef05f5) (w 0x6a40d9817d0706 0xe8c54a83a3040e 0x186407e8ab4840f 0xe8c63486350c66)) (q (w 0xe8c1cb8c7e81fb 0x142c1bc8c208433 0x31a42c182190a7a 0xe0c17282c501fa) (w 0x1afc0408c0d0086 0x86612d83a30326 0x17b42f88b8b0a15 0x3f410c8547076e))) (q (q (w 0x30346348043058a 0xe0c172808104b6 0x3f60c983a30d7e 0x18744dd831b0a15) (w 0x64c04083a31716 0x178447d80428433 0x3f42b381eb0432 0x1afc17282fb01da)) (q (w 0xfac1d183830c6a 0x10a07ec193040e 0x2ca40d042079092 0x192c318421982fa) (w 0x2042be83a31b76 0x92e0c980fd1142 0x64c07e85df1141 0xd9c72b42e58102))))) (q (q (q (q (w 0x20412d83a305ca 0xb960c980fd1142 0x18d46ca8abd13ad 0x2284040857d0c6e) (w 0x64c07e88cd03d6 0x92c17285030746 0x64c07e88a10bbe 0x1b6464840818102)) (q (w 0xe8c0408eda81fb 0x2f20c9c6470103 0x2c00380e91066 0xb964c580428497) (w 0xbee51e86630e71 0x85c0954367999a 0x1dda1bacabb0ab6 0x2943bb43a3906e))) (q (q (w 0xf661ec86ce814b 0xfae35c818d0efd 0x1a8a1f7c08112c9 0x1b12225c6a70312) (w 0x67e225819f031a 0x10960bc842514cd 0x2252225c08111c1 0xa9c5d544b18102)) (q (w 0x31a46898c728a17 0x14562858c5d10de 0x14540468d1310fd 0x2eac1568bc28a33) (w 0x142c28a808d0a32 0x176460144118822 0x145650f871c8a17 0x10a243c4870085)))) (q (q (q (w 0x179402142cd859a 0x14962f480428a33 0x10a297c5d10085 0x174c02145458b9e) (w 0x143628680428aa3 0x10a2adc5b90be9 0x16e428945619066 0x15962e480428a27)) (q (w 0xe3a1cac0810729 0x16e416a438f8102 0x13d604084f485ab 0x10a278c08109e1) (w 0x179c02145678bc2 0x16de04086128b57 0x18422dfc0810c29 0x11f402145c98102))) (q (q (w 0x1206240804288fb 0x10a247c5b9091d 0x122c021448d891a 0x172e2e680428917) (w 0x10a169c5b905a5 0x2041c845cd8bc6 0x173e2dc88888723 0x258a2e8c9810085)) (q (w 0x16e428845d38b72 0x176e4d880428a23 0x29b22eeca310085 0x295402145e18102) (w 0x179655880428bc7 0x10a2f3c5b915c9 0x1ff402145e99626 0x17ce53980428be3)))))) (q (q (q (q (q (w 0x10a2faca3f0085 0x2c44021460b931e 0x184e3f080428c23 0x2c8a30ac5b9168d) (w 0x16e459a46338b72 0x18de2dc8b948c6b 0x10a31fc081102d 0x121402144eb89d6)) (q (w 0x191e4a78042890b 0x10a324c8e70085 0x2e24021464b9442 0x1a2e44780428c9f) (w 0x10a351c0811545 0x2f7c02146bf98be 0x1b1e58b80428d87 0x10a365c8c30085))) (q (q (w 0x26b402146d99952 0x1bce52c80428dc3 0x10a37ec9510085 0x3034021471b910a) (w 0x1cde3a480428e3f 0x224239dcced0085 0x16402147418102 0x1d1e69d804280b3)) (q (w 0x261a19cc5b90671 0x16e467a47498102 0x1d6e2dc8c4e8eaf 0x38823b8c9c70085) (w 0x38ec02147858b72 0x1e9e2dc8aa48f2f 0x39aa3dac5b91b51 0x16e46eb47bf8b72)))) (q (q (q (w 0x139e04084e68f93 0x10a26ac4d50085 0x20475f47d19c32 0x1f6e6a780428faf) (w 0x6a31cc6390085 0x204310401b8102 0x1f7e40180428c43 0x10a3f0c8990085)) (q (w 0x20435a47ef9a26 0x1fc604089388d6b 0x10a3fccbcd0085 0x186c021458b8b16) (w 0x1b562dc86d48c37 0x2de2226c44d0085 0x16e405e47fd8b72 0x20064cd8042817b))) (q (q (w 0x10a350c6a10085 0x16e450647ff8ffe 0x95612a80429007 0x10a404ca2d0085) (w 0x285402147fb8ff6 0x129625280429027 0x1e6a40bcc1f0085 0x2044bc479b8102)) (q (w 0x20de69280429067 0x10a01bc5b9006d 0xb3c021483d907a 0x11962328042859f) (w 0x10a339c6730085 0xa402140d781ae 0x211e0408ef28053 0x10a040c0810661))))) (q (q (q (q (w 0x114c02143318942 0x1286585804288a7 0x28e2424c9270085 0x128c021484f8b72) (w 0x16e62dc86448947 0x10a322ca330085 0x2b6c0214245848a 0x2016402804290e3)) (q (w 0x1aba021cc1d0085 0x206c3b74885997a 0x17fe2ff81929113 0x64a447ce1d0325) (w 0xa640064891817a 0x166c3b64299853e 0x1f240c948958ec6 0x227e66581929133))) (q (q (w 0x3f2450c59d069d 0x1e447c48c3836e 0x233633381929197 0x238637c81850e2d) (w 0x272a473c8d90325 0x1f44243840f0ff6 0x23e60718c32881f 0x48a055c0ab0a01)) (q (w 0x35a40c9450191f2 0x241e41d817491f3 0xb42207c40f09ed 0x2466170862f068e) (w 0xc5448fc2371b55 0x27a493c60304aa 0x66c269812d0d52 0x1f4405983790b8a)))) (q (q (q (w 0x265427782f10836 0x18c41268b090cfa 0x64a0cdc5890bc6 0x69470e493385ee) (w 0x144449781931273 0xc5449d824705ee 0x66c49385890c62 0xc5627d8766848f)) (q (w 0xe440cec17d033a 0x249e3af86eb0ea2 0xe44649816b013d 0x2ff41ac88e9049a) (w 0x4cc38e416b8336 0x23a40b5830f1ac6 0x91c5fe837f06b2 0x17642e4416b8336))) (q (q (w 0x1bb4693809e9277 0xdfc1ac8d8b02d6 0x249c0cd8bfd049a 0xdfc1b783591b16) (w 0x2ca04fc24717fa 0x320c0c9416b953a 0x1e1c0cc86fe848f 0xdfe2cd81928333)) (q (w 0x324a493cb0715f9 0x1694093494f861e 0x32bc64b8706824f 0x22840c9495183c6) (w 0x258e18785c892af 0x4aa4b2c7510721 0x324b5c5ad006a 0x424b6c319063e))))))) (q (q (q (q (q (q (w 0x1c524bcc861031e 0x26060f181eb165a 0x29e24c3c8470e31 0x165c225498b800a) (w 0xe144cdc34f131f 0x21424cec7850f7a 0x68c0ca49a58b2e 0x65461e877a832b)) (q (w 0x65c388419587b2 0xf6605e844a8347 0x26761c181851339 0x3b6c4d6c625131d) (w 0xe0c4ce86eb0df6 0x261e3da8986933b 0x26c13e852b0871 0x138c24a8c3a8a57))) (q (q (w 0x3443704495887e 0x138e32480d188d2 0xeda324c0cf0dc1 0x2c842be85e3124e) (w 0x15f42ee49278a1a 0x271e2ca8b689363 0x1e7201dc03b0241 0xbac56249d596d2)) (q (w 0xa6c4ebccc71446 0x19343d4429b8542 0xa845148c7293b7 0x16440c949f190d6) (w 0x1d063a0834e93e7 0x64a4fdc5930325 0x12f42d44a018b32 0xe1422345a9861e)))) (q (q (q (w 0x28362ca84b0888f 0x1ee2508ce4910c1 0x12041db486390c6 0x24143fb8513138a) (w 0x285601385371246 0x16e02d806502c1 0x1961a788a11c29 0x241250ec1910f05)) (q (w 0xbc491866708b2 0x22442404a1f804e 0xbc491890510ce 0x42450f8829004e) (w 0xbc0168a1501a6 0x187250fc0d30212 0x219c27d84990232 0x4160828a1f09ee))) (q (q (w 0x123c1d981a508e5 0x9c3fb8105120a 0x4660698109005e 0x2f408c845d1199) (w 0x9c6b489051246 0x4660698109005e 0xaaa0d2c9850e2d 0x24d43bd41198232)) (q (w 0x3a42e58a8688e7 0x120427786670326 0xbc49189050fee 0x35a40698109004e) (w 0x1d041c3852a926b 0x24d42e9862b0d3e 0x2414491802d0166 0x34c0848027005e))))) (q (q (q (q (w 0x1f6408987ba8a57 0x2cc23a80eb0a56 0x414013802f1246 0x4646b480d30212) (w 0x424017802d142a 0x25e433d410581a6 0x1c1c0c586cc8233 0x174e30789228a57)) (q (w 0x183e0e681d10af1 0x248c20080270ba6 0x174e08284ad01a6 0x39242e383831571) (w 0x218434081790a0a 0x1e4013869d0cf6 0x2f4069847501d6 0x2b0c21c869f8c06))) (q (q (w 0x174c24385130baa 0x112a3a0c105095a 0x397c3a088a311b2 0x121c05e847b095a) (w 0x23323a0c5d3020a 0x180c05e85131586 0x174c3a084030baa 0x1a0a49ac105090e)) (q (w 0x13bc482843712f2 0x12b406980eb126a 0x4143a0840308f6 0x204434f84368d07) (w 0x2b0c23d84ad0d06 0x144c3a084030baa 0x1a0e08284870ba6 0x259c2e085d9150d)))) (q (q (q (w 0x19ec38a8027118a 0x175456186030d06 0x1d041fb8403076e 0x121c23d80bd0a26) (w 0x174c08280d308ea 0x5f402d8ccc8b83 0x1c8c282894480b7 0x1aea2e9c69d0d02)) (q (w 0xf6c4d146818f36 0x217c687868e8d07 0x440bc818d0302 0x1e40138097188e) (w 0x1a3e2e080d301d6 0x1a3c34fce9b086d 0x1a3e2e08105095a 0x9c081854b0139))) (q (q (w 0x12b4069868f0d3e 0x1ba204ec5c1020a 0x170404e84ad1d36 0x26434f40d3820a) (w 0x12b42e0809d01a6 0x243c074409d820a 0x12b425580b281a7 0x41623a80eb0772)) (q (w 0x170607482e105a1 0x274201814109ad 0x6a41088d348d1f 0x84600281030236) (w 0x1b403483850571 0x8446f18b2502be 0x1408181a90236 0x4ac47e896c8423)))))) (q (q (q (q (q (w 0x1408181a90422 0x144c4c588568423 0x1b40b242b9869e 0x36bc15c469f8352) (w 0xe0c269800507fe 0xa7413f80e30db2 0x45c1d280e1001a 0xa741a78bab0352)) (q (w 0xe9434f800d103e 0x45c34781a90212 0x14081821101c2 0xa7634181928423) (w 0x3b6a108c37b0421 0x50410842b9996e 0xc7c1578d348423 0x11c615468f8352))) (q (q (w 0xec402b469f800a 0xaa400680e10d3e 0x2c940d48de30566 0x1b40a0815e80af) (w 0x2c9402b811712da 0x40c0d482110d1e 0xdc0c94057800a 0xe0c420846900db)) (q (w 0x1cb41a785a303a2 0x40419186970bfa 0x2ff208bc38500ae 0x4242d6821186ee) (w 0x2b0c3644117822e 0x365c62c8c570212 0xc6418280eb0012 0x1a7e08081d68d1f)))) (q (q (q (w 0xe141a782110d1d 0xacc2314117822e 0x8dc0c941ad835a 0x118e4f987bc8423) (w 0x2a4c23c468f8f76 0x24842558491018e 0x5d4026808b077a 0x168468e40c782f2)) (q (w 0x381a23cc34f1142 0x1b263c5849181f2 0xea41a788a1128d 0x1d842ae899f075a) (w 0x1c2c07c88c08dd3 0x297404e89528e83 0xe0c1c286e890af 0x109c4c485628dd3))) (q (q (w 0xea41d38387133e 0x1e62460c59b0aba 0x2842bd8d2914be 0x10b421385630876) (w 0x1dd42ae83a9074e 0xbe2050c59b0dd2 0x2844cf80e90596 0x230413f82a50d62)) (q (w 0x22e438540a18aba 0xbe61a783a9074e 0x1e2a050c7890142 0x158e304842d90ae) (w 0x1d022bdc8570d91 0x28421680a10ac6 0x10b609e81628143 0x1ac2374c46b151d))))) (q (q (q (q (w 0x1b4407e86e9098e 0x3b043b044c79a62 0x1ba603f8181070e 0x1ac423582a50505) (w 0x1e4c26386ef0dd2 0xa6c5fd44c78142 0x1aac531429b8afa 0x14e447889628dd3)) (q (w 0x1e62377c57d0b66 0xe143ba829b0dd2 0x1dd2050c0a10f26 0x1e340508191070a) (w 0x158c2bd40a1898e 0x28605087890537 0x2512263c3870ec1 0xeae1d583ad0c4a))) (q (q (w 0x1e241d483a71171 0x1c2c050874d0536 0xa6e243880a8143 0x1e4430384910e15) (w 0x2a12248c78b0142 0x1ba42f1884305e2 0x64c17b87990afa 0x1dd405087910c0e)) (q (w 0x39da2bdc387070a 0x25dc3a0c6e1025a 0x63442184ef08fa 0x167c3c480310d62) (w 0x2843c885390af6 0xe1c1c287750e16 0x2dc4259447d8922 0xa6c52b87888af7)))) (q (q (q (w 0xeb41d3849108fa 0x11f605087910c0e 0x11f43c886070755 0x1d8223ec4c70142) (w 0x14e449d43ab8756 0x11f4276874c8923 0x1e4430383ad074e 0xe9c276447d8142)) (q (w 0x1e4430384ed875a 0x1d863f9874c8d63 0x28043f9c387133d 0x1e4c05087910c0e) (w 0x1e4c2cc876108fa 0x2843c8860708fa 0x18ba050c3ad074e 0x1fac3cc447d8c36))) (q (q (w 0x2f41a3847c8ec3 0x1c2a23ec55d01d2 0x165c136830102de 0xc3c0508795051a) (w 0x165c23e81929183 0x1e3223ec0a10f2a 0x1dd4385819109f6 0x215c3c448f182fa)) (q (w 0x23c43858ee711fb 0x1e443ba80a10f2a 0x11f4304878b0c0e 0x22e447e86c888fb) (w 0x13b43c883a9074e 0x23c63a6870b0c06 0x1c7a276c4ed0f21 0x1d3423e879311e2)))))))) (q (q (q (q (q (q (q (w 0x23f631d874d09da 0x1e541d683a70fd5 0xb742e447eb8142 0x7943fc865b0a72) (w 0x796394878f03c6 0x19b40f288c10e99 0xcb40008241044e 0x1e4c3f58791061e)) (q (w 0x43c36840018e9a 0x41415e812905fe 0x16fc2ec87710a5e 0x2aec0be850d0b92) (w 0x9c43fc8aad0a72 0x165c000826903c6 0xc3c0508795051a 0x1e643f587910a1a))) (q (q (w 0xa341c787930e9a 0x1e6418780a10f2a 0x1e6418783950e9a 0x1dd4146863b11fa) (w 0x1d3423e80a10f2a 0x211c3a6400191e2 0x9c2082c0a10f2a 0x30a41eb810f83e6)) (q (w 0x2e9411a822f039a 0x182c2fa82cf076e 0x18243cc878b0c96 0x1e4c28681050bfa) (w 0x11f447880010d62 0x1c2a000c3830e9a 0x1e2c30481058d92 0x42b1868283cb)))) (q (q (q (w 0x13b2000c2f90f12 0x1c2c00086c910ae 0x63a682f90f12 0xbdc3b04227870e) (w 0x1e544fd8790845f 0xeb41d3822f0142 0x89c05087950f22 0x431284c6845f)) (q (w 0xe1c27181e4846b 0x8d43f980010a1a 0x1e4a0f2c001045e 0x89c1d5423593e6) (w 0x14342718104844f 0x41178227070e 0x2843ca81e5046a 0x215c3f28788820b))) (q (q (w 0x2843ca83a9074e 0x18243c586070f22 0xf2c43840a1820a 0x1e342f28613070e) (w 0x1e443cc878b0142 0x181c30185fd0c12 0x1342000c001020a 0x13da050c3fd11e6)) (q (w 0xbc42da410588c2 0x23cc2a1853483cb 0x283c1eb8a7b0baa 0x8be0c48eb0844f) (w 0x13c211ac691141d 0x29ec28842698316 0x134c46d8148859f 0x30c4c1851085bb))))) (q (q (q (q (w 0x2f41a78d9f0802 0x2d217cc0790c4a 0xf3401c803304ea 0x179c391883918a6) (w 0x189423d848911e6 0x12cc401803705ee 0x1004720807f0d5a 0x1c1c01b82f905ba)) (q (w 0xe603c8625017a 0xf34396808d0cf5 0x3a4425988f3096a 0xff401c8387069e) (w 0x6f205ac0bd0802 0x1e45d5824f0706 0xe3e3068c7484eb 0xe9e42c808d1285))) (q (q (w 0x134a127c1bd049d 0x2f405a857906a6 0x252430782cf0072 0xe605e8039016a) (w 0x1cb205ac9490c1d 0x1004748867b0e9e 0x9a205ac0bd016a 0x33c26842698992)) (q (w 0x2d431287230912 0x187c1d340b58072 0x11b405883ed056e 0x2eac03c8275037a) (w 0x9d651e8bbd00ee 0x2f8215bc47b08c1 0x1c27b846108f6 0xe9e17082d4859f)))) (q (q (q (w 0xbc491802104e9 0x2f41c3834f00f2 0xe405a81010286 0xea4571855e8753) (w 0xb3c1c181bd0162 0x248c1c3834f1756 0x840808079005e 0x1dc05e80b50072)) (q (w 0x1de05e8b5d0286 0x6f605e85831a11 0x9d203bc35300ee 0x404010824f05e2) (w 0x248c1c3834f1756 0x8f403c8039005e 0x2d405e8077135e 0x4141b783710706))) (q (q (w 0x248c1c3834f1756 0x8f403c80bd005e 0x8601c8077016a 0x18c458e83a706ad) (w 0x248c00384d30042 0x1e405e8039005e 0x3a7a010c0b500ee 0x9a203bc0010262)) (q (w 0x1d9a098c0011a0a 0xf7c03b8131020a 0x26bc03f83b70d5a 0x37e472086eb047a) (w 0x1da401b8af90e0e 0x8417b8e290e42 0x4c01781011246 0x189405e8039016a)))))) (q (q (q (q (q (w 0xadc418402180f2 0x5d2017c00b09ee 0x196c68b8655025e 0xe541218361052a) (w 0x39040c1808b14c6 0x260c7118d790ea2 0x15dc288857d070a 0x1c1c17c823319ba)) (q (w 0x84203804b00f2 0x1c8417b8e29017a 0x189401b86eb0ed2 0x2f40108b270002) (w 0xe624581cc8043 0x174203bc3830f05 0x11fc06d40b58802 0x41622e8a8c81b7))) (q (q (w 0xc0c657804d0ea5 0x4be00086a9153a 0x1b3c35781870e11 0x1cfc0594131833e) (w 0x14ba0c3c3b907a2 0x3a428687f90922 0xbfc18082bd03c6 0x29ec01c419f8bfa)) (q (w 0x18445d280670966 0x14342f48a9f0b06 0x93e12d80808073 0x2ca134c2610729) (w 0x5e407580f912a6 0x23fc184826904eb 0x1c62134c24f0716 0x1dc215bc6df0312)))) (q (q (q (w 0x2abc0c942cf8a4a 0xe9e302852085f3 0x2c521d4c0010775 0x2edc0ba43ab9686) (w 0x293c748868c875b 0x1224593868c8777 0xf5c13843bb8776 0x1a321efca7b005a)) (q (w 0xe42230c145028e 0x1eca236c7831112 0x19a43c1447d8d52 0x4f437d8719070a) (w 0x5143b782c51c46 0x1f5407488e488ff 0x35409688e901ae 0x4f40a288890ede))) (q (q (w 0x2b742bc4491869e 0x4b433387e70802 0x5143b782c51c46 0x514711844b0a22) (w 0x4b4324847c898f 0x1af223ec4c70e32 0x6140c087bd0cc6 0x60637d87191c02)) (q (w 0x3b6a23ec13d08fa 0x3b043d98a7513a6 0x1c64096817501f2 0x60437d81450ede) (w 0xd02263c47d027a 0x1dbc0ba846d05e6 0x11fc06b80e91112 0x35409684c70922))))) (q (q (q (q (w 0x60423e8719028a 0x123426840d5827a 0x27820a2c0d50c06 0x1342179c6fb0302) (w 0x11f6246846d81aa 0x11fe488842109e9 0x124671181450325 0x602179c2f30e31)) (q (w 0x274c54e44c79816 0xd3c3d984ed8e32 0x11f406a85b9070e 0x1e12580070776) (w 0x3e41a78cf30ae1 0x1c24487b30e32 0x602003c24b070e 0x3bc2003c0071566))) (q (q (w 0x64403b43bb8b46 0x2bcc6e540778e32 0x11f471181450016 0x514473452188ea) (w 0x25da29ac47d1c46 0xb1406a85350a42 0x1f3a290c47d0ede 0x28243de45338a66)) (q (w 0x1ecc54e8675031e 0x14d635e87190912 0x1af429a84c50dbd 0x12243d9871901f2) (w 0x30dc3d58666898b 0x35424184c5012e 0xc0c1f6896e898b 0xfdc1db83c7086e)))) (q (q (q (w 0x30dc289866709a6 0x11f40a284c500f2 0x35438c80f90906 0x14ca262c4890f66) (w 0x10dc28281e307da 0x12ac1dc85c70606 0x1ecc23a814501f2 0x3a43ea87190912)) (q (w 0x35461b851301b2 0x120c1fb83b708fa 0xb141c3876e81b3 0x11f403c80d907ef) (w 0x134a282c0d509a6 0x11f206cc0d501b2 0x64a06cc0d907ee 0x1dbc71182c5098a))) (q (q (w 0x19d21fbc47d028a 0x25c1fb8a9d0706 0x1ecc38c850501b2 0xe0c52840978912) (w 0x1c645488c3711b2 0x36604b834f01aa 0x3e40bc881d0955 0x152c3de43f788ea)) (q (w 0x1c641fb8077056e 0x51440883830f06 0x36424487b30906 0x1dc04b852080ef) (w 0x12ca03bc0d509a2 0x131c276409781fe 0x1ecc1c3834f00ee 0x5f40b1818081b3))))))) (q (q (q (q (w 0x1ecc06c80cd09da 0x1dc06a8387069e 0x12cc2638e1a819b 0x1c641a780cd0912) (w 0x33603b87a5070e 0xedc0728dbf0dbd 0xe1c1a787b30c6a 0x156c6b787190302)) (q (w 0x1c1b8836f06d6 0x1dc3d2847d0496 0x11b42418489019a 0x1e940a283bb0326) (w 0x11f4248800780ee 0x2ae0558500819b 0x94c055841309a5 0x3740d5816302c2))) (q (q (w 0x1dbc06a82f31106 0x7043c140ab800e 0x36616284fb0362 0x1b7c06c81810759) (w 0x1dbc0a280f90156 0x1ecc38c847d000e 0x62c23f883e8157 0x1e9436f852901de)) (q (w 0x3663de87b30e32 0x51626886351365 0x186417589f91add 0x3540a285470c3e) (w 0x1dc3f3886b08fa 0x1bec03b87e71582 0x1dbc3de8e2709c2 0x1e3d980f9000e)))) (q (w 0x5860bc842309e9 0x12a20e0c0f90322 0x94e07c84f5083e 0x1c0e083850f05) (w 0x1ef43d987190f4a 0xd3c23e80ab01b2 0x1e03b80cd196e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,14647012050793696149510),(3,131955757834352),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,14362820694),(13,18278913346430690420807794767205490702),(15,515043509127709532471063355532),(16,118205755318287),(20,1058451475145834560),(21,12886147105),(23,8302003209354234437771),(24,1085481322133446801),(27,102265118482547),(28,1058472920454709362),(29,55616823422429918951276679),(33,136901345615986),(34,128654806835287),(36,1237139),(39,129207784562827),(40,14362542103),(42,1058464123825021063),(43,869281049879920779),(44,113257348980766),(45,8265055681309284851745),(47,302093943761077183414962348064),(50,8633859932003519160335),(54,837755850273480814),(58,123709018054809),(59,131955288072304),(61,132506923442383),(64,1080990366084055158),(67,463914196288266251),(71,1008924524231794712),(72,127006882013353),(73,35738154688537),(75,118211594100883),(78,14161666199),(79,1974445),(80,1058464123556790426),(81,1622788381256230504685617648197649),(82,67707446821752297753010198),(89,1753174),(90,1058464123824849010),(94,15704481907),(95,614076293533231804942513602591),(96,1040449725315334291),(97,1058470171139063982),(98,282270278373146871828672757766),(99,19608425387564270560007258854912155670),(100,117657878831238),(101,1040449725517127703),(102,131951261253742),(104,124259243548786),(105,1053909940689109014),(106,131951798411376),(107,1058472916428152946),(108,72543814282106352517931120),(109,64987621918987124745617555),(114,136902687924377),(115,1013428126544494616),(116,15704932475),(120,545000431936913433),(122,531472588745261075),(126,123705258926103),(130,1085485721588998279),(131,508960090381475872),(135,8671010155020405497970),(136,7932964726946336424000),(137,4464643543925894299670),(138,355810211166109718),(139,596745436432401696690921463954),(140,8264798949741574537249),(143,111056513138719),(147,70426718083504490834690182),(151,2393606609856130746813567616598022),(152,105563317993505),(162,8670933594925245292659),(166,1035907082286850064),(168,842216563175317526),(170,128657222721642),(173,129206509445262),(176,33551270559016459316748310),(179,16711852220),(181,117649891909646),(185,8892389103253648261258),(186,17594266632214),(187,17594266632206),(188,17594266599438),(189,17044175241230),(192,131951865233441),(195,1040445326731444255),(201,8188248174),(202,1008911880117485601),(203,85772108308513),(204,1116998271174115361),(205,16174653554),(206,837705268711399453),(207,8522949771336083767318),(208,123155504037921),(209,1008892088638775326),(210,8633724803119682158614),(211,381321199654822347972240957467),(214,8892253987565024190600),(215,123709286490257),(218,63472664173795650820104206),(222,112711351361651),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,14905419600110310195234),(234,92918531571846),(235,95117554827398),(236,99515601338502),(240,194621209362531),(242,1085497266796888209),(243,56628070441002),(246,10847144907794660253702),(247,56826413324833400894414988),(248,64983821448313937288486929),(250,1040455772226838663),(251,95668787273862),(252,126455515512999),(253,7416298266895443984529),(255,224307486441571),(258,4353927053985890902057),(259,136903291977842),(262,9150666051479267893455),(264,132499339329595),(266,102158585702495751690698770),(268,72846045642424524179963937),(269,4538444040915219013657),(274,132506923434153),(275,8892371093253117788295),(276,94015156781103),(279,355820107844542489),(280,1121509569798824014),(282,118211191447687),(283,16174211131),(284,1053937981860438154),(285,1053944578930204810),(286,14430150810),(290,132506252402802),(291,1053968764830138415),(292,129206576603278),(293,128655411011707),(295,1080990362594361391),(296,123709487775768),(297,292187400541908765736710701087),(298,16711524466),(302,8855301913587168927808),(308,41210936160181321316501486498067251231),(312,1058472919313989746),(313,62569475050789542951002254),(314,1040445315523797006),(315,72846340961487381704859846),(316,8854729920145843814430),(321,132506923434160),(327,549504033443586098),(328,968390482009923719),(329,14094409915),(332,810745251450986635),(333,129207046365298),(334,126456320442478),(341,2039922),(348,131955221340271),(349,1080969475833340048),(353,549916578125628597215060713394414268252194),(355,463924643528040495),(357,128655411290235),(358,99517816004722),(359,1058472920119418994),(360,102266662445202),(361,102266662445171),(362,98968060182643),(366,111063157932170),(368,1482931),(369,1013423729169260689),(370,118207567519858),(372,815239503753166984),(374,1080992567725285580),(376,132505379938449),(378,118211661430963),(379,16711630971),(380,8634004073580612993088),(381,123707944304673),(388,67078129041473),(394,102265319587898),(398,136904970092658),(404,136352328261805),(405,136351858401432),(407,8560329705974331482318),(408,75264155635162102235725938),(409,1035951069798907937),(412,136353804116083),(414,123158188458017),(421,968369037439525002),(422,1085497268072161425),(423,1425454),(426,116010960453811),(429,8634112177563386011744),(430,693619219707387926),(434,9187577554025263587538),(435,12886179873),(442,74962256302711064495333524),(447,67078129016911),(454,1085494517279621265),(455,8486430071507879518223),(456,35738154893344),(457,1067469673812541582),(458,35737886392352),(462,129206643695786),(464,8301904116418535981072),(465,7600923335263932129311),(467,4058752127208774098982),(468,2028456387322359838346022978994186),(469,1040449724912812182),(471,8892375605649107108009),(480,12027736546106405347334),(481,12027736550504451858438),(484,1053947878404218944),(492,15704416366),(493,15436013627),(495,1058472920454586482),(498,14905446625006609326090),(501,8486367044206531452959),(503,67078129066063),(508,869298643206906003),(509,1085494517749588166),(514,1062978718636040331),(516,136905372590272),(517,1121523863450353816),(519,123709488218226),(520,7600927850411183169551),(525,8265082710607321956496),(530,2393599185239316608915134063304726),(531,495439944778072134),(532,495439944778072078),(533,495439944778039310),(534,846764701413179539),(535,1080969466973904926),(536,8744815161659289624774),(537,553999935684001830),(546,941363929933275206),(547,1062978719843885228),(548,8375353294700285845542),(549,8188223598),(550,128657961640050),(553,1121514519010951282),(559,9150620972042955382814),(560,1080966725309087856),(561,8855446028775244783712),(562,41210936229533772057357261927011115072),(563,8855365002463449587776),(564,124259243802738),(567,914332989407846546),(568,56220806644775441016283158),(569,74961665822190993291083808),(572,95665162936350),(576,14295916658),(578,124259109658738),(579,14430134386),(581,118211661160562),(582,14161174642),(583,963886882650996851),(585,2028471242300489109506482273075206),(586,160632719458595809547941876949767212777506),(587,554009278982619168),(592,118211795402866),(593,1053966021890269298),(594,12953493618),(595,531473140380483606),(596,531473140380385302),(597,531472590289027094),(600,64878904459323),(603,118211594018951),(608,85221747982367),(609,4538444025521720516633),(611,1080979371840110625),(618,128657156325490),(622,53332152991769),(623,549504033309335631),(624,436881601528569878),(625,124259243868274),(626,74962256293718157952106630),(627,1116976274834063392),(629,968387732828217458),(630,8855364958482313109536),(631,132505379938511),(632,53332488683552),(633,15101231311),(634,53332220182560),(638,97863179329587),(643,16711688373),(644,194621209395299),(645,132506923270261),(646,129208120270962),(647,15705358563),(648,15436898419),(649,15705333875),(650,1116976276981882910),(652,136905640812658),(654,122406174417886809864421391),(655,1843233),(657,8855274878243026100282),(658,16443154546),(661,837753100084658209),(662,124807925784691),(663,134155586650226),(670,16711614645),(671,13282155690358707970088),(674,134155586912370),(677,123708950913169),(678,136905372819534),(679,124807254859944),(680,134154512908402),(684,9150670557827942711496),(685,1117027411990839411),(688,842271545871089778),(690,134705409843314),(691,16712114290),(694,8855365002462174257199),(697,1058470170803470504),(701,7933045760945316683802),(709,1121523863517569138),(722,128102769434758),(723,132506251952273),(724,302093943945616691093421170720),(725,16443416690),(726,869296444452053127),(728,211686776753045521),(731,545000433883217976),(733,8265006138964604706849),(735,545000433077911608),(736,128655343894651),(738,16174653597),(741,134704335839346),(742,136905641074802),(743,1116998268691046464),(744,118211057238130),(745,38884584291475454665116174380379824210),(746,116009685147786),(747,124258908258418),(749,14295449714),(750,16712040562),(751,16175161532),(752,8188182615),(753,15839436914),(754,123709488210034),(755,136355281272947),(756,124259244089458),(757,544988887064920095),(760,1058473471284658290),(761,124259109585010),(767,67077927714919),(778,8634040113378386083955),(779,113809051148334),(781,134702725226610),(784,35737349382169),(785,15704998011),(790,1085491219147604110),(793,117661972906099),(794,129206979240051),(795,1117021914432864371),(796,1040449725651320946),(799,63229301415995),(801,1117005970171084857),(802,129206912147570),(803,10537295986),(806,549505682912428097),(807,112163609067634),(808,508942495175139353),(809,1116998268892332096),(811,8486466158039661658246),(812,14499438098204019736582),(813,14315123789751604543522),(814,14942159955973048975366),(815,15089733908562725388294),(816,1008892088638775327),(817,15100747921),(819,131957100691567),(820,4501298320399858393117),(821,13892796555),(825,14295728242),(826,1080969473349779489),(827,391856600438267921),(829,80273610948638),(830,132505111339181),(831,14942313105852063088706),(832,8633724811920540033040),(833,15436562551),(835,12013895848),(837,136904365719666),(838,1080944184179867760),(839,8855491120846880030816),(843,1116972981198831736),(844,8855486617253091852491),(845,15771557918),(846,1053922586415644778),(847,7932879158553416450186),(848,14295646322),(849,64878568890427),(852,47830903545882),(853,16175161405),(858,292766415130451997),(863,14429511794),(865,136905036890226),(867,124256962101362),(869,1017928976990093426),(874,132506386399347),(876,14429667442),(880,14429634674),(883,1008859095236821014),(884,1085496710933258272),(887,8892389086205580329025),(889,124257364779122),(894,16711647346),(897,508942495175229478),(898,78617161973782),(909,16711614578),(911,136904970133618),(913,837749804301860922),(915,954879131560116373),(918,927821796849270862),(919,67078330392679),(920,1080967826968477808),(922,1058472919917772935),(923,1058472919582457970),(924,105563586428961),(925,12550561906),(927,48384350666783),(928,968359139686481951),(929,15772434605),(931,1080988716816547951),(932,74962256289192566078259256),(933,9150422813657874776121),(936,1116998273186873401),(938,123615100291544634567647238),(939,136354877857907),(940,117269494144196338226946082),(941,9150688560678224183411),(942,132504909906065),(946,64078972100324597892792456),(956,8301899610619080089631),(962,1008908579367706720),(971,118211795632242),(973,67078129016879),(979,136355616759923),(981,1040448076047851662),(982,1035945575932190859),(983,8855491103254693986334),(986,102262836715550),(987,211686226661654545),(991,71032029692171177501450355),(996,16643973235),(1000,14430060658),(1003,433330397450941084114325069846),(1005,1121525511442636914),(1007,136904365981810),(1008,16712007794),(1009,1080969473349263407),(1011,131956832059503),(1012,113813011112078),(1014,131956831797359),(1015,136902151151730),(1016,292766415130460189),(1018,9150621011627119288416),(1019,113813212414094),(1020,1058473471284396146),(1021,15772344434),(1022,117661637386355),(1023,1121520566325100658),(1024,136905372786802),(1025,112712425103475),(1026,129754990026866),(1027,614082942625356764696279244815),(1028,136901278662770),(1029,15772303567),(1030,9150666051479267770566),(1031,927847086555775009),(1032,116562259992721),(1033,8892389113149185663090),(1034,1117015865776078881),(1035,12147990642),(1036,4464643552723061112888),(1037,8855301932278463569979),(1039,869298093518168209),(1040,118210990121095),(1041,136354878636151),(1042,1085494517682217105),(1043,1085496717242679497),(1044,16644751479),(1045,16644882551),(1046,481917598943272974),(1047,123158188392481),(1048,115461204443282),(1049,1117015861078376544),(1050,1013423728900579470),(1051,16711491698),(1053,15772278811),(1054,6862796847897752903769),(1055,53328394526734),(1056,102266997989522),(1057,132506923630800),(1058,914316493377355804),(1059,67078129066031),(1060,8265109733854554488946),(1061,132506923581642),(1062,103914385440826),(1063,116010557792371),(1064,12952387614),(1065,123157047607329),(1066,103914385440798),(1067,15503909071),(1069,86322065752122),(1070,115450868654102),(1071,864771402066083904),(1072,1008886590141939808),(1073,1053968771675185248),(1074,13893214362),(1075,123709286916303),(1076,8301989711202151415872),(1077,131957100494959),(1078,247607957310045204831870730246),(1079,136353267245134),(1081,14362271774),(1082,1117025214175510701),(1083,508933149326360590),(1084,1117015865775882297),(1085,1117015867252465760),(1086,1117010367815278650),(1087,16643973150),(1088,131955220668446),(1090,1116998270368292880),(1091,98416425255046),(1093,136352327721024),(1094,136354475204704),(1095,1053968770467315830),(1096,128650780237934),(1097,549499634859982883),(1098,1053955574985515066),(1099,968388282987126926),(1100,136347630067822),(1101,9187577553474702426318),(1102,116004383023135),(1103,1053955570690605103),(1104,11677851755),(1105,932356186829086859),(1106,75264524642109967228846280),(1107,1085494517078286505),(1108,851247403742085146),(1109,83021047201842),(1110,360331405596942367),(1111,1085497266461343889),(1112,14094532747),(1113,131957099716638),(1114,126457662529566),(1115,128656685785118),(1116,355825057190502431),(1117,927847083804196911),(1118,14429577351),(1119,15705194635),(1121,1013416029835223063),(1122,1053905541636317214),(1123,136905372303390),(1124,35736208482318),(1125,113812741693455),(1126,1080992568865407094),(1127,56628003291150),(1128,136352327213086),(1129,9150670557827942449320),(1130,47832514314271),(1131,1035930179346415643),(1132,131957100232815),(1133,1654931),(1134,1053965469784858720),(1135,8892371089404626256008),(1136,1053928081825996833),(1137,1040445877024571527),(1140,63225945612314),(1141,6494024117452704669832),(1142,118211795796118),(1143,7084382987553988771984),(1145,118211661627592),(1146,968387732895285383),(1147,7674750867052342616200),(1148,126458199490670),(1149,531487981908049942),(1152,8486047245198789304350),(1153,1117021363334103097),(1155,1058459714033278998),(1156,66526292262937),(1157,531460492707962902),(1158,302093037177474018723880124459),(1159,98414209990678),(1160,517962341498273814),(1161,68008940267284168001929247),(1162,62870636581025026764054663),(1163,614090803521236679886690058296),(1164,16376029330),(1165,56628204658710),(1166,1040445326933483655),(1167,136355616604279),(1168,463919145969901590),(1169,129206509420686),(1170,72846488503903778604712080),(1171,132506923622514),(1172,56628070440974),(1173,35738154827808),(1174,72543813750604074475446304),(1175,132506923581610),(1176,9187559539075454533801),(1177,136901680873582),(1179,16376045725),(1180,1121528814071758959),(1182,16376537323),(1183,1040455772025503878),(1184,1117015863091470423),(1187,36876296263881447094837295),(1189,1080992565912526906),(1190,545000429453565977),(1191,544998781192986646),(1192,837761347630063672),(1194,9150670557278186627245),(1195,95665699864683),(1196,355820106770726929),(1197,549504033108009025),(1198,1933493),(1199,7785075503138874343474),(1200,8633941019887026421824),(1202,74960485203536582145425440),(1203,1085481323139809415),(1204,72542633375163836296192038),(1205,58337017197027276717432967),(1206,869296444452053131),(1208,436866758121570329),(1209,1044962122311000233),(1210,16175079631),(1211,129206710821018),(1213,14362001441),(1214,136352327991353),(1215,968390482010407062),(1216,1017924019858759710),(1217,1040449725315760270),(1219,8855274889790179631134),(1222,118211594117267),(1223,67077927739439),(1224,1008919579114192929),(1225,7084401006900703273116),(1226,132506252378321),(1227,968389382498336903),(1228,1013428127887089814),(1229,95665699840113),(1230,72543814187503270068756511),(1232,9187577559522016379086),(1233,126456320417850),(1234,106110456291358),(1235,8265082711157211136016),(1236,1080943079768596510),(1237,64986551913254707258335368),(1238,63229502382127),(1239,15772262554),(1240,136905372819570),(1242,553978492321464352),(1243,129206576603334),(1244,544992185599516697),(1245,16712106153),(1246,74960484874773808474751006),(1247,851278746333962378),(1248,1008919572671488015),(1249,74962256117989255153975326),(1250,127007620407462),(1251,64685132092550302399209561),(1252,1999021),(1253,128656954998988),(1254,391856601444909087),(1255,554655172828296330144885375112),(1256,62265288029301453409869856),(1257,1080977167783157775),(1258,8265105228602035347534),(1259,1121528813869957288),(1260,1053965470992777249),(1261,74961001424169410274902081),(1262,1121528813870252208),(1263,355801964828901393),(1264,265729972281516054),(1265,1117019165250486383),(1266,85772108693537),(1267,1040449725517127830),(1268,7600923345158597246998),(1269,1058459717724274719),(1270,15772434637),(1271,129207784562893),(1272,70729761316759426506784879),(1274,1117015867252736089),(1275,1080990367291924544),(1276,15772000413),(1278,55616491349509745386070151),(1279,1008919573678522415),(1281,123708950970513),(1282,70427603630808318149271692),(1283,7600923335263932358715),(1284,15101075609),(1285,78617229123610),(1286,531487985532264507),(1287,14430126215),(1288,8265006116423945207841),(1289,15772000427),(1291,136903225057464),(1292,8671005660219488985288),(1293,15101075601),(1294,8855301908088200896543),(1298,132506923376816),(1299,136904701657257),(1301,1040455772629491847),(1303,14094147731),(1309,64987437370481044064665735),(1312,1085496718316134569),(1313,4464634545523806445655),(1314,1040448076048294042),(1315,127008761233447),(1317,85771571437601),(1318,72544182802608279392100431),(1321,508942495779250208),(1325,98968060395688),(1327,1121528814205984976),(1329,66524816048160),(1330,38219199569457789008807764962986541190),(1331,4353868498943659786262),(1332,14430150858),(1333,436866758121570326),(1335,9150670554528199868616),(1336,16712007861),(1339,1121528813870399662),(1341,127008022642823),(1342,9150548944142778089522),(1343,103916332540050),(1344,16376029339),(1345,508942495175147545),(1347,134156526633164),(1348,544988887064903712),(1349,481941788937289775),(1351,123709018054801),(1354,16712081601),(1356,136355146293354),(1358,47830903545870),(1360,58034195013916011658469390),(1363,9187523450898834276434),(1364,8301755465740365455374),(1365,113812339654689),(1370,1044962122310992040),(1371,14428987415),(1373,136355549880457),(1375,4464621029226963460161),(1376,136904701190297),(1377,1040455773166624934),(1378,9187564043223227007144),(1380,15772262587),(1381,1040449725651321031),(1382,8523413693780991524998),(1383,129207784562858),(1384,126457662529583),(1385,8855274904080005603375),(1386,4353827965996922167366),(1387,1121528264315732168),(1388,115454559649823),(1391,85217989885983),(1393,16175161525),(1395,64080005226082965445083276),(1396,16376537293),(1399,15839273117),(1400,11031603344631304355874),(1401,8375371313497579864114),(1402,8597011493599558443158),(1404,102265051635847),(1407,1085494518957662409),(1408,1121523315976626377),(1409,1121523314097250473),(1414,127008022667399),(1415,468430991934480431),(1424,132506923581645),(1430,127008761258150),(1431,15839223963),(1432,508960090113040416),(1433,126458870554720),(1435,16175079636),(1437,1044962121573064870),(1445,64079857652130375701569672),(1447,136904768495769),(1448,481918149437308975),(1450,9150670557277851328681),(1452,9150449835258994450454),(1453,15772237997),(1454,15772115117),(1455,16376094901),(1458,1035941176878686272),(1459,8523413693231168536719),(1462,4058747614811778531342),(1463,15906521293),(1465,53199119357155448965939336),(1469,1058470171474780360),(1470,8744670988740275822634),(1471,136905305669845),(1473,136905037021384),(1475,1035951066040360999),(1478,14295728282),(1479,134705946730703),(1485,128656686456943),(1492,8634085150470546735193),(1493,113259361722383),(1494,355810211233259542),(1495,4169459592354651750414),(1496,48384350765087),(1498,927843788289327131),(1499,1080966175620202523),(1502,927847080649941007),(1504,837768498281513018),(1505,98967590600734),(1506,864790096045736000),(1507,8523413693231168536710),(1509,8486466157489234174016),(1511,1117025214175502509),(1513,129207784300717),(1517,224308023312483),(1518,136353603354803),(1522,1085466478122491934),(1524,13557276811),(1525,15771869323),(1527,932325396946477086),(1528,1085494518957547689),(1529,1085466478122246174),(1532,436884901741330463),(1533,1121528814205984944),(1536,2039989),(1537,134156593750204),(1538,136900741759006),(1541,14094393501),(1543,1121523315976298665),(1544,869298643206905886),(1545,6936750478822166659216),(1546,1085473625149415454),(1548,1121502422503882782),(1549,129208119345182),(1554,1117019164310954048),(1556,98967590625448),(1557,6789217058629136621704),(1560,72846488431799445993488416),(1561,123709286514833),(1562,1058469621383159953),(1563,15772278938),(1567,9150666051479267508390),(1574,8671005660219421343883),(1576,85222352937094),(1579,124806650757288),(1580,98967590600871),(1584,1080943078694838302),(1585,1035941169831927838),(1586,127001244287006),(1587,136904701313193),(1588,136904701386921),(1590,1053941280395296874),(1591,136905573703833),(1592,62266321312731442619433038),(1593,927840490828922958),(1594,1035941169227751463),(1595,128655343706227),(1596,16711590041),(1597,16174915772),(1598,132505379864764),(1600,136902889504952),(1601,128658296397871),(1603,9187564043226314031272),(1607,1085466478256726161),(1608,117657944973335),(1609,63225878478870),(1610,1008905284121591904),(1611,63225878478886),(1613,128658296463466),(1614,810742502202146832),(1615,1035926881885814886),(1616,544997681681260576),(1617,1117019159478525991),(1623,47832514215967),(1624,1226677109833320969141501487879933566155636742),(1625,869298093987987513),(1626,7600923297329841561632),(1627,131955220668463),(1633,355810761995763743),(1634,292759816382890001),(1635,136905372786872),(1637,128656685785135),(1638,123158188490785),(1639,1035911484024561697),(1641,118211594313880),(1643,136904701452472),(1645,737845512785097024938428432422),(1646,129207784300683),(1649,129758144053387),(1652,1058460275534323857),(1653,114363102445583),(1655,1040445877024596103),(1656,1085496718316085393),(1657,15772278931),(1659,129206576603271),(1661,132505043869835),(1671,15101075613),(1675,14351864145615215845386),(1676,66523809308713),(1677,1085495067438227601),(1679,1085496718316142761),(1680,508942495779258400),(1681,123709018349725),(1684,66524815949856),(1685,123708951240849),(1686,136349911801884),(1687,4058540427786295001129),(1688,15100780697),(1690,869295894964732061),(1695,779210707002671249),(1696,7859033637662647066764),(1697,815239504021635225),(1698,927827845304074318),(1700,1085494517749383337),(1701,74961886858856304440893471),(1705,1085494515601842257),(1706,6789154008234084860039),(1707,508942496047685664),(1710,123708548259985),(1711,544992736026746945),(1713,1116978473857392668),(1715,9150395803062139101241),(1716,15436791927),(1717,810742502202245148),(1719,1080962878159519856),(1721,9187500967539676381337),(1722,927847086018904097),(1724,864793391291850816),(1725,98967926169768),(1728,6862891410292029530143),(1736,3578934080271934529558),(1737,36574359938868021761269782),(1738,124807523311784),(1740,123705595469969),(1741,1117021362931589240),(1742,128655343706142),(1743,927843781712404495),(1747,72544183180948034036293662),(1749,136351925067834),(1750,123155772473377),(1751,1058457524204880006),(1754,136355548946544),(1756,7084400999203316408384),(1757,1085496718316282025),(1758,62266542601536204991356950),(1762,869293696008462448),(1763,869295894763380881),(1769,8892389113697733558444),(1770,698111270704111638),(1775,15772164269),(1776,7121289975503831335057),(1779,8670987639219748421766),(1782,4464643554371925901368),(1783,355810761995796494),(1788,837753101829955608),(1791,1080990369439408224),(1793,67706967192906584519057504),(1797,9150593984536695742522),(1799,1035951073422860384),(1801,1053968769125048378),(1806,128658297176175),(1809,1080966173405634672),(1811,9150666047630171045977),(1812,1116994970424639603),(1814,1053965470590263392),(1816,1117024664419237999),(1819,968390482010366106),(1824,927843786075037774),(1825,85768417058849),(1826,1053965471932342368),(1827,1035933474257379361),(1828,7084207325725359611937),(1829,1053968769527701568),(1833,1085496717980680366),(1834,1085496712611577990),(1835,8892389113697934983342),(1836,1035941176476033082),(1840,128658296397854),(1842,7084401006901038776476),(1843,1098983874678390940),(1846,134151224402075),(1849,7932820613957418115208),(1853,1080977166776803358),(1856,869295895300407456),(1860,70727916309041694875312150),(1862,7859263322892843270280),(1867,15772303499),(1872,8892168412026620747834),(1873,1040455773166362759),(1874,85214298890254),(1875,355820106770759697),(1876,1080990361922691111),(1877,56220363630189743521914906),(1879,355810211233259546),(1880,355810211233259545),(1881,1117021364273741935),(1882,72543149586752627638919200),(1886,792729753094307879),(1890,950324398467506246),(1891,896281202939060246),(1894,950324398400258070),(1895,4353895519991332724758),(1896,83015275634702),(1901,1581102),(1907,35969712453515984150724639),(1908,136905372786901),(1910,8855486620552029077654),(1912,1531950),(1922,132502694854686),(1925,1121498023584948377),(1928,517961789863297055),(1930,1080966172868739123),(1931,693614821123940366),(1935,15100780689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354003848909a1 0x2ae23a8af2800f 0xa06ac0ff05c9 0x432e40038002) (w 0xade000865e8383 0x1962179c0010cfd 0x43aa43ad8002 0xfde0008cb08777)) (q (w 0x345a209c0010a39 0x4436441f8002 0x31600080c48847 0x125200dc0010035) (w 0x4063446d8002 0x31e66982068003 0x1e9438c84c702a1 0x1a3426b80eb0806))) (q (q (w 0x121c35f84610dc2 0x2643464207800e 0xc61c3803088c3 0x68a02bc00b00ad) (w 0x182407a41a38cc2 0x11f62cc85fe81eb 0x364a078c5fb01e1 0x180c3cd447f8bf2)) (q (w 0x10ae2ca842a8923 0x2fa24ac5fb0b51 0x21fc3d740bf8f92 0x131e34185d2898b) (w 0x1ce226bcaa10ebd 0x52280c82f0ef2 0x1d5c0c9450590ae 0x257453286308a3b)))) (q (q (q (w 0xe1c266847b0726 0x260c03183850282 0x134c04c80050806 0x32440ba43878806) (w 0x1aa43d74521939e 0x170426684810c02 0x10d4005862d10ce 0x100c04c83870166)) (q (w 0xe145558147025a 0x1ff42ee45298282 0x1fa42048ad7082a 0xe1c2018099086a) (w 0x11c2904533870a 0x13141c081db0652 0xe4c408895d0c62 0x170408484350fd2))) (q (q (w 0x11c1da82ec808f 0x250427a86e6808f 0x399c173812500a2 0x6fc24c849b0c5e) (w 0x13340238cfb09de 0x100c04c84350876 0x2c0848147025a 0x5041c28aab000a)) (q (w 0xe1c05985330a52 0x250453386e6808f 0xb8c057812500a2 0x399c24d82e70576) (w 0x16bc30c84cd0c5e 0xe4c300827d171e 0x15dc39b85270a5a 0xe145558047009e))))) (q (q (q (q (w 0x2cc21a88a30772 0x4b420180990cae 0x4240a3814100c6 0x11e1c380050016) (w 0x134a04cc0f911f5 0x93a023c403008e 0x28244f240af817a 0x76e6418890837f)) (q (w 0x13c62685110fa1 0x9f6335805d0806 0x10d432b8a6909dd 0x19ac02e8403000a) (w 0x180c2718d68800b 0x138c35480b28577 0x51c13e850f025a 0x31dc22542e38cd6))) (q (q (w 0xd3c64182e305cf 0x19ac0a3827d008e 0xbb66ce819285c7 0xe1e28782bb1906) (w 0x9f428784e30f59 0x263a290c66b028e 0xb8c0c0852118ee 0xd3c13e8005070e)) (q (w 0x19ac0a38141008e 0x33ec3168dac800b 0x19ac02e81410806 0x1bac0c2831484fb) (w 0x5f40a3844b0c4a 0x50413e81810b2e 0x6063358047069e 0x36b43d58481117d)))) (q (q (q (w 0x100c39b805d0282 0x9f6002866b00c6 0xd9c13e845b037d 0x19ac02e84350282) (w 0x257c26641bf8806 0xb1438b804f0a06 0x1c1c13ec7b50922 0xd3c30481bf0302)) (q (w 0x260c0598147008e 0x19ac02e8403000a 0x11c13e834e8303 0x100c002898310e6) (w 0x19ac0a3870700ba 0x9f66ce879a837f 0x21cc0df873718ca 0x51c0318047069e))) (q (q (w 0x19ac02e80051306 0x2b7c05940478806 0x100c002898300c7 0x11c0c0866b00ba) (w 0xd3c0618c82800b 0x146798de6808f 0x17646d800503a2 0x6060bc84210951)) (q (w 0x113c2bf840502e5 0xf84206849282e7 0x16dc2de82fe837f 0x208c0c942e3861e) (w 0xe1e4408192862b 0xd02201cad10325 0x3bb2202c33f00a6 0x3b6a206c7e1106e)))))) (q (q (q (q (q (w 0x100402e44218b46 0x214a22dccf7086b 0xa0a249c10b09d2 0x1c64290c45d0566) (w 0xcf40d087170e1a 0x165c2d188a10216 0x13a40c58493069e 0x1af40c787188217)) (q (w 0x22842ef87168927 0x1c546dd8c11070a 0xd3c2d088a10e2e 0x36ec35d4529870a) (w 0xd3c2d086b91142 0xdcc64e452d870a 0x1aec29685df06ee 0x165c2498529031e))) (q (q (w 0x292c1c2834f1142 0x14a6274882f0927 0x1b2a296c03f0245 0x287438c45338a1a) (w 0x1d7c0c887068a6b 0x157e62b85728a73 0x2342b1c43f0369 0x15de2cf8b6c8ae3)) (q (w 0x2532119c23319c5 0xac46a4457f858a 0x16a6146801a8563 0x16be080803505d1) (w 0x1c1a2dac0e3076d 0x42c0c945b79b02 0x16e41c180368b73 0x15ac27145bd832e)))) (q (q (q (w 0x16e41c18d9d0fa2 0x62c43f85bd0c62 0x2fba2dcc19706f6 0x7e05b801f09d6) (w 0x7e00f84531021 0x2de0f588570665 0xa9c428801f192e 0xc141908c1900de)) (q (w 0x7e0be81a10706 0x180c64b810d0605 0x64a05bc0b7058a 0x154c1db410d87b6) (w 0x187430f8bc30b9a 0x14642a843db8fde 0x2cec08642cd859a 0xab405d8a050416))) (q (q (w 0x2fbc24582cd1786 0xf6c228807104e6 0x7c6e38851016e 0x65c1c182f70a56) (w 0x42c274817d0342 0x1b200fc5b90316 0x20b205bc32d0c06 0x155c4238c650822)) (q (w 0x30641ed858b0762 0x263c38c827f1786 0x30441d282190e32 0xe0c29582f7003e) (w 0x5f4274819710a2 0x7e2dc818b1832 0x7c15688550749 0x6840cb838b1832))))) (q (q (q (q (w 0x62c0be85b909d2 0x4362298ae6803f 0x43410cc6030961 0x77c1bb810d80de) (w 0x65c1c1852b003e 0x5f408585b90342 0x13a4047401f89d2 0xcac6e3401f803e)) (q (w 0xbac16f8550811f 0x9ce12886d6832f 0x108a166c87f0325 0xd041a1821f0442) (w 0xcae5c383008443 0x237405b8487032d 0x143419541978ece 0x2b321d8c0b70a5e))) (q (q (w 0x22bc1e8845d0862 0x1e743de87b9020a 0xd3c2d185970b42 0xb7c0cb83b1020b) (w 0x32541b983a505d6 0x22343e0808f0626 0x9cc38880ed069e 0x3252047c3830ece)) (q (w 0x1d9c18d80b70fb6 0x416082808f0706 0x65e1d28dc71c05 0x41464a88dd0219) (w 0x23c0cb831b072e 0xe140be83830ece 0x38b4419408f803e 0x34d419088dd0706)))) (q (q (q (w 0x23c1c2801f02fa 0x2ccc5c38302820b 0x65e0be8d34821b 0x16843ce8b3b0f71) (w 0x1fe419542df8b46 0x1d9a16fc2df016e 0xc8444682df0706 0x65c18282170412)) (q (w 0x1c44076808f020a 0xe141a7801f04e6 0xcac1a7408f9e3e 0x38b43cd4105911a) (w 0x4141ef81978f76 0x165c3b380b7111a 0x2dc3f7834f0f7a 0xd3c15987bd0b2e))) (q (q (w 0x1d9c15382ad192a 0x1f044d687ee842f 0x1ef410b82df8626 0x1d9c64a871101da) (w 0xab41538f1f0706 0xe141a7808f0566 0x9ca10bc01f04e6 0xe141a787bd05be)) (q (w 0x9c216fc01f0ece 0x65c1678039095a 0x2dc3f7888d020a 0x1d9c10b81f705be) (w 0x325407685970706 0xa9c78f87110f7a 0x9cc04782b3055a 0x7e1c2834f003e))))))) (q (q (q (q (q (q (w 0x68a047c50d1569 0x68200fc01f0a3e 0x7e0be801f09f6 0x2de080805703a9) (w 0xfc18f89ab0252 0x1d6a082c17d003e 0x26b4346862f022e 0x242718385069e)) (q (w 0x4144b68c571782 0xdec1d283190646 0x2dca08bc01f02fa 0x65e0eb80350696) (w 0x1bc0cb814102c9 0x5f41bd801f022e 0x45c06e842c822f 0xe0c0be801f06f6))) (q (q (w 0x65e08089fc822f 0x68607080ff0249 0x6840ec80570249 0x65e18c80e1032e) (w 0x315c5e089ad09c5 0x7c1c181971b8a 0xd3c153810502fa 0x3252082c1170546)) (q (w 0x45e6b58bc3030a 0x3fc04f899d05c9 0x16341db4197803e 0x23ac05d825907ce) (w 0x12bc0eb811b00d6 0x1e5c2438a0f0966 0x210400f809f133a 0x5f415383a50706)))) (q (q (q (w 0x41440f8117032e 0x22ba035c01f0a3e 0x1c5c38c870d0b02 0xd3c45085970b46) (w 0x20c208dc2a7070a 0x65e24386e101fe 0xe94191887f0962 0xe0c2db82a70236)) (q (w 0x7c40f811702fa 0x147c0358711020a 0x1aa08dc39700d7 0x37c53f41a186f2) (w 0xfc5a5812b0f2e 0x5f45e1838301bf 0x46c0d0806b020a 0x165c258411b803e))) (q (q (w 0x1c442db87190347 0x41428f838310a2 0x14420eac11b0c06 0x7540ebcdd31b76) (w 0x46c1628b510e2e 0xe0c2db838510a2 0x147c38881a11786 0x26740358359020a)) (q (w 0x1eea08dc51f020a 0x3a424881a191c2 0xe0c1a782d303ae 0x41408b811b070a) (w 0x46e03583790a3e 0x41408d80df022d 0x147c1cb817d003e 0xe0c035837900d6))))) (q (q (q (q (w 0x5f41598e8080d7 0x37e00f806b0632 0x46e38c81850df5 0x1ac18c817d1d01) (w 0x46c3de41d5803e 0x187469681928237 0xc640c2899d0a4a 0x46c2cb801f00d6)) (q (w 0xd3c28f810501be 0x20ca0ecc1d50546 0xc644ce85250c3a 0x7641a78597003e) (w 0x41406f811b00d6 0x7660ea82a30a3e 0x10a0fbc5970599 0x165c00f81f70432))) (q (q (w 0xa8c1a781d90e0e 0x37c08d806b03aa 0x129208dc51f020a 0x41403580df133a) (w 0x1ed425240df8a3e 0xe0c035811b01be 0x3840ef8c1280d7 0x147c0358dad06e6)) (q (w 0x2206fc17d003e 0xee08085ad0076 0x7c07f80570231 0x41628f806b1b5a) (w 0x36b40a0813d0231 0x4141cb81248237 0x7c0be83770076 0x37c28f806b1b5a)))) (q (q (q (w 0x9447683b683ab 0xec0398123007a 0x58c0b4811b0202 0x36b400f817d03aa) (w 0xee06f851f00d6 0x305464e818f1929 0x46201ec2af0552 0x2bd2039c009001a)) (q (w 0x2de5a78323016e 0x4a425a80250b49 0x9402b869e804b 0xc8c5a780b700e6) (w 0xec06e80df02fa 0x147c0358dad003e 0x7c0808104804b 0x2de1ff84d280e7))) (q (q (w 0x38c317855b0dc1 0x37c01d8073004a 0x147c0358dad06f6 0x105c058401f803e) (w 0xf3447b40258172 0x1c403783b70012 0x1ae0be8a3a8077 0x5f403584ff105d)) (q (w 0x13fc19e406b803e 0x7c0be806b00e7 0x7c0be807280d7 0x48c071803a80e7) (w 0x20bc01a85af0252 0x1ac039810109f2 0x333201dc01f02fa 0x7c0be803b09fe)))))) (q (q (q (q (q (w 0x1ae72387b88077 0x20ba039c5390ecd 0x37e00f817d09f6 0x7c06f80350055) (w 0x416435819281bf 0x2412684150c61 0x942d78129041e 0x38c45e8821076e)) (q (w 0xcf406f81010246 0x7c417803b199a 0x133a01dc51f02fa 0x284206fc489027a) (w 0x333401d80df17d2 0x12245174119803e 0xc0a08dc01f199a 0x23430182c51302))) (q (q (w 0x4a411180eb1bde 0x9fc14c820f069e 0xedc00680410162 0x264469f89d90a26) (w 0xffc36c80e101c6 0x140a0840700c2 0x46c508806900b6 0x333419e803b02fa)) (q (w 0x46400f8073105e 0x42c4ff400d8a3e 0x1860ce86ea80b7 0xd3a08dc5350f79) (w 0x1846bc41238062 0x1b62030c0370c4a 0x3400f8ccd0286 0x3841b4815e833b)))) (q (q (q (w 0x75616a835682bf 0x7bc508813f045a 0x5f40ef806f06da 0x333419e800d0076) (w 0x7660ce801f105e 0x5f4006815f03a9 0x4fc005819d06e2 0x3400f833d199a)) (q (w 0x2c03381188017 0x57c296800e8017 0x284409d80ff01ba 0x3401d817d0016) (w 0x7c4178ccd067a 0xb2406d400b83b2 0x7ec01f83b7001e 0x39cc09d80ff01ba))) (q (q (w 0x2c03480711422 0xcf4666882f03b2 0x3401d801f02fa 0x634468400b8a3e) (w 0x84c012400d910a 0x7e1dc84b4801f 0x684012c6470b81 0x276405e84e90706)) (q (w 0x13a44ec403b89d2 0x1a606e812a80cf 0x1e8a013c0270211 0x1c640882f1149a) (w 0x1a4013812101c6 0x55401d80b10176 0xc7c156803f0016 0x19c1bb837318da))))) (q (q (q (q (w 0x574095402782fa 0x31b418f803f004e 0x19c0be837306ee 0xe940548c2a804f) (w 0x5f40378c6d0632 0xfe0338027103e 0x371c4b581090249 0x5f46e38c6d01c2)) (q (w 0x19c013881f0016 0xfc0be816880d3 0x1c405d40a9804e 0xa9c05480e3023a) (w 0x5f4034831918da 0x207c00581550076 0x19e01f8067004e 0xfc03380dd02d1))) (q (q (w 0x64a013c17d004e 0xec085803f82aa 0x9e01386dd0016 0xec01385290325) (w 0x9e470800b02aa 0xd3c04684870369 0x1f5421f8027070a 0xc8c42b8cc70f46)) (q (w 0x180c64d81551532 0x1db201dc7170c82 0x320c76d40678706 0x1c601d819280d3) (w 0x1a603480a9817a 0x2a403488571735 0x1a41c184e280d3 0x4044cb40a98a1e)))) (q (q (q (w 0x36e04681b48177 0x2a2070c85710d5 0x1c60388b9b10ae 0x4044438057032d) (w 0x1a403880e90dc2 0x9c35440578706 0x1a638b80570f62 0x10642ad8a950b1d)) (q (w 0x18c431780e304ae 0xdec6a1816302ca 0x4b409986f90352 0x1c63b6871700d2) (w 0x1c200bc0170605 0x4b41ae40718706 0x3e401d80690153 0x1bf43ec84bd0e2e))) (q (q (w 0x15c3d8807106f6 0x3e41c1876d1d12 0xee38b80570f62 0x12d424483d30d39) (w 0xc0a02bc0050966 0x138c38b82c501da 0x326c0f583830eda 0x1b7442b850f0f9a)) (q (w 0xfc1c2834f0076 0x1a61c182f6807f 0x1a401f8a9511b1 0x2a543ea403f870a) (w 0x9c2748ba91662 0x1c601f87a30076 0x42619883b30c71 0xe141a7803f113d)))))))) (q (q (q (q (q (q (q (w 0x36c38b406980d2 0x8dc24387d5087e 0xe0c3b680690c06 0x332c3d1802700e2) (w 0xfe1c2834f007e 0x13445c687271bc1 0x25c409681a506f6 0x1be41c2834f004e)) (q (w 0xec36e871701da 0x99c41f871680d3 0xe141a781930602 0xfc3ec83131532) (w 0x1292038c03b0dba 0x3b438b40db817a 0x1a406d80710217 0x1b72034c03b0dba))) (q (q (w 0x34a038c03b0216 0x14fc0c940d38626 0x13d2085c2f30d2a 0x7f42df810b07c6) (w 0xd3c2ec89c918da 0x34c2648313070a 0xfc3ec8a9900e2 0x1f14013803b0dba)) (q (w 0x1a425284db09b2 0x2a6426483131bda 0xec36e803f0fb2 0xfc3ec84c909e2) (w 0x1a6013803b0dba 0x1c40348c9300cd 0x1b7401f87d90626 0x80c697403b8076)))) (q (q (q (w 0x1a60288c9280cf 0x13f2038cb03069d 0x7ac1638303057a 0x4664ed87768217) (w 0x2fe3bd80bf0e11 0x137208ec18109e9 0x67c0c9412198c6 0x4ee02c8192824b)) (q (w 0x6fa09fc2e3094d 0x13c427a879f0e56 0x5e40268019023a 0x244400cc4a702ea) (w 0x1e7400c84a882ab 0x4743dc40199242 0x1eea00cc0190f42 0x16546b7403f807e))) (q (q (w 0x19c20aecc73158a 0x5ea0afc1ed0382 0x19bc1d68085026e 0x324c181831103da) (w 0x19042124165858a 0x382c0b087628303 0x58453e418d81f2 0x58616280b301f2)) (q (w 0x1ab20cecae31785 0x3e409f41a18cee 0x6963da8192827f 0x16643ec41a9916a) (w 0x3e473041b58fa6 0x7663978718837f 0x7b60e281c304dd 0x4920f7c009178d))))) (q (q (q (q (w 0x27dc0c941f781f2 0x14941be8c0283f7 0x1f4c00087a883fb 0x6600c84bd0e8a) (w 0x1a4a101c4411511 0x25ea107c509056e 0x63400a42178bc2 0xe400a418d8ece)) (q (w 0x315a10cc0eb01f2 0x3522116c5c5102e 0x34c41d142378542 0xc22126c80f1322) (w 0x3c7c5d542578b2a 0x9be42b8e0a84b3 0x171a139c4bd0a09 0x21e478841ff83fe))) (q (q (w 0x2c0c8897b00e6 0x19d42a586de8533 0xa9e07c85048547 0x20a2154c94b0325) (w 0x26c23042ad90ae 0x540cf8494855f 0x1ddc2ca86528593 0x2cb42da8374859f)) (q (w 0x1342169c50d0ff2 0x28941db893d0932 0x1aac49542df8f4e 0x1e9c2be892504fe) (w 0x3a8468f8bc085c7 0xb96171809f15c6 0xd64268812d11d1 0xedc49e86310932)))) (q (q (q (w 0xbae3d3857d069a 0xb92050c0a109a5 0x41a171c2e305d6 0x17dc1f74107829e) (w 0x2140bb414f8ee6 0x196c0838a6b083e 0xe541b18361052a 0xdc375808594c6)) (q (w 0x1c843b48751029e 0x1dbc3b187670ee6 0x95c3ee410785c6 0x7fa0a7c7c90c4a) (w 0x11d434680130776 0x4b45db84d117d6 0x1c39e86250aba 0x2fac586868c83ff))) (q (q (w 0x1aa440d86df002a 0x3c540ff88e90afe 0x146c0a787c9000e 0x41c17187c9141a) (w 0xeac6a280a0800f 0x78c07586f114f6 0x189464b8c930cd2 0x190c24a8015058a)) (q (w 0xb8c00387a50f52 0x12c2003c1070c4a 0x1f043ce85950bee 0xb8c08380070f7a) (w 0x3e40c68124800f 0x1fec00a887d0ea2 0x472050c773000e 0x1c4934107897a)))))) (q (q (q (q (q (w 0x1d142d487dc824b 0x1a5a0c6c08d0f96 0x193c37f81f50c8e 0x3374354812d0266) (w 0x16544f6818d069e 0x3e4083850d0fba 0x49427180151052 0x28605080070a1a)) (q (w 0x21e410c819f04ad 0x1f0409287bd111a 0xb22050c0070142 0x1e9432184e30432) (w 0x2843d4879d124e 0x256a003c0070a1a 0x52050c34f0b2e 0x41e1378857027e))) (q (q (w 0x1c03dc07b08b5 0x4fe7888014824b 0x138437f813d186d 0x1a5c42b801501f2) (w 0x1f043ee80a1123a 0x142008e290ee6 0x17c13440a18f92 0x10ec48e8037069e)) (q (w 0x100422d805d05ba 0x4fa02fc7c9000a 0x17c3b3887910ae 0x17e00381250142) (w 0x73424680d712ed 0x143439b80c31456 0x1c200800500be 0x17e2be85e6800f)))) (q (q (q (w 0x552050c4cd08f6 0x49600a84bd01f2 0x173c3bd87870142 0x122442f40a1800e) (w 0x49408882270966 0x2841fe8407017e 0x1c3bd87870b9e 0x12f407c811c8143)) (q (w 0x2843fd80150bf6 0x1c3bb877b0f0e 0x16546bc844a8143 0x1c3bb80a10f06) (w 0x138c2398014817f 0x28423380bf0a1a 0x134a050c0070ef6 0x215c00a80f91baa))) (q (q (w 0x28420080070ef6 0x31446988148800f 0x283c25988b10092 0x2cdc1da847b09a2) (w 0xca406781268093 0xe044188af90b66 0x13440a989930376 0x13dc24c849d08d6)) (q (w 0x17c49e8ae30c62 0x17e00384fb0afa 0x2863d4814f0ee5 0x18dc20385d51389) (w 0x8f426984d11332 0xbc75540bf89ee 0x132c4c6402f825a 0x2fc01782dd0292))))) (q (q (q (q (w 0x1c3b184fb1226 0x277c33186a4805f 0x23a42bf835f04a2 0x15fc07340cf8f92) (w 0x281c47441118356 0x13ec0968111019e 0x1c01787c9017e 0x2532017c05f0142)) (q (w 0x198c366864d0436 0x165407c89590d5a 0x2fe3e487630ede 0xc24354859503fd) (w 0x2fc31287c9058a 0x146c050802f002a 0x3c42067c00700be 0x5405f80cf0c86))) (q (q (w 0x1c02f80a1005e 0x120406b8532805f 0xfb4197405f8bb6 0x14344f683b709ee) (w 0xc3c0cf83088143 0x138c02f80a0817f 0x1c01780cf8a1a 0xb745c78e6c805f)) (q (w 0x100427d84f309a6 0x282c21c40d7800a 0x17426983d5025a 0xbe01781118802) (w 0xf0c07780750d9d 0xf8400e83bb0d0a 0xfd421488b90876 0x3abc26b812d09a6)))) (q (q (q (w 0x146c5de8bad0b46 0x1ddc3af8725000e 0x28343c1401d805e 0x1d7c2e780070092) (w 0x22c0b24049805e 0x3e40ba8179026a 0x173c00e8049002a 0x1e1c3af87250a36)) (q (w 0x1c067802f0eee 0x215c08f8014800f 0xea2003c0070802 0x11d425584a70972) (w 0x4b409b813509a2 0x10f478b401d822a 0x165408a801d025a 0xbe14c8006803b))) (q (q (w 0x274024c0351d19 0x1004405805d0c66 0xbc41e788de80eb 0x1434590805f076e) (w 0x7d4406408b806a 0x11d425583b90712 0x218404580f90a66 0xcf44bd8beb0c8e)) (q (w 0x64443d882f199a 0xbc28680070016 0x5f42d38500805f 0x33e2ca806c8117) (w 0x2c19c8d750cea 0x203c06786de81df 0x22c0c480ef1b32 0x1c005833905f6))))))) (q (q (q (q (q (q (w 0x266c15140cf805e 0x33c200805d123a 0xbc045818900c2 0x291c65740cf800e) (w 0x143400684ab0772 0x2c4bd80f91052 0xbec323853308ea 0x30cc0678007005e)) (q (w 0x1c017817d00be 0x1204433400d819e 0x2f12017c80b08b6 0x20bc57185c519e2) (w 0x33e003800d06ce 0x236c26680491c91 0x10a407583f50c66 0x1c940be8bbd003a))) (q (q (w 0x1dec417833d0efa 0x25ec2fd87770b2a 0x11dc0b2401d8016 0x3e439f8bb1077e) (w 0x33c3c18467003a 0x1c9428d877717d6 0x12f42fd83670ebe 0x1e1c005897b0ef6)) (q (w 0x5f403a8007001a 0x1c417833d0016 0x12f444e8532803b 0x191c3c3800b12f6) (w 0x7400683670ef6 0xb3c3c1401d800e 0x1c030800d0116 0x24744cd4049803a)))) (q (q (q (w 0x184024840100ba 0x1c00e808b0f06 0xfb427c4049801a 0x12ac1dc84650be2) (w 0x5f407c853308ea 0x2c4bd87870bf6 0x7402486470116 0x1cd4003800d06ce)) (q (w 0x124014864710be 0x1c006836717d6 0x1e9c47989ca800f 0x7c2006c51315fe) (w 0x2f444c401d8882 0x12f40b04049800e 0x391444a800d002a 0x1c024886b1d66))) (q (q (w 0xce40368ccc8093 0x27644c8859b0016 0x17aa024c0070092 0x344e5801508ea) (w 0x1f24184406d8f4e 0x2d6203ac007017a 0x72c06080eb01fe 0x3060028ac31d46)) (q (w 0xedc522854304ed 0x4f4268848309de 0x33c5158696819f 0x1bfc00285130f4e) (w 0x30400a80f909c2 0x1dcc3e087d91142 0x1c02480750a26 0x1d432081068183))))) (q (q (q (q (w 0x302077c0c10092 0x215c00a8f11061e 0x1f72060c04901de 0x3c42077c7d90b22) (w 0x252c00a80ef061e 0x144c03a80c1041a 0x33aa03ac049000e 0x12f454e843b030e)) (q (w 0x12442b801508e6 0x30603a877b0f0e 0x3924067c7a7019d 0x3334417845d19de) (w 0x12400285130182 0x97403a877b000e 0x2f403a87810b9e 0x247c1844049800e))) (q (q (w 0x1d60038eb31b36 0xd7c04981970dc5 0x30641487730dfe 0x191c45f8a0f0d2d) (w 0x95c41480c1090e 0x1243d480750fba 0x8b203ac0071b36 0x1382060c389114e)) (q (w 0x120442e40ff81f2 0x1a5c04d88e309de 0x1bfc0c988a10c8e 0x215c00a80f901fe) (w 0x1f646cd8773123e 0x364207fc005000e 0x64c41484870196 0x3ac6ea84d08197)))) (q (q (q (w 0x852083c48713ce 0x1a1434484bb0782 0x4b409a83bb06ba 0x1a5c07c86a90026) (w 0xab40838647002a 0x3fc07780cb0dfe 0x1f0403a841d000a 0x1d1440a87731b36)) (q (w 0x4e02480070a36 0x11a203ac0eb0dc1 0x191c45f81cf03a2 0x1d744e540cb890e) (w 0x34a400e827f0d5a 0x7624388950ec6 0x36ac00e81f70029 0x4c00388950ea2))) (q (q (w 0x17f4184401d8092 0xc3c3f886f881ff 0xf5c06041078b36 0x1b4a060c4e30196) (w 0x24e5038093032e 0x3a437082bd1155 0x41c07fc0ff023b 0xc3c2fe80c10126)) (q (w 0x5407c80be8127 0x7404980bf9052 0x30600380490026 0x13d44f88d5318e5) (w 0x1ad40c086f1102e 0x30418780f90336 0x740498015097a 0x7600980070092)))))) (q (q (q (q (q (w 0xe22049c6e10029 0x2234184401d803a 0x1c00e8e2d1c8a 0x30618780fe803b) (w 0x4c02480bf0bfa 0x76003801d10d6 0xdfa05fc6a300e5 0x27644c888290c4e)) (q (w 0x1c00e800b00e6 0x2a60548174803b 0x18bc2c485251acd 0x11541fd40ff8c62) (w 0x16ac63e4107878e 0xeda08fc3590c5e 0x359c350852515d2 0x8dc07f867d0d0e))) (q (q (w 0x1a842d58a8081ff 0x113c27781258c9e 0x49c07f8390824f 0x741c48107023e) (w 0x12f405440498092 0x5408fc0f901ff 0x17f400e812790ae 0x38b4347413d8026)) (q (w 0x17f40038049027a 0x237405f40498026 0x6444ec882f0062 0x27640c8862708c6) (w 0x742fe804900e6 0xbe2009c0070026 0xcdc181401d8792 0x76445801c8093)))) (q (q (q (w 0x49c05fc013000e 0x4c3c3877b1116 0x222c0038960827b 0xc429a413f8026) (w 0x20bc09f88a10b22 0x1e043bd80bf027a 0x36f2009c0070026 0x2cda018c17904b2)) (q (w 0x13ec00940bf89aa 0x2a3c37c413d82fa 0x1d440998d62827f 0x18bc1ac83910d52) (w 0x272c30a80150932 0x3600387a7001a 0x3f40c98c931129 0x4c0068d3112fa))) (q (q (w 0x4143e48007017a 0x3600380bd0f92 0x340098007017d 0x41603a8174817f) (w 0x3441487410db1 0x5263118192801b 0x3400380bf10d6 0x25d4006c007003a)) (q (w 0x188c154401d8026 0x2fe003801d0f92 0x3e4184894f01dd 0x741068015017e) (w 0x188c00685130f92 0x4c003844d000e 0x1644329401d801a 0x3400989750f06))))) (q (q (q (q (w 0x7400387810792 0x280c098400d827a 0x223a009c17d1a62 0x7605e800d0eae) (w 0x278a05fc6e90ee5 0x30a422582a10dde 0x24bc05f862515c6 0x343ab85111ca6)) (q (w 0x212a00ec01d013e 0x7400685110802 0x2f4709819281df 0x4c6006875701de) (w 0x1d5c0da86a30fb1 0x3428e413d801a 0x131a0a9c0bd029f 0x10dc23a84890136))) (q (q (w 0x8f42778e3709a2 0x11c00280bd025a 0x3ac02b409b8a22 0xb14788801505fe) (w 0x24341a24057861e 0x23a41ac862f0bb2 0x3e40894155858a 0x26c268801508ea)) (q (w 0x54c02b8155025a 0x4f405e800d0eae 0x15e00e80ef0262 0xd3a04dc12d034d) (w 0x325c11d827f1d7a 0x21e404f8d290922 0x218c04d817700f2 0x4f402b835b0f76)))) (q (q (q (w 0x3bc05e8131000a 0x760068757003a 0x15e3ab8e290325 0xdc37587510109) (w 0x15c3ab87630326 0x743b787210ed2 0xdc16e4057801a 0x15c00284010326)) (q (w 0x3b1202bc00d0eae 0x13341dc80151c4e 0xabc346892311ea 0x216200800500ee) (w 0x343ab84b100ad 0x15c258876680af 0x17202bc00d0eae 0x21424a801500aa))) (q (q (w 0x38c43f6863d0eae 0x15c6ff87e70802 0x224202ac01d001a 0x1d5c00e80550cce) (w 0x1aa400a401d801a 0x1bdc69886da80ab 0x53c4ba8e1c80af 0x216077801d001a)) (q (w 0x53c33380d70fcd 0x21600e800d010a 0x177c4c988750701 0x1d2c3a4409b95c6) (w 0x3be31785d90c4a 0x110c14b80a31d4d 0xd6407786630d5a 0x35c3b180370dd6))))))))) (q (q (q (q (q (q (q (q (w 0x25947118625017a 0x2f431280370136 0x7600e800d010a 0xb7c37682a11b71) (w 0xd641a1812d0266 0x24bc4aa821d0bbe 0x35e43af85111ca6 0x11f2042c00d003a)) (q (w 0x2f12051c77f1af2 0x28c3c040ef8542 0x7ec00e8085001a 0x3400e8d790eae) (w 0x2165aa8812803b 0xc52051c4ef086d 0x2089c12d0db2 0x44a000c57702e2))) (q (q (w 0x1b62089c01d001a 0x172c2684131825a 0x3a409ec3590c5e 0x53e3b986e914c6) (w 0x1d8c3668d5d0341 0x26bc20084c30c9e 0x1344311847509a6 0x1dbc29d8d5f0ece)) (q (w 0x1dac0988015029e 0x4b400e800d0ee6 0x2894327414f8226 0x159472b4153935e) (w 0x5562be893d0c62 0x24e07580f90125 0x100407c8ecf0f51 0x125c31d87d31b36)))) (q (q (q (w 0x134c36c8475002a 0x44c0a7833509a2 0x44e00e800d025a 0x53e4088897076d) (w 0x340b0c82b0325 0xf1425083b682cb 0x53a0c0c4b502e6 0x209c2ac414f8942)) (q (w 0x259c537418d8afa 0x175c2a281cf0b56 0x106c0aa84cc832f 0x289414181e5132a) (w 0x6320cdc57d0bc6 0x41402a419f9092 0x44e00e8113020b 0x686544843b08b5))) (q (q (w 0x278a0d3c5e3166d 0x6ae71881b500f6 0x67a0dac2a5115d 0x1ba470e419f890e) (w 0x6ee00681130356 0xc3c00a81bf0fad 0x8ec287864109c6 0x1ec2878047179e)) (q (w 0x44c0d581bb000a 0x37fa023c01d001a 0xa6c00a80d70342 0x6ac02387e70cce) (w 0x11e00e800d0226 0x13440aa85c501dd 0x4cc37681fd02a6 0x74082875f025a))))) (q (q (q (q (w 0x1fec00a40ef808e 0x3bc23381139512 0x11c3bd8787003a 0x4b43e8805481df) (w 0x740778401186e 0x541fa800080ab 0x1c9409687fb09a6 0x309400e8777020a)) (q (w 0x6023800d0efe 0x1074124864510d1 0x7402a80010052 0x392c4b04001808e) (w 0x340238c250002 0x9342cf80568003 0x333a00ec1890306 0x11e00e83eb0a96))) (q (q (w 0x11d427c84450999 0x5bc55440558956 0x25ec0be83bd00aa 0x178c17840558016) (w 0x10ca02bc57d044a 0x245414f834f170e 0xcf4255847509a2 0x25ec03583bd105e)) (q (w 0x3e44bd40ef8016 0x3b3426641058016 0x3bc21d842707ea 0x25ec3ce83bd020a) (w 0x2844035800b1046 0x1ef43fa864717d6 0x205c4fc8c9500ae 0x184716882f06ce)))) (q (q (q (w 0x34000819102ca 0x116c240881081df 0x38b441780ef1016 0x40b280610322) (w 0xd3a077c0010a3e 0x383c2d0845d19d2 0x1ac4178dff10c6 0x199c61a867480d7)) (q (w 0x11c04585930fda 0x644077806b003a 0x1cfa00ec001001a 0x25ec3c3877b097a) (w 0x290a023c00b1796 0x11a035c4bd08da 0x11e000801d001a 0x22e32288110491))) (q (q (w 0x59403083c90052 0x74000882f008e 0x1ddc02a877e8053 0x74006800b1046) (w 0xa400980290002 0x1402009c00106ce 0x27dc5b285a10246 0x400e877f0026)) (q (w 0x17b41784001801a 0x321a009c8430c32 0x764ee82b1054a 0x7600e8ee905e1) (w 0xe5200dc1ed0035 0x148c3b14029852a 0xa61858028808f 0x2da02ac9a30325)))))) (q (q (q (q (q (w 0x159c4d040618282 0x159c44d40b7890e 0x144c00e40ef890e 0x112a00ec5410026) (w 0x2a9a082c00105ee 0x151c1e584af08ea 0x18740ab8e648283 0x8f423d849f0b0a)) (q (w 0xedc5c185ed02ce 0x5564f68b0102a7 0x171c2ec847506c9 0x18aa0abc5030b86) (w 0x176423a8a8716de 0xaaa0b2c5c30b8e 0x13ea0b3c001020a 0x70c0af416f9186))) (q (q (w 0xc476d415f8402 0x1794084403182de 0x2eb476d4109890e 0x12d423d8aca8307) (w 0x112c40181898966 0x60c07580f9002a 0x6ac720844a8357 0x60c0ddc0930357)) (q (w 0x70e01d8e2c837f 0x4b407f86d90029 0x7cc62c41cb82ea 0x1e7443781ca839f) (w 0x6ac0dd81bf0f52 0x57c18141bb8062 0x180c1628c93026a 0x72e243885c82bf)))) (q (q (q (w 0x2b041918dc718e5 0x36f44ea8bab0fde 0x5430480a902f2 0xd3c0df80930396) (w 0xc40dd81ab070a 0x13d20ddc2a70357 0x6aa0dfc1791196 0x35c05e41cb90ae)) (q (w 0x61c0df41ed8f0a 0x13ec0db8806837f 0x20d434041f19436 0x20cc0f881f5830e) (w 0x1e403e812d186e 0x72c0d5817902ea 0xe141a786030376 0xc5a0f6c1ab03da))) (q (q (w 0x19c20982db0cf2 0x4d4111874516a2 0x12f425f82c51926 0x6fc27480151c16) (w 0x5d40968c370076 0x72c0d5838b02f2 0x7b41c2834f0376 0x1eaa033c6031266)) (q (w 0x4b409386c10bb6 0x2a74354807900fa 0x20a400a80670356 0x251a093c385069e) (w 0x1a4c71687bb03c2 0x134c1dd8c3707ea 0x2a743548089025a 0x146c1c2834f0e66))))) (q (q (q (q (w 0x49c00a80670356 0x30dc31181f48377 0x1e403e81f1025a 0x540d58a9d0d52) (w 0x7861c2834f1052 0x49c0f081bb0ecd 0xadc5ed41278396 0x6ee11188930ad2)) (q (w 0x6ec01f8d0f1089 0xfd420e81350266 0x120428187fe807f 0x1db413187ab0ad2) (w 0xfd401f812f0d5a 0x1f409684d3186e 0x5d403c804d0112 0x146c07c860902f2))) (q (q (w 0xe141a782f70356 0x6ac2828067024e 0x19e1c288a0807f 0x30da093c03f0076) (w 0x5407c81271baa 0x4be1c288dc824f 0x4fa09aca9d0029 0x2364450806508b2)) (q (w 0x4bc07c89e1070a 0x4d40938015007e 0x1db2093c01513d6 0xb72097c03f00ce) (w 0x10040d087671a1e 0x1dcc00a8005025e 0x13042694127824e 0x49e42b8126825f)))) (q (q (q (w 0x2a7409ac2670605 0x4fe32080f9058a 0x3b6a0afc13702bd 0x4fe00a803f027e) (w 0x4fc3b18e0b04a5 0x49c01f864109d2 0x15fc369413f802a 0x168c3d4879d1412)) (q (w 0x5c0af41ab8c82 0x1aa432080f9058a 0x5e00a81ab153a 0x4fc00b84210ec5) (w 0x5e093803f0a36 0xedc2a18bf1011d 0x332c286805f1642 0x23e15c8385069e))) (q (q (w 0x4fe01f81270571 0x3ac0afc7a70311 0x190409a81788357 0x5c09f81ab058a) (w 0xfc093834f011e 0x49c2108763070a 0x4bc3df4017807e 0x1004061807703a2)) (q (w 0x141a788d90b2e 0xfc15c803f070a 0x2362047c017152a 0x23c1c287470186) (w 0x2a5401f82b9007e 0x2c10b4017802e 0x236405e803f802e 0x49e30484b0811f))))))) (q (q (q (q (q (q (w 0x248c61b809510b5 0x16dc0c786ad030e 0x25ec093826f0ece 0x2543df412f8016) (w 0x1ef43468493026b 0x4bc03bc59700ee 0xd3c00b80050a3e 0x49c4bd408f811e)) (q (w 0x4be00b81278016 0x37463483f902c5 0x5c0be83d50e46 0xb40118128827f) (w 0x4fa011c537127e 0x5f401183d510b6 0x8e1918005002e 0x1004269813510b5))) (q (q (w 0x63c35680230a26 0x4bc3b3852b0b6e 0x1dc46c4023802e 0x23c1a780170046) (w 0x5c0be84fb000a 0x1a6405c4023870a 0x30fc26980350426 0xb65e38b670a62)) (q (w 0x1de0118cb7025d 0xdc047c60909bd 0x1d8c3b787670b6e 0x5c005897b00ee) (w 0xfa097cedb0046 0x37e2011c023196e 0xdc3758a0902fe 0x1dc09780170046)))) (q (q (q (w 0x9c46e40239db6 0x149c4db403f9142 0x1eda03bc45d1a36 0x14a426986b7025a) (w 0x3e420080c300ee 0xfc1a7800b12f6 0x1de0118017024e 0x58c396837712d5)) (q (w 0x2fac005817d028a 0x22a41d2412f81c6 0x324c04c830504ca 0x18d41db812f025a) (w 0x61415986f1071a 0x16c3ce86d30926 0x3e4304817d00ee 0x168c312800b12f6))) (q (q (w 0x8c093803f069e 0x10b202dc385002e 0x33bc39180dd07f2 0x1de002845d104a) (w 0x144c452806d0ee5 0x1ab403b82b3071a 0x14ac005817d031e 0x8c02d87670b6e)) (q (w 0x1bc4b5406d802e 0xedc391849b1a82 0x2fac31a814509a2 0x1d8c08a812d00da) (w 0xd3c07c817d00ee 0xacc1c6852b070a 0x16dc011818f0d5a 0x2c4bd805b0ece))))) (q (q (q (q (w 0x147c00b4023802e 0x24fa011c02300b7 0x1eac1dc809503a2 0x134423a84810956) (w 0xe92036c0050c8e 0x2c45b981590b5a 0x9c3dd406f806a 0x26631381c2804f)) (q (w 0x25ec01386090f35 0x5c04c834f0016 0x24fc1f88d548163 0x2ec41dc89f50be2) (w 0xc142eb84750956 0x78c1818301057a 0x1c7c4f683b7165a 0x25ec07c860902fa))) (q (q (w 0x17e02f850d0016 0x3e4304833b0605 0x5a08ac00b12f6 0x8c058805f80be) (w 0x21340b440b1870a 0x1bc40880ad01c6 0x1b442d8cef012a 0x23c4bd406d8716)) (q (w 0x5c05887670016 0x21345ee84d080df 0x4b403782f701d2 0x2c43b385b70716) (w 0x1d8c6cf817b002e 0x3e4304817d00da 0x16dc011800b12f6 0x1d9c0c786ad0a56)))) (q (q (q (w 0x1dbc00b834f0162 0xd4391406d8162 0x191c1db8061035a 0xacc1c6807709aa) (w 0x16dc011817d00da 0x1d9c0c786ad0a56 0x8c02f80b1002e 0x1eea00bc05b070a)) (q (w 0x26424840238076 0x2df4269403b8046 0xa14211405b95de 0x32cc180405f8512) (w 0x18654581eb04fe 0x1f7c345848b05a1 0x12943cd882b1ad2 0x8c04c80170a1e))) (q (q (w 0xee1c2834f0076 0x1e72036c00b11f1 0x68400a406f986e 0x23e63a830280ef) (w 0x1fb414e4095975a 0x79a056c017070a 0x1e7c3d2833700be 0x22461b80950f42)) (q (w 0x4dc0498179175a 0x83a02fc683025a 0x5c02f40958392 0x2a74046808e80bf) (w 0x18ec36c80151076 0x1894049833b025a 0x2c63128092811f 0xec0478175015a)))))) (q (q (q (q (q (w 0x2b400b8385069e 0x2b600b806d011f 0x233a036c01700d9 0x3e40b681eb0092) (w 0xfda024c00b12f6 0xe143f640e38486 0x327a056c017015a 0x34fc6a18127903e)) (q (w 0x53419988d706f6 0xe141a781151236 0x3e40be8017031e 0x23c096800b12f6) (w 0xd3a097c0ad0676 0x4bc3dc83851236 0x25ec07c80170676 0x4be056808f0016))) (q (q (w 0x1e45d5815b076d 0x2bbc0bd86730b06 0x25ec07c8dad06f6 0xe141a7812f0016) (w 0x23c01d80ad0c4a 0x12944fc8126826b 0x5c19986f706f6 0x27e440f8c70824f)) (q (w 0xdec3238beb094a 0xeda09bc6d30de2 0x4da09fc15b0c8a 0x5ec03c808d0116) (w 0x3e40c2818b026a 0xd3c097800b12f6 0x23c0568625070a 0x269c09f408b8076)))) (q (q (q (w 0x1e44e0807d0492 0xe141a7808b02f6 0x3e40568625025e 0xec047800b12f6) (w 0x22e00b829c8077 0xd3c3cd8a951055 0xec00b8023070a 0xec2888e52811f)) (q (w 0x2b600b808f070a 0x54045818115a1 0xd3c00b80eb01f2 0x30dc54a80188117) (w 0x4c40968015002e 0x2b404580170d06 0x6601d808f070a 0x5d2097c4870af5))) (q (q (w 0x2b41c2808b0032 0x394a00cc03b011e 0x88c02d408b870a 0x218c0118385069e) (w 0x4b409986f5002e 0x2eb4037405b8032 0x24c02d8385069e 0x16e0568019025a)) (q (w 0x2ccc011838512ad 0x53a037c0170032 0x5dc00a86b700f2 0x3ac07c81730b62) (w 0xd3c75781750f3a 0x2b402d806f070a 0x1b400cc03b0032 0x26dc1f48a1880b7))))) (q (q (q (q (w 0x124c568845d1a36 0xe141a7800b00b6 0x5c01d8019011e 0xe941ac822080b7) (w 0xc0404a8305040a 0x1e7c63a82b301ea 0xf72036cbab0f42 0x10dc05c83e9006a)) (q (w 0x1ae4159845d1a36 0xd6005817d0666 0x145c0e980e30441 0xafc10283a70826) (w 0xc0c1808095038e 0x1b401a81eb01ea 0x1e404680890106 0x3e46b4817d02f6))) (q (q (w 0x18201ac00b12f6 0xd3c11180491152 0x35a40be8023070a 0x1ee4005897b01f2) (w 0xe14024834e80c3 0x16c3dc800b1ad2 0xd2024c0170032 0x4340bd82c500fa)) (q (w 0x1241c2834f0b42 0x16c3dc80610aba 0x64005897b01f2 0x235a00cc03b002e) (w 0x174448d856b15de 0x4b41a7801709c6 0x235c1638bb4806b 0x15f47298aef0a06)))) (q (q (q (w 0xd3c00b8035002a 0x12609680b4806b 0xcec049807b0069 0x2c40ba40358c4a) (w 0x6404c8385006a 0x24c0bd40358076 0x4cc1c2834f1382 0x15f403d8aef0dea)) (q (w 0xec00c80990c4a 0x246c093814c80b7 0x189400b833b022a 0x6140c780190132) (w 0xd4005897b01f2 0x16e1c2834f00b6 0x66c4ae82b30079 0xe1401a86250afa))) (q (q (w 0xf601d80190132 0x5cc3128705027d 0x25ec07c805b007a 0x6404c80350016) (w 0xb6406240198076 0x7ac04483030602 0x7041f24035809a 0x233c4948053047e)) (q (w 0xee07980f702e2 0xf600c801700a9 0xee1a7803b1d5d 0x1dac01e85a11db5) (w 0x1d9201ec019002e 0x2b4c1db81b30082 0x158c43b848908f6 0x8406187631006)))))))) (q (q (q (q (q (q (w 0x18f43b38511006e 0xd3c0f5803d0ede 0x3ac00b876b070a 0x3b436680f9002a) (w 0x11244f7404d8032 0x14ec31e89a312fe 0xf417b87730ede 0x1dac1c2834f03d6)) (q (w 0x5402684a1002e 0x136075801901f2 0x11c6cf801f0855 0x3e400a804d0ec6) (w 0xd3c3b7876701d6 0x30a00fc019070a 0x112406140478a22 0x5d401a8178809b))) (q (q (w 0x1dac1a78047006b 0x14c5d6876280a7 0xe141a789a3003e 0xd200fc0170032) (w 0x2f4271801501f2 0xe141a7801f0a1e 0x6400b89a30ed6 0x7ac026401f807a)) (q (w 0x268c026c385069e 0x1dac3b7853b0c7a 0x6417b8773002e 0x11fc3b14055807a) (w 0x5c3b5805500b7 0x25ec07c82f70ee6 0x643b3801f0016 0x191c1684055807a)))) (q (q (q (w 0xdc02a80e901b6 0x643b3801f0b6e 0x124097401f807a 0x643b380f9002a) (w 0x14c00b8385008e 0x6400b89a3070a 0x1b84288808a806f 0x5c07580f9002a)) (q (w 0xdc3b18183003e 0x148402d40378032 0x25ec0c780f90d5a 0x5c3b580370016) (w 0xf417b87730ece 0xd3a00fc01f0032 0x268c3b58385006a 0x2f4271801501f2))) (q (q (w 0x5c00f850f007a 0x942db40378032 0xf400f80bd006e 0x5bc00cc0190ece) (w 0xea012c907003f 0x1dac390855d070a 0x943b18183002e 0x180c1c28080804b)) (q (w 0x17c0ba4037802e 0xe141a78037004a 0x35c00c4037803e 0x9431287fa8077) (w 0x343c00c403d806e 0x13ec03f83a0808f 0x640998bb5153a 0xf400a8175008e))))) (q (q (q (q (w 0xdc01286250126 0x116422d40258076 0x9600c80250062 0x62018c57d034d) (w 0x96012817d09f6 0x11c00c8d2b08e1 0xaec31188cc806f 0xee00b80250a1e)) (q (w 0xe141a7801f006d 0x348c27d81b913ca 0x6401d8a0908b2 0x143c15d81488033) (w 0x5c01280191c3a 0x1ed414d8076802f 0xbdc00b8d9d0e3a 0x141200cc0170e22))) (q (q (w 0x1c6200fc6830c12 0x1ec012c017134a 0xde00c801f0326 0x64c01b80670045) (w 0x214200cc019003e 0x111a00fc7150b42 0x6a201bc09f0afa 0xee3018019002e)) (q (w 0xe1a01ec489012d 0x6400b87b50c06 0x365428585c2808f 0x180c6dd80370a06) (w 0x1ed41628047006f 0xee00b803b0e0e 0x214430180bd0f35 0x8e00b803b0046)))) (q (q (q (w 0x25407d810b0955 0xef4163808701ea 0x11ba01dc55d03d6 0x1b643e880cb007a) (w 0x2a2428a883d002a 0xb32023c71d1662 0x8443834049802e 0x39ec089405380b2)) (q (w 0xec00a4055802e 0x1c1c02a871d01de 0x306c38a869b0e1a 0xee00b8711002e) (w 0x66c60a83991009 0xec1c280170afa 0x11a01dc01710a2 0x5c38c80170556))) (q (q (w 0x5c38687111cf6 0x5c6ce8052808f 0x64011803b008e 0x8e45981928033) (w 0x1f7a01dc0bd02c9 0x1c6a023c68b06aa 0xe6c2ef4053873e 0x16e17b829c80ab)) (q (w 0x3674341879b10a1 0x39840c9405f802e 0x1b600b8d9c80c3 0x164c38386830961) (w 0x3c2037c7190e2a 0x35c3fd801518c6 0x13ec0db86c500de 0x164c0a480170e3a)))))) (q (q (q (q (w 0x1a0c00b87190e2a 0xb72037c019002b 0x24a203bc401000a 0x1dc4288c611756) (w 0x1c5450d84fb0362 0xb1401d4077802e 0x1c1c2838047118a 0x143c00b8715002e)) (q (w 0x64037868300ee 0x11e02a84fa8077 0x11c00b805f0e2d 0x1c1a01dc0190076) (w 0x1c74362831300d2 0x215c1c34055802e 0x1ed427d81b700aa 0x21fc01d80191836))) (q (q (w 0x188c011403b802e 0x8e00b887f0076 0x7e201dc1d109c9 0x8ac1a7405584b6) (w 0x1a6150834e80bf 0xad2037c25b0471 0x96c1c4407784b6 0x20613d834e80ff)) (q (w 0x2362043c25b0fd9 0x96c477408984b6 0x23e12d8ab48117 0x24fa049c25b14ed) (w 0x2f941a7409584b6 0x2b612d89e8812f 0x30a058c25b1ca5 0x1f5c1a740b584b6)))) (q (q (w 0x30e607834e8173 0xd3a062cbd3069d 0x28ac1a740cb92e6 0x19612d806481b7) (w 0x75a071c25b08f1 0x8cc1a740ef84b6 0x3ce520834e81e3 0xd3a01fc25b007d)) (q (w 0x24741a740f5846e 0x42e0da834e81ef 0x692086c00b12f5 0x1c642c9810d0c12) (w 0x89c0170e2a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136352328269855),(1,1787947744971800582),(2,1695883),(3,9150643533478849101855),(4,98967590600839),(5,1761313),(6,1117019714067316767),(7,70427492918818678030581896),(8,657604719695413264),(9,1121528814138884241),(10,9150666050929444790458),(11,12953534495),(12,123158255845408),(13,272377034186566954412201467918),(14,1121528813869736051),(15,126456790114334),(16,118205755318287),(17,1117024661936750624),(18,131954348867695),(19,128657893703713),(20,62126769381408),(21,12886147105),(22,2765619114076084127997047745050761962009600145),(23,129207717453938),(24,132506923573362),(26,292188307457499275610898554902),(27,72846451641933676248195122),(28,1058472920454709362),(29,9150666051473898553478),(30,14429659283),(31,1053965465556475937),(33,136901345615986),(34,128654806835287),(35,132506923573441),(36,1116998822943211630),(38,581894387496574733123526131815),(39,129207784562827),(40,14362542103),(41,136902150987890),(42,126455112851503),(43,1085496714155139186),(44,113257348980766),(45,136904634220654),(46,129206509453446),(47,129204227498030),(48,1053968764830138398),(49,117658146308127),(50,8633724805868461219855),(51,12952920171),(52,132503030800430),(53,2454463750349678758144177208942626),(54,128655813984379),(55,1053936882281431087),(56,1121523314097201198),(57,1008911882129981473),(58,14429339671),(59,7084346956007787855919),(61,16175161551),(63,12886425647),(64,11476787246),(66,9150670557277851033714),(67,131956831281199),(68,131957099716655),(69,7084382987553854324783),(71,1044962122310942767),(72,127006882013353),(73,1121528813870399535),(74,1040455772025176111),(75,1085466478121435166),(76,8634085138927956484155),(77,74962293205222905991348380),(78,14161666199),(79,1974445),(80,71032915311549095958134898),(81,1085484072321990798),(82,67707446821752297753010198),(84,4353827965993566330902),(85,8375772136063640690738),(86,7600923284684316868630),(87,8855491124145146454063),(88,1085496717980680239),(89,1753174),(90,1058470171139063855),(91,1121528812796493938),(92,420935279067036881478645702678),(93,968389382498361479),(94,15704481907),(95,74962293205198708211662880),(96,70730093092407935576686657),(97,1121523315976249390),(98,129207784284206),(99,1121514518809346162),(100,117657878831238),(101,1044962122310950958),(102,131951261253742),(103,614091105789594087137331011699),(104,124259243548786),(105,8633630235778609258518),(106,118207768846450),(107,129207717454010),(108,72543814282106352517931120),(109,1040455772629164078),(111,118211057262739),(112,1080992568933277807),(113,62679612252190),(114,136902687924377),(115,1013428126544494616),(116,15704932475),(119,596758130448736628517312028719),(120,129758143799342),(121,1085496718316085294),(122,1085494517749325870),(123,1040445326933155886),(126,123705258926103),(127,36574359911840922747527190),(130,864793390754938911),(131,132506654990537),(132,1121523315909517426),(133,1085497266461089838),(134,704545),(135,8671010155020405497970),(136,1058472919916871711),(137,8855473089410235260961),(139,8264952087524081369121),(140,74961001739423583751225422),(141,1080987068757049377),(142,8634044568043839701048),(143,4464643543925893890079),(144,8486430068761784729625),(145,132505043869742),(146,117111680204914),(157,927808601367396382),(158,98416626384957),(160,75264155635157148929777762),(168,842216563175317526),(169,75264303209111393108754618),(170,75264303281181082781221050),(171,616563963405992272196753317938),(173,129206509445262),(174,75264155594613210767229039),(175,9150670555078156533875),(176,136354877882478),(179,105565599416351),(181,117649891909646),(187,17594266632206),(188,17594266599438),(196,127008023085206),(198,74962293205222907535048912),(201,8188248174),(202,1008911880117485601),(203,337600155644457797560260334780218801733746),(204,1116998271174115361),(206,1085496714356654110),(207,5030634339837428231989317961121906),(209,531487985532100655),(215,123709286490257),(222,112711351361651),(223,69823103471688895107948566),(224,1823976541990764550),(230,94018043199622),(231,1040430481513177223),(232,124804368777350),(234,56826413414912540334506099),(236,1080930988899229726),(237,1053968764561678383),(242,1085497266796888209),(243,56628070441002),(247,571996610354788217590283305126),(254,1085496714960543858),(257,4464548962835624099857),(259,1080982120619196528),(264,132499339329595),(276,94015156781103),(278,1085492316041617522),(279,355820107844542489),(280,1121509569798824014),(282,118211191447687),(286,14430150810),(290,132506252402802),(291,1053968764830138415),(293,128655411011707),(295,1080990362594361391),(298,16711524466),(299,549504033309188161),(312,1058472919313989746),(313,8523328109439380889689),(314,1040445315523797006),(316,8854729920145843814430),(318,8633913960905128140830),(327,549504033443586098),(328,968390482009923719),(329,14094409915),(333,129207046365298),(341,2039922),(342,136354945687671),(344,1085494517749325969),(353,549916578125628597215060713394414268252194),(357,128655411290235),(358,136347630026782),(361,41210936229538909918150507829535121522),(362,98968060182643),(366,111063157932170),(368,1482931),(371,128655343640686),(372,815239503753166984),(374,1053944575305826334),(376,132505379938449),(378,118211661430963),(379,16711630971),(388,67078129041473),(398,136904970092658),(404,136352328261805),(405,69521499300663735771062294),(414,123158188458017),(435,12886179873),(454,1085494517279621265),(455,8486430071507879518223),(456,35738154893344),(457,1067469673812541582),(458,35737886392352),(462,129206643695786),(471,8892375605649107108009),(492,15704416366),(495,1058472920454586482),(513,1035941172181123119),(514,549472143847866379),(516,136905372590272),(517,1121523863450353816),(518,9187559539076192452722),(519,123709488218226),(527,1751918948825358346),(533,508950743660150798),(535,1080969466973904926),(538,15772278918),(549,8188223598),(550,128657961640050),(559,9150620972042955382814),(564,124259243802738),(578,124259109658738),(579,14430134386),(583,963886882650996851),(593,1053966021890269298),(596,531473140380385302),(600,64878904459323),(603,118211594018951),(610,9150666053126252871710),(623,549504033309335631),(627,1116976274834063392),(630,8855364958482313109536),(631,132505379938511),(634,53332220182560),(646,129208120270962),(647,15705358563),(648,15436898419),(649,15705333875),(655,1843233),(670,16711614645),(677,123708950913169),(678,136905372819534),(679,124807254859944),(685,1117027411990839411),(687,1058456975187476648),(688,842271545871089778),(694,8855365002462174257199),(696,519968972712984417545637593119),(697,1058470170803470504),(725,16443416690),(733,8265006138964604706849),(741,134704335839346),(750,16712040562),(751,16175161532),(753,15839436914),(756,124259244089458),(761,124259109585010),(779,113809051148334),(781,134702725226610),(784,35737349382169),(785,15704998011),(794,129206979240051),(796,1040449725651320946),(799,63229301415995),(801,1117005970171084857),(806,549505682912428097),(807,112163609067634),(808,508942495175139353),(813,14315123789751604543522),(817,15100747921),(829,80273610948638),(833,15436562551),(838,1080944184179867760),(845,15771557918),(848,14295646322),(863,14429511794),(865,136905036890226),(867,124256962101362),(874,132506386399347),(876,14429667442),(880,14429634674),(884,1085496710933258272),(887,8892389086205580329025),(889,124257364779122),(894,16711647346),(897,508942495175229478),(909,16711614578),(911,136904970133618),(920,1080967826968477808),(925,12550561906),(929,15772434605),(940,117269494144196338226946082),(942,132504909906065),(973,67078129016879),(986,102262836715550),(1005,1121525511442636914),(1009,1080969473349263407),(1011,131956832059503),(1016,292766415130460189),(1019,113813212414094),(1020,1058473471284396146),(1021,15772344434),(1022,117661637386355),(1024,136905372786802),(1028,136901278662770),(1029,15772303567),(1034,1117015865776078881),(1035,12147990642),(1036,4464643552723061112888),(1044,16644751479),(1045,16644882551),(1047,123158188392481),(1051,16711491698),(1063,116010557792371),(1067,15503909071),(1074,13893214362),(1077,131957100494959),(1079,136353267245134),(1081,14362271774),(1084,1117015865775882297),(1087,16643973150),(1088,131955220668446),(1093,136352327721024),(1096,128650780237934),(1110,360331405596942367),(1113,131957099716638),(1114,126457662529566),(1115,128656685785118),(1117,927847083804196911),(1123,136905372303390),(1124,35736208482318),(1126,1080992568865407094),(1128,136352327213086),(1129,9150670557827942449320),(1130,47832514314271),(1137,1040445877024571527),(1152,8486047245198789304350),(1153,1117021363334103097),(1156,66526292262937),(1157,531460492707962902),(1159,98414209990678),(1160,517962341498273814),(1163,614090803521236679886690058296),(1164,16376029330),(1167,136355616604279),(1171,132506923622514),(1173,35738154827808),(1174,72543813750604074475446304),(1175,132506923581610),(1176,9187559539075454533801),(1177,136901680873582),(1179,16376045725),(1180,1121528814071758959),(1189,1080992565912526906),(1192,837761347630063672),(1198,1933493),(1204,72542633375163836296192038),(1210,16175079631),(1214,136352327991353),(1219,8855274889790179631134),(1224,1008919579114192929),(1236,1080943079768596510),(1239,15772262554),(1240,136905372819570),(1242,553978492321464352),(1244,544992185599516697),(1245,16712106153),(1246,74960484874773808474751006),(1247,851278746333962378),(1248,1008919572671488015),(1249,74962256117989255153975326),(1250,127007620407462),(1251,64685132092550302399209561),(1252,1999021),(1253,128656954998988),(1254,391856601444909087),(1256,62265288029301453409869856),(1257,1080977167783157775),(1259,1121528813869957288),(1269,1058459717724274719),(1271,129207784562893),(1274,1117015867252736089),(1276,15772000413),(1289,15772000427),(1291,136903225057464),(1293,15101075601),(1298,132506923376816),(1299,136904701657257),(1314,1040448076048294042),(1317,85771571437601),(1321,508942495779250208),(1325,98968060395688),(1327,1121528814205984976),(1329,66524816048160),(1336,16712007861),(1345,508942495175147545),(1354,16712081601),(1358,47830903545870),(1371,14428987415),(1373,136355549880457),(1375,4464621029226963460161),(1378,9187564043223227007144),(1380,15772262587),(1383,129207784562858),(1384,126457662529583),(1386,4353827965996922167366),(1388,115454559649823),(1391,85217989885983),(1393,16175161525),(1399,15839273117),(1400,11031603344631304355874),(1415,468430991934480431),(1424,132506923581645),(1430,127008761258150),(1431,15839223963),(1453,15772237997),(1454,15772115117),(1455,16376094901),(1459,8523413693231168536719),(1463,15906521293),(1469,1058470171474780360),(1471,136905305669845),(1473,136905037021384),(1475,1035951066040360999),(1478,14295728282),(1493,113259361722383),(1494,355810211233259542),(1495,4169459592354651750414),(1502,927847080649941007),(1505,98967590600734),(1506,864790096045736000),(1509,8486466157489234174016),(1525,15771869323),(1529,1085466478122246174),(1532,436884901741330463),(1533,1121528814205984944),(1536,2039989),(1537,134156593750204),(1538,136900741759006),(1541,14094393501),(1549,129208119345182),(1560,72846488431799445993488416),(1563,15772278938),(1579,124806650757288),(1580,98967590600871),(1587,136904701313193),(1591,136905573703833),(1593,927840490828922958),(1594,1035941169227751463),(1595,128655343706227),(1596,16711590041),(1597,16174915772),(1600,136902889504952),(1601,128658296397871),(1607,1085466478256726161),(1610,1008905284121591904),(1616,544997681681260576),(1617,1117019159478525991),(1626,7600923297329841561632),(1627,131955220668463),(1633,355810761995763743),(1634,292759816382890001),(1637,128656685785135),(1638,123158188490785),(1643,136904701452472),(1645,737845512785097024938428432422),(1656,1085496718316085393),(1676,66523809308713),(1680,508942495779258400),(1684,66524815949856),(1700,1085494517749383337),(1701,74961886858856304440893471),(1707,508942496047685664),(1716,15436791927),(1719,1080962878159519856),(1721,9187500967539676381337),(1725,98967926169768),(1742,128655343706142),(1747,72544183180948034036293662),(1751,1058457524204880006),(1754,136355548946544),(1775,15772164269),(1825,85768417058849),(1828,7084207325725359611937),(1834,1085496712611577990),(1836,1035941176476033082),(1840,128658296397854),(1867,15772303499),(1874,85214298890254),(1876,1080990361922691111),(1880,355810211233259545),(1882,72543149586752627638919200),(1891,896281202939060246),(1896,83015275634702),(1901,1581102),(1907,35969712453515984150724639),(1912,1531950),(1922,132502694854686),(1925,1121498023584948377),(1928,517961789863297055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x164c08686090099 0x1c5438e87190a76 0x1c32026c019002e 0x1c04304804d00d6) (w 0x1c5438e8719021a 0x6400b87110226 0x3b6c0778056809b 0x2bbc4ae8a4b022e)) (q (w 0x1c4400c809f0afa 0x64a026c04d002e 0x4343048017003e 0x7e02682f70032) (w 0x64086860900c1 0x5c383801f0132 0x2d4055880a803f 0x13426f870c809b))) (q (q (w 0x1c1c1628edb0c12 0x1c4400f8c1b0f6a 0x13600c810d002e 0x15f4077895d1785) (w 0x3b6c6ef804d0e32 0x7e00b801f1836 0xbb2026c5471901 0x182400b801f007e)) (q (w 0x6676d8019021a 0x6200fcc5703dd 0x112c029405781ae 0x15c03684fb059a) (w 0x52029c019002e 0x8a00ac019008e 0xb1401b80190a3e 0x1c1c00a8c1b0f6a)))) (q (q (q (w 0x1a6c4994015802e 0x12200ac017002a 0x369a011c0150c46 0x3b6c0298017002a) (w 0x8c54a80191436 0x62011c025002b 0x1c5a00cc023008e 0x6400a801700ce)) (q (w 0x164c31f8706802b 0x12f43fd870e802f 0x1a0c38c80171032 0x234438a871d0e22) (w 0x1ba200bc0150002 0x15f4384810b105e 0x6445a863e8033 0x1c7438385110162))) (q (q (w 0x5c00a80010e2a 0x7f404b86ee8033 0x7f45f981e48047 0x1c243888e43105e) (w 0x1c242f186e90afa 0x1c7400b80190afa 0x63200bc0150002 0x178c0cf848705e2)) (q (w 0x1ba40ec40198afa 0x4012c7090e2a 0x26a46904037802a 0x18bc37285ab035e) (w 0x1c641c8835906be 0x11c011809a808f 0x5c34180370f6a 0x446887090e0e))))) (q (q (q (q (w 0x8e00b851f002a 0x2c4042822d0135 0x5c01287b5008e 0x8c46887090e0e) (w 0x5c28f80150002 0x54000871c802f 0x10c4044017802e 0x2042bc40238fb6)) (q (w 0x2dfc1db840102b6 0x5a012c51113de 0x54082403780b6 0x5c01287e6808f) (w 0x1c542c98718804b 0x9414d87e68093 0x177430b839280a7 0xaf420086a100ba))) (q (q (w 0x15e3f3801711aa 0x5c02b83050e35 0x12401280530166 0x5c17b824f006e) (w 0x27ac05940258d06 0x3e437080b2806f 0x10742a6404981d6 0x2e2029c017004a)) (q (w 0x3964082405780be 0x300a02dc0150e0e 0x1a46bd83590bde 0x2e0c10e8a25067e) (w 0xb14590857d125e 0x5c17b805b0a22 0x944d8802500a6 0x14c2014025802e)))) (q (q (q (w 0x94341801705ee 0x100407b8434802f 0x64c029c881004b 0x5c003887f0f6a) (w 0x1ba438e405b802a 0x17e3f886e480bb 0x1c04f80f30339 0x16e02d8015002e)) (q (w 0x1c02d887f130d 0x12c2030c015002e 0x5c003875f10fe 0x1ec45d4067802a) (w 0x54030805b00ce 0x21fc25880be80cf 0x18400a8017000e 0x1ec3d4406980ce))) (q (q (w 0x1a42d180670dd2 0x1ca033c05b00c2 0x7a41814069802a 0x3464161406b81f6) (w 0x199409c814b0332 0x87c03580030382 0xd0419f8405038a 0x11dc2ec8c0306b2)) (q (w 0x157414785c70b86 0xb14086887f0a36 0x16c05885030c4a 0x1c030806700d2) (w 0x19c28f8017002a 0x540038c1a8007 0x252001c003002e 0x23a003c4a90772)))))) (q (q (q (q (q (w 0x143455d87f90416 0xca41048c5880b7 0x1b3a030c12905d2 0xc17f80ed18f2) (w 0x543af82c50c06 0x19c182853c80cf 0x5406180c5178a 0x2ca033c0170006)) (q (w 0x171c0ab847515b2 0x5c301800305ee 0x140c00a875f058a 0x5403f870900ce) (w 0x574200855e80cf 0x30c0238c0100d7 0xc00b807f018a 0x3140618c05002a))) (q (q (w 0x54001801700fe 0x11c29e806a80db 0x54a039c0170006 0xc17b80150282) (w 0xf5c0384081802e 0x37c5ad81d118ae 0xff4078895d05ba 0x5c03f80810b06)) (q (w 0x23e28180150006 0x180c63c805700d5 0x2e0a02bc0170006 0x102c03585470b0a) (w 0x3e431a80571802 0x1b404780b3008e 0xc00b807f00ce 0x271c4884057802a)))) (q (q (q (w 0x17b41db83c701b2 0xee430f83251376 0x18d402b854900e2 0x23c059804701f2) (w 0xc00b807f00da 0x335c5c14047802a 0x319c03940578b0a 0x5c023830500ae)) (q (w 0x1b404786350006 0x180c02984b0808f 0x5c03f80470e0e 0x13430f4047802a) (w 0x95c012879c809b 0x5c03f860305ee 0x1ef400a877b0006 0x29c45624025808e))) (q (q (w 0x942a0809f01e6 0x5c001801500fe 0x5542818080804b 0x11e00b8003002a) (w 0x31e45e281911785 0x14e06180c5067a 0x54029801500fd 0x14e01280170006)) (q (w 0x18d402689f91ae5 0xcf46668c790016 0x9400b8003002a 0x31e449b819480af) (w 0x15c02940678bde 0x32540d180c480a7 0xc3018067144e 0x543b38025002e))))) (q (q (q (q (w 0x14e02b80530f7a 0x14c2a08013105d 0x5c0018015004a 0x15cc200801e8027) (w 0x1d0c5138c0118b2 0xeda00fc01502aa 0x13dc10485ed138a 0x962a4861f1376)) (q (w 0x315c012808f0c69 0x5c0098c01003e 0xc144a8401f8006 0x13dc30f80b3138a) (w 0xff41db80470a8e 0x7c4e48b5b0bda 0x4e00b80030026 0x4c00b871f0005))) (q (q (w 0x31dc30188cc8007 0xc17340138006 0x5400688b2802f 0x3600180170026) (w 0x4c07087fd10d5 0xc140268003002e 0x3407080b31e22 0xc45980131296)) (q (w 0x374247400d802e 0x4e26881630936 0x7e00a80010e0d 0x966ab83590df9) (w 0x11e00a80010599 0x14e00a80010e11 0x188c00a80010989 0x3600682ab0006)))) (q (q (q (w 0x11e0018c77008d 0x36c33d80cf00bd 0x144c468800d000a 0x5400080530006) (w 0xc45b8e61003e 0x48c41780150002 0x540008047116e 0x22da00fc003001a)) (q (w 0xc006801712ea 0x5e00a8001003e 0x3d200fc64d0e39 0x205c27a8bc30876) (w 0x3984139805f013e 0x1c746ce801f00b2 0xc383871111a2 0x14c48f80150002))) (q (q (w 0x4ea00fc017001a 0x9c313882f0246 0x4001801f00d2 0x5c006891f002a) (w 0x64c4ba8058803f 0x5c48f80150002 0x34001801f0c46 0xc13e8716802f)) (q (w 0x3448f80150002 0x59c3834001802e 0xbdc0068211002a 0xc49c40158002) (w 0x5600a8001001a 0x144c04980cb13ad 0x42a0809f0006 0x3400a8801001a))))))) (q (q (q (q (q (q (w 0x27420640018002 0x363cd87168007 0x200ac255118d 0xe0c0004017865a) (w 0x860108176803f 0x2013c36b0001 0x51c00040478ac2 0x15e0a1800080a7)) (q (w 0x202cc3570001 0x3bc4000405f86e2 0x1a61a8800080cf 0x2035c3530001) (w 0xd24000406d868e 0x1ce1b7800080e3 0x203fcac90001 0x2cbc000408196ba))) (q (q (w 0x25e2428000811f 0x336a04ccc0b0001 0x1bcc000409b802e 0x2ae39d8000813b) (w 0x2058c61b0001 0x16ec00040b58526 0x2fe2a780008173 0x2061c2cb0001)) (q (w 0x1cc400040c58496 0x33e10380008197 0x206bcb5f0001 0x75400040d982a2) (w 0x5e00b80348003 0x1c7446884bd1031 0x1c2201ac7190e2a 0x272a06dc71d1a52)))) (q (q (q (w 0x18bc31885cb16de 0x14e0298057137e 0x19a057c603015d 0x32d405940dd849e) (w 0x2e342ad862e81bf 0x180c06e40e180e2 0x9ac0f3838e81bb 0x112a077c28d0e06)) (q (w 0x10fc21540f1810e 0x198c25a877b0772 0x2eb436780b301d6 0x14ec0338eb1161e) (w 0x1ddc0f5896901e7 0x1c243bf8787177a 0x384033801f159e 0x328403340f58a22))) (q (q (w 0x328c66187a881ef 0x144456780f781ee 0x3d40708067051a 0x19c00f80f5137a) (w 0x15e411a8dae81eb 0x2a7436f80cb0166 0x1e944e9822f0002 0x3d438c80cd0f06)) (q (w 0x144407881bd159e 0x38400f8067010e 0x3332057c067015e 0x213c02c805f09f6) (w 0x7c057817d09a2 0x2bc404d40af81c2 0x30dc05e409b8482 0x3c6785893081c3))))) (q (q (q (q (w 0x2ef40bc80ed0d9e 0x2bc5098bc501c2 0x7c38480bd135e 0x3945e240f580ce) (w 0x8f400083b700e6 0x3e436780b3007a 0x2eb405e89af01da 0x1c2407a8acf0eee)) (q (w 0x2bc00f851100ce 0x3840774001817a 0x3740008087043a 0x213c268403d80ce) (w 0xa34495835900b2 0x374000803d00ce 0x8bc07886de8003 0x284c6b78c370f4a))) (q (q (w 0x7c3c18719015e 0xf60008067135e 0x32c2ba86291375 0x33416a803d00b2) (w 0x19c05780870a22 0x21c30188910002 0xc1c17e400180ce 0x17c009403d8582)) (q (w 0x5f428f8ccd067a 0x7c00080138016 0x112c03d8ad08003 0x91a039c0670002) (w 0x1ce03380730c06 0x34a43ac841f0601 0x190c3cf872b007a 0xf6041808d177a)))) (q (q (q (w 0x24bc2be80710c61 0x14440008073017a 0x91c06e8ae30003 0x1dfa039c60300ce) (w 0x1f0c033801f0036 0x23461b87a08037 0x6e38a801b00ce 0x1f3c146801f0efd)) (q (w 0x19c013801b0bbe 0x19c114892e8037 0x18f41364083817a 0x190a057c06703d6) (w 0x198c3ce8bf90462 0x1e943bb86510da6 0x1f461b801f0d66 0x19c05e80af011a))) (q (q (w 0x294c60088d0815f 0x2bc38c801f0e12 0x2f400d80670106 0x144400080730c7a) (w 0x2be57180bc8107 0x1e1c61b80f30eed 0x7c3f187831802 0x31bc36f40cb80ce)) (q (w 0x17bc61b87a5045e 0xa440e640dd80ce 0xfca070cacf009e 0x1a341e68033014e) (w 0x107c02082e90096 0x8bc5d686df01d6 0x8f41db80e10f4a 0x3742aa8a9d0166)))))) (q (q (q (q (q (w 0x1cf43e380cd0cb6 0x32c14682870502 0x6c0ee805505ae 0x19c00f87e3135e) (w 0x23461b856c8037 0x2f4057801f0036 0x144400080730c7a 0x10ba00dc08300ce)) (q (w 0x6c013801f0bbe 0x2f400080670106 0x2e4037401b80e6 0x35c02c82ef09f6) (w 0x9c00f8ae305c2 0x5f400081df00ce 0x15bc02c401b8036 0x134c01382e112ba))) (q (q (w 0x6c04388910002 0x24ba000c60300ce 0x93c288801b80d6 0xce000860300ce) (w 0x4b401080630001 0x355a010c0010066 0xa3401487030136 0x6c38c8a53060e)) (q (w 0x16840f5801f0e12 0x8438087130e2a 0x1574000851100ce 0x6301806703b6) (w 0x1ea401e825f1a51 0x6e04686030eee 0x1eea010c25f0601 0x1b74481854b17f2)))) (q (q (q (w 0x1943c086210126 0x16741308ccb0112 0x144c000806707b2 0x9d46654029803e) (w 0x4033802907b2 0x2f40338603001a 0x27c3748f04801b 0xa6006801f0e12)) (q (w 0x19c00f87091386 0x294c182804c8067 0xa438c803300fe 0x4006801f0e12) (w 0x3b440af402980ce 0xce014800102d6 0x177c0138cf118e5 0x19c019808d1756))) (q (q (w 0x3404f80290002 0xedc038839c804f 0x22c2f686d5142e 0x297c2a0801d0c32) (w 0x15f4013809317f6 0x3400f8067013e 0x3a944d7401d8002 0xa40bc80eb0312)) (q (w 0xa40b58001001a 0xa400f801b004f 0x32dc225401b80ce 0x9c046823100ce) (w 0x7c033801d0036 0x444006401b8052 0x600d80290002 0x10fc5d68ab71159))))) (q (q (q (q (w 0x4c02b8ccc801b 0x6000801f0a3e 0x1b4a009c28d09cd 0xaaa00dcc751216) (w 0x344081401d8002 0x245a013c50d0072 0x33c013802994a6 0xcf400e897d0002)) (q (w 0xf7c014403380ce 0x744be80670066 0xa600080cf067a 0x4033850d000d) (w 0x13b2003c8290166 0x25f448b803394a6 0x3b1c1384039867a 0x2743a1800903e6))) (q (q (w 0x27d401c850d000e 0xa405980511052 0x1e00e800100ce 0x9a004c0010031) (w 0x26000800907be 0x1c4200cc001124d 0x30c2013c6c50242 0x1acc3d485e305e2)) (q (w 0x2940138cc5175a 0x2405980510032 0x19c19e80070afa 0x1e00e897d0002) (w 0x143404b87fb0141 0x3ac43bb40098002 0x43fd40278e12 0x9e01386ce8053)))) (q (q (q (w 0x147c018897d0066 0x19c00380290166 0x1b4a003c01d0002 0x2b40334031861a) (w 0xe6000871e8067 0x19c01980d91d69 0x1e82019c0011836 0x9c033403d802e)) (q (w 0x10652980ce804f 0x9a025c0b11231 0x940674027867a 0x960338001016e) (w 0x944be811d0325 0x13600080671996 0x193a02ac0d30c99 0x323c3ae838d00d2))) (q (q (w 0x11406186b30f4a 0x1b4c1848cc51506 0x134059805101b2 0x19c0038ccb0002) (w 0x19a026c027067a 0x274400080cf1dce 0x1660008067019e 0x2342fe88c90dc5)) (q (w 0x19c00080b710de 0x1824059405980b2 0x9c19e804d00b2 0x403a80d8809b) (w 0x3b400b4059867a 0x402c86d30f42 0x166026833d00ce 0xcf402c80251055)))))))) (q (q (q (q (q (q (w 0x362012c04d004e 0x1446b4801b00a2 0xcf4033804d004a 0x1a436c401b804e) (w 0x2004060871c804b 0x1040338ccb0002 0xcf4003800100ce 0x6c3628027061a)) (q (w 0x16648586c4809b 0x27407482f50965 0x3ac0c980010a1e 0x13438a81eb00b2) (w 0x9c03380071996 0x104033404d8036 0x181c38a88010002 0xcf4000804d10fe))) (q (q (w 0x6c3628027061a 0x27c02a8f048083 0x1444398a830e32 0x9c00d86c50082) (w 0x19c0038ccb067a 0x1ddc07e80d88037 0x412240278036 0x19c0008a83019e)) (q (w 0x106013801b01ce 0x114029813d1369 0x9c06c80310612 0x19c0038ccb0002) (w 0x182402080510166 0x6c28f80410166 0x3a402986d8804f 0x19c66580010326)))) (q (q (q (w 0x114058862e8063 0x1c7453183590326 0x2cc5418719002a 0x19c66580010062) (w 0x42438a40158d8a 0x5443f88730c0e 0x9c384851f0002 0x5a003c0070036)) (q (w 0x1b3c3bf80ed0c0e 0x19c00088570e12 0x215c0014015800e 0xe00080c70002) (w 0x19c06780130029 0xe00080070006 0x1c05989eb0e11 0x2cb40e780948027))) (q (q (w 0x17cc3a18b7b078e 0x4033850d0d8e 0x1f747548908802b 0x2cc529801b8dbe) (w 0x296c1ea810e804f 0x2740278743008e 0x56000850d002a 0x4c00e897d004d)) (q (w 0xc003801500ce 0x1dfc4dc87868027 0x2cc4be8a530d9e 0x1c03d8012804f) (w 0xc642b80068027 0x11a40cb84b7008d 0x13bc2048005090e 0xc428785e901a2))))) (q (q (q (q (w 0x4c00380010006 0x1c6c41b83268007 0x1dea018c0011802 0x112020c709037e) (w 0x19c0448309121e 0x2cc4fa8041008b 0x20a44be801300a2 0x113400380030062)) (q (w 0x4e00980070002 0x4c01880270035 0x4e00180b300ce 0xeda00dc0070812) (w 0x2192013c001024a 0x9e0138587011e 0xc60038013020e 0x14405980a908bd))) (q (q (w 0x27d40188d6900ce 0x1c4ba801b0006 0xe00f802b0026 0x19c0008bad0079) (w 0x400b8066800f 0xf7c74b80468027 0x4286848708d2 0xcc5d68642802f)) (q (w 0x3e40008c1b00ce 0x2cc0008c1b002a 0x5e01c8019002e 0x202405f85850d85) (w 0xc0008043106e 0x1ef200dc001063a 0x1dec5c389c1175e 0x37c033402b810e)))) (q (q (q (w 0xce27680668063 0x2fe4321830f1a95 0x19c0158031051a 0xac01a87108057) (w 0x20ac01480b30066 0xa6a014c01b002e 0x21e4496402b8002 0xae01580368063)) (q (w 0xa401589c30e11 0x3952014c01b00ce 0x121c06a8e970d7e 0x1a015c0030002) (w 0xa401580b301f2 0x1e00b801b1056 0xa4003805d0e11 0x1e014807b0036))) (q (q (w 0x4a00bc0130f71 0x3da014c77f01f2 0x54004402b851a 0x21403b88d28013) (w 0x198c00080670afa 0xca01ac0090006 0xba015c0670056 0xa401a802b0002)) (q (w 0x2cc41480810012 0x6c00380010ff6 0xa2c00d80da8013 0x1c00186630d4e) (w 0x1e03380090e12 0x2600180010045 0xb405581f31c91 0x5f4001805717d6)))))) (q (q (q (q (q (w 0xd9c004882f0016 0x64000850d000e 0x1d0c04e8bc5002a 0x663bd80010a1a) (w 0x11d44c88bcb15a9 0x2c02b8099186e 0x2054086877b097a 0x6400383670012)) (q (w 0x66003810d0c12 0x1fe45b3800f05a5 0x3e000850d0006 0x82403080c90255) (w 0x27464a800f03e6 0x143400a805b0e86 0x2c0be800300ce 0x17c2ef8009105e))) (q (q (w 0xcac000800706ce 0x3e400c8191061e 0x2440a810d0c12 0x2e033800706ce) (w 0x306c3888abf0e29 0x177c08d800b0e12 0xd9c02f8009102a 0x147c003810d0002)) (q (w 0x15c40334007800e 0x215c00687768013 0x47c059400b80ce 0x222c3c387830016) (w 0x14321400b8ef6 0x4040048395008e 0x33c3708487051a 0x26001800100ce)))) (q (q (q (w 0xa341ca89cd0c85 0x3406c87a4801b 0x193a006c0f900ce 0x1fdc360845715be) (w 0x2a7403c807d11c6 0x11401d830f07aa 0x2cc07c800d000a 0x19c04480010012)) (q (w 0xc407480c50c76 0x21ba004c00b00ce 0xc246da82ad1dce 0x19c044800b0012) (w 0x92004c007003a 0xbc4158400b8002 0x3e32188d4801b 0x291427780911a91))) (q (q (w 0x2e340598bad001e 0x1b452d800b0092 0x3a406182bd00d2 0x27c000800700ce) (w 0x2d463d8638801f 0x4243800b0d42 0x19c66581188017 0xecc1e380a2802b)) (q (w 0x5e403c8015004e 0x2cc41480f9175a 0x1c033800f0016 0x34a2004c009003a) (w 0x5e43d486430042 0x124056400f975a 0x19c00780670002 0x2eb432182fe801f))))) (q (q (q (q (w 0x11a415e882b00ce 0x124003850f0002 0x56004801d0002 0x5400280bb008d) (w 0xc000848708d2 0x5600380090a1e 0x20ac07f80130fa5 0x2cc07c801701f2)) (q (w 0x74004882b002a 0x4e2e589188013 0x2e033800b04f1 0x2e3400682030d4d) (w 0x27c5e1806900da 0x19c3868a530e32 0x150c22a83ae801b 0x1c6404f80271786))) (q (q (w 0x1433d83d514a6 0x19c00580b3001a 0x30c06282bd1202 0x1c326806701d2) (w 0x1c24000806701c6 0x1c4438e88d110fe 0x1342004c01d0012 0x3a406280570026)) (q (w 0x24003800106ce 0x1c033803f0326 0x26004810d0c12 0x2e0008857081d) (w 0x31407480010095 0x238c008400d800e 0x14251807900fa 0x19c07c800f02f2)))) (q (q (w 0x2ac0018663000e 0x2c41480b30002 0x582000c009003a 0x400e80671906) (w 0x36a000c00d000e 0x1c24353828b003a 0xc03386630002 0x7c004851f0012)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h27 h79 h91 h95 h97 h108 h109 h110 h114 h126 h184
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u18 Z972 18),(R u109 Z1892 109),(R u63 Z3030 63)⟩,⟨Z310,Z1184,(R u109 Z2096 109),Z3639⟩,⟨Z547,(R (R (R u27 Z1366 27) u31 31) u155 155),(R (R (R Z2487 u108 108) u110 110) u128 128),(R Z3961 u79 79)⟩,⟨Z779,Z1547,Z2783,Z4074⟩⟩,⟨⟨(R u65 Z116 65),Z1037,Z1965,(R (R Z3123 u108 108) u128 128)⟩,⟨Z362,Z1215,Z2170,Z3868⟩,⟨Z612,Z1438,(R Z2616 u179 179),Z3985⟩,⟨Z795,(R u95 Z1640 95),(R u63 Z2824 63),Z4108⟩⟩,⟨⟨Z185,(R u18 Z1081 18),Z2020,(R u63 Z3241 63)⟩,⟨(R u1 Z417 1),(R u27 Z1239 27),Z2233,Z3916⟩,⟨(R u109 Z653 109),(R (R Z1470 u31 31) u157 157),Z2678,Z4011⟩,⟨(R Z828 u79 79),Z1769,(R Z2933 u185 185),Z4139⟩⟩,⟨⟨(R u65 Z233 65),Z1139,Z2052,Z3328⟩,⟨Z497,(R u82 Z1319 82),(R u63 Z2392 63),Z3937⟩,⟨(R Z719 u110 110),Z1512,Z2720,Z4051⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 Z1800 34),(R u126 Z2992 126),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z998 82),(R Z1901 u97 97),(R u63 (R u27 Z3037 27) 63)⟩,⟨Z317,Z1189,(R u109 Z2103 109),Z3706⟩,⟨(R (R Z564 u79 79) u91 91),(R u27 Z1398 27),Z2512,(R Z3966 u79 79)⟩,⟨Z783,(R u95 (R (R Z1600 u79 79) u91 91) 95),(R u126 Z2794 126),Z4079⟩⟩,⟨⟨(R u65 Z126 65),Z1051,(R Z1982 u167 167),(R u126 Z3221 126)⟩,⟨Z391,Z1223,(R Z2195 u171 171),Z3899⟩,⟨(R Z616 u108 108),(R Z1442 u91 91),Z2624,Z3989⟩,⟨Z815,(R u34 (R u1 Z1666 1) 34),Z2869,Z4112⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1108 82),Z2031,(R u63 Z3269 63)⟩,⟨(R u65 Z434 65),Z1267,Z2242,Z3921⟩,⟨(R Z665 u79 79),(R u95 Z1475 95),Z2682,Z4018⟩,⟨(R u18 (R u1 Z840 1) 18),Z1779,Z2946,Z4147⟩⟩,⟨⟨Z275,(R (R Z1151 u31 31) u151 151),Z2056,Z3495⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),Z2435,Z3943⟩,⟨(R Z723 u110 110),Z1532,(R Z2726 u181 181),Z4057⟩,⟨(R u27 Z934 27),(R u98 Z1828 98),(R u126 Z2998 126),(R u27 Z934 27)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1008 82),(R u98 Z1937 98),(R Z3093 u188 188)⟩,⟨Z330,Z1197,(R u34 Z2119 34),Z3773⟩,⟨(R Z588 u140 140),(R u27 Z1403 27),(R (R Z2538 u97 97) u114 114),(R Z3972 u79 79)⟩,⟨Z787,(R (R Z1629 u31 31) u160 160),(R u63 Z2808 63),Z4091⟩⟩,⟨⟨(R u65 Z130 65),Z1064,(R (R Z2005 u111 111) u119 119),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨Z400,Z1227,(R (R Z2218 u108 108) u111 111),Z3904⟩,⟨Z620,Z1454,(R (R Z2642 u119 119) u123 123),Z3996⟩,⟨Z819,(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4119⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1115 82),Z2041,(R u63 Z3273 63)⟩,⟨(R u65 Z446 65),(R Z1282 u91 91),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3926⟩,⟨Z699,(R u95 Z1485 95),Z2692,Z4023⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,(R (R Z2960 u123 123) u125 125),Z4155⟩⟩,⟨⟨Z288,(R u95 Z1157 95),Z2060,Z3505⟩,⟨(R u27 Z522 27),(R u27 Z1343 27),(R Z2458 u176 176),Z3949⟩,⟨Z735,(R u126 Z1536 126),Z2745,Z4062⟩,⟨Z950,(R u98 Z1841 98),Z3007,Z950⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1012 82),(R u98 Z1950 98),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z342,Z1211,(R u98 Z2151 98),Z3847⟩,⟨Z597,Z1432,(R u34 (R u18 Z2561 18) 34),(R Z3977 u79 79)⟩,⟨Z791,(R u95 Z1634 95),(R u63 Z2817 63),Z4099⟩⟩,⟨⟨Z174,Z1072,(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63)⟩,⟨Z404,Z1231,Z2226,Z3912⟩,⟨(R Z640 u45 45),Z1465,Z2647,Z4007⟩,⟨Z823,Z1746,Z2912,Z4135⟩⟩,⟨⟨(R u65 Z226 65),Z1126,Z2045,Z3319⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),Z2342,Z3932⟩,⟨Z705,Z1500,(R Z2697 u114 114),Z4030⟩,⟨(R u82 Z903 82),(R Z1794 u97 97),Z2965,Z4160⟩⟩,⟨⟨Z300,(R u95 Z1166 95),(R Z2089 u45 45),Z3586⟩,⟨(R u27 Z531 27),(R u27 Z1355 27),(R (R (R Z2483 u108 108) u110 110) u111 111),Z3956⟩,⟨(R (R Z749 u31 31) u143 143),(R u126 Z1541 126),(R (R Z2752 u119 119) u125 125),Z4068⟩,⟨(R Z965 u91 91),Z1881,(R u63 Z3023 63),(R Z965 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z981 18),(R u109 Z1893 109),(R u63 (R u27 Z3031 27) 63)⟩,⟨Z314,Z1185,(R u109 Z2097 109),Z3641⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R u27 Z1367 27) u31 31) u155 155),Z2488,(R Z3962 u79 79)⟩,⟨Z780,(R u127 (R u95 Z1583 95) 127),(R u126 Z2787 126),Z4075⟩⟩,⟨⟨(R u65 Z117 65),Z1038,Z1968,(R u63 Z3135 63)⟩,⟨(R Z377 u136 136),Z1216,Z2183,Z3895⟩,⟨(R Z613 u108 108),Z1439,(R Z2619 u179 179),Z3986⟩,⟨Z796,Z1644,(R u63 Z2826 63),Z4109⟩⟩,⟨⟨Z186,(R u18 Z1087 18),Z2021,(R u63 Z3242 63)⟩,⟨(R u1 Z421 1),(R u27 Z1247 27),Z2235,Z3918⟩,⟨(R u109 Z654 109),(R (R Z1471 u31 31) u157 157),Z2679,Z4012⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,(R Z2934 u185 185),Z4141⟩⟩,⟨⟨(R u65 Z237 65),Z1141,Z2053,Z3422⟩,⟨Z498,(R u82 Z1322 82),(R u63 Z2399 63),Z3938⟩,⟨(R Z720 u110 110),Z1514,(R Z2721 u181 181),Z4053⟩,⟨Z917,(R u34 Z1811 34),Z2994,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z999 82),(R u34 Z1910 34),Z3071⟩,⟨Z318,Z1190,Z2106,Z3756⟩,⟨Z565,(R u27 Z1399 27),Z2513,(R Z3967 u79 79)⟩,⟨Z784,Z1606,Z2795,Z4081⟩⟩,⟨⟨(R u65 Z127 65),Z1053,(R Z1983 u167 167),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨Z392,Z1224,(R Z2196 u171 171),Z3900⟩,⟨(R Z617 u108 108),(R Z1444 u91 91),Z2630,Z3993⟩,⟨Z816,(R u34 (R u1 Z1668 1) 34),Z2897,Z4115⟩⟩,⟨⟨Z194,(R u82 Z1109 82),Z2034,(R u63 Z3270 63)⟩,⟨(R u65 Z437 65),Z1268,(R u109 Z2320 109),Z3922⟩,⟨Z671,(R u95 Z1476 95),Z2683,Z4019⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,Z2947,Z4149⟩⟩,⟨⟨Z276,(R (R Z1153 u31 31) u151 151),Z2057,Z3496⟩,⟨Z512,(R u82 Z1329 82),Z2448,Z3945⟩,⟨Z725,(R u126 Z1533 126),Z2732,Z4059⟩,⟨(R u27 Z935 27),(R u98 Z1829 98),Z3001,(R u27 Z935 27)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1009 82),(R u98 Z1938 98),(R Z3094 u188 188)⟩,⟨Z332,Z1199,(R u34 Z2122 34),Z3774⟩,⟨(R Z590 u140 140),(R u27 Z1404 27),(R (R Z2539 u97 97) u114 114),(R Z3973 u79 79)⟩,⟨Z788,(R (R Z1630 u31 31) u160 160),(R u63 Z2811 63),Z4093⟩⟩,⟨⟨Z139,Z1065,(R Z2006 u111 111),(R u63 Z3232 63)⟩,⟨Z401,Z1228,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3906⟩,⟨Z621,Z1456,(R Z2643 u119 119),Z3999⟩,⟨Z820,(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4120⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1119 82),Z2042,(R u63 Z3274 63)⟩,⟨(R u65 Z447 65),(R Z1283 u91 91),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3928⟩,⟨Z700,(R u95 Z1487 95),Z2693,Z4025⟩,⟨(R u18 (R Z900 u2 2) 18),Z1790,(R (R Z2961 u123 123) u125 125),Z4156⟩⟩,⟨⟨Z293,Z1158,Z2063,Z3517⟩,⟨(R u27 Z524 27),(R u27 Z1344 27),(R Z2459 u176 176),Z3950⟩,⟨(R (R Z745 u31 31) u143 143),Z1538,(R (R Z2747 u119 119) u125 125),Z4063⟩,⟨Z953,(R Z1850 u108 108),(R u126 Z3010 126),Z953⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1021,(R Z1955 u110 110),(R (R Z3119 u123 123) u128 128)⟩,⟨Z345,Z1212,(R u98 Z2152 98),Z3849⟩,⟨Z599,Z1433,Z2594,(R Z3978 u79 79)⟩,⟨Z792,(R u95 Z1635 95),(R u63 Z2820 63),Z4103⟩⟩,⟨⟨Z175,Z1074,Z2011,(R u63 Z3237 63)⟩,⟨Z405,Z1234,Z2228,Z3913⟩,⟨Z650,Z1466,Z2652,Z4008⟩,⟨(R Z824 u79 79),Z1751,Z2919,Z4136⟩⟩,⟨⟨(R u65 Z227 65),Z1129,Z2046,Z3321⟩,⟨Z455,(R u18 Z1299 18),Z2344,Z3934⟩,⟨Z711,Z1501,(R Z2699 u114 114),Z4031⟩,⟨(R u82 Z906 82),(R Z1795 u97 97),Z2969,Z4162⟩⟩,⟨⟨Z305,(R u95 Z1169 95),(R u109 Z2091 109),Z3613⟩,⟨(R u27 Z532 27),(R u27 Z1361 27),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3957⟩,⟨(R (R Z750 u31 31) u143 143),(R u126 Z1542 126),Z2753,Z4070⟩,⟨(R Z967 u91 91),Z1882,(R u63 Z3024 63),(R Z967 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z985 18),Z1894,(R u63 Z3035 63)⟩,⟨Z315,Z1186,Z2100,Z3651⟩,⟨(R (R Z561 u79 79) u91 91),Z1394,Z2499,(R Z3963 u79 79)⟩,⟨Z781,(R u127 (R u95 Z1588 95) 127),(R u126 Z2788 126),Z4076⟩⟩,⟨⟨(R u65 Z118 65),Z1046,Z1977,(R u63 Z3137 63)⟩,⟨Z382,Z1218,(R Z2191 u171 171),Z3896⟩,⟨(R Z614 u108 108),Z1440,(R Z2620 u179 179),Z3987⟩,⟨Z797,(R Z1658 u128 128),Z2859,Z4110⟩⟩,⟨⟨Z187,(R u82 Z1103 82),Z2028,(R u63 Z3244 63)⟩,⟨(R u1 Z423 1),(R u27 Z1248 27),Z2236,(R Z3919 u79 79)⟩,⟨(R u109 Z663 109),(R (R Z1473 u31 31) u157 157),Z2680,Z4013⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,(R Z2935 u185 185),Z4143⟩⟩,⟨⟨(R u65 Z238 65),Z1142,Z2054,Z3445⟩,⟨Z504,(R u82 Z1323 82),(R u63 Z2401 63),(R Z3940 u79 79)⟩,⟨(R Z721 u110 110),Z1529,(R Z2722 u181 181),Z4054⟩,⟨(R u27 Z922 27),(R u34 Z1812 34),Z2995,(R u27 Z922 27)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1000 82),(R u34 Z1916 34),Z3081⟩,⟨Z320,Z1191,(R u109 Z2109 109),Z3765⟩,⟨Z571,(R u27 Z1400 27),Z2525,(R Z3969 u79 79)⟩,⟨Z785,Z1617,(R u126 Z2799 126),Z4085⟩⟩,⟨⟨(R u65 Z128 65),Z1057,(R Z1984 u167 167),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z395,Z1225,Z2211,Z3902⟩,⟨Z618,Z1447,Z2636,Z3994⟩,⟨Z817,(R u34 (R u1 Z1669 1) 34),Z2898,Z4116⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1113 82),Z2039,(R u63 Z3271 63)⟩,⟨(R u65 Z441 65),Z1271,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3924⟩,⟨Z679,Z1478,Z2690,Z4020⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2948,Z4153⟩⟩,⟨⟨Z281,(R (R Z1154 u31 31) u151 151),Z2058,Z3498⟩,⟨(R u27 Z518 27),(R u82 Z1332 82),Z2453,Z3946⟩,⟨Z726,Z1534,Z2733,Z4060⟩,⟨Z940,(R u98 Z1837 98),(R u126 Z3003 126),Z940⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1010 82),(R u98 Z1943 98),(R Z3096 u188 188)⟩,⟨Z333,Z1200,(R u34 Z2125 34),Z3799⟩,⟨Z593,Z1413,(R u34 (R u18 Z2551 18) 34),(R Z3975 u79 79)⟩,⟨Z789,(R (R Z1631 u31 31) u160 160),(R u63 Z2814 63),Z4095⟩⟩,⟨⟨Z172,Z1069,(R (R Z2008 u111 111) u119 119),(R u63 Z3233 63)⟩,⟨Z402,Z1229,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3907⟩,⟨Z630,Z1457,(R (R Z2645 u119 119) u123 123),Z4000⟩,⟨Z821,(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4121⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1120 82),Z2043,Z3317⟩,⟨(R u65 Z449 65),(R Z1285 u91 91),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3929⟩,⟨Z702,Z1490,(R Z2695 u114 114),Z4028⟩,⟨(R u82 Z901 82),Z1791,(R Z2963 u125 125),Z4158⟩⟩,⟨⟨(R Z296 u66 66),(R u95 Z1160 95),Z2064,Z3524⟩,⟨(R u27 Z528 27),(R u27 Z1350 27),(R Z2460 u176 176),Z3952⟩,⟨(R (R Z747 u31 31) u143 143),(R u126 Z1539 126),(R (R Z2748 u119 119) u125 125),Z4065⟩,⟨Z962,Z1852,(R Z3015 u114 114),Z962⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1023,Z1958,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨(R Z347 u79 79),Z1213,(R u98 Z2163 98),Z3854⟩,⟨Z605,Z1436,Z2607,(R Z3979 u79 79)⟩,⟨Z793,(R u95 Z1637 95),(R u63 Z2821 63),Z4105⟩⟩,⟨⟨Z176,Z1076,Z2014,(R u63 Z3238 63)⟩,⟨Z406,Z1235,Z2229,Z3914⟩,⟨(R u109 Z651 109),(R (R Z1468 u31 31) u157 157),Z2656,Z4009⟩,⟨(R Z826 u79 79),Z1763,Z2922,Z4137⟩⟩,⟨⟨(R u65 Z231 65),Z1130,Z2047,Z3325⟩,⟨Z486,(R u18 Z1306 18),(R u63 Z2388 63),Z3935⟩,⟨Z714,Z1502,Z2700,Z4032⟩,⟨(R u82 Z907 82),(R Z1796 u97 97),(R Z2990 u62 62),Z4163⟩⟩,⟨⟨Z308,(R Z1178 u119 119),Z2093,Z3632⟩,⟨Z534,(R (R (R u27 Z1363 27) u31 31) u155 155),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3958⟩,⟨Z777,(R u126 Z1545 126),(R u126 Z2781 126),Z4071⟩,⟨Z970,(R u109 Z1886 109),(R u63 (R u27 Z3025 27) 63),Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z997 82),(R u109 Z1898 109),(R u63 (R u27 Z3036 27) 63)⟩,⟨Z316,Z1187,(R u109 Z2102 109),Z3690⟩,⟨(R (R Z563 u79 79) u91 91),(R u27 Z1395 27),Z2511,(R Z3965 u79 79)⟩,⟨Z782,(R u127 (R u95 Z1594 95) 127),(R u126 Z2793 126),Z4077⟩⟩,⟨⟨(R u65 Z125 65),Z1048,(R Z1979 u167 167),(R u63 Z3139 63)⟩,⟨Z388,Z1222,(R Z2193 u171 171),(R Z3897 u79 79)⟩,⟨(R Z615 u108 108),(R Z1441 u91 91),Z2623,Z3988⟩,⟨Z814,(R u34 (R u1 Z1663 1) 34),Z2866,Z4111⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1107 82),Z2029,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨(R u1 Z424 1),Z1260,Z2241,Z3920⟩,⟨(R u109 Z664 109),(R u95 Z1474 95),Z2681,Z4014⟩,⟨(R u18 (R u1 Z838 1) 18),Z1778,(R Z2938 u185 185),Z4145⟩⟩,⟨⟨(R u65 Z239 65),Z1148,Z2055,Z3488⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),(R u63 Z2402 63),Z3942⟩,⟨(R Z722 u110 110),(R u126 Z1530 126),(R Z2724 u181 181),Z4056⟩,⟨(R u27 Z926 27),(R u98 Z1826 98),(R u126 Z2997 126),(R u27 Z926 27)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1007 82),(R u98 Z1932 98),(R Z3092 u188 188)⟩,⟨Z329,Z1192,(R Z2114 u97 97),Z3771⟩,⟨Z572,(R u27 Z1401 27),(R (R Z2537 u97 97) u114 114),(R Z3970 u79 79)⟩,⟨Z786,(R (R Z1628 u31 31) u160 160),(R Z2802 u114 114),Z4087⟩⟩,⟨⟨(R u65 Z129 65),Z1058,Z1985,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨Z399,Z1226,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3903⟩,⟨Z619,Z1452,(R (R Z2641 u119 119) u123 123),Z3995⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),Z2901,Z4118⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1114 82),Z2040,(R u63 Z3272 63)⟩,⟨(R u65 Z443 65),Z1280,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3925⟩,⟨Z681,Z1479,Z2691,Z4022⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,(R (R Z2959 u123 123) u125 125),Z4154⟩⟩,⟨⟨Z287,(R (R Z1155 u31 31) u151 151),Z2059,Z3500⟩,⟨Z519,(R u82 Z1334 82),(R Z2456 u176 176),Z3947⟩,⟨Z729,(R u126 Z1535 126),Z2736,Z4061⟩,⟨Z949,(R u98 Z1838 98),(R u126 Z3004 126),Z949⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1011 82),(R u98 Z1944 98),Z3112⟩,⟨Z336,Z1202,(R u34 Z2135 34),Z3823⟩,⟨Z594,Z1420,(R u34 (R u18 Z2557 18) 34),(R Z3976 u79 79)⟩,⟨Z790,(R u95 Z1633 95),(R u63 Z2815 63),Z4097⟩⟩,⟨⟨Z173,Z1070,(R (R Z2009 u111 111) u119 119),(R u63 Z3234 63)⟩,⟨Z403,Z1230,(R (R Z2222 u111 111) u123 123),Z3909⟩,⟨Z632,Z1464,(R (R Z2646 u119 119) u123 123),Z4006⟩,⟨Z822,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),Z4122⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),Z2044,Z3318⟩,⟨(R u65 Z450 65),Z1288,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3931⟩,⟨Z703,(R Z1498 u125 125),(R Z2696 u114 114),Z4029⟩,⟨(R u82 Z902 82),Z1792,(R (R Z2964 u123 123) u125 125),Z4159⟩⟩,⟨⟨(R Z298 u66 66),Z1161,Z2080,Z3560⟩,⟨(R u27 Z529 27),(R u27 Z1351 27),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3955⟩,⟨(R (R Z748 u31 31) u143 143),Z1540,(R (R Z2750 u119 119) u125 125),Z4067⟩,⟨(R Z964 u91 91),(R u109 Z1880 109),(R u63 Z3019 63),(R Z964 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1025,Z1964,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨(R Z348 u79 79),Z1214,(R (R Z2166 u108 108) u110 110),Z3866⟩,⟨Z608,Z1437,(R Z2615 u179 179),Z3982⟩,⟨Z794,(R u95 Z1638 95),(R u63 Z2823 63),Z4106⟩⟩,⟨⟨Z184,(R u18 Z1077 18),Z2019,(R u63 Z3239 63)⟩,⟨(R u1 Z411 1),(R u27 Z1236 27),Z2230,Z3915⟩,⟨Z652,(R (R Z1469 u31 31) u157 157),Z2670,Z4010⟩,⟨(R Z827 u79 79),Z1764,Z2932,Z4138⟩⟩,⟨⟨(R u65 Z232 65),Z1135,Z2051,Z3327⟩,⟨Z489,(R u82 Z1316 82),(R u63 Z2390 63),Z3936⟩,⟨Z718,Z1503,Z2713,Z4050⟩,⟨(R u82 Z910 82),Z1799,(R Z2991 u62 62),Z4165⟩⟩,⟨⟨Z309,Z1182,Z2094,Z3633⟩,⟨Z542,(R (R (R u27 Z1364 27) u31 31) u155 155),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3959⟩,⟨Z778,(R u126 Z1546 126),Z2782,Z4073⟩,⟨(R u18 Z971 18),(R u109 Z1887 109),(R u63 Z3029 63),(R u18 Z971 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
