import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 4094107701) (lf 120960977551514) (lf 3342667)) (node (lf 12013756563) (lf 68723570810909) (lf 1612345848116068390) (lf 3383707)) (node (lf 8043492070650799079562) (lf 5436448843) (lf 63228563054643) (lf 119859250413626)) (node (lf 1342104577746755594) (lf 7718199315) (lf 8658034801) (lf 1342104577746755594))) (node (node (lf 13745036271623) (lf 11437260579666835849238) (lf 68725718491165) (lf 3359067)) (node (lf 3691175955) (lf 4228309023) (lf 132506789404841) (lf 126453501706256)) (node (lf 10551960982613777367054) (lf 44535523139599) (lf 139104664576181) (lf 123159127523406)) (node (lf 7315365933) (lf 14832836821) (lf 3522841) (lf 7315365933))) (node (node (lf 13624369291) (lf 66524279136281) (lf 9298167940976811344028) (lf 3342691)) (node (lf 10330573028832560988180) (lf 127007486173319) (lf 68727060930605) (lf 136349643374616)) (node (lf 160532187676712) (lf 62128917192783) (lf 66528306077785) (lf 133056342933606)) (node (lf 96768768688294) (lf 6510288969) (lf 3326251) (lf 96768768688294))) (node (node (lf 44531361898509) (lf 11584834534455804051482) (lf 12987084341976450662480) (lf 3424627)) (node (lf 87421711769747) (lf 14564270217) (lf 13577380161132188991536) (lf 119857371365406)) (node (lf 1035923583082487942) (lf 132505178595473) (lf 14020102025498287898684) (lf 1035923583082487942)) (node (lf 63225610018867) (lf 136904298930329) (lf 3391803) (lf 63225610018867)))) (node (node (node (lf 9799024774) (lf 12685058227) (lf 53332555817045) (lf 3457359)) (node (lf 15944596496403) (lf 139100906021045) (lf 15504007335) (lf 3506559)) (node (lf 10478164980977407000588) (lf 7315529805) (lf 134706483716275) (lf 133053390143546)) (node (lf 102816082649227) (lf 133055135768722) (lf 3187075) (lf 102816082649227))) (node (node (lf 92919001391241) (lf 12416639143) (lf 139103322218715) (lf 3490139)) (node (lf 3691175943) (lf 178126521466952) (lf 136904835670185) (lf 138548129792016)) (node (lf 10671595673) (lf 12322848423588720623630) (lf 139104664330421) (lf 138552290541646)) (node (lf 12685025453) (lf 16443416725) (lf 3408159) (lf 12685025453))) (node (node (lf 918828892453707914) (lf 101717107974297) (lf 794719) (lf 3506535)) (node (lf 32437673631771) (lf 5436416071) (lf 16175177933) (lf 1277980)) (node (lf 12081004712) (lf 53331750395921) (lf 13872528070709319761976) (lf 136355548954736)) (node (lf 1450033) (lf 5973286937) (lf 3457327) (lf 1450033))) (node (node (lf 14027202705) (lf 103916399648923) (lf 123709823844560) (lf 3252619)) (node (lf 102814874558611) (lf 50033081294923) (lf 132507057856721) (lf 1425454)) (node (lf 7046897705) (lf 132505178546321) (lf 139104127525053) (lf 7046897705)) (node (lf 63225878437907) (lf 51133398278171) (lf 3244349) (lf 63225878437907)))) (node (node (node (lf 2617434119) (lf 16443187381) (lf 68725718605909) (lf 3162451)) (node (lf 954862087519248530) (lf 139100905971869) (lf 66528037642343) (lf 86871082516496)) (node (lf 14832345243) (lf 15906480331) (lf 68727597867123) (lf 1785946)) (node (lf 837765199746654346) (lf 6241820755) (lf 3326211) (lf 837765199746654346))) (node (node (lf 1812062219) (lf 12282388631) (lf 139103322218709) (lf 3375457)) (node (lf 100615985504407) (lf 14228750536) (lf 15906463915) (lf 102264782405656)) (node (lf 15100797081) (lf 114363102478534) (lf 2040051) (lf 136354072559706)) (node (lf 15906218125) (lf 1540282755513466950) (lf 3522847) (lf 15906218125))) (node (node (lf 43433863553039) (lf 136901614297241) (lf 6376087583) (lf 3309933)) (node (lf 50029725442059) (lf 7047094345) (lf 139104396091597) (lf 126454307012636)) (node (lf 10847144907794660253702) (lf 101553901350691461298487368) (lf 16712016057) (lf 10847144907794660253702)) (node (lf 132503030849709) (lf 66526963769417) (lf 3309875) (lf 132503030849709))) (node (node (lf 5570224147) (lf 103366643826842) (lf 16309346531) (lf 3539321)) (node (lf 102815008776339) (lf 120410416455883) (lf 132506990739664) (lf 1490998)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 139104060407996) (lf 12416589993)) (node (lf 100617462112403) (lf 12765570287955624935450) (lf 3195205) (lf 100617462112403)))) (node (node (node (lf 11208417415) (lf 34638441930803) (lf 68725718605853) (lf 3424599)) (node (lf 1677910023) (lf 4228341815) (lf 66528037642281) (lf 1179664)) (node (lf 1302559) (lf 15906480269) (lf 13724936101522781667380) (lf 1982578)) (node (lf 3020251149) (lf 14564368595) (lf 3514795) (lf 3020251149))) (node (node (lf 5033385995) (lf 31339772813337) (lf 139103322218653) (lf 3490145)) (node (lf 711652314142883974) (lf 5302181895) (lf 15839346858) (lf 123155503644696)) (node (lf 15100780689) (lf 1712209) (lf 1990839) (lf 133055940280416)) (node (lf 11142112670088899674126) (lf 1777753) (lf 3326245) (lf 11142112670088899674126))) (node (node (lf 25840603750407) (lf 1116994424628740264) (lf 1843297) (lf 3482023)) (node (lf 32437673615371) (lf 14564335817) (lf 1974385) (lf 100066161770526)) (node (lf 100617059360903) (lf 123709085573321) (lf 68727329235005) (lf 100617059360903)) (node (lf 132503030800529) (lf 123709622493337) (lf 3506487) (lf 132503030800529))) (node (node (lf 10403094675) (lf 1548349) (lf 57731273482279) (lf 3391869)) (node (lf 120409073901723) (lf 120410416439435) (lf 1990771) (lf 131953610063926)) (node (lf 1400875) (lf 63228026200147) (lf 210015311609918) (lf 1400875)) (node (lf 1089971177462849682) (lf 120410684874907) (lf 3162439) (lf 1089971177462849682))))) (node (node (node (node (lf 1138823) (lf 3825639445) (lf 990912328639266970) (lf 3359055)) (node (lf 14161240211) (lf 68723570745373) (lf 1612345298024710182) (lf 3408255)) (node (lf 8043618171440365453450) (lf 6241755211) (lf 1666395641519816786) (lf 123157785346106)) (node (lf 102816082665643) (lf 63228026183699) (lf 8658034785) (lf 102816082665643))) (node (node (lf 40133852274697) (lf 11437260579116744491030) (lf 105181121531399715324264476) (lf 3391835)) (node (lf 30238650327047) (lf 4228243487) (lf 136905372803273) (lf 131951059927056)) (node (lf 86441664369572064459407374) (lf 44535523106831) (lf 139104933028053) (lf 126457662455886)) (node (lf 11879686315) (lf 16443449557) (lf 3391773) (lf 11879686315))) (node (node (lf 13624500363) (lf 66524279119897) (lf 9298167940976811278492) (lf 3359079)) (node (lf 10330573028832560988168) (lf 126457663258823) (lf 1639371844329504812) (lf 138548666662936)) (node (lf 1417385) (lf 53331750412305) (lf 13872528070710125199448) (lf 136354877866086)) (node (lf 11812593834) (lf 8120967257) (lf 3359023) (lf 11812593834))) (node (node (lf 10035389073414974177288) (lf 11584834534455803985946) (lf 15101305049) (lf 3539315)) (node (lf 87421711769739) (lf 15638012041) (lf 13577312604388730732592) (lf 126454441230366)) (node (lf 1035927981128999046) (lf 132506252353741) (lf 14020088509751603462204) (lf 1035927981128999046)) (node (lf 32439284424723) (lf 136903761928345) (lf 3440955) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 12148170901) (lf 53332555817037) (lf 3490127)) (node (lf 46731190542357) (lf 103916399599773) (lf 127008828350631) (lf 3539327)) (node (lf 10478164998020038606860) (lf 7315628109) (lf 16309313715) (lf 136351925076026)) (node (lf 12550791339) (lf 1089990970819895442) (lf 3195139) (lf 12550791339))) (node (node (lf 900812294115631238) (lf 12416639127) (lf 123709890977949) (lf 3539291)) (node (lf 87421443301523) (lf 1679561) (lf 1080992019110232232) (lf 85772107743256)) (node (lf 10671595665) (lf 12322848423588720590862) (lf 1135043461982863540) (lf 123159932829786)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 3440927) (lf 11879686285))) (node (node (lf 25839664226311) (lf 136901614297269) (lf 6510338127) (lf 3309929)) (node (lf 50029859676187) (lf 7047028807) (lf 16175177901) (lf 113260167282716)) (node (lf 1368103) (lf 62128917192777) (lf 16712114409) (lf 138554572243056)) (node (lf 62125695688749) (lf 8120901657) (lf 3506479) (lf 62125695688749))) (node (node (lf 936845489248239752) (lf 103916399583387) (lf 1859683) (lf 3375481)) (node (lf 120407060603027) (lf 50033081278475) (lf 132507057856689) (lf 131953073193006)) (node (lf 11879653543) (lf 132506252353681) (lf 139104597410012) (lf 11879653543)) (node (lf 11289668611578937106450) (lf 51133398212635) (lf 3350935) (lf 11289668611578937106450)))) (node (node (node (lf 4764917767) (lf 12685058197) (lf 51133398294557) (lf 3375445)) (node (lf 1237015) (lf 139100905906333) (lf 66527500755017) (lf 95667175669776)) (node (lf 12684861581) (lf 14832771277) (lf 66528306159701) (lf 1835104)) (node (lf 1417261) (lf 7852466261) (lf 3350935) (lf 1417261))) (node (node (lf 2885804043) (lf 12282290327) (lf 123709890928797) (lf 3408225)) (node (lf 100615582834823) (lf 1630279) (lf 15235375275) (lf 1245208)) (node (lf 15100797073) (lf 13960339658) (lf 2040039) (lf 138553095848026)) (node (lf 1433647) (lf 1540282755513466902) (lf 3178789) (lf 1433647))) (node (node (lf 25840603750411) (lf 136901614280857) (lf 778319) (lf 3375473)) (node (lf 50031738724379) (lf 14027399367) (lf 139104396091565) (lf 131951865233436)) (node (lf 100617059377319) (lf 123709085573325) (lf 136905641238745) (lf 100617059377319)) (node (lf 132503030849705) (lf 66526963769369) (lf 3359031) (lf 132503030849705))) (node (node (lf 3422773267) (lf 103366643761306) (lf 16242229475) (lf 3187075)) (node (lf 120407194820755) (lf 13893214411) (lf 132506990739632) (lf 113261912113206)) (node (lf 15637815465) (lf 1728595) (lf 1139544861982818492) (lf 15637815465)) (node (lf 133603213615283) (lf 12765570287405265141786) (lf 3227973) (lf 133603213615283)))) (node (node (node (lf 13355901063) (lf 31339772796951) (lf 68725987057749) (lf 3473751)) (node (lf 3691192343) (lf 4228341807) (lf 13282196226605859799080) (lf 113259361976336)) (node (lf 17044242358287) (lf 8707854109071898132620) (lf 13724936103172250435636) (lf 2031736)) (node (lf 7315234859) (lf 14832804051) (lf 3547567) (lf 7315234859))) (node (node (lf 10403029131) (lf 66524279136309) (lf 139103053717661) (lf 3514795)) (node (lf 819738705199775878) (lf 12027736546106405347334) (lf 15168258218) (lf 126454038577176)) (node (lf 15100747921) (lf 53331750412365) (lf 1892535) (lf 136354475212896)) (node (lf 11142112670088899641358) (lf 6510288981) (lf 3211559) (lf 11142112670088899641358))) (node (node (lf 43432789794823) (lf 1531963) (lf 106390194929471084095537232) (lf 3506545)) (node (lf 50029859659787) (lf 15638077641) (lf 62129722695761) (lf 102265185058846)) (node (lf 127005875364007) (lf 132505178595529) (lf 14020102025498824900700) (lf 127005875364007)) (node (lf 797232803100295312) (lf 136903762026649) (lf 3522871) (lf 797232803100295312))) (node (node (lf 10403111059) (lf 68723570860085) (lf 57731273252903) (lf 3416479)) (node (lf 120409073868947) (lf 13893197963) (lf 64329148555347) (lf 136351656640566)) (node (lf 32438747504683) (lf 63227623530515) (lf 8658067577) (lf 32438747504683)) (node (lf 1089973376486105234) (lf 120960977617098) (lf 3342663) (lf 1089973376486105234))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 120410617757850) (lf 3408207)) (node (lf 14161436819) (lf 11658900734477227950124) (lf 15638257891) (lf 3441023)) (node (lf 1286173) (lf 7315497035) (lf 1666395641519816754) (lf 126456320278586)) (node (lf 11745468587) (lf 12470512453668838203410) (lf 8657969249) (lf 11745468587))) (node (node (lf 110510650499207) (lf 101717107957927) (lf 123709890978005) (lf 3440987)) (node (lf 2080563207) (lf 630857) (lf 136905372803241) (lf 133050571571216)) (node (lf 10671579287) (lf 43435743043599) (lf 139104933028021) (lf 131955220676686)) (node (lf 12684992683) (lf 16443482325) (lf 3522845) (lf 12684992683))) (node (node (lf 42333143965709) (lf 66524279021593) (lf 9298154428528259072156) (lf 3424615)) (node (lf 7969822186296669536392) (lf 126457260597382) (lf 1639378441399271468) (lf 95667980976156)) (node (lf 1482921) (lf 62127843434513) (lf 13872528070710125199416) (lf 138553901154406)) (node (lf 11812593830) (lf 6510288921) (lf 3408175) (lf 11812593830))) (node (node (lf 11879456909) (lf 11584825526706189451290) (lf 15101305041) (lf 3178869)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 13577380161132188794928) (lf 136350046027806)) (node (lf 1384489) (lf 132505178579089) (lf 139104664527069) (lf 1384489)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 3506491) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 16443154611) (lf 68725987057755) (lf 3539279)) (node (lf 99516339626131) (lf 139100906021037) (lf 15503777959) (lf 83572547584016)) (node (lf 10537361549) (lf 14027432139) (lf 1099011914909499570) (lf 138550948364346)) (node (lf 11745452171) (lf 133055538421906) (lf 3227907) (lf 11745452171))) (node (node (lf 900812294652559497) (lf 100617327796375) (lf 139103053766869) (lf 3244381)) (node (lf 100615582834835) (lf 1745097) (lf 1117020816129196200) (lf 86871619387416)) (node (lf 15100797085) (lf 12322848423038629232654) (lf 1117027414004367540) (lf 126458467762266)) (node (lf 15906250925) (lf 5973368903) (lf 3473695) (lf 15906250925))) (node (node (lf 25840603766799) (lf 101717107875993) (lf 778331) (lf 3342697)) (node (lf 50029725442067) (lf 4899528713) (lf 16980484301) (lf 119857237147676)) (node (lf 30239724216359) (lf 53331750363153) (lf 16712114393) (lf 136355683172466)) (node (lf 62125695688745) (lf 66526963769429) (lf 3522863) (lf 62125695688745))) (node (node (lf 1812127763) (lf 846779546229620890) (lf 23757373539) (lf 3424633)) (node (lf 102814874558603) (lf 1486230763086635018) (lf 132507057660081) (lf 133052584837166)) (node (lf 12416524455) (lf 8265082710607389065360) (lf 139104597409980) (lf 12416524455)) (node (lf 11289920815357093109778) (lf 12765570287955625001034) (lf 3547567) (lf 11289920815357093109778)))) (node (node (node (lf 11208302727) (lf 16443220149) (lf 68725718605901) (lf 3359063)) (node (lf 1677910035) (lf 851282596235411612) (lf 66527500754985) (lf 100065222246416)) (node (lf 14832607389) (lf 15906513101) (lf 68727329415253) (lf 1884262)) (node (lf 3288703019) (lf 7852499029) (lf 3449251) (lf 3288703019))) (node (node (lf 5033287691) (lf 828762948696850582) (lf 139103322218701) (lf 3440993)) (node (lf 100615985488019) (lf 5302198343) (lf 15839543498) (lf 113259898847256)) (node (lf 10537345169) (lf 13960339654) (lf 2039991) (lf 126458870415456)) (node (lf 26941189316623) (lf 1540282755513368598) (lf 3227941) (lf 26941189316623))) (node (node (lf 43432789794827) (lf 136901614182553) (lf 778271) (lf 3441009)) (node (lf 32437673615379) (lf 14564270279) (lf 132507057627309) (lf 136349911810076)) (node (lf 127005338443943) (lf 132505178595533) (lf 1121530463204868280) (lf 127005338443943)) (node (lf 132503030849681) (lf 66526426767385) (lf 3424567) (lf 132503030849681))) (node (node (lf 5570256915) (lf 846779546229620890) (lf 1892455) (lf 3219847)) (node (lf 102815008776331) (lf 14698520779) (lf 132506990543024) (lf 119858981978166)) (node (lf 12416524425) (lf 6107603027) (lf 1056831) (lf 12416524425)) (node (lf 102816619585683) (lf 121510733439131) (lf 3293509) (lf 102816619585683)))) (node (node (node (lf 13356032135) (lf 11437260579666835947558) (lf 68725987057741) (lf 3490135)) (node (lf 30238650327059) (lf 4228341791) (lf 136905372803303) (lf 119856431841296)) (node (lf 10551960982613777399830) (lf 1695823) (lf 139104933028083) (lf 2064508)) (node (lf 4094042157) (lf 16443416787) (lf 3383707) (lf 4094042157))) (node (node (lf 11476770955) (lf 31339772715033) (lf 139103053652125) (lf 3162467)) (node (lf 48929945346069) (lf 127007486189767) (lf 1941613) (lf 131951596797976)) (node (lf 86871888822416) (lf 44535523155985) (lf 136355684073654) (lf 138553498501216)) (node (lf 11142112669538808283150) (lf 8120901717) (lf 3244331) (lf 11142112669538808283150))) (node (node (lf 43433863667727) (lf 33539064487963) (lf 12987084341976450695256) (lf 3359091)) (node (lf 50031738740763) (lf 14027399305) (lf 70926084153393) (lf 1294366)) (node (lf 127005338427527) (lf 132506252353743) (lf 14020102025498824900668) (lf 127005338427527)) (node (lf 1080961228892078224) (lf 136904298930377) (lf 3309881) (lf 1080961228892078224))) (node (node (lf 12013723795) (lf 68723570860077) (lf 1612345848116297798) (lf 3441021)) (node (lf 120409073868939) (lf 14698504331) (lf 64329148555315) (lf 1523770)) (node (lf 32438747488267) (lf 7718264915) (lf 8658067569) (lf 32438747488267)) (node (lf 1482805) (lf 990912328639266970) (lf 3162443) (lf 1482805))))) (node (node (node (node (lf 1204363) (lf 12416622771) (lf 1810525) (lf 3440975)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 15504007367) (lf 3473791)) (node (lf 51129237069837) (lf 6241787981) (lf 1666395641519685682) (lf 131953878499386)) (node (lf 12550774955) (lf 133605361361107) (lf 3162371) (lf 12550774955))) (node (node (lf 110511187370119) (lf 12416639155) (lf 123709890977997) (lf 3473755)) (node (lf 3691241495) (lf 696397) (lf 132506789159081) (lf 136349106503696)) (node (lf 10671571094) (lf 12322848423588720623686) (lf 136905641074869) (lf 136353267253326)) (node (lf 15906218155) (lf 14832803989) (lf 3359007) (lf 15906218155))) (node (node (lf 774704907479523466) (lf 11511308765289616048152) (lf 6510338139) (lf 3457383)) (node (lf 1269787) (lf 1646665) (lf 16980517101) (lf 102265050841116)) (node (lf 1482925) (lf 62128917192781) (lf 13872528070710125068344) (lf 133057014022256)) (node (lf 11745444006) (lf 8120901705) (lf 3440943) (lf 11745444006))) (node (node (lf 11879456905) (lf 11584834533905444192282) (lf 15101272273) (lf 3309941)) (node (lf 120407194837147) (lf 1663051) (lf 13577380161131920359472) (lf 138549069316126)) (node (lf 3825606697) (lf 132506252353737) (lf 139104664395965) (lf 3825606697)) (node (lf 63225610002451) (lf 1794139) (lf 3522875) (lf 63225610002451)))) (node (node (node (lf 4764852231) (lf 12685090997) (lf 53332555816989) (lf 3211601)) (node (lf 810733705035423890) (lf 139100906021021) (lf 1908841) (lf 85771570872336)) (node (lf 12684861595) (lf 14832738507) (lf 2007157) (lf 1687630)) (node (lf 12550758539) (lf 1744981) (lf 3293443) (lf 12550758539))) (node (node (lf 2885787659) (lf 12282388647) (lf 139103053766861) (lf 3318163)) (node (lf 87421443301511) (lf 1745101) (lf 15906660555) (lf 100065759117336)) (node (lf 10671562897) (lf 114912858300615) (lf 1135041812513849524) (lf 131956025983066)) (node (lf 15906349229) (lf 5973270551) (lf 3490079) (lf 15906349229))) (node (node (lf 43432789811215) (lf 136901614297257) (lf 6376087631) (lf 3244397)) (node (lf 32437539397643) (lf 5973352521) (lf 16980484269) (lf 123155772080156)) (node (lf 56628540203047) (lf 62128917192721) (lf 16712016089) (lf 138555109113976)) (node (lf 62125695688721) (lf 66526426865689) (lf 3162419) (lf 62125695688721))) (node (node (lf 3422740499) (lf 103366643826858) (lf 23757471843) (lf 3449251)) (node (lf 120409073885339) (lf 1486237360156401674) (lf 132506789224625) (lf 138550143057966)) (node (lf 11342766217) (lf 8855378520966094717072) (lf 139104597278908) (lf 11342766217)) (node (lf 102816619602099) (lf 12765570287955625000986) (lf 3178821) (lf 102816619602099)))) (node (node (node (lf 13355786375) (lf 1499191) (lf 51133398229021) (lf 3408215)) (node (lf 2080579607) (lf 1135011022027194524) (lf 66528037642313) (lf 102264245534736)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 68727597867061) (lf 1966192)) (node (lf 4094009387) (lf 102762974726248130400632852) (lf 3482023) (lf 4094009387))) (node (node (lf 2885902347) (lf 1515577) (lf 123709890863261) (lf 3473761)) (node (lf 100615985488007) (lf 6912860231) (lf 15839543466) (lf 119856968712216)) (node (lf 15100780697) (lf 13893189830) (lf 1990887) (lf 131956428636256)) (node (lf 11142112670088899674150) (lf 1540282755110715414) (lf 3309861) (lf 11142112670088899674150))) (node (node (lf 43433863536651) (lf 833265998702641304) (lf 6375989279) (lf 3457393)) (node (lf 50029859659795) (lf 15638012103) (lf 1135039063399170220) (lf 138548935098396)) (node (lf 100616656707719) (lf 114912858316945) (lf 2072701) (lf 100616656707719)) (node (lf 132503030833297) (lf 136904298930389) (lf 3473719) (lf 132503030833297))) (node (node (lf 10134659219) (lf 102816283967642) (lf 57731273482311) (lf 3375485)) (node (lf 120407194820747) (lf 14698537163) (lf 132506722107568) (lf 123157516910646)) (node (lf 15637881001) (lf 7718215763) (lf 778303) (lf 15637881001)) (node (lf 133603213631667) (lf 121510733373595) (lf 3342661) (lf 133603213631667)))) (node (node (node (lf 891803995751907463) (lf 11437260579666835947542) (lf 68725987057693) (lf 3539287)) (node (lf 2080563219) (lf 4228309039) (lf 132506789404873) (lf 123154966773776)) (node (lf 10551960982613777399822) (lf 44535523139655) (lf 139104664576213) (lf 119860592590926)) (node (lf 7315267629) (lf 14295916693) (lf 3522833) (lf 7315267629))) (node (node (lf 11476885643) (lf 66524279136297) (lf 8265136760400524181660) (lf 3309923)) (node (lf 48932092846103) (lf 113812943986823) (lf 68727060930637) (lf 133051108442136)) (node (lf 123155772539024) (lf 53331750412361) (lf 2039929) (lf 131956831289446)) (node (lf 97318524510375) (lf 5973385241) (lf 3309867) (lf 97318524510375))) (node (node (lf 1187857) (lf 11584834534455804051498) (lf 12987084341976450695248) (lf 3391859)) (node (lf 50031738707979) (lf 15638143177) (lf 13577380161132188991568) (lf 113260301500446)) (node (lf 127005875298439) (lf 123709085573265) (lf 14020102025498824769596) (lf 127005875298439)) (node (lf 1466419) (lf 123709622395033) (lf 3359035) (lf 1466419))) (node (node (lf 14161207443) (lf 68723570860061) (lf 1612345848116297766) (lf 3359103)) (node (lf 6862900449933387776138) (lf 981897982156300426) (lf 64329148424243) (lf 113262180548666)) (node (lf 1342097980676988938) (lf 6107586579) (lf 8658067553) (lf 1342097980676988938)) (node (lf 3825639475) (lf 120960977617050) (lf 3244363) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d4634c81cf0dd1 0x1d4e1a0844b064d 0xcca3aac2d90561 0x190a3abc33705a6) (w 0x1a042d346438d02 0x1d661e986ba8b4f 0x1d2439b83d30d79 0x1d6e03d82708e6f)) (q (w 0x1cd21abc3570665 0x19b23acc7430eb2 0x19bc32a475d8cde 0x1d86273875f8cda) (w 0x18d22e1c6810b85 0x1d9633687638cde 0x15e23b3c4910a85 0x16bc2cc87698d12))) (q (q (w 0x15e23b6c1210ed7 0x19ac3b7c59d0cfe 0x1dce340866a8ee3 0x15e431886810cfd) (w 0x177a3bbc4610eeb 0x1de631885df8d02 0x1dee39f834f0d41 0x5042fa862f0b6d)) (q (w 0x1dc42a3477d8552 0x1e062cb86468eff 0x174a3c1c7710ecd 0xbdc1fd45d38ee6) (w 0xcd418687548ee7 0x19fc34086528f0b 0x19fe248857909ce 0x47c2d8c59b0b61)))) (q (q (q (w 0x1e1e2bc868b01ba 0x13142f986690c9d 0x62c0e344c58552 0x1e2e0a781b68f13) (w 0xcd23b0c7610ecd 0xd3c230478d8566 0x1e4614d86e88f1f 0x1bc43c9c2a10db9)) (q (w 0x1e5e06e811e8f2b 0x11823c2c785066d 0x19cc2e747998786 0x145c13d855c8b9f) (w 0x69c2b6427b8af6 0x4dc3894517834a 0x1c4c214871c8f37 0x131c278479d8e22))) (q (q (w 0x165c2e481ba8f3f 0x12d23d0c1210b5a 0xa3c37e47a3898e 0x19ec31947a58e3a) (w 0x18ec31c47a78cf2 0x182632c86088f53 0x172c305c63b0c15 0x17562ca85d48f57)) (q (w 0x18c43d6c6810c41 0x17962cc85e48f5f 0x16a43d8c67b0bc1 0x17962f286288f67) (w 0x1e6c3dac57f0e39 0x3a407680088f6f 0x1eee3d686768f73 0x1ef621383590561))))) (q (q (q (q (w 0xac2342c6850af1 0x10023dfc4350862 0x17223e0c42f05e2 0x112438947c38b2e) (w 0x1f1e1a982b08f8b 0x115436e47c98e1e 0x1f3607b80088f97 0x16642ec47cf81e6)) (q (w 0x1f4e33786188fa3 0x1f5e1da87d58b56 0x19ac30ac6810c29 0x1f6e2ea85aa8fb3) (w 0x1a1a3eec29d0db9 0x17262bc85c90cb2 0x166c2e646598376 0x1f7e3e986068b9b))) (q (q (w 0x18c23f0c42f0561 0x19ec33c47e38c2a 0x16662cc85ae8fcb 0x71a2d7c5ef0551) (w 0x164c2dc47e78466 0x180c19545938282 0x1fa63ba845e8b73 0x223f5c0f9024d)) (q (w 0x49a3f6c0f501e2 0xa7c37447ef81ea 0x16e62ce85b88fe3 0x18c23f9c18b0971) (w 0x10a41ff45b98b72 0x1fde224845e8feb 0x18c4301c6810c05 0x1fee33d86228ff3)))) (q (q (q (w 0x1ffe1f787fd8c2e 0x1c6a400c57b0e35 0x18242d648038b02 0x1c6a403c32b100b) (w 0x186a404c7130b06 0xed4405c4810f02 0x1f5e3eb8120901b 0x1c62407c15b038d)) (q (w 0xa8c374481186fa 0x124424048138dba 0x205e2268710902b 0x12b23d0c2a30f41) (w 0x206627a84f305b6 0x195a344c63b0d11 0x106439546578b2e 0x135a40dc6cf0e7a))) (q (q (w 0xabc1b8481d862a 0x1d7c2a4481f855a 0x9cc04081f89043 0x19bc330482384de) (w 0x1976340865c8cc3 0x1cb208ac115052d 0x19f2340c6f5029e 0x1656336855f0b2a)) (q (w 0x19b6103820f04e1 0x16cc33ec6730b0d 0x151a412c1410002 0x19ec32f48278a26) (w 0x20a6288871c8cbf 0x161e2c485870001 0x14ec2c4c2d30589 0xbe405d83370666)))))) (q (q (q (q (q (w 0x22415c003000e 0x49a416c0b7016a 0x6c19a482b9056 0x20ae07b882a905f) (w 0xcca418c5110a0d 0xffa2c4c3370b12 0x8240fc483381f2 0x20de1ad82b0906b)) (q (w 0x157a2cdc59b0bcd 0x24c09345e78a22 0x20ee2ef86769073 0x12ea2cbc5970bad) (w 0x20fe01f883d8082 0x64440e84ed0389 0xbdc19b4841834e 0x12ec42084b49087))) (q (q (w 0x13d416d836c9083 0x73c273484589e6 0x131c25b4847869e 0x212e00e81c49093) (w 0x522426c18b0385 0x9e42b7484f8512 0x208427348518a1e 0x214e263856a9043)) (q (w 0x6442b4803f0801 0x11ca42ac4bb096a 0x11ca42bc5330a62 0x1f8242cc5390a76) (w 0x216e1fd87e1885a 0x52242ec20d0add 0x2186144885f851a 0x15aa431c0fb07fd)))) (q (q (q (w 0x70a432c571042a 0x70a433c1a7035a 0x70a434c1a50352 0x165c323486b82d6) (w 0x15ac10a852c8b2f 0x79413046478ae2 0x21be1ce838890db 0x7e2438c35b0669)) (q (w 0x127c2784873841a 0x21de1d2857090eb 0x18462f786730c21 0x17f243cc48f08f9) (w 0x4c435945fd8ce6 0x1ef621287bc90f7 0x101243ec35d08d1 0x20c3e6487f85ee))) (q (q (w 0xcca3e6c3fb0802 0x109421382b106b2 0x1f2c3e2801d0f9a 0x1c44229870f05ee) (w 0x1c3c17b8337089a 0x2206226871108a6 0x114c441c3370e1d 0x221e120871a910b)) (q (w 0x49a444c5710e39 0x50c14b488b87f2 0x19163378644911b 0x19be38783590f91) (w 0xfea3e4c4270561 0x9fc364488f884e 0x224e0a381dc9123 0x12b244ac1c70dd1))))) (q (q (q (q (w 0x12b627884f502e6 0x1c3c44bc2f70e21 0xa5244cc453089a 0xf74158489b8352) (w 0x227e299871a913b 0x1f22442c8991109 0x9c437e47c9884a 0x228e1e585469143)) (q (w 0xccc38748a58a22 0x2102453c89908a6 0x712420c8810aae 0xa540a2885503ba) (w 0x1c742b5856f035e 0xe741c384731082 0x19bc160835f06ba 0x3dc07c80e70e1e))) (q (q (w 0x10043e584530f9a 0x221444c888107f6 0x229c2328817114e 0x165c11047cb8f8a) (w 0x6340e345978902 0x1f1e1ac87c68f9b 0x16762ce86770ac1 0xaa4000867d0bdd)) (q (w 0x22401180210bdf 0x8606080c30116 0x9da011c3670561 0xe8c2b5408983ee) (w 0x3061cc83fa8117 0x30e22082af0885 0xcc20fbc63b0cb5 0x10a42b743a385ee)))) (q (q (q (w 0x115404b811c8883 0x122e24584728887 0x1dfa33ec67b0b51 0x1dd422e48178a22) (w 0x21063fd86828eeb 0x15fc206857907da 0xbac2f74855888e 0x1674310488185d2)) (q (w 0x143c2a1459d87da 0x1f8c2304621891e 0xa7408e47e3876a 0x19f4311488581ba) (w 0xf7c1ec82b08c47 0xf7e24784f687b3 0x8a33ec3d71139 0x854137402386c6))) (q (q (w 0x32408e4899841a 0x10341f8489d853a 0x21ae43581c6914f 0x1172454c0410665) (w 0x22b61f788ab8f5e 0xbb42c885eb0c01 0x133425a48af8002 0x18e2459c2f31163)) (q (w 0x1f4430e41f783ee 0x1dae3b5811c8c73 0x11723e8c7db043d 0x1dd230cc6190ec6) (w 0xcfc2304763881e 0x22d60b581608fb7 0x187245bc0dd0ed5 0x1172344c5790d12))))))) (q (q (q (q (q (q (w 0x22e633c867b0c66 0x1dd245dc6830af1 0x69c0c848bd883e 0x23062068774917f) (w 0x15e433c867b0d05 0xaa2341c55b0cf3 0x1a1c2bc45f78bee 0x135c0d384ba8d0f)) (q (w 0x187631d861c9187 0x15e4133859b0d15 0x176e2f685da918b 0x231e2bc821f0d16) (w 0x982464c09b0482 0xd7419948cb84fe 0x233e1a0845e919b 0x117a468c34f08bd))) (q (q (w 0x29c08e48d38f5e 0x235e248847c91ab 0xfb22f9c5f30551 0x19ec45d48ab9156) (w 0x236613185e18bc2 0x230246dc51d0ad5 0xbcc19948c1888e 0x237e15887c711bb)) (q (w 0xfc2447c2f5111d 0x17d415448e181ba 0x67e0cf84c48beb 0x2202262c7650a85) (w 0xaa21bac37f06ea 0x16e423046118c22 0x18a631d86288b73 0x87a31dc0fd0809)))) (q (q (q (w 0x178413048e3814e 0x12d402182fe8bc3 0x10c42b548e5896e 0xb9c25a48e78a3e) (w 0x15e442083ee91d3 0x23ae3df856a9083 0x13c23a9c2b70ea5 0x13c08f48ed893a)) (q (w 0x13c403811e91df 0x1d9e2c08766900f 0x229a442c4511109 0x16143c748a7888e) (w 0x235615088d48f1f 0x1f8a478c4490f31 0x111c45647e38892 0x201e22b8806915b))) (q (q (w 0x22c7c58f0001 0x162c00045918b22 0x62c680008b17 0x5022c6c5b30281) (w 0x16dc0a045b38b6a 0xaa62f882a88283 0x15e21cbc613072d 0x19ec2d145798d16)) (q (w 0x167e2f6859e8b47 0x16922d0c5ed0b41 0x19cc31e45a58bda 0x16de33985f88b6b) (w 0xaa22c5c6750b15 0x19a400042a98cea 0x16ce33485b28003 0x163a2f6c6690be5))))) (q (q (q (q (w 0x18bc2fa458f8c5e 0x17062f585c08be3 0x23522c8c5eb0b21 0x160c47845eb88aa) (w 0x17d62bf88c08be7 0x17e61e383bd0be1 0x232a309c7fb0c09 0x20ec2ae462f81a6)) (q (w 0x19a618b84f48c7b 0x1df2339c2cf0ef9 0x174224ac493092a 0xbc419946758b1e) (w 0x19ee3ef832c85e3 0x12b2345c0cb0bd5 0x1ff41f9483b89a2 0x232e00281029183))) (q (q (w 0xffa46ac0cb0885 0x198430348f186e6 0xe0e1c1888091e7 0xfba47ac61307d9) (w 0x1ff41d947bb8f76 0x1eec2af48f787de 0xcd247cc27f01a6 0xfba47dc003058a)) (q (w 0x18be2af862f09fe 0x135a47ec4bd0969 0x230c25a48ff834e 0x240604d83b29187) (w 0x140a2cac5950a8d 0x131c47249038cbe 0x130c2f88650920b 0x1e341da46518342)))) (q (q (q (w 0x24261fc8332920f 0x23e2015c02b0189 0x12fc3be48f98832 0x17ec15d490b8982) (w 0x31c20045fb8b22 0x243e291856a921b 0x24461b982e707f5 0x18ba489c2f71185)) (q (w 0x11f2317c41901a6 0x8542b84915856e 0x24663308624922f 0x12d248dc48f09e1) (w 0x10f4158491d861e 0xe84045491f8876 0x130e32784c28117 0x193e16b82d309e1))) (q (q (w 0xb6e27a82db09e5 0x1462490c4710969 0x14662a18549040a 0x248e1838303064d) (w 0xc9c01a800d0b21 0x1c41c249258656 0x7aa1c2c3b1076a 0xd043bb421b8436)) (q (w 0x132417a84b4924f 0xc9c01a82ee9253 0xc2c0cf492b8656 0x67e24884df09ce) (w 0x1002185c8b90abd 0x150a45cc0fd05fa 0xc3c47247d98fb2 0x9ca490c4711242)))))) (q (q (q (q (q (w 0x24be13b892d906a 0x24c616c82df0f3d 0x24ce0c780ed04e5 0x24d620080830711) (w 0xabc21382f5111e 0x223e15b83b0884f 0x11ca49bc4d10c8d 0x131c3cf88e5093e)) (q (w 0x12ec18b88fe893f 0x16f40bf48ff896a 0x17f42d745bd8b66 0x13442b549399256) (w 0xe0404f83b69277 0x24fe26484b4927b 0xac24a0c4a30561 0x1d521edc3e307b6))) (q (q (w 0x13c21f1c3a10626 0x5c40a447558992 0x24d649a83fa9287 0x15c2458c2f51161) (w 0x15ba4a2c4cf051a 0x1f8a4a3c5250512 0x16443004949812e 0xcac495805500b6)) (q (w 0x140a495c2b7127a 0x12024a5c6850cc2 0x854297494d891e 0x253e1498570842b) (w 0xe0a4a8c0230f3d 0x1ebc1f8438386f2 0xdf444747af88ba 0x1d560118754911f)))) (q (q (q (w 0x15ba344c689111d 0xc4c1584953835e 0x255e07c827292ab 0x18ba4acc4d30ad9) (w 0xabc49a462f84fe 0x1dca4adc91311fe 0x17f4176495d8732 0xe743b945fd8b5e)) (q (w 0xf14480495f874a 0x1f8448782b09203 0x256e17b895a921f 0x3124b0c50f0aa9) (w 0x258e162801b002e 0xecc1d880130575 0xac426686468577 0xe861d0895c92cb))) (q (q (w 0x24fa15ec2bd0661 0x2424200493f85e6 0x1172484c2f70ee6 0xab421f47658eca) (w 0x259e053812092bb 0xd5a4b4c2e70665 0xc44278435785e6 0x20de1aa883692d7)) (q (w 0x131c498808b0561 0x25be053888492db 0xcda333c5f10ccd 0x38404349718582) (w 0x13162628460810f 0x24da4b9c50f0a0d 0x7dc2734937855e 0xcd20fbc34f0f1e))))) (q (q (q (q (w 0xdf41d94975857e 0x25e61be83b092ef 0xeda4bdc49109cd 0x98a4bec3ed0ffa) (w 0x1efc4b2497f8bca 0x260616a833492cb 0x15aa2a4c7710a91 0x154c2b5477189d2)) (q (w 0x260e26884f10aa7 0x1d824c2c41f0615 0x8640f547618922 0x11b4281850506f6) (w 0x164c2c686410b9e 0x15d44c242199216 0x126424b821886f7 0x1d9c141828104fe))) (q (q (w 0x157c2ad85470a86 0x18c432e85750a22 0x18d43ae86330fca 0xa0606983ee8433) (w 0x9ca141c18d0971 0x18c43c744978312 0x62c13b44998ede 0x19060c782768b9f)) (q (w 0x1642485c3d30ee9 0x163a4c3c0d501b2 0xac206dc0d701b6 0x11a4219c4370866) (w 0x262607c8404886f 0x262e139820904ed 0x22b24c6c4310ae1 0x62c139498f881e)))) (q (q (q (w 0x1fcc27681c29323 0x58c0e349938316 0xdf43ff499590d6 0x740e347ff92f2) (w 0x266627c848a932f 0x266e200808307f5 0x19f23ebc0970fad 0x22aa3aac3d70eaa)) (q (w 0x19ec447499d881e 0x2304447467b856e 0x1ff41d848c186fa 0xc4417f47fd87e6) (w 0x14624cfc4bb096e 0x12340b145198cce 0x6a40d68570891b 0x26860aa81c08ccf))) (q (q (w 0x268e139808104dd 0x47a4d2c1a909e9 0x12da4d3c0cb08a2 0x1f841ff49a990ae) (w 0x50c0e888189357 0x26be2e681b8935b 0xa5a4d8c30d06d9 0x1f400449b38412)) (q (w 0x10041cd8954936b 0x24ba4aac2d3080a 0x22fc25a49b78312 0x255419948bf8976) (w 0x7942834955866e 0x26ee32f85069373 0x8724dec5cd036d 0x159c10a49bf83ca)))))))) (q (q (q (q (q (q (q (w 0x27060d784d6842b 0x156a4e1c5110a89 0xe2420249c58a22 0x3cc03f8126938f) (w 0xe241cd84009393 0x1c05d463b8c76 0xe6c1c440bb8006 0x21c615f88709397)) (q (w 0xb124e6c2d70669 0xce41ef49cf86b6 0xaa4307835087bf 0xd4616b82c48553) (w 0x13c2307c2d50589 0xc4425d49d18946 0xd1440349d3896e 0x14402e8690900f))) (q (q (w 0x1b7c026869a8d23 0xadc19546918d22 0x275e161801e93ab 0x1bc22e4c5c90379) (w 0x1743b647f18fe2 0x19660a7865893b3 0x1b4a4edc5f50e21 0x1b2a369c74b117a)) (q (w 0x277637f86df0192 0x11124efc4cb096d 0x1c3a4f0c4690222 0x270413949e38682) (w 0x1b724e0c9d3096e 0xfc24f2c70f00ba 0x15dc2ba840f11a6 0x279e2c785be91a7)))) (q (q (q (w 0x70a4f4c3c31159 0xdf445649eb8306 0x27be07a827293db 0xe2e1fa839b0715) (w 0x15c42b683a50a59 0xfd6113826e8737 0x5224f8c2290381 0x9341fa89f38306)) (q (w 0x1bf440987950492 0x6a44f843f58fba 0x1bf44f9814907ea 0x204c3ca8249049a) (w 0x3c409343f58fba 0x4c438940ab8156 0x1d963b2854693e3 0xa64103820f1141))) (q (q (w 0x962450c6f104b2 0x8960b68207044a 0x1ba43f6829b0df9 0x1bf20afc15b02be) (w 0x1bc40ae82990fda 0x10120afc15f0fe2 0x14dc38c49f5810a 0x27e63c886fc93ef)) (q (w 0xa644fdc53b0de1 0x12dc0d7826e93fb 0x5240c38859044e 0xa6c124824d0dfa) (w 0x27c2113c6e90fe2 0xadc38a429b883e 0x1bf229bc53713e3 0xa640c2886904e6))))) (q (q (q (q (w 0x94c12a86f10292 0x49c1fa49ff84a2 0xa6412486f09403 0x5c4501c6fd0292) (w 0x71c0e2818b030a 0x1c4414d83f0940b 0x38407986290d92 0x10423f80090c92)) (q (w 0x12e4248846b05ce 0x7440d68717096e 0x15dc12481590292 0x1c540b6814b018e) (w 0x6fc1fa8a0102be 0x9bc37e415f844e 0x96414c820f0537 0x89c0df815f0de2))) (q (q (w 0x57e112871b02da 0x28060c581851405 0x94c0a481ad1351 0x5b450081c302be) (w 0x23e20afc227140a 0x27fc4504a0386fa 0x1bf40b687ed1143 0x1fc43788299140a)) (q (w 0xfd40af80b1015e 0x28140b688a082bf 0x15b428e81f89143 0x52414681ad04de) (w 0x83c13741f984a6 0x7e4112825913ff 0xa6437e88a101e2 0x57c38e83f50de2)))) (q (q (q (w 0x28140b68a010386 0x7020afca050452 0x89a0b6c17102da 0xdf44f4415f82be) (w 0xa3441141f98aea 0x89e43b852c844b 0x71a12cc9530ad5 0x134c4d643f5830a)) (q (w 0x228626784b690ef 0xd0c2dc4953830a 0x60c43482728b73 0x27fe10389fe93d3) (w 0x1c92113c2270a55 0x1b5a295c343069e 0x71a392c40d081e 0x1fb43814a0182b2))) (q (q (w 0x263e2ba898e940b 0x281e36a83d30d55 0x282639883d30d6d 0x16e2505c02309ed) (w 0x1bc22dcc5770aea 0x283e37e8a0d8532 0xcb2508c4c709e5 0x1cca47ac57711ea)) (q (w 0x1c9639286cd083e 0x1a9635485110d49 0x15b247bc57711ed 0x18644bb451d8a3a) (w 0x284e0c5899e8c33 0x111250ac18b0975 0x206a222c2ab055a 0x7440a447258e4a)))))) (q (q (q (q (q (w 0x10fa50bc1d31037 0x247c18987bf0fc2 0x6144ef4a19874a 0x80418386729437) (w 0x156c26f819d02ce 0x59e2be84e10aba 0xc9a0cec49109c1 0x86a339c3b10fbe)) (q (w 0x214a10dc1ff00de 0x15c248bc4c7122e 0x13ca50cc56d1432 0x10407f4a1d893a) (w 0x1494144856c81ff 0x28860118468943f 0x15aa511c4c70ad9 0xda41584a258a4a))) (q (q (w 0x28a607783fe944f 0x6ea370c40d0dc1 0xbdc19947ab8f56 0x28b61af83329457) (w 0x25f23dac7b50e25 0xf2c38d4a2f86fa 0xdf41404a318d66 0x28d629a86f09467)) (q (w 0x7a14cc2991462 0x1ae251bc0b702b2 0x1cea51cc3c30796 0x28ee51c86c1078a) (w 0x28f615682af06dd 0x11a251fc3c50d69 0xf0c38d4a418672 0x1c4c522c5351487)))) (q (q (q (w 0xa64098825b141e 0x6340e142998fba 0xd741b58690941f 0x291e05a81268d23) (w 0x49a524c2b70fc5 0x6244da4a4b8fda 0x1802526c27104e6 0xe9410a45c18b82)) (q (w 0xe2e041838a842b 0x2382246c01d0919 0xd6c4e8460188a2 0x179e2bd85e691c3) (w 0x23ba4bbc44d12ed 0x11443cb48ef88ae 0x1e5e227888e88a3 0x2602447c4551279))) (q (q (w 0x11544b3493d85b2 0x233e2c288ce92cf 0x1a224a4c3c51291 0x15d42ca4689889e) (w 0x1e0e2c087828b2b 0x230240bc57b102d 0x11343fe48c1889e 0x25f6226897c8ffb)) (q (w 0x1f5a4c0c57f1309 0x114c339445588aa 0x13162c184c48ce7 0x24023ebc4571255) (w 0xa7422849018892 0x11462268978853b 0x233a495c2a112cd 0x1c4db48cf8896))))) (q (q (q (q (w 0x127e155849e92cf 0x19ea3ffc44d0ffd 0x1134517467b88a6 0x67e2c0819e889b) (w 0xadc1a180510655 0x142c23949798892 0x754505450b8912 0x26de17b8a2c930b)) (q (w 0xffa516c37d131d 0x34c4f64a2f880e 0x232a4f6c2990aea 0xbdc4aa48cb8006) (w 0x1ca41a186a8949f 0x1a3c1a186ca94a3 0x21e046808694a7 0x291c0798a030e21))) (q (q (w 0x1c7428880870d92 0x8bc40c8149098e 0x2d42bb857502a6 0x216450d853b0fba) (w 0x14e438c825b13f2 0x71450685350e36 0x49a043c25b13f2 0x1f7405a80870106)) (q (w 0x49c3ee4087941a 0xccc4e78336811b 0xfc119808c9407 0x7140e181590012) (w 0x283412d89f9010e 0x14e404081fa810f 0x1ca415b8744811b 0x51429d816094ab)))) (q (q (q (w 0xdee2bb837a94af 0x52252cc12d0d91 0x10c2c44a5b830a 0x27b620789ec94bb) (w 0x9962ba863d04c9 0x1c7231ec5351419 0xeac287852911f2 0x15d4337846708ca)) (q (w 0xb9c3fe4a5f8aee 0x297c19a83330566 0xdf44c787130e1e 0xa6450685390e32) (w 0xadc405879694bf 0x54c52f8a5a94c3 0x1c4412d89f9141a 0x1e407080830d92))) (q (q (w 0x29840e1803f0012 0x52c0ac87cf0e22 0x96c4fc80c70532 0x124429c87190fba) (w 0x1c5c506853b0e2a 0x71431e871b010e 0x203252dc25b13f2 0xadc441480d8aee)) (q (w 0x1c54248880d0566 0x70c0a5815b0086 0x2dc05a8009038a 0x1f7450682990126) (w 0x1c5c38d825b13f2 0x296c093863d010e 0x15d452440878fba 0x12443a7415b8682))))))) (q (q (q (q (q (q (w 0x14444c0463d8e8a 0x220e14c857704fe 0x6424c0c5391419 0x292625b84b50086) (w 0x1eba0f8c1f10469 0x27b444b47af881e 0x1c643ee812b0d92 0x1c3c1998a0d0a72)) (q (w 0xce41a783410d32 0x124429a871a912f 0x24c38a814b101a 0x10c093880f038e) (w 0xcd419988a90566 0x4cc34c83450e1e 0xce450682990e26 0x1ff2406c791112e))) (q (q (w 0x7ec11a47fd86fa 0x4cc0ee814502e2 0x240ac80b707ea 0x3cc3fe8710901f) (w 0x49c15982e7018e 0xd1438783350666 0x203c05a81330d32 0x14e440687130e32)) (q (w 0x21c506829904b6 0x225c19c84d90f22 0x9fc2f347fd8fba 0x203e17b8756901b) (w 0x274c26b489786e2 0x12443a649ed896e 0x118438947418e82 0x139c32d87a90266)))) (q (q (q (w 0x1c5438d81dd0922 0x15dc2ba8145028e 0x136404381c90532 0x14d429d87dd0ffa) (w 0x28cc3ce474d941a 0xa542b74a33880e 0x1c743648a330cce 0x1d9c3898511025a)) (q (w 0x1eb43d4875d08c2 0x139c329865b0caa 0x1c5438c871b0922 0xa6412d85770aea) (w 0x1f743fe80870392 0x283429a85390a76 0x1d8438d46558e9a 0x72414c85750e2a))) (q (q (w 0x14d429d87fd010e 0x2dc11a465b941a 0x143c32d474d82b2 0xbec2c446558caa) (w 0xbe44aa465b8006 0x1ce44bb872a8ec3 0x2441681f08ffb 0x52425d81bf031a)) (q (w 0x283404381d303a2 0x11cc32a87170f22 0x49a0f8c9fd1302 0x7c650681f10456) (w 0x49c41680430fcd 0x7c63c88a0d03e2 0x38438888d30d91 0xd74004871301e6))))) (q (q (q (q (w 0xcd417380410672 0x31c32a8717066e 0x27f44e7422b83e2 0x8ae11586550e2e) (w 0x1ebe2bb85750f5d 0x3843888a5f0d91 0x24079808300f2 0x524387822b1152)) (q (w 0x195438b81d303a2 0x7c406380870f22 0x8ae48b871c8107 0xa643ff84070832) (w 0x1c5c0e981d10292 0x273e04387910caa 0x273c52dc5390e31 0x38438886c9056e))) (q (q (w 0x1c54506800901e6 0x20c0f880c713fa 0x1c6415b89ce94bf 0x38c38886c91302) (w 0x27f438a8a5f01ee 0x20e04181f1018e 0x13b444184690e25 0x214c1cc84b50e3a)) (q (w 0x21bc1c4838b07f2 0x1c6404386550e2e 0xb0c0168a3681c7 0x28841708a3683e3) (w 0xab41fd84b10c9e 0x8d40ef82648717 0x165425a8237097a 0x7c41c5840707ee)))) (q (q (q (w 0x9fc28887130262 0x74c4fe82991106 0x21c32a871703aa 0x31c38c81c702f2) (w 0x1c6c364810301c6 0x14e405b81270a6a 0xc506815910b2 0x20c002879104b6)) (q (w 0x131c1fb84b481c7 0x40c071871d122e 0x1c5c0e981d10292 0x96c00280870caa) (w 0x1e44001812710b2 0x38e5068083016e 0x1c4c0fc840d0e39 0x4440968711122e))) (q (q (w 0x12d20f8c0c701ce 0x38c17b833309da 0x1c6438d81f10206 0x216429c8535024e) (w 0x20c0018005016e 0x1c5c0e881d30292 0x1e440438a0d04b6 0x402041c7dd0caa)) (q (w 0xc64024408780f6 0x38e122877c8093 0x140a0f8c4d30ae1 0x89c4ac426586fa) (w 0x7bc0a4422789a6 0x1d2c28887468533 0xe2e24785548633 0x4021ccc84b066d)))))) (q (q (q (q (q (w 0x16564d182730082 0x151232ac4670665 0x27d4138477d8922 0x15d4468479181f6) (w 0xa2c13947dd8aee 0x7540e1484b8532 0x212e425827690df 0x220e14381ef04d9)) (q (w 0x9da468c21908b9 0xf2c4bb498180f6 0x220e07688829347 0x15dc20c87bb0bcd) (w 0x6b425b457786fa 0xdcc51747bb93da 0x15ec33c85e6939f 0x27d6248847e8cf3))) (q (q (w 0x1e9e22e87a70bcd 0x15524fec2b70dbd 0x87a10ac21508c6 0xa241384a0d83ca) (w 0x1da4305832c945f 0x1e1e027878694bf 0x2986391814f0de5 0x298e06e80c90d99)) (q (w 0x242a2cbc14f0b2d 0x1f1438186b10b06 0x242e2c187768f8b 0x1b6a4dfc083137d) (w 0x1aba36dc6b1012e 0x15e2532c0a7012e 0xd8427b49bd937a 0x29a6053822094cf)))) (q (q (q (w 0x22822f0c0830bc1 0x78c11148a1830e 0x1ed4292880894d7 0x1e8602e87a094db) (w 0x26e2537c05d0241 0xa8c36e49b986fa 0x29ce3a8871694e3 0x27b24bfc97f07e1)) (q (w 0x106c2fb4a758326 0xbf425d4a77883a 0x1f6e1e887da94f3 0x164e11f823b0b25) (w 0x117a53dc4db0ab5 0xbdc4cd4a7d881a 0x2a060ac81c494ff 0xe62541c2f71199))) (q (q (w 0x20c3b74a8583ba 0x130e2d984c2950f 0x2a2626482f30971 0x2a2e26482f50971) (w 0x29f2546c35305e1 0x284253ec57d069e 0xb6c3f04a8f8942 0x2176104885c9523)) (q (w 0x21b2505c4a31415 0x7942f0486d8106 0x2a4e2c0877c8bc3 0x126a4a6c2b31299) (w 0xb2e23f84830596 0x53611f814d0439 0x126e0de811b0445 0x11fa54ac23f1049))))) (q (q (q (q (w 0x10342af446f88de 0x16342da846c952f 0x2a6629188368b1b 0x2a6e02c80530b1d) (w 0x13da54ec4c709e9 0xfc4aa4a9f86ba 0x6b425c403f8976 0x13544a049558346)) (q (w 0x289a26ac4f509ee 0x135626a894186ca 0x289e108820f0ad9 0x1c72550c0510371) (w 0x19d40f649db93b6 0xa1c145814883db 0x2a8e01c85fc8ceb 0x117c1e183430e4d))) (q (q (w 0x69414b4aa588ba 0x1ba2553c27104ee 0x6d60da8aa9838a 0x7b2555c1c90296) (w 0x1f442f541ed80e6 0xa406247d1814e 0xf0419f87e28053 0x27943b647e3856a)) (q (w 0x1a9a556c6dd0dd2 0x2a96552845d0786 0x1b5636a8a530f31 0x107c3a78a510f31) (w 0x1a8a36acaa50daa 0x14ae295869b0682 0x86620f82190fb9 0x118420683430e3d)))) (q (q (q (w 0x76427b469b88ba 0x1aca0ecc361094a 0x26c3564799910e 0x61c4ef47dd94ca) (w 0x29be04b8a6e910f 0x1d8a552c1530389 0xfa41d947638786 0x1da43ba876b0c3a)) (q (w 0x2abe17e84b887d3 0x2ac638780510d31 0x103434e41bb8376 0x1b84373469d8d52) (w 0x53c3d589d48dc3 0x134626885528f57 0x1bd22a9c2db1361 0x16644d346f5814e))) (q (q (w 0x157c18486509363 0xa6451746518ab6 0xc045514ab38292 0x11be2da846e9547) (w 0x1b222dac46b0905 0xdcc2014ab58f4a 0x2ade1bb85ee8807 0x52255cc40f0d91)) (q (w 0x2af60b98abb8346 0xfa61e2809707d1 0x1c9a55fc2910291 0x1a32393c6b507a6) (w 0x1c9c1a186a707a6 0x1a6222fc45d08be 0xf4c3a747278256 0x1c943ba4ac18d86))))))))) (q (q (q (q (q (q (q (q (w 0x29bc3734ac388b2 0x27742214a6f8d86 0x25c44e46b58d6a 0x1b2c20f872893bb) (w 0x11742068a50958b 0x10345604ac788c2 0xf143614ac988be 0x2b265648ac69597)) (q (w 0x1c42537ca6f0e51 0x1f4c4834acd87d2 0xbdc45f4acf8d0a 0x1a0c26d854295a3) (w 0x1462569c6850eba 0xd2c183875d072a 0x1dd434284910f06 0x131c52445199216))) (q (q (w 0x1ccc504869a9493 0x1a6e22f8ac90d3a 0x1d1a297c3a50a5d 0x2b123a3c74b102e) (w 0x282622e84610682 0x1d9a3a3c7470e91 0x1a9c3bd86a30d4a 0x1a960c784ba8d47)) (q (w 0x7ea353c4910a91 0x2b4c22d477b841a 0x1e9a22dc7690f52 0x103422d4ac5881a) (w 0x1af435f86b70a22 0x211a22dc6c30d82 0x73c0fb46c18922 0x227444286cc83ef)))) (q (q (q (w 0x18c450486d28d9b 0x23fc49a46d38ede 0x294a17ac2af05ea 0x1d2a423ca51083e) (w 0x1aaa24cc6a90932 0x14443c146ab878a 0x1f163e2870a91ff 0x29ca024c1b10091)) (q (w 0x85c3ee41b18366 0x98604182608fbb 0x99a131c08304c5 0x20c12f42678106) (w 0x114e22989d484bf 0x1e823adc07d0eb5 0x112c3ed47a188ae 0x6762c0819c8897))) (q (q (w 0x1b023edc44714f9 0x51c11346c18b02 0x27560788a46844f 0x282a4bfc08312fd) (w 0xa843e84a09855a 0x196614f86588fa3 0x165a462c0831189 0x115c4ec4597853e)) (q (w 0x236604188d888af 0x18ba223c4470c31 0x1f2c51946198106 0x27662278a5e8c5f) (w 0x126a224c4490da9 0xa84534449b8546 0x282e0418a0c8dab 0x532225c5830895))))) (q (q (q (q (w 0xa84471414d853e 0x238e2bf8a968543 0x115a26ac1d709a9 0xa7c3d542a38546) (w 0xbd649482f488af 0xca2227c44f0f0d 0xd3c35147878686 0x1d2418c88a28d47)) (q (w 0x67439743198d7a 0x69e0d381488d7b 0x140a0fbc49103ed 0x1d74330854308ee) (w 0xdf41f787ff0c4a 0x27f64fe86e28f57 0x8d2506c0d30dad 0x18f2519c20914ae))) (q (q (w 0x19e231ec549102e 0x1cec39c873d0e4a 0x29461b98a288e73 0xed44bb82b70e59) (w 0x295e1a2845294a7 0x1d9a4f6c1af13d9 0x223afc19d0ebe 0x1a8c3974a5f83ea)) (q (w 0x12643bb866b081a 0x1c0a24cc76f0eea 0x18f43a046a38786 0x13c22a463d8a92) (w 0x1aa4361872914aa 0x18f43a344558dce 0x1b444ee86e28c7b 0x1b3a354c7050d76)))) (q (q (q (w 0xd3c26246bb940e 0x1a5c288849107a6 0x1c2438286b10e06 0x9fc06482608d87) (w 0x1b8e20c880c8da3 0x1af639686bd0e61 0x1d7a35ac6b50dbd 0x1b7e2878571097a)) (q (w 0x1c2a373c42914fd 0x107c46846a38d46 0x1c3436187068e53 0x12444e146c38e16) (w 0x2b0439b866b0d7e 0x18f43b783d30eb2 0x11cc0c787ba8c7b 0x2b3c55646bf8012))) (q (q (w 0x2d4409890b0672 0x1afc0fa82350126 0x1afe22c8a3b116a 0x1c5438b81f70d31) (w 0x1b22385c6e903ef 0x1c5c38e87190e52 0x204c385812b0e5b 0x5be0b781608e5f)) (q (w 0x1cde38e88ff0e31 0x1b4a3a0c4731381 0x63c3a080ed1152 0x1cbc004890b0672) (w 0xa5a3a0c4591476 0x9c40a281430256 0x3c411a81610e16 0x1d1e0fa8813016a)))))) (q (q (q (q (q (w 0x12644ad852b1215 0x514446449988e6 0x8d4095816104e2 0x5860fa80b501e2) (w 0x1dd422d8acd0dc1 0x1aa22dc4591476 0x8d4369816f0226 0x1004138807f05ee)) (q (w 0x101c22d80fb10c6 0x1afc48587750672 0x7d43a3849902c2 0x44e3a084591476) (w 0x58638a87370e2d 0x1cbc31e416f93f2 0x28ec0b78113046e 0x8c413b411388b2))) (q (q (w 0x9b6145826c82df 0x1cb40c480ed1381 0x11cc22c8a3b0012 0x185448341138226) (w 0x13143b383390cd6 0x56c24885110e1e 0x1c5c38e8719012e 0x44a145c6b30e2a)) (q (w 0x28ec14586dd13aa 0x28ec0b0411388b2 0x3f4004445b88b2 0x44e089845a8933) (w 0x1b74394812b0d8d 0x1c3438387090d86 0x116451d80830516 0x116451d81610226)))) (q (q (q (w 0x6b440e41138a72 0xbec0e184b90666 0x864376428b831a 0x1a4c36286ef0dd6) (w 0x204c097812903ee 0x62c3dd81c28433 0x44c10c847308b7 0x14e45228161148a)) (q (w 0x86604186fc8227 0x14e41e1811302c2 0x111c0958ab88227 0x1c3a0b0c1270126) (w 0x2d40ad80091056 0x1c4409387150126 0x1c64409870b02c2 0x7da0b0c8130fda))) (q (q (w 0x204c3748161025e 0x5220b0c539148a 0xa24146818910d6 0x1fb405a8a4d0012) (w 0x9cc1468ab283ef 0x111e2078446898b 0x7dc05c807b0b9d 0x10426240b98462)) (q (w 0x7de387886b0b12 0x1fbc36e809702b6 0x712295c7150312 0x18f60a9823502e2) (w 0x1a4e13b8a2f13e5 0x3a43888a2d0d91 0x1a4e34980c701f6 0x14ac00481f50c7a))))) (q (q (q (q (w 0x7da05cc6b30172 0x2b4004815b0312 0x1312056c7150126 0x71c0c48153107a) (w 0x54c349415b8312 0x56c00481f5046a 0x291405c815f015a 0x58429c84730e32)) (q (w 0x1c5c04186fd0226 0x2e609a86c8815b 0x9c2014c24d0051 0x291c004415b94be) (w 0x5860c68a7882bf 0xacc46b84fb0761 0x249c19c870f066a 0x18743c185191216))) (q (q (w 0x291434286450ed2 0x2b408985570e2a 0x62c0fa8276815b 0x7de55c87108227) (w 0xa3c0ad44c58eea 0x1c6c056871689f7 0x1c6441c8446815b 0x10342ce452b8e22)) (q (w 0x12f413c87a505ce 0x63c25b89330976 0xf0c29586c904b6 0x11cc38c871106fa) (w 0xf41d481168a57 0x9cc138820d0a5a 0x2b1c203828f0ade 0x45e3b786310eea)))) (q (q (q (w 0x83636e85390a55 0x1b241e180cb1459 0x1d8c36442718e32 0xea629c827104e7) (w 0x17d408b813514dd 0x1ba41e187690b32 0x70a08bc1191026 0x220c0a4811703a6)) (q (w 0x63c424865b13be 0x11cc10680ad0752 0x28ca08bc7110a72 0xdf44ce420d8cda) (w 0x12d417387190d92 0x1e921d4c297098e 0xea413c8719158a 0x56c13b81a5041a))) (q (q (w 0x240fa80b5148a 0x11cc12d80ad1026 0x1c7452285f4841b 0x45c106827309f6) (w 0x9ce0898008841b 0x1c4429c8117041a 0x8362fa871c822f 0x1e7a1d4c83b0561)) (q (w 0x101c19c88530c42 0x1a143ba890b0eba 0x14ae0e98aa489f7 0x292442481a5044d) (w 0xf0c10c820c8a5b 0x14ac0a4420d822e 0x86427d820c8c43 0x45e05681170786))))))) (q (q (q (q (q (q (w 0x8360e981530381 0x1c4231ec4cb1359 0x6945244117822e 0x1c31d46939092) (w 0x10e4ab815b0086 0x29420adc49702b5 0x1dd44a586c9080e 0x27240044497917a)) (q (w 0x1b242038a291172 0x10c13c837b0616 0xbf431d40439026 0xec2185c11304e6) (w 0x150c1b9837b88ee 0x101c335861d1452 0x1dbc3b484970d92 0xc2c02188bd0eea))) (q (q (w 0x1c5408b87190a22 0x1faa021c71d148a 0x204c424818f105a 0x45c02184fb08e6) (w 0x2a42185ca45015a 0xa2431044978ad2 0x10c185887702b6 0xdec4a54043815a)) (q (w 0x150c20383ff06e6 0x2a1c33585110eea 0x1c543b4861d0dfa 0x291438e86fd0106) (w 0x45e08b80430e32 0xf0c27d80430431 0x1c3a021c0ad022e 0x14e4021411793e2)))) (q (q (q (w 0xc2e41b83308087 0x9c636e82710e21 0xdee00480f101d2 0x1b2224cc0fb0931) (w 0x1dd427dc71d083e 0x3ae10c800901d6 0x20fc00480e91585 0x20fc1bd83c308e6)) (q (w 0x221bdc04308e6 0x10c41f837b01f6 0x8644ed437b88e6 0x98a10cc3c306f6) (w 0x20fc07545698ef2 0xdec10c83c308e6 0x9c426240eb8086 0x2407a80ed0433))) (q (q (w 0x3a410c42718086 0xf0c021827101e2 0x8d210cc0430932 0x20640df8149144e) (w 0x24040807b0a56 0x2124296883f135a 0x3ac2398043098e 0x10e29c8219015a)) (q (w 0x1c6a03dc381156d 0x1b7c2b740818086 0x244c135844081d7 0x76a10cc2f70976) (w 0x62c37442718316 0xe2a1c0c4b706f7 0x174c505438b846e 0x13162ca84ba8933))))) (q (q (q (q (w 0x49a01dc03b008d 0x26d409340bb8176 0x5cc0d182708a57 0x9c627a84b709e2) (w 0x20c22e9c2370aa9 0xc5425a462191e2 0x1afe3cc86f08c77 0x1b0e2c0857b0e95)) (q (w 0x1d22362ca0d0e65 0xfba369c57b0afa 0x188c36fc7cb01ba 0x75434c46e1910a) (w 0x1bb609486b28dd7 0x17263e5814f0b91 0xc3c4aa83130cd1 0x1bbe2be87168cd3))) (q (q (w 0x1d3a383c7cb0fd1 0x1f2c3ba46c38d86 0x1ca640187168e17 0x712396c7cb150d) (w 0x131c16d472f83aa 0x1cde155895c8e67 0x11723a0c5850e2d 0x200438e445d8f96)) (q (w 0x1b0e36986c28e8f 0x1b4e350814f0d29 0x279438a85c90de1 0x1bbc38e474994e2) (w 0xc5c18787f28ddf 0x1cfc0a786f88e97 0x1a163e586848df3 0x18c439fc7cb0edd)))) (q (q (q (w 0x1d7e3e588408eb3 0x1d8e2638a190959 0x1d923b7c4a509e1 0x1f2c08e47658f96) (w 0x4863e58120823b 0x11821d8c7cb0761 0x1f2c08f44618f96 0x48e3e58122823f)) (q (w 0xfc23bac7cb0f1d 0x1f2c1f743f18f96 0xfb63e583ec87df 0xeda1dac7cb0769) (w 0x1f2c1d943b78f96 0xfce3e583f28767 0xcaa194c7cb0651 0x1f2c193432b8f96))) (q (q (w 0xcb63e5832c864f 0x16723b6c7cb0ed9 0x1f2c40b459d8f96 0x1e3e3e5889c8ef3) (w 0x23223f4c7cb118d 0x1f2c47c48018f96 0x1dfe3e5877e9007 0x22ea2bcc7cb0af1)) (q (w 0x1f2c3b4480d8f96 0x1a1e3e586868ed3 0x231240bc7cb1249 0x1f2c1c2481d8f96) (w 0x1dae3e5876a870b 0x248a30cc7cb0c31 0x1f2c49c482b8f96 0xaee3e582ba9077)))))) (q (q (q (q (q (w 0xa023bbc7cb0eed 0x1f2c4a542818f96 0x1e0e3e587829083 0x19e2341c7cb0d05) (w 0x1f2c4bf46798f96 0x22363e5890a910b 0x196244ec7cb1379 0x1f2c22b46598f96)) (q (w 0x22d63e58aac88af 0x117a45cc7cb11b1 0x1f2c1f4445f8f96 0x17863e585e087d3) (w 0x1a9a28cc7cb0a31 0x1f2c3d546a78f96 0x1ce63e587388f57 0x1e1a45dc7cb14a5))) (q (q (w 0x1f2c36647878f96 0x1aa63e586a88d9b 0x152234dc7cb0d35 0x1f2c3d345498f96) (w 0x10e3e580428f4f 0x249a056c7cb0159 0x1f2c33f48bd8f96 0x22de3e588b68cff)) (q (w 0x202455c7cb1155 0x31c1f940818f96 0x23164d887688f97 0x15aa463c6290ed1) (w 0x153c4b5454d8a9a 0x1ba2464c35d0cfa 0x18741da48d18386 0x29943ee86d891b3)))) (q (q (q (w 0x6ac086803a8db3 0xee27a831b00ca 0x1aca086c80b0761 0x29c04b86f104a2) (w 0x1f76298871884a3 0xeda405c0d31109 0x13a447247d58faa 0x12c4199488586c6)) (q (w 0x23e63aa855491e3 0x131247fc04f0241 0x201419544c58316 0x242e064811e920f) (w 0x17ba425c0ef1095 0x269203ac39100ea 0x16c42bc439189a6 0x1902492c1231247))) (q (q (w 0xb541d1464181ea 0x5643c4492785b2 0x1bf409387ed1267 0x29740e349398106) (w 0x14ec11980b7105a 0x252e1e586b28467 0x190249cc2331271 0x284c3f782318462)) (q (w 0x184193495d90b2 0x2f4440810911ea 0x18243e983b7012a 0x18ac31386250b4a) (w 0x1861e483bf07de 0x11a205eca41064d 0x70c0d681dd1326 0xb9c0c587f310d6))))) (q (q (q (q (w 0x23d6098894a8213 0x2d405b82310011 0x1c6c0fc87188463 0x31c20785350a72) (w 0x3e438880e50d92 0x1f4c03087969297 0x45c1be83ef0c4a 0x227a030c70f0e2a)) (q (w 0x26c4fd489f8796 0x2c030889f11ee 0x1c4438c837d018e 0x1c4c1a187f680c3) (w 0x1c3c03086b30262 0x1400181010aea 0xfbc3d68631020a 0x1c44063871906fa))) (q (q (w 0x1acc1e28a2c80c3 0x1a64099812f0e26 0x1c44063871900c2 0x41400280030202) (w 0x26c4a586f080c3 0x22b43d783750fc6 0x4cc3888713078a 0x20c37e857501f2)) (q (w 0x14e43ca4105818e 0x41600581050f5f 0x414359812f0f5d 0x1ebe4bb8710820b) (w 0x20c37e87891025 0x7d60fa89808fc7 0x1a6244fc0cb0d91 0x1e2437e48ad868a)))) (q (q (q (w 0x204c0a9808311ef 0x13c34c494b8f2a 0x3b4136814892d7 0x9b604186fd1106) (w 0x20c37e886104dd 0x3f42bb87109107 0x9dc38d8279018e 0x14d4364871d04de)) (q (w 0x20c37e826d1106 0x14ec239883c84db 0x204c04186fd0312 0x21a40ad483d8f2a) (w 0x9b414c8003107a 0x1e5440981890e32 0x14e404186fd1296 0x3ec089415b8f2a))) (q (q (w 0x280400441138012 0x20c37e818b03ea 0x1f9a0fac7951026 0x20c37e81f50312) (w 0x71a0c4c7951026 0x15dc36441f5845e 0x3ec07482790e22 0x564004871d018e)) (q (w 0x8d4441827704de 0x14d438d894b03ea 0x6240ad85390e32 0x1e5404186fd1026) (w 0x204c04186fd0316 0x1e5411487e282b7 0xf9c509415b82b6 0x29620c4c0830dfa)))))))) (q (q (q (q (q (q (q (w 0x173a0fac7130832 0x2d43f8807d01e2 0x2d60ad80830dfa 0x1c5a0fac40d03e9) (w 0x7cc0a4422983aa 0x173c4f4886b106a 0x1fc4092818b1322 0x2d40ad80830dfa)) (q (w 0x56c04186fd0462 0x1bf43f58710816b 0x8be05a815b0106 0x8c605a812702b5) (w 0x259438e81f500c1 0xabc30487870e26 0xbfc36486270556 0x3d43f680e507e6))) (q (q (w 0x20c37e8231018e 0xdf427c83e702b6 0xb9c18e853f045e 0x26416685ee84db) (w 0xf2c4d180630ce6 0x41c06684170826 0x4c436486b301a2 0xfcc2f98713025a)) (q (w 0x1fec3e9863107da 0x181430386030b3e 0xdf40ad83290c1a 0x3441f94063845e) (w 0x185c2d087fb0042 0x1afc04d89a30c3e 0x1acc29f837d0de2 0x1b2433d87150a76)))) (q (q (q (w 0x11a409681310772 0xce419e83430e26 0x86117815b00c6 0x131c38e81f51389) (w 0x18e0ad8575097a 0x1fcc25a88590fe1 0x185c3f2806380c6 0x1c4c23483b908a2)) (q (w 0xc7c1a283430e2e 0x20c37e822f0672 0x20c03186fc81a3 0x1fc4244878880c7) (w 0x41e27c84730a76 0x1c5432986150f2d 0x1fc43a8853b09ca 0x12ec25a818b097a))) (q (q (w 0x20c37e822f0aea 0x114c3ef8796859b 0x1bf408382cc867b 0xf2c03187170106) (w 0x8bc0ad81310d66 0x84068805f0fca 0x254359405f84da 0x102436488810252)) (q (w 0x18e0ad822f081e 0x144c2e8821b0a0d 0x20c440858f104e 0xfba04ac2eb0aea) (w 0x25dc04a806d00c6 0xad415c86150eba 0x17cc2dc86310c6a 0xdf402f87130786))))) (q (q (q (q (w 0x9b401080d1045e 0x268a02fc65f0ff6 0x1c4c09886b30136 0x8bc0ad86f10be6) (w 0x185c19581170a76 0x34402f86330c0a 0x8618e826d0042 0x1d7422882b50129)) (q (w 0x18c431a86150cba 0x33404c88ab08ba 0x1b242238a2d081e 0x4ac38986b31472) (w 0x56c2ba8133025e 0x62202fc22f06fa 0x20c37e84730fde 0x13e411780b502b6))) (q (q (w 0x292a036c31d00c7 0x3363c4809582ba 0x8455886e900da 0x1bf418e805f0d32) (w 0x8605a815b0106 0x14f202fc3c3131d 0x2d406684f91272 0x14fc04186fd02b6)) (q (w 0x12ec17383f280db 0x3ac329826b0f5a 0x1c5c0d8849109c2 0x1bf42ba84bd098e) (w 0xe6a068c0c70106 0x34425b886504d6 0xdf429f80830dfa 0x1c5442c86e9045e)))) (q (q (q (w 0xf2c09987f10a76 0x1b411881310d66 0x56c010870f09f2 0x14440fa87aa81a3) (w 0x1acc1e580d10e3a 0x1c5411880c70262 0x8bc0ad85750a76 0x84387806d0fe2)) (q (w 0x39402f86c88043 0x20c37e8127018e 0x1c4c0ad822f016a 0x86117837d0042) (w 0x18202fc5350fe1 0x18611783e7063a 0x39436487ed09f2 0x1b60ad80830dfa))) (q (q (w 0xce419a801d0f11 0x18c4036870f0fee 0x1b2420783ef0f5a 0x15d406387ed01ca) (w 0xdf40ad80830dfa 0x1b602f8713045e 0x1c6c05a815b024e 0x21f40ee40d18042)) (q (w 0x213443588670cfa 0x18c0c584b713a6 0x1bf4099853308e6 0x3440ad84f90106) (w 0x1c6c02f80210e36 0x190c2da40218042 0xd0c3fb86311426 0x1b2420781050d32)))))) (q (q (q (q (q (w 0x20c37e857501ca 0xc7411783e702b6 0x1c544f881270006 0x2d40a580951496) (w 0x17e04186fd02b6 0x1e22031c0210fb9 0x186c3c084830296 0x11c438a89f1076a)) (q (w 0x26c3f78a1308d6 0xf2c29c86f10fe2 0x2d40ad81310d66 0x20c37e822f07ce) (w 0x1e2204ac71b063a 0x1fc404186fd00be 0x254389853900bf 0x18e010871900c6))) (q (q (w 0x1afc24883cb1041 0x1acc29887170e36 0x234c389813106ba 0xcd40e482e70672) (w 0x62c00e81c3066e 0x1fc406687150f12 0x1fb4063822f0aea 0x8438c80630e1e)) (q (w 0x1bf407286c9016a 0x1c6429c815b0106 0x14e43f840218042 0x56c010812680c7) (w 0x2543874021816a 0x8423283350a62 0x25640348370812b 0x7cc13483350292)))) (q (q (q (w 0x17c441851f0e1e 0x1c4c0618737087e 0x21ac0e1801d012a 0x62c3a585390f12) (w 0x1fb4010822f07ce 0x1bf40ad823101ca 0x18202fc0630106 0x1b243f68021080e)) (q (w 0x20c37e823101ca 0x1c6a030c05f02b6 0x8bc389806d03f2 0x1c640638021080e) (w 0x1c6a031c23100be 0xedc1e5809b146a 0x1acc19a82b308a2 0x1c3c03184650262))) (q (q (w 0xfbc31287d300c2 0x31c02f871906fa 0x8bc01084070462 0x119419a402182b6) (w 0x1861be875e80bf 0x18e1b48365121d 0x2ad2036c1390d31 0xc9a04ac0dd0196)) (q (w 0xdf41f940b58672 0x33637586e88187 0x201a068c20f0add 0x1e6c35940eb8aea) (w 0x41e0e986e8820b 0x11520adc62307e5 0xf841dc85750a66 0xd8c09c812d11ba))))) (q (q (q (q (w 0x1ed437787470cfa 0x1d1c46486ee8313 0x19f41b183330f6a 0x7e637787b50e8e) (w 0xc5c47684730969 0x19f41b187dd09f2 0x86e3da86ef0e8e 0x52c388837d0219)) (q (w 0xf41c481c707fa 0x19402381db000e 0xc6c24784a50356 0x13e4278803b09ea) (w 0xd8c1eb83b90fba 0x1ed437787470cfa 0x6243a28a550992 0x1d1c33e821b03f2))) (q (q (w 0x1d1c29987b50dde 0x1c3409982708077 0x230406586c50dba 0x1d1423984270e22) (w 0xec173831111da 0x62436b81f90e1e 0xd8c1dc87dd09f2 0x1ed437787470cfa)) (q (w 0x4e44b586dc8077 0xfb420c86c9025a 0x185c3fd837d0cf6 0xf5c46f870f0f2e) (w 0x127438a83b907ba 0x109c388803b0eaa 0x19f437787dd09f2 0x11cc47487b50e8e)))) (q (q (q (w 0x13e43aa84c9093a 0x1bbc3a3867d0fba 0x26c51a403b8f6a 0x19603686c8808f) (w 0x23e2036c9c90711 0x4360a281710a5e 0x29c0ed81330db9 0xacc246844d038e)) (q (w 0xccc17384b1066a 0x1bc40868a2b0e22 0x2a7c27881ad0a6a 0xec43e840706ba) (w 0x1d1c37787dd09f2 0x25c22641898f6a 0x1b7419a86b30566 0xd743ee81330276))) (q (q (w 0x128c3e48711080e 0x1ed443e87470312 0x258a0d5c03b0dde 0x10dc36e813d04a2) (w 0x113418782b1074e 0x101c3e487110566 0x624251833305ce 0x1f7443e853306ba)) (q (w 0x1bbc3a3803b0f6a 0x4c402386b283f3 0x101c159844d03f2 0xccc3e482e70e22) (w 0xd7401d87dd10fa 0x1d1c0c484a30f6a 0xb9c0d583350dde 0x1bbc3da835d0666))))))) (q (q (q (q (q (q (w 0x62618782fe808f 0x1acc0d5c1310db9 0x7e63da809b014e 0x18ac2cd886d1469) (w 0x1b24069828104fe 0x1d1c3ee837d0e3a 0x2ac40de421b8e22 0x1b7430f81330b9a)) (q (w 0x53c0fc868b076e 0x14cc38a82b70aea 0x1f741be80470e1e 0x16c436487b50e8e) (w 0x1bc40fc83b70c3e 0x12ec37481790a6a 0x62410d86fd1426 0x1c5415b8473080e))) (q (q (w 0x11c38784f90a66 0x1c441be803b08d2 0x6f63da87470fba 0xb9c352821b0df9) (w 0x1f7438881f9089a 0x101c0de8a350e8e 0x14cc38a82b708e6 0x1ed43ee84f908d2)) (q (w 0x11c38787470076 0x1c41f89c6837b 0x197c4b988f88437 0xedc09e861704a6) (w 0x1c5415b837300da 0x1094023870f0a66 0x14d437881f90946 0x1f7427c84690f92)))) (q (q (q (w 0x1ed401d87470dde 0x1b2413f8562845f 0x8dc47c850f0e3a 0x177c2ea86771416) (w 0x101406382670bc6 0x86c45f8985045e 0x101c25d8179034e 0x12f4212853308e6)) (q (w 0x128c504810d13a2 0x1bc437e81e503f2 0x11a40de87c90a6a 0xec3da87dd09f2) (w 0xb920d3c7470dde 0x58e0b18015091a 0x53c09987a10db9 0x14cc38a86e903b6))) (q (q (w 0x86e0e487470f6a 0x71c3c484b1034d 0x1bc40fc81630436 0x282429a84cb021a) (w 0x6f43e484a313a2 0x11a429980470e1e 0xec3da87dd09f2 0x23da0d3c7470dde)) (q (w 0xdf40ed81630dc2 0x14d4265810d14ca 0x274450486dd0e22 0x10ac09c87b70946) (w 0x101c0d38433025a 0x1f7427c84690a66 0x1d1c377803b0f6a 0x43623287b48077))))) (q (q (q (q (w 0x58e30685b1023d 0x23e2086c10d0075 0x282c4dc82370a1e 0x187c30b85db0cbe) (w 0x1c44442837d076e 0x14cc239803b008e 0x7e437787dd09f2 0x1ed43a385350de2)) (q (w 0xc9c48883b6834f 0x175c2ec86090c3a 0x52429388f8837b 0x71450d81d309de) (w 0x8dc0a5814f0dd2 0x69c0de8a0b0446 0x11c387857503ca 0x1c5401d80230672))) (q (q (w 0x1f7427c853308e6 0x14d437881f90dde 0x69e3da810d0e8e 0x31c19388050bd5) (w 0x86e1fd83ff05ce 0x1ba43048ab108a5 0x13b41db884d0c36 0x1c3c38888e506fa)) (q (w 0xd8c1b58339008e 0x14cc23987150076 0x7e437787dd09f2 0x1ed43a385350de2) (w 0x1ba2117c1a70dfa 0xc9c55882e71326 0xce4023870f08a6 0x8c63da86ef06d6)))) (q (q (q (w 0xdcc419821b0db9 0x8c430387d3076e 0x7e40d386fd045e 0x14cc38a85350de2) (w 0xce4023870f0e8e 0x1d1a01dc10d0076 0xec15b87150a66 0x1c5201dc0470e1e)) (q (w 0x241c47f40478a66 0x522086c575009e 0x1d0438941a78352 0x287c42f856c83f3) (w 0x193c19a422f8076 0xd7443e87bf0463 0x94601d87291012 0xdcc1be850d0e31))) (q (q (w 0x1ca4263825084d3 0x152c49d42518076 0x9b633781f884d7 0x9c612982550291) (w 0x155c166c37d0f39 0x25f2175c7410076 0x1e7435986f10136 0xb9c203803b0aae)) (q (w 0x4c419a83330566 0x1b8218bc1f90e82 0x1b7437e86f1014e 0x101c01d85570f3a) (w 0xc5e3a0818b062e 0xacc359809b076d 0xb9c36e83310262 0x1f4c2cc83ed0d16)))))) (q (q (q (q (q (w 0x17142e385cb0ff6 0x1e74378814f036e 0x155c2ba87150d92 0x7e421c84070e82) (w 0xc5c37481b10076 0x14d4298871905d6 0x5e412884690a66 0x1ecc12f431783f2)) (q (w 0x1b740f280dd0bd6 0xec2ab812d0f4a 0x62c3a8431b84f2 0x195c0a284e3052a) (w 0x15542d6848f0956 0x4f436e82710d16 0xc6c36487170a66 0x14c438c85350de2))) (q (q (w 0x5e40fc803b0a2e 0x8841c584e28657 0x170c2ea86530663 0x1d440a781b70b8e) (w 0x2a120dbc5750dd2 0xa542c48371828a 0x1acc04d81b70316 0x1bc418d832b0262)) (q (w 0x1c6438b87150e22 0x12c429a85330a62 0x145c2b7856b097a 0xd6413685230862) (w 0xc740fc83170672 0xc5e01d817904a2 0x1294117880b0df9 0x240435982710aaa)))) (q (q (q (w 0xdf41f686250fa6 0x1bc425a871905ce 0x1c4c29a88570a62 0x247c3df82790d92) (w 0x145c429856d080e 0x8be01d84c702f2 0x9c641b88dd0561 0x2384388822f0a46)) (q (w 0x9c2117c03b098e 0x8bc128427191c2 0x27fc411422f862e 0xec42b8848862f) (w 0xea18dc22f04a2 0xe440a4432b898e 0xe2601d857110ca 0x94411784cf1351))) (q (q (w 0x2464140438b8076 0x208c37886fd1372 0x155429a82150a1e 0x1c4436487bf0952) (w 0x101c117838b0292 0x14c438c82eb0872 0x7e4234803b04a2 0x273425542818636)) (q (w 0x51429285550a66 0xc6c01d82510502 0x1c644b4844c8503 0xb94298809b0566) (w 0x9540ba81770d66 0x1c44140840704a2 0x7e4234803b0f7e 0x18bc14d41758636))))) (q (q (q (q (w 0x1d042ab85310e32 0xec0fc84390d92 0x53c11085d90c52 0x15d438a81c30dd2) (w 0xa0411b822f04a2 0x1bc418d81f908d2 0x94c359809b0a66 0x5240ee8207041e)) (q (w 0xa0412886f102ea 0x93c0a441758636 0xa0412881750496 0x5de29a825082eb) (w 0x1fec1f782cd0fb9 0x1b7434580cb0b52 0x5dc37882570262 0x9442ab87110d92))) (q (q (w 0x11a421c84070e82 0xa0418d81f90076 0x5d60ba8143028e 0x17aa0bbc2e70185) (w 0x2543d2886d0f66 0x15bc378871904f2 0x4b436e85350a62 0x10c412885230aae)) (q (w 0xc740ba826d0076 0x256388831b03f2 0x56e065815b0d15 0x1bf413b807d1069) (w 0x1f606380d3024e 0x1ba43a8814f0661 0x1bf44a3814910d6 0x176c2cd865710da)))) (q (q (q (w 0x1f41f9862b0c4e 0x1b7409886b30136 0x9e4173837d02b6 0x12ec38c84bd099e) (w 0x15ac2b786f10e2a 0x14d429988570a62 0x148c19c822f0aea 0x9b401d843104a2)) (q (w 0x1c5c0fc831d02ea 0x25436487110636 0x6441b8829480fb 0x12ec10c810f0012) (w 0x133c2b784011336 0x243c291865b05ee 0x11a4546835904da 0xec18e81f90852))) (q (q (w 0x94403e88570a66 0x56e04783aa812b 0x9440bac52310a5 0x24d2103c03b012a) (w 0x944298820705ee 0x131c470420780fa 0x1f404a82070fc2 0x7e203ec03b04a2)) (q (w 0x1f204ac72907ba 0xd544b64207927a 0x86601d807d0666 0xf5c199831d04d9) (w 0x864394807d03f2 0x1ca41eb81f88433 0xec179896d0562 0x1f610c820700fa)))))))))) (q (w 0x1b72103c5331011 0x1f04388421994b2 0x8be01d80c70196 0x25b2127c2d50f09) (w 0x1ca4128c03b055e 0x93c1f2425388d2 0x1f409d846904a6 0x49f)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(16,63),(17,132506252378321),(20,65288746528713412862705809),(21,4381495706021261461097490666356870),(29,2064513),(31,1017933926202163339),(33,74961887142613322904313953),(35,2039910),(36,130302598029450),(47,123709890879686),(48,4722884447410435112986),(49,76473745654671269923790993),(50,15099723792),(54,1089991520575709343),(58,28110587807869520008265734),(61,4243124977508542398470),(62,13892714625),(64,9150620989088540393569),(65,516155),(67,8043492070650799120522),(68,1094477526070542490),(69,139104060383445),(70,837770148085915803),(74,131955959603329),(85,102815008759955),(86,74962256289190918019350625),(90,1504317179809054790),(92,10268844060),(93,819742553691848843),(94,100953607963565375965708358),(96,990912329109119178),(97,1558308699096301594),(102,132503029792784),(104,1139544860908789941),(109,1824007878944710662),(113,299606879753503323454850826265),(117,38992027002555304792768529),(127,7490215850328657715346),(130,10536878104),(131,132503030800430),(132,68010194893595658874388555),(134,38990809517446439962329105),(137,8080516178032161013894),(138,1135028614817284268),(139,15436726343),(142,1288063580369010710),(143,1288063580369010702),(144,1288063580368977934),(145,10551816850382935736334),(160,222104838832168),(166,11437526291494759424041),(173,4949452702198146668784348896100498),(175,824246153319104646),(176,124259512213643),(177,1508739962110165006),(179,63145794036037720617211347521329856569),(182,101716571013289),(183,842273747041992855),(186,1139547611097432277),(187,1558357079218675738),(196,995415378242396298),(206,13577348635934797389872),(207,7464233779847732961745848897241160),(211,103915929870504),(213,15100747806),(216,131951059410991),(218,792724797170966543),(219,22747340215909276050153672531483270125377395441686),(221,91281500088015305449005094),(222,94002100028762154697539606),(236,1121528812259319953),(246,34456525915544701768908806),(248,1139543211641372845),(250,87419563778139),(251,119857237205085),(252,16107962497),(259,15503982721),(262,1085468127255675049),(266,75264561540101164989128888),(268,15099740188),(269,544759813722184064266538508319),(274,76473487157030168680571050),(275,9335169527061702738093),(276,97318524297328),(277,132505916579964),(279,7637875355359945924635),(280,1085497266528706761),(281,932345739924988055),(295,9150598491436335358081),(296,132505715515521),(300,139104597278893),(303,1414163272303001642),(304,1414163272303001626),(305,1414163272302936090),(306,1666395641519816795),(307,1414162721943142426),(308,1099002565838463059),(309,9335174030111037685965),(312,1121528814205829327),(313,6899906538516784431238),(317,14020088512500382261301),(321,129755929501835),(325,1135039061385666699),(332,842273747646120104),(334,1288079525166702606),(336,1396146674501828639),(337,576504186167091222),(340,33853465102418673280843848),(349,103375185313602399072010312),(350,1040445877025063113),(357,891425031574052344718489354278),(365,132506990485680),(373,1080985415261773907),(376,120410483581133),(378,1135040162172723405),(389,1085484072322023622),(395,8929070911222122463402),(396,7626810007715158032248881940398136),(403,1504246261309063238),(404,1504246261309063182),(405,16175177857),(406,1504245711217672206),(414,34760417753075722912129038),(424,128108541304966),(427,13893214353),(442,3357681263619953197062),(445,12550758446),(448,129757540212782),(449,34759974995184208725999622),(450,103375628089504463544025158),(452,8892393614000302391425),(456,1139543210836074669),(459,124523639479311455545344020),(460,932356185352691847),(461,9335169527061367193780),(464,120411087610063),(465,120410483581126),(468,76473708761179823500034248),(472,188022394601542),(473,188022394601494),(474,188022394503190),(475,188021991850006),(492,123709622419609),(493,136903761952921),(495,132502963167313),(497,14832836817),(500,4722803382065440219161),(502,1558296054712647754),(503,1558296054712647706),(504,1558296054712582170),(505,1558295504352788506),(506,11745468582),(513,990912328102002771),(531,133056008249549),(544,1139544861244612796),(545,1288063580369010713),(546,1135028616763613340),(548,871585959134056323021737558113),(549,1585333595798102089),(550,4243165518151660650518),(551,38688983890908008111398929),(552,1540294300586934342),(553,1504258905759932430),(555,31132791689943105130586126),(557,1135039062660833455),(558,1585337444088905816),(559,871584748658467005222938746972),(560,1585337444088873040),(567,14353179240691772743718),(581,133056142303399),(586,36573880323514957748928556),(587,9335137990317962666160),(588,13909362977973501091862),(589,6288294709540321106910483858055195),(591,76473487400244341647196361),(598,9150670557827942711496),(609,4132561606655254822952),(610,68312352435422231763599516),(616,76473745654669620723523789),(618,1121528812594897041),(637,138548934877277),(645,15235178663),(652,2596455474971368998528150712025150),(654,1139547611231781052),(661,806231754809622662),(662,76473708765689471380701358),(667,16308101191),(676,4722911475605067776056),(678,1139547610761887961),(681,596758433823993266230007300240),(692,1589803657770385434),(700,28992077886),(707,213856219643910),(708,126457730384006),(709,216055242899462),(710,459421591307386920),(711,222652312666118),(712,224851335921670),(713,1842038771873669164),(714,65893947393870761792094364),(715,31435871654542306642878486),(716,3514655),(717,3547451),(718,316950432973831408656149200956),(721,3416349),(722,3547421),(723,3383583),(727,213310893555784),(728,3547423),(729,218256548134952),(731,3187015),(734,1918668573440794230794),(736,2711851),(740,38689426536200734379425806),(742,3547439),(743,102816284008602),(745,1121530463204868153),(746,3449143),(749,3547447),(752,4722884429816101527578),(754,2842939),(755,14020088512500852293692),(757,157233854013466),(758,218258695880776),(759,3099395317538511470598),(760,222656742391880),(761,193522167455824),(762,563003285842886718),(763,224306009833544),(764,222659225526348),(765,30830486416546749686562822),(766,3099404326940615180298),(768,12765561280205473407007),(772,3481935),(773,3514703),(775,126458401448070),(776,186372858675272),(777,2842959),(778,3383639),(780,7708172398800220013494626989596701),(782,3514711),(784,916142128071627735384957280306),(788,3514715),(791,104580237416055585389371421),(796,2810167),(797,124258841370826),(798,1117025214175502509),(800,102816283877515),(802,3449191),(803,9335169527061367455956),(807,132506990485703),(808,7707632599820903830486333428211784),(810,123709622444234),(811,3481969),(812,4722830383871055749134),(813,15436734603),(814,3383667),(815,3416435),(816,3449203),(819,139102986313901),(820,132505983885485),(822,102816753819802),(826,103916399558813),(828,4612231017210392854588),(830,136904298930380),(831,38690090848697359413002288),(832,8486484158686758821927),(833,4722929496601989447742),(834,28186771518),(835,28455206974),(836,38689869442725882091921470),(837,1288079524898267165),(840,8892344068353730928655),(841,9335137993064728445102),(845,7140032177226632345236223594332257),(846,9298140877039728304144),(849,1117015865373171770),(850,124258371461259),(851,38690090848697359949873208),(852,86446682442476294964969574),(853,702645111263797276),(858,708163969013848120577982316606),(861,9150593952648576835612),(862,911198831170329092483483123760),(863,136351656902713),(864,111225640025575111036100625),(865,138555110064257),(870,10552519480646496935958),(872,11585118260681968443421),(873,8486322008206566809616),(874,1396146674501730335),(876,100066162573335),(877,837756402310529047),(879,12765561280206010277919),(880,3394610782212584628246),(881,114852565094406981922807837),(883,1139534415481397395),(886,10671595544),(890,981884780364947479),(892,8855473083357954695207),(899,576514084792041534),(901,576514084792107070),(914,1135030266030686301),(915,10671595536),(916,16644964481),(918,27717009467),(919,132502896558225),(921,139104395796656),(923,1008927827197239452),(924,5111781311527983705351631355232316),(927,27717009470),(928,16107184225),(932,69520835506141548071215146),(934,6789226075725204021383),(937,12322934004627232383050),(939,13893189833),(940,23690477630),(941,103366643605651),(942,3449209),(943,4722780864068645797914),(944,120410416038027),(945,9335169526511208825020),(946,38690090862204860565749816),(947,13872496542763753201752),(948,28723642430),(949,576494839244472342),(950,576494839244439566),(951,1121528814205796521),(952,9335151512112900833489),(953,120960977617103),(954,1585329197751664657),(955,576514084523606078),(956,4612231017210124419128),(957,1103514962096447634),(958,113643749955257346237980728),(959,4722911482202137542712),(960,3481959),(961,4464634545523806371902),(964,12550791334),(965,91277699689437103546294314),(966,13960339527),(967,1288061931101593622),(968,986399381686542483),(969,10603716663),(972,136349642858551),(973,10537345120),(974,121504357154906),(975,139104396050640),(977,139104396001482),(979,316950433453550340663233151036),(980,3514721),(982,3383643),(983,1540350927046377494),(984,3416379),(985,2580767),(988,102814874558598),(989,1135039062660751530),(990,1013431426891784399),(991,139103322218696),(993,3481903),(994,74961665795205130460053562),(995,123709286916303),(996,123709890977992),(997,1558330689328922698),(998,11745411211),(999,120407194820742),(1000,252231819058208794),(1001,3449175),(1002,157785422086166),(1003,6937411063155531667581317725913119),(1004,12655042961845294792792),(1005,12987070839973862924305),(1006,2039922),(1007,2810191),(1008,139103053766856),(1012,4722645736836559159318),(1014,102815008776326),(1015,102815008735371),(1017,129755929600175),(1018,1139534415481421978),(1019,1585337444088905808),(1020,2892111),(1021,3416411),(1022,103372086810108639601950742),(1023,4243165518152600174618),(1024,4722911452513108901913),(1025,38690238436154151035953181),(1026,2744607),(1028,16644833409),(1030,27918336062),(1031,14698537161),(1032,16241090643),(1034,13208413754460270542886),(1035,123624987840968476690931730),(1036,9150670557827942449320),(1037,1085466478122492072),(1038,576493191252230170),(1039,1080987070167130256),(1041,8929070911221921120426),(1042,1918659564040838266886),(1044,138546586230899),(1045,1504253408134668358),(1046,100615985488010),(1047,114363102060679),(1048,13651153631026661179442),(1049,990912328639144095),(1051,132505379938511),(1052,10671570967),(1053,826971150172988688578250342470),(1055,15167873163),(1056,4722888963654916128830),(1057,14698537158),(1058,72846488503903778604712080),(1059,76169927396920719559073873),(1060,139104396001450),(1061,8080516178031825715357),(1062,12550799535),(1063,1139514622124327080),(1064,139102985822269),(1065,139104597450972),(1066,4612122917624525439038),(1067,2040035),(1068,1859767),(1069,1139531116342493384),(1070,139102986346675),(1072,139100906021032),(1073,990912328639144083),(1074,139104060407989),(1075,15906234541),(1076,12685009069),(1077,11745444009),(1078,11585073225236054728730),(1079,132502896590993),(1080,132505044328583),(1081,1103514961828012178),(1082,1085497268072218825),(1083,9335169526511208620205),(1084,1612416766616289350),(1085,15100796952),(1086,1085491220020134095),(1087,120410617798810),(1088,27506161805062804009533446),(1091,132506319282349),(1092,129757137567868),(1093,986404330495271062),(1094,544988887132012606),(1095,1540294299177181203),(1096,85770296074299),(1097,1080963428250878096),(1098,11409866798),(1099,72543814304626003613941904),(1100,134702725243050),(1101,851282596235452572),(1102,4722645732437975711782),(1103,85768014127131),(1104,139103389049005),(1105,13872528070710124806169),(1106,113643749973274493660364825),(1107,12765709902292852490266),(1108,114363102093451),(1110,79172421165135),(1111,2878034390303264292870),(1112,139103389311181),(1113,139103389212877),(1114,7600842271573506768918),(1115,4722776344524556066838),(1116,576493741612023834),(1117,103371644061172647422713878),(1118,4722875442959758254142),(1119,1017924578943811722),(1121,1135039062660972746),(1122,4722776344522677002254),(1123,23287824446),(1125,981886983818403975),(1126,132506252337354),(1127,1585329197751697487),(1128,11812552750),(1130,10551947471814895312921),(1131,13208413754460270772294),(1132,235851150311446),(1133,1139547611231781084),(1135,123709286899912),(1136,1121528814205788361),(1137,14020088509750865256508),(1138,1062973771504795852),(1139,1139544312227045589),(1141,1139544861982859464),(1143,10551893428619366842385),(1144,130306088231083),(1145,3039567),(1146,123705729425497),(1149,1035942277397676171),(1150,15168258157),(1151,10551893428619366809617),(1152,1540284404378034201),(1153,1878064824006230098),(1154,9335137993066674766028),(1156,120960977600719),(1157,10551816865776434126862),(1158,120960977551387),(1159,9335174027361318961352),(1160,120960976576587),(1161,9298240001319695409356),(1162,1612345848116297807),(1163,139104395952309),(1165,132506990542953),(1166,129757540491469),(1167,139103053611165),(1168,8966180596343327375566),(1169,19261292606),(1170,4722645723090717425678),(1171,120411087560905),(1172,132506319544525),(1173,157233854013454),(1174,73146911988722182323912850),(1175,8929066404872709161106),(1176,139104395927753),(1177,102816619552903),(1178,1089992070801293514),(1179,9335169527061703000269),(1183,132506319446221),(1184,132505379938449),(1185,101716906614956),(1186,139102986395821),(1187,1139547609687875765),(1188,4722803376018663137305),(1190,1612416773058781222),(1191,1139540462862180509),(1192,1139543212446982356),(1193,139103388950701),(1194,13557440685),(1195,986391685037899935),(1196,1139544862318100653),(1197,9298249016216001405135),(1198,8043708260477222379679),(1199,134704872988879),(1200,1121523865061097589),(1201,69521204522110359302250644),(1203,8929066404873044705419),(1204,13960339531),(1206,139104395927756),(1207,1288079525166899231),(1208,127007486197895),(1210,114363102470279),(1211,1540294300586934294),(1212,12322888965331215573009),(1213,111225898316026437949849648),(1217,76473745654662473696542925),(1219,1842004685268148230),(1220,986403780672577695),(1221,102816485294234),(1222,1139540463198052540),(1224,103366643802266),(1226,1035927981598785670),(1227,109413152407687),(1228,124807925784691),(1229,120960977551507),(1231,1017933376378978442),(1232,1040428282691272873),(1233,12618117945200270843926),(1235,10551947471814895312910),(1236,16712040618),(1237,1139531116342476954),(1239,15975159617400802197518),(1241,1135011021960085660),(1243,123709756661905),(1244,13651113095329869160503),(1245,1878064824006098994),(1247,11437499272096421175334),(1252,120410684514451),(1253,133055739748498),(1255,120406858768467),(1256,1121528814205796553),(1257,15168282794),(1259,69520835587210740887519367),(1260,38688983890914605919617038),(1261,1135026959375073342),(1264,623989789920938291659305222299),(1265,113257281757265),(1266,113260301246479),(1267,164378196393990),(1268,102816082665626),(1269,102816149790893),(1270,9298240007367478976682),(1271,846779545692659851),(1272,15435685959),(1274,13208413754460270772262),(1275,1892466),(1278,1035941174596657182),(1279,102816753819818),(1281,1085493967926673542),(1282,8264857502583775559738),(1285,11437499272096421175318),(1287,11812593803),(1288,139104396050608),(1289,8338910219297732550794),(1290,124258371461295),(1291,132503232192687),(1292,1139540462124204220),(1293,132506319184045),(1294,1121528814205984944),(1295,1139547610761617589),(1296,1085491220020134100),(1297,139104597450940),(1298,1139547610761887925),(1299,139104060121269),(1301,14698545359),(1303,1139513522210095258),(1304,16644243545),(1306,2039862),(1307,7305734908138730094727),(1309,136354475475033),(1310,1080981022584717456),(1311,927825092632322126),(1313,16643792985),(1314,12281716825),(1315,100615985512595),(1316,9335137993064527020204),(1319,14698537114),(1323,12322934004626023915534),(1325,1499250),(1327,842273747645841542),(1328,8486430115490425069607),(1329,981870484633411611),(1331,1085495067438088337),(1333,93694038682141518159069203),(1334,134705208270977),(1338,1135039062660694061),(1339,1837537373954220104),(1341,940873120095325175170542043217),(1343,120960977592467),(1344,100617126535303),(1345,132506252435663),(1348,132505044361386),(1349,132505849667754),(1350,123709756661965),(1351,1139543212379472041),(1353,13872496542763753201720),(1354,299598718729367594470465421318),(1356,9335174032310597722319),(1357,1823983689688825871),(1358,139104395854000),(1360,91276814245717717129969681),(1361,3099417838839008919579),(1363,9298001285247925452954),(1364,11812519982),(1365,3288653839),(1367,129757070311563),(1368,113259361722383),(1373,98967926169768),(1374,128105185681579),(1375,1139514621117661341),(1376,9298275989428407902297),(1381,1134990677303369817),(1384,8338914723447048618122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4438888db1021 0xecc01d8655151a 0x15d422185ab0fa6 0xac409c86c9045e) (w 0x1acc04b83dd07ae 0x1f409986dd0276 0x8be234824f0772 0x76401d84c70711)) (q (w 0x8bc404807d03f2 0xd841af81f8845f 0x128c3cf424f80fa 0xcac0fc42538fc2) (w 0x11cc0c8884884af 0x238450f853111f6 0x7540a4853304ae 0x93c01d8a9d03ae))) (q (q (w 0x202403e81f903b2 0x1efc26382308323 0xec127822f0322 0xfbc17587dc8463) (w 0x15d422185a90ff6 0x1acc3888729080e 0x4ec09986dd0196 0x10e411886c90e22)) (q (w 0xec11781910852 0x1c3c03ec24f00fa 0xec2a7879e8323 0x2ac2117c1f91012) (w 0x13b42a6423180fa 0x20240fc803b07c6 0xcf4388424f845e 0xec1b2896c84af)))) (q (q (q (w 0xdb2136c22f03f2 0x95c0fc807d1252 0x1c6450e871508e6 0x9b41b68531062a) (w 0x20241dc807d049e 0xb6419c819103f2 0x9b4118424f845e 0x28940a4424f849e)) (q (w 0x202401d81d103a6 0x1344279425783f2 0x9b41b6831504ae 0xf8c16c824f0dd2) (w 0xec40481f9045e 0x93e233822f80fa 0x9b6359809b0de1 0xa060d0819b04c5))) (q (q (w 0x25b414dc435126d 0x19f4166c22f0076 0x10d44c142d9845e 0xb34127803b05b2) (w 0x69c2b842cd845e 0x1e7c54e89170942 0x93c49883a9098e 0x13e43ee803b04a2)) (q (w 0x69e1178463059a 0x1ca2127c5310e51 0x296c37842518a66 0x10d4266854c859b) (w 0x1ca41eb82b10076 0x25611781a7012a 0x16c446a813b0d65 0x1f742ba89770c3e))))) (q (q (q (q (w 0x7e439481390d92 0xecc1ba8328834f 0xae415a87d30c12 0x48408685ab0b5a) (w 0x1a641a2804f0aea 0x28d20d3c717034e 0x69e39481a7014e 0xeda117c13b0d31)) (q (w 0x94408b85311022 0x25c46a85ab0fa6 0x4e4364813b0d66 0x7e4394807d0aea) (w 0x3ac299811684a3 0x1c5c394807d0196 0xfba075c2510d32 0x17b406b862d0846))) (q (q (w 0x182419482e91102 0x16b41d682b90ff6 0xefc090810d0b52 0x4dc35980970792) (w 0x155c2ba80eb0d92 0x69c0fc87410076 0x1a640278717068a 0x1f7c1db40eb84a2)) (q (w 0x1bc408b80a7064e 0xdcc17385350a66 0x1ca403e83ff0802 0x1e7423483390e22) (w 0xec2ab874101d6 0x1f520d3c09503f2 0x29c10d85eb06e6 0x14d429986f1022e)))) (q (q (q (w 0xce4388872900fa 0x1d04075879d08d2 0x7e404a803b0aae 0x6ea075c1a7018e) (w 0x88a0d3c07d0aea 0x28dc378826d03ca 0x120426e81a70dd2 0x181c2e685db0c8a)) (q (w 0x1c5408b80bd0c1a 0x1bf400f85330296 0x3e407b81250012 0x4c438b857501e6) (w 0x1c6416982dd05ce 0x4cc186836f0a62 0x11a403e80eb0dba 0x1ca404a81f90852))) (q (q (w 0x28f403640bd8076 0x3ac36e81330a62 0x1ca404a846900fa 0x7e421480bd07fe) (w 0x93c49a40bd8076 0x11a40998a3d017a 0x25403e803b0852 0x2f607586dd03f2)) (q (w 0x1bf406981e504cd 0x1ba425d810902f2 0x182422983271562 0xedc30f861b0b36) (w 0x4b409886c904da 0x215c38b8699068a 0x45c38a85350de2 0x1c641be807d0a66)))))) (q (q (q (q (q (w 0x3ac36e81330a62 0x1c44394809503f2 0x18bc37e4109817a 0x6dc30b818b0ff6) (w 0x1d0404a8557076e 0x10e436487170e52 0x4960bc803b03f2 0x4940d3c13104d9)) (q (w 0x12d425d84bd0aca 0x45c38c837d0212 0x215c29886f10e2a 0x1ca403e85350a66) (w 0x1a641a280bd0e22 0x7e407586dd0266 0xfb2084c7170076 0xadc1be83270c26))) (q (q (w 0x4cc34c83450e22 0xb9c38b80eb0dba 0x42405e81f9080e 0x1ca402387290fba) (w 0x10429a80ba808f 0x11a4186813105fe 0x1b7405e8109008e 0x1ca404a807d01d6)) (q (w 0x29c086404783f2 0x28842b284f08177 0x2f6291854b0046 0x192430e8a310769) (w 0x824134846b08fa 0x21dc0a485210ada 0x123c25385970dd2 0x13c437886bf04da)))) (q (q (q (w 0x21d438a82b70a72 0x239c0118a210f7e 0xec04a81310e32 0x11c1be87dd1012) (w 0x3ae023803b098e 0x212450884851031 0xa540d281430cce 0x28842638917131a)) (q (w 0x1c4409684291066 0x42604a803b1012 0x23c0788077024d 0x15bc2698213052a) (w 0x8c23283ab0ad6 0x3ac08480bd025a 0x254023813106e6 0x1e74234408f8076))) (q (q (w 0x25422c8557011e 0x154a047c0eb0076 0xa541c881a909aa 0x15ac43285710a46) (w 0x39c263807d0076 0xec1fd83ff1066 0x4961188456821b 0xec5368a270aa9)) (q (w 0x49438a41b7812a 0x74c092c6e90a66 0xca20ddc1c9008e 0xb9c0fcc50511e6) (w 0x143c42484b908d6 0x68c374856d0462 0x6ec0a481d10352 0x1bc419c836903ca))))) (q (q (q (q (w 0x1bf429a89d105b6 0x128c0db85310e32 0xec388810d0fc2 0xdcc0758109011e) (w 0x61c4ab421b808e 0xda40dd4187851a 0x1bc43cf87330672 0x86c0c381490a6a)) (q (w 0x4343f084a3036e 0x3ac084808f0e22 0x131c01d804706e6 0x12d2047c0470076) (w 0x202402384c710ae 0x11ac0fc40eb8076 0x212428781e50462 0x68c2b686fd0dd2))) (q (q (w 0x5240d4818703a2 0xce41b486f10376 0x1e7c39981b70a6a 0x128c2988719098e) (w 0x2024023810d0fc2 0x3ae07582e70076 0x1ba2086c1d30291 0x131c0234187942e)) (q (w 0x1f8413541b78076 0xec40484a3121e 0x7e60d484f28377 0x25040e482570249) (w 0x11c27884f30672 0x202401d856b0a46 0x11c0dd85350de2 0x1b2092c809036e)))) (q (q (q (w 0x3ac2988125085a 0xe22036c8090076 0x2414186830f0ede 0x202403e803b096a) (w 0x1f7427c820708e6 0x131c023806d1012 0x11a036c0470076 0xec0368095017a)) (q (w 0x13cc0fc8942817b 0x2f42aa8a270ada 0x6dc02380950076 0x152c25188ea817b) (w 0x11c03681b7017a 0x119424f40bd8076 0x11c03e80eb8f7e 0x214c27c806d0076))) (q (q (w 0x2412092c03b008e 0xa6c03e847508e6 0xec023806d09f2 0x21d43df41b7817a) (w 0x1a620ddc4690aca 0x7240bc86e91542 0xbfc54784b90fe6 0x77c4a286410292)) (q (w 0x9b4505821f0dfa 0x140c33185cd0bb6 0x14a4263890508d6 0x1afc0dd84650046) (w 0x6dc38a853b0de2 0x4cc047807d0aea 0x13e414d80950262 0xec023806d017a))))))) (q (q (q (q (q (q (w 0x214a092c1250a1e 0x42451081b7873a 0x2f409283e70852 0x1b401d8095008e) (w 0x9b2084c9f7017b 0x192430e83b70a72 0x241423582b708fa 0x25442148435091e)) (q (w 0x1c5426388e71442 0x1f405e87190212 0x2540238131011e 0x3aa036c06d0076) (w 0x58c194408f8852 0xfec4d582e7018e 0x1b436e8575036e 0xec23283670672))) (q (q (w 0x2f640480470046 0x25c35981370d91 0x20242ba8121134e 0x11ac132871881d7) (w 0x214c48288e70a1e 0x3ac2d4865f098e 0x119401180bd0e22 0x1b436e807d06c6)) (q (w 0x2f601d80471012 0x123c23589150e29 0x23c4a889051242 0x10d4218807d098e) (w 0x1c4407585ab0c8a 0x202405e84690852 0x1b7401d8095008e 0xf40e1408f80da)))) (q (q (q (w 0x1efc171806b0092 0x75423484f709ea 0x1ba434c836b0272 0x1b74047805d009e) (w 0x11c04a803b1012 0x134c4e8403d80da 0xc4c42b89048093 0x11c01e807d0076)) (q (w 0x11c0ea803b153a 0x11c54e803a80d7 0x1f40ba894080fb 0x1ba434c81d500d6) (w 0xec36e805d009e 0x1ae01e806d008e 0x13a429185d30da9 0xce40318941037a))) (q (q (w 0x52c15b8a9d014e 0x14cc0e286f10e2a 0x13c34c81d50a6a 0x1ac36e805d0dd2) (w 0x1b401d8095007a 0x128c27b4063808e 0x18c21687e11282 0x13c374869903aa)) (q (w 0xec03586dd00ba 0x18e01e806d008e 0xec01e8253008d 0x1c5415b80ba80d7) (w 0xf429a85330de2 0xda434c806d0dba 0x10b4158806b0672 0xee01d8047085e))))) (q (q (q (q (w 0xcb2023c5350079 0x1f4c30483b71222 0x24ac05385ab0b5a 0x1ac02386f080d7) (w 0xf42998715056e 0x1b436e803b00c6 0x11e269894e8077 0x29c1be82b70fa9)) (q (w 0x1c6429a86f11256 0x1b436e80630a62 0x14cc38a803b0e22 0x1dc42aa403b807a) (w 0xee01d8190807b 0x1c02031c37d07dd 0x98a035c709089a 0x1ac53186cd0f66))) (q (q (w 0x232c09386dd0db2 0xacc1a8801b12c6 0x5e40a48a1f066a 0xe441588849074e) (w 0xc3c203891f04f2 0xccc2b5856d05ce 0x12942a5855109d6 0x215c29a85310946)) (q (w 0xec3b6406b953a 0x1f61be83b680db 0x1ae299806b0f3d 0xbc426388e1121d) (w 0x1c1c389406b80d6 0x841ae83390076 0x954359408f80d6 0xec3bb8149078a)))) (q (q (q (w 0xd7419c82590e26 0x15bc01e820f0042 0x1ac04784071532 0x1ae01d8706807b) (w 0x2392047c4c71431 0x27aa04ac4b5061a 0x6942b840bb83a2 0x2f626988490cd2)) (q (w 0xeca01ec03d0e1d 0x1da2075c3cb012e 0x17040bf41098c3a 0x18741db412585da) (w 0x5d601d876882c7 0x1743b48599023d 0x6464dd880c82ff 0xfcc0918325076d))) (q (q (w 0x6de30486868247 0x11720ddc36109e9 0xec39f41bd881a 0x81e28083f283f3) (w 0x15b210dc15d038d 0x212210fc2891132 0x5540e242318316 0x946120877e849f)) (q (w 0x1dda129c3390eed 0xec2bc42558772 0x99646b871484af 0x215c25684af0665) (w 0xeec1e085f684d3 0x15fc20f870684d7 0xad601d87768537 0x144440142b98106)))))) (q (q (q (q (q (w 0xb6646c876885a7 0x144434142dd856e 0xd241a685ae85c7 0xfec07f83fe85cb) (w 0xec010876c81ff 0xec010880c85d3 0x19040c7892c85d7 0xbc601d880c85db)) (q (w 0x50e0a184d31031 0x1da217fc1e51039 0x74c4d0430f8afa 0xc5631c8a0a8623) (w 0x9c218dc96d0079 0x248c14e42718992 0xbec0c684ba853b 0x1f844af8852864b))) (q (q (w 0xfa194c35b106e 0x9c062403f85ee 0x2a740b9879e804f 0x70c0b5878882e7) (w 0x63c4f7416b8316 0x83440d81c08657 0xf1434641ef83de 0x1c2c4e783b28663)) (q (w 0x1f219ec6850fa6 0x843b4407d856e 0x22ec38f43498076 0xd662c18764869b) (w 0x22da1b1c9231215 0x94c19a40838106 0x4643c9892484a7 0xda604d83b486cb)))) (q (q (q (w 0x121c134436d878a 0x24fc17983550616 0x237a134c2ab055e 0x2782185c7c712ea) (w 0xd5630782c5055a 0x1b821b7c4ed03b9 0x228c359437186fa 0xec2d5875d0e36)) (q (w 0x8960a3822486eb 0x1d9a1c4c42f126d 0xf0c22e438b8786 0xea605b8126874f) (w 0x2cc0ab824d0469 0x9363ad812682af 0x6f21dfc29f0f15 0x160c02141bd8afe))) (q (q (w 0xf262bd88a48087 0xbd2169c57b05a5 0xec04042f59162 0xc6636183188103) (w 0x19fa1f0c57b0f4d 0x74c12743e38b02 0xbb600382ec849f 0x1c2a1f2c0211169)) (q (w 0x14fc02143fd8076 0x103e2c086a68087 0xb8a14fc29f0b91 0x161445e42e38af6) (w 0xf9601d83e48827 0x1d2220bc0210d69 0xf0c1ac44238076 0x109617380b486b3))))) (q (q (q (q (w 0x1ddc565829b0d55 0x6de0db8a56885f 0x10ce3bb88470e15 0x52221ac5990691) (w 0x135c472443790ba 0x13d455e84f0888f 0x11364e984c9012a 0x7b222ac3430e0d)) (q (w 0x113448241ed83fe 0x1a6422786fc83ff 0x1b7401d87110e1e 0xec3ac444d8042) (w 0x118e15b83b0889f 0x101620089cb0809 0xc6c16bc2d70959 0x1e7c263893f066a))) (q (q (w 0x231c1f64467863a 0x1f641d8447186fa 0x1b22168c3c705a2 0x123620c847d8f36) (w 0x11b400888150ca2 0x1bc359863f1102 0xedc1de83cb0bf2 0x187433b864508a2)) (q (w 0x1cfc34281911082 0xb4401083010ed2 0x4601d837d0a22 0x12761e5848d0d65) (w 0x1a2430b846d1205 0x17c431f849d0762 0x8423883070822 0xec1be851105a2)))) (q (q (q (w 0xe43af40118022 0x127423883010bfa 0x14441688021077a 0x46008803b06fa) (w 0x44168c1090761 0x4601d837d0042 0xec00883c305a1 0x130a008c37d0042)) (q (w 0x5a40d082010612 0x150c2a388e30ab6 0x1034288866b0cee 0xe418f88ae85a3) (w 0x20c403780130602 0x19741d983ed07de 0x10341be86150f5a 0x29ec2a140138786))) (q (q (w 0x4c335867705a2 0x4e1e1840d0a22 0x80412e807303d5 0x164c0c880610ba2) (w 0x13042fc85f70a8a 0x157c32884bf09b6 0x1cfc33586770ab6 0xdf428883bd093a)) (q (w 0x8400880130592 0x136c32840138076 0x19ac33b85430ab6 0x1ce16485110e7e) (w 0x5a426d81a10985 0x151c2ad855f0406 0x19ac33b83970a86 0x1cc39f82a70a22)))))))) (q (q (q (q (q (q (q (w 0x11dc236407386fa 0x1cfc33585431082 0xc1c20885f10c7e 0x44164801300e6) (w 0x1444010803b06fa 0xf5412180e28023 0x227c36e4013879e 0x4c409b848d07e2)) (q (w 0x4c25a86b305ce 0x116425e84bf0982 0xb8c208816680e7 0x14443c1877d00e6) (w 0x194c388847508e6 0x1fec39f86770cd6 0x8401d84f9101a 0xfc2039c71b0922))) (q (q (w 0x4c436e80cb12d2 0xec40687fb0e22 0x1e3422840e38042 0x1b2407186b30796) (w 0x1c7423484070872 0x1f4c388871b00e6 0x1ce010803b0d0a 0x38e199882f1115)) (q (w 0x9fc0bc85690fed 0x1ef438e81c70e26 0x216c19c801d080e 0x28ac42187730eae) (w 0x1bf4063803b05ee 0x21fc07386c901f2 0x59c3e7887e82cf 0x49c00d884282cf)))) (q (q (q (w 0x6860b389c90012 0x11cc14a84411225 0x7741c3839d028a 0x7ae54187c706a6) (w 0x5c4048825512c5 0xec40f81dd028a 0x24638983390042 0x20dc25a838708e5)) (q (w 0x7ac09f809109da 0x740e283f500d2 0x38c3ab83370582 0x39c3e7816707f2) (w 0x682048c0f901e6 0xbfa048c0910ec2 0x214c38e40e38076 0x2209fc407081a))) (q (q (w 0x763c480f1003a 0x21ac25c81ad03b9 0x5c4046823482cf 0x6140df81dd028a) (w 0x236093806902ce 0x20ea0b3c9e30e2d 0x29da0b8c3270606 0x68622e8461067e)) (q (w 0xdf422880bf076d 0x1440e78456835b 0x1c544bd871a837f 0xd140f5c03b0e2e) (w 0x80e38b86990e1e 0x95634386090659 0x1ec443688511371 0x74c54742a78cbe))))) (q (q (q (q (w 0x1b941e586ac85a3 0x34610880d085ff 0x15e0be8057053d 0x237a181c0a114d5) (w 0x9c2184c3d707ba 0x249c1584271855e 0x8412b42af8742 0xc9e01089da863f)) (q (w 0x76e54e817303b5 0x8401d89f104a9 0xd4e2df818084ab 0x5221c3c435023d) (w 0xec1b143978492 0x247448243638042 0xd740d843a1898e 0x293c38843b186be))) (q (q (w 0xf561e1888c879f 0x7da1ebc3430eed 0x1acc31483ed026a 0x1c441be83e90ed2) (w 0xb9c01d802105ee 0xcd41af87190e26 0x2e43594135866e 0xedc1f980970196)) (q (w 0xdf43b4861d0c52 0xccc1738a2b0e22 0x1c6401d83610173 0x8405c43dd8042) (w 0xe5a05cc7190076 0xe7c26780c50052 0x256c157885b096a 0x42422840298562)))) (q (q (q (w 0x1acc0148711148a 0xd7c19787131292 0xec1ab80b90672 0xf7401084730e32) (w 0xb0415f80170036 0x5e00481350566 0x6e04880f915a1 0x6c38881f70ffd)) (q (w 0x1c6415982c108e6 0x4bc35983c5018e 0x1acc38983c504a6 0x4ac09781270266) (w 0x8400b86dd016e 0x5e29c80090076 0xd743898a450eed 0x6e19c803b0042))) (q (q (w 0x1b72014c53503d5 0x2e606380dd0752 0x119a084c8a71111 0x1c7438b83390a76) (w 0x18c40de877508c2 0x1c4c1e281090f5a 0x43c09681110d66 0x2dc09381030252)) (q (w 0x12cc17386990076 0x2e40ac81c70962 0x2437e82f70e22 0x8d41248aba8213) (w 0x1acc0ef80b302ae 0x16c42cd844304ce 0x1b74059c57902f2 0x1c4405c8109026b)))))) (q (q (q (q (q (w 0x1bf401d802105ee 0x240ac81c7038a 0x101c206822a8213 0xec01080b282af) (w 0x5640e381c50dfa 0x1ffc38c40b38012 0x2aec29c83c502ae 0x4b40e986b30e26)) (q (w 0xacc081808d0252 0x2dc19b8333024e 0x240ac81c5038e 0x2cc36e408d8e22) (w 0x4d2046c109011a 0xec010808d0122 0x5640e281c70dfa 0x2e41e7408d8012))) (q (q (w 0x1bf4004808d018e 0x2ce42c8ad0811b 0xcdc19c82c10051 0xdf41f982e70666) (w 0x194c31485390e32 0x840d8873f0ed2 0x1bf438880b90076 0xb9c00d83328053)) (q (w 0xec3b4862907e6 0xdf437e80b90042 0x1ba401485390e32 0x2404680b30e22) (w 0xc2c04580728037 0xce438984bd0e3a 0x7ac360819d0022 0x1c5c0d885350e36)))) (q (q (q (w 0x194c38c87110d32 0x8401d87150e7e 0xb3c15440118a72 0xfb42288855082a) (w 0x119c17382b30e3a 0xdf419c8333066a 0xec3b486290c3a 0xa626c831d0042)) (q (w 0x1c7438d849d08a1 0x119c29a83ed0566 0x23341ae82e7066a 0x11cc38c837d0e26) (w 0x291423040738a72 0xac41c7802900e6 0x18a40088871127e 0x1cfc3b486310c3a))) (q (q (w 0x14e438c853b08e6 0x2401d80210dd2 0xe1a008c711002e 0x3e436e8029809a) (w 0xbdc29c8405018e 0x8449986e90022 0x5c00d86990012 0xc00bc0050023)) (q (w 0x1ce30e83b28037 0x1c5a045c53903f5 0x23638986990eea 0xa0a045c08b0469) (w 0x51444940b385f6 0x40e28783588173 0x2b42084c9ed096d 0xa340f84135807e))))) (q (q (q (q (w 0x1dac03883f282af 0x6f63b4862901ae 0x2a740ed81a90ae1 0x643c441db898e) (w 0x7c601d876a8033 0x90411041fb8042 0x94e2448a1a8457 0x66401780450249)) (q (w 0x1fec085826307e2 0xda2017c5a30f62 0x125c42941258796 0x23e399808e8333) (w 0x99e16d8a1909e9 0x2072141c03b1171 0x149c1d542a98076 0xdfc04f8122855f))) (q (q (w 0x23e0478a9c8247 0xafe19b848b0975 0x6140e882530381 0x70e27581c2830b) (w 0x19e2129c0d30d91 0x102c2d7427f84fe 0x13c37942c18812 0x1e4420242cf8d2a)) (q (w 0xf2c39842db81f2 0xed41db837d0d6e 0x1ae404d87fc865f 0xd7e27c853c86b3) (w 0xa121b4c4f90735 0xa9a142c5b30bd2 0x13c52b42a7880e 0x6fe1a281be809f)))) (q (q (q (w 0x48a0bfc03b02fd 0x99438b412381ae 0x1b4c0288a6084cb 0x7ce0f9871886ff) (w 0x11721c3c5090e31 0x147c38c438f8076 0xe6e01d8546872f 0x15121cfc03b0a85)) (q (w 0x13e41c643ab8076 0xf3e01d84de871b 0x15721eec03b0ac1 0xec3fb43ef8076) (w 0x102601d84e687f3 0x1672205c4f908e5 0xec3f444118076 0x115e01d8800882b))) (q (q (w 0x191a22ec8e70e31 0xec342446189f2 0x11b601d868688cf 0x24d2238c03b0c31) (w 0x13e4213447389f2 0x11de01d8688884f 0x259a245c03b0e59 0xec420448d89f2)) (q (w 0x127e29b8718893b 0x1c62113c4f9044d 0x13e410a44a18a3a 0x129601d89d8842b) (w 0x1962253c03b1139 0xec32844a98076 0xa8e01d82a28957 0x117a224c03b0891))))))) (q (q (q (q (q (q (w 0xec1f4445f8076 0x12be27c882287d3 0x1462259c03b0bc1 0x13e418c44b98076) (w 0x130e27c87388633 0x1522264c03b0d35 0x13e417a44cd8076 0x2b601d80ac85eb)) (q (w 0x20a268c4f90a59 0x13e41c440838076 0xa7e01d829e8713 0x18226ac03b0ebd) (w 0x22438c40618076 0xc5e27c83168113 0xb7226dc4f910e5 0xec46242dd8076))) (q (q (w 0xbb627c82ec89bb 0xcf21d3c03b074d 0xec1b2433d8076 0xb6601d82d886cb) (w 0x24ba217c03b085d 0xec21944df89f2 0x64601d81908867 0x8920dbc03b036d)) (q (w 0x13e4202422589f2 0x94601d8250880b 0x68214ec03b0539 0xec02b41a18076) (w 0x115601d845480af 0xf5a270c4f90ef5 0xec0de43d78076 0x6f627c82be8077)))) (q (q (q (w 0xd6215fc4f905b5 0x8426142db89f2 0x7e4318808c86b3 0xc0c68994811b) (w 0x115622a870e8987 0xfba271c4fd07dd 0x107c13f44e5897a 0x306060847289cf)) (q (w 0x119a239c1310d7d 0x1aa274c9770fa6 0xf0c1fe44eb881a 0x1c6c01084ef8e26) (w 0x13e621484f7880e 0x6a427ec9f70285 0x134c27c85038ae2 0x6a424b44f98fba))) (q (q (w 0xce44e8449792b2 0x144254406b80d6 0x1460e481d10dd2 0x1244a0869f04ce) (w 0x10b401e806b0e6a 0x10a424b87e10ace 0x12601084d3080e 0x1241dc838f0e25)) (q (w 0x7e431884070852 0x100a024c5330042 0x7942598507018e 0x143c1c8830d0dfa) (w 0x243c01084670cc2 0x134c2b882790946 0x12412c84f902ae 0x1242b881a909e6))))) (q (q (q (q (w 0x21dc268404989a6 0x124113828d0816 0x121425b406b89f2 0x6a40d2806b09e6) (w 0x134c27c8049044e 0x51c14683688093 0x134c21c857080d7 0x102c1d041478526)) (q (w 0xc7414984d30942 0x11c0248533007a 0xff43e982da807b 0xf41dc83db08ce) (w 0x51c0238407087a 0x12426984a10042 0x134254403d8526 0x101c21c84ee808f))) (q (q (w 0x8414984d30ae2 0xc6a01ec03d0e36 0x2f605e8905063a 0x2f4269806b0df9) (w 0x212205ec40b0092 0x1c4406980e302f2 0x1b2405e840b0092 0x14cc11340bd807a)) (q (w 0x38e129871081a7 0xf4069827910da 0x12412b859b017a 0x14cc03586fd0042) (w 0x13f4035c4d3017a 0x12b205ec06b0fba 0x1cdc250831313ee 0x15b41d2843f00d6)))) (q (q (q (w 0x2f40d485710092 0x22ba069c03d09a6 0x5f402281e30096 0x9841f884a900a2) (w 0x1c5434c83bf0216 0x1fec38886c901c6 0xbc42e685a50b36 0x8401e804904ae)) (q (w 0x1ba40eb81c9080e 0x1ac4fb80bd03a2 0x1ac3ee84d30a06 0x12e0ab86fc808b) (w 0x1d74028c91b0755 0xa342b6850f08ce 0x8c01080450dfa 0x1ac06984d308ba))) (q (q (w 0x1b740658028817b 0x1e6409d81310d32 0x12438886c9017a 0x21d443b86e9007a) (w 0x1174011804b0f7e 0x34c03587dd008a 0x1f7438d84d30042 0x14438d402980d6)) (q (w 0x143c01084670eba 0x15c42b683a50046 0x134c01482790942 0x8fc142403d80d6) (w 0x134388871b053a 0x4ec09886990dba 0x1ba401e82010f32 0x1efc011887510ee)))))) (q (q (q (q (q (w 0x8402481930aae 0x15b41d2806b0942 0x134c01482790ae2 0x9e4250857109ee) (w 0xa603584d30052 0x123201ec37d0575 0x28fc390404581ea 0x12e198869e8093)) (q (w 0x1c441be89010e25 0x1ae078824c80a3 0x1160228009109e 0x11205ec98b0291) (w 0x1e2429d815502ba 0x58c0ba40458dd2 0x1b2420c86788197 0x173a069c71d0e22))) (q (q (w 0x19e420c871101f2 0x82438e871b0d92 0x42e0108279050e 0x52451d824f0119) (w 0xa5c096812b0252 0x22046c0210216 0x62c195806b0436 0x1ba42998045011a)) (q (w 0x1ae448871c808b 0x642046c41900c5 0xdf425980610ab2 0x73c023410b83ca) (w 0x51e0408712808f 0x556010890d03e1 0x1c6a0abc0210195 0x576010871307aa)))) (q (q (q (w 0x1ac37e41638672 0x1a7c34e83f880d7 0x95c1bf89ae82eb 0x26c115417d894e) (w 0x10a44988a208327 0x58408941a5855a 0x18ec515411382b2 0x21920b0c91305ee)) (q (w 0x27a405e41a987ee 0x17ea05ec18b02d6 0xf0401880d7001e 0x13a403681f10196) (w 0xe8448b406d86fa 0x35e09484488197 0xfcc018882b0bdd 0xef444084a507da))) (q (q (w 0x62e010837d078e 0x12a0e7c021089d 0x8421784330686 0x75e01081f88097) (w 0x7fa0f1c0210569 0x31c05e41f18196 0x8420a41f98bd6 0xb6419182b483ff)) (q (w 0x73c1fc42018042 0x89e01083fc839f 0x64a0a3c535028d 0x6e20c9c021029e) (w 0x8408e41b98042 0x4860108120823b 0x88208fc021023d 0x8410e42218042))))) (q (q (q (q (w 0x88e0108222843b 0x2152115c0210885 0x843bc424f8042 0x95e01085f484a7) (w 0x119a12cc02108ad 0x8423642678042 0xa1e01088ee850b 0x1272146c02108ed)) (q (w 0x843c142938042 0xaee0108678856b 0xfa216dc021094d 0x8425c42f18042) (w 0xc4e010840e861b 0x104a195c0210999 0x841f143318042 0xdfe01084d486d3))) (q (q (w 0x23fa030c02100c1 0x84171438f8042 0xb7601082dc85c7 0xc3a1c8c02109b9) (w 0x8414d430f8042 0xcf6010833c8537 0x10ca16cc02105b1 0x840c843a18042)) (q (w 0x6de01081b68323 0xc0a128c02104a1 0x8414e43038042 0xe9601087c4853b) (w 0xea1dec02107ad 0x840bf403b8042 0xf1e01083d482ff 0x34a091c0210245)))) (q (q (q (w 0x840be40d38042 0xf5601084e682fb 0x9fa1ebc02108a9 0x84274427f8042) (w 0xfa601084ea87c7 0x1b2085c0210215 0x101c11340218042 0xfce3fd82ea80db)) (q (w 0x1b2200ec01d0179 0x1bc21b1c6fd06c6 0x29c17443f7814e 0xbe4001858887fb) (w 0x103e05381fa8807 0x100c19b8487007d 0x1542c8403f85f2 0x205c415826a85f3))) (q (q (w 0x1ca1d7c0a1075e 0x9440ff834909fe 0x1d2039c2410136 0x1a6203ac2c9060e) (w 0x1c5438b86dd009e 0x26e3dd81c0809f 0xd8c04b81370d65 0x70629d840a812f)) (q (w 0x22e0e289430115 0x1c6c38e85111525 0x75c33583190e2a 0x110429d8a5b03ff) (w 0x924125820f0422 0x141fa808b046e 0x914412420f82b2 0x97c447827d00aa))))))))) (q (q (q (q (q (q (q (q (w 0x45c38e82550d66 0x166c37e870f0dba 0x1c6c1a4861d063e 0x135c25a82e703fe) (w 0x82409d82f50882 0x216452d81df09c2 0x83c29d82350a6a 0x71c0bc800b136e)) (q (w 0x22c05c813303fa 0x714002878907ea 0x19c00f420f82b2 0x4422382ab0586) (w 0xc1fa808b0172 0x216429d81c5000a 0x19e10781590f12 0xa3436d86df05fd))) (q (q (w 0x1aa420b832f06fa 0x187431482b30d7a 0xd2400f86530b62 0x1d5c01281d7063e) (w 0x1efc21c84bd0962 0x4ec21b856d080e 0x296c270820900ce 0x7240e382350a6a)) (q (w 0x22c05c8133028a 0x14ec0e2800507ea 0x960ac8789041e 0x18a437e862f0d91) (w 0x155c06884390692 0x92c52d81ff08b2 0x14ec01282370492 0x5643c483f50116)))) (q (q (q (w 0x13b404a4025800a 0xb5400f406786ba 0x49c226409585c2 0xaac156809513c2) (w 0x14ec20580670e5e 0x943c48a5b038a 0xb44eb409582b2 0xfd40458145012a)) (q (w 0x14012853b0e5e 0x12b204ac1590f12 0x7fe46688710962 0x1cbc04a81310899) (w 0x714205806703fe 0x1e2452d853b0a6a 0x32c0ac81c7004a 0x7140e3806703fe))) (q (q (w 0x14ec20583f50116 0x140128a5b0a6a 0x245a033c1590f12 0xb7c27840958852) (w 0x11a406084b1095a 0x644414871a8183 0x3fc11a837303be 0xb409b81310492)) (q (w 0x3041b382c3003e 0x14ec3978145038e 0x19c04a8a830a6a 0x1e2400283f50116) (w 0x7e0128a5b02b2 0xf6411a820b004d 0x1bf2013c1590492 0x4f409380c70506))))) (q (q (q (q (w 0x1f24215806b004e 0x19c2138095003e 0x22c012872f14b6 0x5e43c483f5000a) (w 0x19200fc159038e 0x1c3c36e878f071e 0x1400186fd0022 0x2dc049831f0b62)) (q (w 0x7e0ac8789003e 0x9612f803704c1 0x9e13185e500c5 0x2aba016c3bb1101) (w 0x11e42824063831a 0x19e069871a80cb 0x30638880dd0df9 0x32e0a6858d0a09))) (q (q (w 0x34e0e484f50361 0x1ba206ec86f0dd1 0x17fc17740ff83aa 0x31c19e40018002) (w 0x53602d8986828b 0x6460f183df0655 0x1ba20e2c1e50445 0x60c37441c783a2)) (q (w 0x7464f486e88307 0x1ba20ffc46b10f1 0x804174416b82d6 0x82618a89768403) (w 0x1ba20fcc1f90dd1 0x1d40f140bd817a 0xba4018800f044e 0xd2430e83b303f6)))) (q (q (q (w 0xed203ac2d9001f 0xb7430e8721001e 0x80439a400f8692 0xb02007c00f0e46) (w 0x1144164803d0b6e 0xd2411381e30c3a 0xcfc3088384807b 0x1f4c304882b0836)) (q (w 0x99c142822703c6 0x3c4fe82d8841f 0x8461f1834c801f 0xd92120ca150dd1) (w 0x16ec2c5805501b2 0x282c111823f02a2 0x54618f85db03ca 0x712122c7d30f5d))) (q (q (w 0x20ac3eb41c5814e 0x9264678341056e 0x1c0435182570e19 0x78e1a581e28497) (w 0xc32128c37d05a5 0xe5c41b42558786 0x73c19083f084c3 0xaae20382ba84c7)) (q (w 0x20a156c13b0e25 0x1c4429d86f1014e 0x10741fc42bb8dfa 0xe744d542c18676) (w 0x23c39982b10332 0xb0413541998712 0x7ec02d8631130e 0x806174820103ae)))))) (q (q (q (q (q (w 0x1bc41e180a700e9 0x1d6389871b0a76 0xac63e487bd0579 0x4644f280970545) (w 0x179a04bc70f00ea 0x10ac214879d00d6 0xa8e22c83e7080e 0xba406a805b02a1)) (q (w 0x14ec37880a703f6 0x1c6c37e8475012e 0x55202dc9f70e1e 0x266c00886f1014e) (w 0x16c17b803f0562 0x802008c2bb00ea 0x9ac0d0405b814e 0x17dc1e681a080eb))) (q (q (w 0x7ea04bc2c10896 0x5340fd4145828a 0x2742c8414d85d2 0x67a0a6c14d0146) (w 0xcc4467844b079a 0xce41e341518682 0xf4425541559456 0x10341f48257079a)) (q (w 0x622100c1d70cee 0x6941b3864f066a 0x63426387630ae2 0x3161ec80c484d7) (w 0x1d8c44d81430529 0x1c420a1c1a5012a 0x1a6430083d7101e 0x1d8c2b88229080e)))) (q (q (q (w 0xb9c26384d9011e 0x74c55f41a58f46 0x30406481990d92 0x69413c8283018e) (w 0x1344424863d02f2 0xd2431486fd0816 0x100406041a58022 0x4340cc41d3818e)) (q (w 0xa0c06380c1012a 0x1e8c0bc826b04f2 0x102c26888490c7a 0x15c204ac6fd0022) (w 0x10a40e9410d8f3a 0x25438941998182 0x43438e4095834a 0x25604a871c821b))) (q (q (w 0x99415981630669 0x1c3c13386450e36 0x31c52780c0834b 0x30410382a883a7) (w 0xb9c17b81790e22 0x18a437e84b5096e 0x2aac08f42078692 0xcd415981d3102a)) (q (w 0x12f40ce83cf0672 0x54438781a5040e 0x1c5c248840b0e26 0x194c31887150e36) (w 0x19141a4859903ae 0x546008809504ce 0xc8c34c813906c5 0xacc19a870f068a))))) (q (q (q (q (w 0xce40a880950e2e 0x16640da811e834b 0x6d60a581c90692 0xbdc09c88ad0e1d) (w 0x30406481990d92 0xf3c0d28815036a 0x1c5c24886fd033a 0x75c32987150e36)) (q (w 0x4404a82670c8a 0x118204ac71d02a2 0x1fd4214856b073a 0x17f20ccc0c70182) (w 0xde401a83050706 0x1efc1bf8601058e 0x1c740868571080e 0x12f422c83490c52))) (q (q (w 0xa0c0bc84b6806b 0x47c006803504f2 0x25425e819903f6 0x1c7437e840b02a2) (w 0xd600883490b32 0xdcc12e82ab07fd 0x198428882930a0a 0x188204ac0c704ce)) (q (w 0xb8c1f7840704ba 0x1bc2086c0c70a22 0x16440a6800b0102 0x12f4103870f012e) (w 0x36406a8095021a 0xd438d86fd0816 0x19840eb86770c62 0x682005c01104ce)))) (q (q (q (w 0x5541e1870f05f2 0x18c4288829300e2 0xe7a038c00d03ae 0x106c13e84950786) (w 0xb8c1f7827b083a 0x19dc33585110dfa 0x7a42c8409583ae 0x1c3c154809700aa)) (q (w 0x12f425b820702f2 0x47c0068071012a 0x804388800b03f6 0x144438a86fd0816) (w 0x75c318871b006a 0x136400883490b32 0xdcc07586b28017 0xa8c36483ff026e))) (q (q (w 0x1bf406380c10192 0x18740eb86770e36 0x8ac35940558692 0x1c4423886c9026e) (w 0x18a40eb86770dfa 0xd242cc831f0b36 0x13d403584e480e3 0x1a641b581d50272)) (q (w 0x1c3c4f282870dd2 0x2a0c08f85570232 0x2c389805500e2 0x19dc38d80350a22) (w 0x2e1a4859903ae 0x1c5c0eb866b0715 0xd428880110e2a 0x4c08240558e36))))))) (q (q (q (q (q (q (w 0x1b2408684bf0982 0x19dc37e80c10192 0x4e133866103ae 0x1bf4388847108f9) (w 0x166c31481d70cee 0x8ba038c349063e 0x244a04ac70f050e 0x1acc0388095151a)) (q (w 0x1c4c00981fb017e 0x1c5c15a8a9300aa 0x155c38a840b0016 0x19ac38d80350a22) (w 0x441a4859903ae 0x131c16b879e8017 0x7c40ff879e8027 0x101c19c8908806b))) (q (q (w 0x1ba202ac3a70be6 0xe400040719502 0x294229832d0602 0xe60ea81ba8003) (w 0x25617b83290665 0x20c04bca5b07ed 0x20e00586fd0e22 0xa741a4862904c5)) (q (w 0x17ac16640d58e1e 0xf0c04b814481b3 0x25e00580830e36 0x3241ff842b0d91) (w 0x3ac082410d818e 0x32408686c906e6 0x187404b80d90e26 0x1c6c04183490b32)))) (q (q (q (w 0x62a005c00b0dfa 0xadc091807d014a 0x18743058599051a 0x67a041c3490c52) (w 0x1c3204bc2a5060e 0x23a052c70107d2 0x1a4c4248a490346 0x131c45888448193)) (q (w 0x4160a781c481b3 0x46619b89971329 0x25e1a38097039d 0x882091c3d103c5) (w 0x53c02c822303da 0x163c1a940318062 0xa7c2548037032a 0xde04e80a30236))) (q (q (w 0x25e0eb8653012d 0x176c08e80310241 0x1f437f40318b62 0xb9203ec7050e02) (w 0xadc0b8409d88de 0xf041dd8341119e 0x4761e183308147 0x93c05480a10059)) (q (w 0x1c3403e833f04ae 0xd2430e86ff014a 0xbf4202402d86fa 0x16ba003c00701ee) (w 0x48c18683cd012e 0x25e12b820e80fb 0x28617b88970665 0x1b61e1806d122d))))) (q (q (q (q (w 0x1261d0804b0091 0x1a3c35d83bd0d95 0x1bfc1a1829a8097 0x29638686970d8e) (w 0x12c560841f08bd 0x1941d5404b8742 0x1960f28511137e 0x182039c3cb00e5)) (q (w 0x54c37440f7854e 0x48e0c686e88243 0x1ba20a2c1590dd1 0x21a4374414d90ce) (w 0x54e3e686e882a3 0x22fa0aac86b0dd1 0x123437441598366 0x62e43b86e882e3))) (q (q (w 0x1ba20c6c3f50dd1 0x284c374416d82da 0x6663c486e8832b 0x1ba20cfc74d0dd1) (w 0x6cc1f241a18732 0x4d60d981348347 0x1ba20d2c20d0dd1 0x6cc06441b58516)) (q (w 0x6ee13986e88193 0x1ba20e2ca0f0dd1 0x131437441cf92ba 0x78e4c886e883ab) (w 0x1ba20f4c5cf0dd1 0x8c437441ed92a6 0x81e19286e883ff 0x1ba2106c3110dd1)))) (q (q (q (w 0x2134374420f8436 0x7be0f786e88437 0x1ba2114c2330dd1 0x7437440918122) (w 0x6ce0d981da803b 0x1ba20c2c1850dd1 0x116c37440b38166 0x6600c86e883b7)) (q (w 0x1ba20e1c1c30dd1 0x130c37440bb8176 0x44e08986e88457 0x1ba2045c08b0dd1) (w 0x7c374406380c6 0x26e04d86e8803f 0x1ba2118c2d10dd1 0xe437441198232))) (q (q (w 0x5ec13e825e8073 0x166c330823b0196 0xc7c13382530bb6 0x2c36e40cb83ca) (w 0x8ce10b835e82f7 0x11ba12ac2550e29 0x1244133807d0c8a 0x1c4c12a871680fb)) (q (w 0x95611985570e36 0xba009c0130669 0x18cc09f86c901c6 0x1c4c38886990be6) (w 0x9e4429843b0dfa 0x20dc1ad8a19072e 0x25401c80130672 0x8cc12a84c7063a)))))) (q (q (q (q (q (w 0xd0c0668a9c8073 0x1c3c1e182b90672 0x95401c86fd0e26 0xce42f940398e36) (w 0x191423f848f0f3e 0x11ac1a482670f52 0x1c4c38a814f0192 0xe612a80390e36)) (q (w 0x18c41e18055064d 0x15601c871303ae 0x1b24066c1290d7d 0x1c4c38a83d500ca) (w 0xc7c2ed81d70cd6 0xe438e82670cc2 0x4fe0bd82170dfa 0x4fc08b83c3012d))) (q (q (w 0x1c3c01c871d0e26 0x4a01cc71b00aa 0x23d4189401386ba 0x85c38a871708e6) (w 0xd202ac17b0072 0x8cc24f845d0046 0x4b40a180130e1e 0x191402a84c70e2a)) (q (w 0x8e0bd803904ce 0x38c34c81f5005d 0xc7404881330e22 0x49443d402f8d92) (w 0xd61a4861d093e 0x8fc11d819b0b79 0x194012825f07de 0x1c3c01a81e50a22)))) (q (q (q (w 0x1c74096806b005e 0x19ac17586fd0e2a 0x166c2ed81d70cee 0xbe1338661063e) (w 0xe201ac12d00d5 0x8e011817b005e 0x176c10b81a70441 0x1c540a78473063e)) (q (w 0x8c0bd8039042e 0x74c2f540238e36 0xc7c2d8802f8dba 0x1f744b782488073) (w 0x1b7437e80390e1e 0x18c438b87130e2a 0x182c18f85b103ae 0x15601183490c3a))) (q (q (w 0xdf407189010dd9 0x196048871101ee 0x1d4c05183eb01ed 0x1943878331119e) (w 0x1bf438a87130e2e 0x182c0eb863105d6 0x1543ee83490c3a 0x199428d40658046)) (q (w 0xe5410280a90b0e 0x88c18180df07da 0x3dc1be89b9043a 0x1c5438881e5029e) (w 0x176c17585570dfa 0x19841a48629063e 0x196c0ac82e704ce 0x8c29f840b026a))))) (q (q (q (q (w 0x8c03287dd012f 0x233c1d7822281bf 0x59c0f2814f0662 0x1c5438987170e1e) (w 0x176c0eb86310dfa 0x1f741a4860b063e 0x196011806501be 0x65c0c0806f13cd)) (q (w 0x8741108033001a 0x53c25483bf137e 0x38c07b8710801b 0x1bf4017812d0122) (w 0x19418f85b105d6 0xa840d5826c805f 0xce0f282171416 0x55c06083730219))) (q (q (w 0xc7c2d880a70bd6 0x10941fd406f8dfa 0x1e741dc837308d2 0x6b416e81570e22) (w 0x1b7409886b304da 0x1c3c08b803300de 0x155c10b86fd0e2a 0xc7c2ed806508b2)) (q (w 0xbc1a4861d0c16 0x9b2017c0230fba 0x53c11181bf045e 0x85c38a87170e1e) (w 0x1bf40f2831f0bb6 0x1f740178065012e 0x1c9c364402f8046 0x1c4423887db0067)))) (q (q (q (w 0x58438987170e3a 0x18c402a840b005e 0xc7c2cd81d70cee 0x15637e83490c52) (w 0x59c19883e90145 0x1c4c38b871d0e1e 0x182c0eb86310e2a 0x15601780550692)) (q (w 0xe43878139009d 0x15436e86d10d92 0xc3c30586fd03ca 0x166c017871d0e2e) (w 0xd412f404f863e 0x88c0a5809b02f2 0x1bf40f2813104da 0x102c18f859b0bb6))) (q (q (w 0x13c10b802f00aa 0x53c0d38222805f 0x1bf40f2804f0e2a 0xc7c2ed8055042e) (w 0x41436e402f805e 0x1f7401140358e2a 0x2a8a017c02f009f 0x14541f4810b0782)) (q (w 0x26e438e8327049e 0xc74134831b06fa 0x1b2202ac0910e22 0x88c23880bf0dda) (w 0x1c741938711137e 0x1540648135029e 0x1c5438981e50072 0x75c33b802f0dfa)))))))) (q (q (q (q (q (q (w 0x18a418f859b0bb6 0x8c13386610692 0x22cc18d40398816 0xe40274055863a) (w 0xfbc0e189608073 0xb9c25e8410809f 0x5e4032c4bb096e 0x12d427681a0812f)) (q (w 0x26e17b8a2b1406 0x1b7438880a706e1 0x19f443e84070dfa 0xbc01c8a8304d2) (w 0x232c09340a38046 0xcd422282c5105e 0xd7454180a3025a 0x9a433e887d0636))) (q (q (w 0xbc01c8023063a 0x288a01cc0230fba 0x41c55d82790a4a 0x243c0bc873304be) (w 0x28e49484c71092 0x1c3c36e805b0e39 0xc7c2cd80a30e26 0x13a02dc1e50816)) (q (w 0x5e42de84b70336 0x1bf2012c02504be 0xbc01c802300b6 0x1c7420680d4809f) (w 0x1c4c36e87110182 0x102c02781f10dfa 0x2742027c039005e 0x1e8c48782e7016a)))) (q (q (q (w 0x29202dc929098e 0x1ac402d8129025e 0xd24305861d06da 0x1c0c38286ff056e) (w 0x8c027840b0072 0xf5c34c405b805e 0x1acc094812f09f6 0x28c389811706da)) (q (w 0xc7c1a4859b0c3a 0x8c02d81e50816 0x16e0278039005e 0x7c4381802d0e01) (w 0xe4017840b00b6 0x11c41eb8032805b 0x1c4c388871d081a 0xc7c2cd81d70cee))) (q (q (w 0x7c401683490c52 0xbc205803900b6 0xb601187dd009e 0xc0c054859100e9) (w 0x53c02b82230582 0x1c4c387871d03ca 0x75c31886fd0e2a 0x32401c831f0bb6)) (q (w 0x1f74016802f0816 0x28c0f8402d8046 0x8f411c80248067 0x9b40358a0b046e) (w 0x1b74098812d0d66 0xb4213806f0cfa 0x85c2ed81d70cee 0x166c019871d022e))))) (q (q (q (q (w 0x102c37e81e5063e 0x96011802f0072 0x1c444b784710431 0x18a4019871d004a) (w 0xd2433b85b10b36 0x1bf40f281d7063e 0xb401c802f0046 0x69c01a40258816)) (q (w 0x85c38a814f0446 0x79418f85db005a 0x8c3ee80250dfa 0x9604886dc8047) (w 0x1b7400480f3149d 0xb601f82f712e2 0x1c4c38883c30079 0xc7401184750e36))) (q (q (w 0xb60118011005a 0x1c4c38b811d0e1d 0x1b72016c02d0e36 0x21ea008c0230022) (w 0x1bf438d81e504b2 0xb6016802f8022 0x10409181bd02a5 0x101c0818a228067)) (q (w 0x8c40a489170522 0x4a413640358052 0xe6c33885db1416 0xd438e85110786) (w 0x1c6c10b80cd042e 0x8c40368148806b 0x1c7201cc0230052 0xd4364803907aa)))) (q (q (q (w 0xb4011871b0e26 0x1e7201ac0110dfa 0x5241e589170412 0x155c10b86b304da) (w 0x8c409884730052 0xf2201cc459042e 0x1afc359826d0932 0xe410b871d0262)) (q (w 0x4401a86fd0046 0x32a008c71b005a 0x101201ac71d0a22 0x245c0a4403985ee) (w 0x101c01a802902e6 0x5741e183a70672 0x4423a848b0c62 0x8c38d86fd005a))) (q (q (w 0x8a008c02f0e26 0x49a008c01113ee 0x14cc008402981e6 0x64c38a40118046) (w 0x22a011c31f0bb6 0x13840a2819f01a2 0x444070856f0012 0x202016c127021e)) (q (w 0x2c38980251196 0x16240348070804b 0xbe17b80a11456 0x1cac17383f30185) (w 0xbc46580ad0b12 0x81c45981ed005a 0x8a409380c70816 0xbe0bd80110de2)))))) (q (q (q (q (q (w 0x22a01ac0110de1 0x514038818d0172 0x49c09580e10012 0x232c0568358807b) (w 0x8a4093803d00d6 0x58436e81b5006a 0x2e205800b005e 0x2e00580110599)) (q (w 0x2c017c53b0069 0xf629a80348017 0xa4004400b8016 0x5ea014c03f105a) (w 0x162201fc0350a6a 0x7c014871102ee 0x8a409380c70016 0xd24314803f006a))) (q (q (w 0x2e017803514b6 0x92013c097004d 0x4c09380b3005a 0xfc01a8229098e) (w 0x2a009c00b0316 0x92c38140258136 0x1cac12886ce8053 0x9a016c73b0e7a)) (q (w 0x10c3a7873106fa 0x3840358725005a 0x49c01980c70012 0xfc01280290452) (w 0x5c01a80130816 0xfc11481270066 0xbcc1aa4017806a 0xd7400f88cd066a)))) (q (q (q (w 0x8a40938025002e 0xfc20580350016 0x296c01a85350026 0x2e01a853b006a) (w 0x2dc093812b1195 0xb9c3e58a468027 0x196c2c4837d0012 0x2c20581350e22)) (q (w 0xd41a486290036 0x14ec01a8a5b02f6 0xc6a005c03d006a 0xcc200bc31d04e2) (w 0x1c5c38786f1148a 0x96389800b0022 0x1e042048aab0901 0x12441a281b70ca6))) (q (q (w 0x1a6408b848b050a 0x1bf438787150e36 0x5ec01281330016 0xd429d803d0e2e) (w 0x1abc1e98190804b 0x4437b86fb0d7e 0xa0c1d24011804a 0x3cc0f8872500d6)) (q (w 0x240958127018e 0x102c00581c5105a 0x440a280dd02f2 0x3fc01f8aa9025e) (w 0x6a40934011804a 0x36441681070292 0x131c0f887a300c6 0x9401f800b0316))))) (q (q (q (q (w 0x18c42248712804f 0xa6094800b03ae 0x39c016c8390679 0x2c51d87130092) (w 0x132438940338052 0x75c020c00b0c62 0x102c01380290066 0x4601f8011006a)) (q (w 0x4ac1e184fb044d 0x1c6c20580250192 0x3243898029004f 0xfc008840b004a) (w 0x1c6c1d480428053 0x9c014804b01ce 0x3241a487a90e26 0xd4005840b004a))) (q (q (w 0x202013c03f0022 0x102009c0350026 0x102c01280c901ae 0x2c1a487a903ae) (w 0x4401387130026 0xfa008c02f007e 0x50c0124013825a 0x1ec0678280804f)) (q (w 0x10841218493092a 0x9fc129839f07de 0x9c38e806b0a22 0xb74231809906ee) (w 0x1c3c01787150796 0xfc09886b30016 0x187418f859b0cd6 0x19dc00986c90692)))) (w 0x4438d86fd0916 0x4f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,55497358135062499754777246494365990926),(3,120407194689651),(5,1695930),(6,6288294727676163819059827196690479),(7,8486511193483226316822),(8,136354475753587),(9,15101018269),(11,139104932995279),(12,102814471741486),(13,13893034119),(14,896319140855365678),(15,123707340152878),(16,34760380886610822390079510),(17,1035894438440067097),(18,1966266),(19,136354140209267),(21,4381495706021261461097490666356870),(22,986375739904106584),(24,1072090532207288853196399960086),(26,1523894),(27,31131979925113071665897495),(28,986402128183574643),(29,50032745373715),(30,2039994),(34,8523238029752802369582),(35,4169428061659701960721),(40,12618581872588349693977),(42,1139547611097481423),(47,123709890879686),(48,63228093358106),(50,68310581264212146682216508),(51,9298276025714439249980),(57,66528171450393),(62,37481165033591828967596070),(64,1117019163707097185),(65,4464630036425815482399),(67,8043492070650799120522),(68,842273747041992818),(70,12765709912188456771610),(71,139104395690160),(74,139104395944143),(78,7261384919872126854630684450144273),(85,102815008759955),(93,132503701921838),(94,12550619182),(97,1558308699096301594),(98,68009604453651418717520008),(105,1062963870932803631),(109,1824007878944710662),(110,132502560841774),(117,1540297598517370905),(127,132503030603822),(132,1135039062660849834),(137,8338914712451730956334),(138,1135028614817284268),(139,15436726343),(140,8486434630092149047342),(143,157232243359758),(144,100616656707630),(145,11476754478),(146,1540297597712261145),(160,222104838832168),(162,100616522227758),(163,126458871079046),(166,15906218030),(168,12684992558),(169,11141210158),(170,11409891374),(171,5503500310),(173,4949452702198146668784348896100498),(175,824246153319104646),(176,1135039062661095631),(177,16644833489),(181,12550742062),(182,101716235460654),(183,842273747041992855),(184,6899902023371278147630),(186,106394770294026689950908432),(190,69520835506133846121111594),(191,43433863667738),(193,102815948431406),(194,132506654711854),(195,132503232192558),(196,995415378242396298),(202,8338910219297732247598),(204,12550717486),(206,13577348635934797389872),(209,113260301246486),(210,1085468126920122414),(216,131951059410991),(217,9335137989767468285999),(220,1360113478899417102),(221,6899906526970838564910),(224,15235211379),(225,1085497817961938990),(227,132503030833198),(231,8043708260477222248494),(232,102815948292142),(234,68312352435422230622732334),(235,413),(236,1121528812259319953),(237,1135039062660833326),(241,103366643630126),(244,102816283836462),(245,13577920662914648899632),(247,72844680538322124657705006),(248,1139543212044271822),(249,102816485367922),(251,119857237205085),(252,1288132301456523295),(253,2080587798),(255,1139543212044017710),(256,4612231017761491132507),(257,111230326070596812242288688),(259,124258706612270),(262,1085494515199189038),(263,127005002620974),(264,103371644061222677013790742),(266,75264192573692292235722867),(269,12550799406),(271,1139540460647653546),(273,1396146124410372118),(274,9334894774494520754291),(277,126456052146222),(279,15100747792),(288,124258371461166),(290,1896135297608646678),(294,846779544954421395),(299,68725987041368),(304,9335156015710917484658),(307,420),(310,12215058455),(322,424),(332,842273747646120104),(335,463901001343385614),(342,10268844128),(343,75263749811297729922900116),(344,8523409193480704614602),(351,8080583734776156119155),(357,891425031574052344718489354278),(359,7600878292668978028559),(365,26391433527334),(372,2080555022),(374,6899902026121064046707),(376,53332421107737),(388,136904298930383),(389,123709286899847),(395,6936818046562150465651),(399,432),(403,138553095626840),(414,986372987299758102),(420,428),(424,128108541304966),(427,13893214353),(431,136354878374003),(436,544997684231667760),(439,8744698040578771058832),(442,1292669442698674232),(445,12550758446),(447,50583642456090),(448,129757540212782),(451,134705409581170),(454,119860928594035),(456,50029859676174),(465,120410483581126),(468,100615985512583),(472,1013424829015400495),(474,188022394503190),(475,188021991850006),(492,123709622419609),(493,136903761952921),(494,1711436585126035516),(496,37783396492990289057349692),(497,63228026224662),(500,68725987041360),(503,1711436585663037500),(510,3691241486),(516,1657386792259289136),(517,15436898419),(519,3691241498),(529,8486430115495793778730),(538,287),(546,1135028616763613340),(548,106394770402106484743864417),(589,6288294709540321106910483858055195),(598,9150670557827942711496),(599,6936818044912748806259),(621,1103481976277581939),(623,6899902032168378056819),(625,114852565067381536404766771),(637,138548934877277),(645,15235178663),(661,806231754809622662),(708,126457730384006),(712,224851335921670),(714,65893947393870761792094364),(716,3514655),(723,3383583),(728,3547423),(746,3449143),(749,3547447),(757,157233854013466),(761,193522167455824),(773,3514703),(782,3514711),(788,3514715),(802,3449191),(811,3481969),(822,102816753819802),(826,103916399558813),(832,8486484158686758821927),(837,1288079524898267165),(840,8892344068353730928655),(850,124258371461259),(863,136351656902713),(874,1396146674501730335),(876,100066162573335),(881,114852565094406981922807837),(883,1139534415481397395),(890,981884780364947479),(892,8855473083357954695207),(914,1135030266030686301),(923,1008927827197239452),(937,12322934004627232383050),(960,3481959),(980,3514721),(988,102814874558598),(990,1013431426891784399),(993,3481903),(1000,252231819058208794),(1006,2039922),(1014,102815008776326),(1015,102815008735371),(1020,2892111),(1026,2744607),(1046,100615985488010),(1047,114363102060679),(1049,990912328639144095),(1055,15167873163),(1060,139104396001450),(1061,8080516178031825715357),(1065,139104597450972),(1067,2040035),(1068,1859767),(1072,139100906021032),(1073,990912328639144083),(1087,120410617798810),(1091,132506319282349),(1098,11409866798),(1100,134702725243050),(1104,139103389049005),(1108,114363102093451),(1121,1135039062660972746),(1128,11812552750),(1144,130306088231083),(1150,15168258157),(1186,139102986395821),(1187,1139547609687875765),(1190,1612416773058781222),(1194,13557440685),(1212,12322888965331215573009),(1220,986403780672577695),(1221,102816485294234),(1228,124807925784691),(1231,1017933376378978442),(1233,12618117945200270843926),(1236,16712040618),(1241,1135011021960085660),(1252,120410684514451),(1257,15168282794),(1266,113260301246479),(1274,13208413754460270772262),(1275,1892466),(1279,102816753819818),(1282,8264857502583775559738),(1296,1085491220020134100),(1303,1139513522210095258),(1309,136354475475033),(1313,16643792985),(1315,100615985512595),(1319,14698537114),(1325,1499250),(1327,842273747645841542),(1331,1085495067438088337),(1338,1135039062660694061),(1343,120960977592467),(1348,132505044361386),(1349,132505849667754),(1354,299598718729367594470465421318),(1357,1823983689688825871),(1363,9298001285247925452954),(1368,113259361722383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1c72008c0130021 0x1c4436486e303e2 0x102c012800b0dfa 0x9c0eb86770022) (w 0x2e38d80350a76 0x4638889a30d65 0x842005c03d0015 0x296a009c3490c3a)) (q (w 0x96c005c0350016 0x1c5c0ce871a804b 0x12f41bd88d10392 0x1c54005840b0702) (w 0x1c52013c1d70ca6 0x1c4c44a814b00fa 0xdec2ab87170e36 0x27d438a40298016))) (q (q (w 0x1c5c38d88950296 0x1e0401481db08d6 0x2c013837b050a 0xdec17b8118804f) (w 0x9042058a5b0016 0x1d4a014c00b05ee 0x1c4c38a81f9100a 0x1c3c37887170dba)) (q (w 0x102c25d82e70016 0xbe005802906f6 0x14d401787dd004d 0x7cc0054027804e) (w 0xce144800a805f 0x2a01ac18f0015 0x3f4005403d86f6 0x10607d800a807f)))) (q (q (q (w 0x2a021c0ef0015 0x3d4005404981f2 0x13e076800a8097 0x2a02bc0e50015) (w 0x3a4005405b81e2 0x1ae137800a80c7 0x2a036c2750015 0x9dc005406f851e)) (q (w 0x1d6012818080e3 0x2a03dc1830015 0x19b4005407d8fda 0x24644c800a8117) (w 0x2a04bc9450015 0x218c0054099928e 0x2860b8800a8137 0x2a051c0251409))) (q (q (w 0x65400540a58156 0x2ae0cc800a8153 0x2a056c1d10015 0xa6400540b393fe) (w 0x2de2ca800a816b 0x2a05cca2f0015 0x1ee400540bf90c2 0x32633a800a8183)) (q (w 0x2a065c1bb0015 0x2a9c00540cd8fde 0x3460e7800a819f 0x2a06ac6a50015) (w 0xc5c00540898112 0x366257800a81af 0x2a06fc1d50015 0x7a400540e183c6))))) (q (q (q (q (w 0x396419800a81c7 0x2a073c16f0015 0x87c00540e99096 0x3be1c0800a81db) (w 0x2a078c1ff0015 0xbb400540f382d6 0x3de4c4800a81eb 0x2a07cc8a10015)) (q (w 0x7bc00540fb8436 0x40e126800a81fb 0x2a082c4df0015 0x8940054107910e) (w 0x7600e800a8217 0x2a086c1db0015 0x262c00540198032 0x44615f800a821f))) (q (q (w 0x2a05dc0bb0015 0x44c0054045808a 0x46652f800a8227 0x2a05ec0bd0015) (w 0x9401b400b83f2 0x960128030806f 0x26a018c1550291 0x4140878085022a)) (q (w 0x17ac36e409b81c2 0xc7c070c5b10de2 0x234208ac071018e 0xd7c08a802f030e) (w 0x38a08ac027007a 0xed204dc03d0136 0xee41ed86d9022e 0x244059861f0aaa)))) (q (q (q (w 0x24601e829701c2 0xee41ed86d9001d 0x35c03584db0aaa 0x31c02180410122) (w 0x26a407881c30136 0x2ec01e80291516 0x45401387dd10ae 0x3f42058112801f)) (q (w 0x22601e80e30112 0x2400c81450469 0x1ac05f82970166 0x10446881c7016a) (w 0x6940748089007e 0x3e0078027007a 0x1bd2013c83f0151 0xd240fd86290186))) (q (q (w 0x9c05080a88113 0x2e21a800a8123 0xf426380ed0061 0x24620580908137) (w 0x2e36e800b0de1 0x202050c01b0101 0xe05080a90006 0x102c08680f3017d)) (q (w 0x1c941be80648153 0x9e405480f10e7a 0x32c08c80c100d6 0xf4005801b040e) (w 0x196007872b0816 0xc03280270179 0x296c005800f0816 0xe00585350016)))))) (q (q (q (q (q (w 0xc0248a430059 0x2ec04d400f8e26 0x7419a833903d6 0x18dc32b83270456) (w 0x72400783c30be6 0xce401e871b11a2 0xc115801d066a 0x6242b9402d8e26)) (q (w 0xe1c0a484cf12aa 0xbe05f806b005e 0xeb43c084830e85 0x95c1bf82850786) (w 0x1c9438987110e3a 0x2ac079814b005e 0x2344016802708d6 0x8ac05e80c700ae))) (q (q (w 0x3c1af8003007a 0x2c451d83e2805b 0x1cac05181270126 0x34400d8a5b0142) (w 0x3e0168003001e 0xb600180490179 0x102c25b814d06dd 0x1f7407d80f3007a)) (q (w 0x7407d833500d2 0xc05e804b001e 0x3c04887dc8007 0x3c29a8003005a) (w 0x47c2f582ce8007 0x5600a80aa801f 0x1aa008c0110e35 0x25c0a8810d0a16)))) (q (q (q (w 0xcd402f835d03ba 0x7405580f301f6 0x8ac00ec133007a 0x492016c00b0006) (w 0x1874359871b022e 0x1bc401681310692 0x9a016c00b0006 0x215c05e8049003a)) (q (w 0xc016800b0456 0x4840b682348017 0x1bc01980870292 0xaa00ec03d00d6) (w 0x11a403c80b3088a 0x4ec04381010292 0xae1ae813707b2 0xac06e80c90279))) (q (q (w 0x6bc00e810d034a 0x81c08c80cb00d6 0x296c20580ef13a6 0x2c001801f0052) (w 0xfc004401d807a 0xc00f80298082 0x9a001c0bd0016 0x74005800310b2)) (q (w 0x5140044003817a 0x7e0198030803b 0x48c016c82d024d 0xbe03880030016) (w 0x464066822d02a5 0xc00583a9005e 0x16c00e80aa805f 0xc005802f0096))))) (q (q (q (q (w 0x1bc434587108007 0x13ec1e183e08017 0xcda00ec71d0e26 0x37c05b88951332) (w 0xbc085801e805f 0xc10780290182 0x225200fc03d017a 0x17e08480318912)) (q (w 0x19638e808d0e21 0x304017801f00bd 0x2f4001820f0052 0xa405e401f807a) (w 0xc01e820e80bf 0x1224055405f80be 0x17c018802680d3 0xc05e803d003e))) (q (q (w 0xc61078008803f 0x26a027c063009e 0x13c001405f8216 0x22a4015813c809f) (w 0x374106835d030a 0xc10780291512 0x9e400e80bd007a 0xa402f804f005e)) (q (w 0x7c05e820f0e36 0x522014c003007a 0xdd2015c4c701da 0x7428880c50d7e) (w 0x7613c82130e3a 0x1bc406286bf0fa1 0x1ac0ef820b0e26 0x169c3188449003a)))) (q (q (q (w 0x1c6c36e80b3001e 0x2400c80150292 0x234407f81c70056 0x10c020803f1516) (w 0x7c10680bd018e 0x3e0148003007a 0xa40078069004d 0xc4fb8003017a)) (q (w 0xc29980030a76 0xc03d8030801f 0x56007805b0096 0x66378826d0445) (w 0x11400a80ad0089 0xc4fb800f0006 0xc52784228007 0xdc08f400f82f2))) (q (q (w 0xbc4123401585d2 0x4e42ee81e10e26 0x1b2406d822302ca 0x17ac05386d50292) (w 0x293c38880f90d16 0x102c00a89e500b2 0xd242cc835f0a7e 0x53c36e82670baa)) (q (w 0x1a6400186f10e2a 0x1b7438a86f1008e 0x22200ec7170006 0x72c0a081e10936) (w 0xa143e182db039a 0x7e0a782670baa 0x7c0bc8a7500e9 0xb9c01d8a9b0b7e))))))) (q (q (q (q (q (q (w 0x5841ab87111186 0x5434c89e500a6 0x16642058715008e 0x1b74378801f8692) (w 0x76001801d0e2e 0x154424800f03e1 0x3e00e840b06be 0x561a485990029)) (q (w 0x1afc34c83c30559 0x293c05386d5048a 0x53c13385d513ca 0x1c6c0018015009a) (w 0x9e37886dd0e2a 0x17540a780a70445 0x1b52014c00304ce 0x53c23f82cb02d2))) (q (q (w 0x1a441b081748057 0xc52783350672 0x55c15989e5005f 0x2a6c325802b0a02) (w 0xd243d4853f09b2 0xa40f38015009a 0x17541428781014e 0x1a82018c00304ce)) (q (w 0x174026872303b2 0xc018814907fa 0x740138107001e 0x3e37886dd0816) (w 0x1c5401481df0171 0x7c38b401d801e 0x1bc436e8003003a 0x7e0a782da803b)))) (q (q (q (w 0x9e14287c30371 0x193401584e30e39 0x79c036859104f2 0x12dc25e802903be) (w 0x19dc205801f02f2 0x1754142878103ae 0x54029805904ce 0xba014c53f0006)) (q (w 0x279434c8a67129a 0xa40e4802b8006 0x1ea40a7801d09b2 0x13414287810692) (w 0xa60018715002a 0x65c006803b1529 0x144452783ef0e22 0x75c33b871b13ca))) (q (q (w 0x99c2ea82850f86 0x1c7400a805300b2 0x12f41738003003e 0x7c0bc84b70976) (w 0x53c015400d8006 0xa143c083490f52 0xa400681c9009a 0x102c00781fd003a)) (q (w 0x1b740018715002a 0x5e40e4801e801b 0x340198849011e 0x3c20580030e2a) (w 0x362006c6f1003a 0x31c207400f8212 0x3637886dd001a 0x1b7200ac05d0e1d))))) (q (q (q (q (w 0xc36e801507fa 0x1b2409c8712802b 0x1a64388800b0042 0xc1a48599009a) (w 0x31c08d8a4f063a 0x541fe8475081e 0x2e37886dd001a 0x14d4005400d8a76)) (q (w 0x20c04f8000802b 0x1c6c0d1811702fe 0x182c38a870f13ca 0x3400180150692) (w 0xbec06a40018dba 0xe44026822e803b 0x3ac35981370d92 0x1c6c388871306fa))) (q (q (w 0x861a4861d0006 0xa600d82f70b11 0xa400d80810041 0x2c0008015001a) (w 0x77c03840018dba 0x2ac4013400b82f2 0x407a8008801b 0xf1419e8050802b)) (q (w 0xd2430e826d0d66 0x294010c6f10e26 0x82013c001002a 0x40138127015e) (w 0x1c440fb80608043 0x31c02480570e26 0xa614f8714804f 0x51a015c85903e1)))) (q (q (q (w 0x841d480210a76 0x8600080270002 0x32013c0010266 0x11940bc84b101a6) (w 0x394013852b00e2 0xc00a89c901ee 0xb400080070042 0x42003c001000e)) (q (w 0x361a4861d0126 0x102c0be81f10361 0xb4299800c805b 0xabc510400d8006) (w 0x62447e83dc805b 0xee40d8802d080e 0x14cc205801302fa 0x840eb80670cee))) (q (q (w 0x1c7403b807f0126 0x5e400680cf0006 0x49c081807104f2 0x5407a80270a56) (w 0x49a003c0070002 0x4004803501ce 0x1e0008007148e 0x1a004c0730e35)) (q (w 0x1e0108001025a 0x12dc00784cb1365 0x36087807101b2 0x1b9c007c26d0021) (w 0x2c00c40118042 0x1bc438a814f003e 0x4429980170362 0xd2418f861d0bb6)))))) (q (q (q (q (q (w 0x401081330006 0x22c1a882148017 0x1ef4067835f0746 0x29fc04281110562) (w 0x84000887f05ee 0x14cc0074011802a 0x1c52007c3490c3a 0x34a009c6f1003e)) (q (w 0x5e00183b111e2 0x102c00681790026 0xc0058011001e 0x5400080210266) (w 0x4010812d000e 0x57c0e0801c8017 0x1e00080070016 0x2637880090d65))) (q (q (w 0x2e3788ab10051 0x8429981330006 0x1c002810502f2 0x11ec38a400d8002) (w 0x1a04204837d076e 0xb6c30e86530df2 0xce41ae834903ae 0xe400b8093105e)) (q (w 0x4140bc800d024e 0x4cc00280030a66 0x240108001000e 0x4c400080070752) (w 0x2a002c0210002 0x14cc205899f02f2 0x12402580030a6a 0x1e0138001000a)))) (q (q (q (w 0x194c101400b8012 0x14ec01581b103ae 0x1402480030016 0x1e00380270002) (w 0xd2431480650d91 0x15c06380070017 0x4c400080050092 0x56a003c0010042)) (q (w 0xc2c21885230132 0x15c184838d00fa 0x84002804900b6 0x22006c001000e) (w 0x14006807d0036 0x2a003c001000e 0x140248057018e 0x8409880070002))) (q (q (w 0x163ee80018002 0x27da003c00114b5 0x9418f40098002 0x27dc01180028017) (w 0x124527400d8002 0x1bc400686b2801f 0x1438d800114b6 0x40058002801b)) (q (w 0x243788715014e 0x32003c0070dba 0x32005c007025e 0xd3c1b440118252) (w 0x1c5438d87170d32 0x1400581b10e26 0x17ca009c0090006 0x1c6c1a189790ff2))))) (q (q (w 0x1c4c38a86990e1e 0x2400280030016 0x214c13081b2800b 0x12b200ac0010006) (w 0x131c00a873702c6 0x1f74008800b012a 0x4c00280010012 0x191404e4011800e)) (q (w 0x95c1f485410726 0x1c440a7820104ce 0x1a64007871b0e3a 0xc37887130e2a) (w 0x44002800b09b2 0x4c00380010fba 0x1c00681310012 0x114b6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h80 h95 h96 h107 h117 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1299 18),(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨(R u65 Z449 65),Z1519,(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z666,(R u34 Z1906 34),Z2932,Z4055⟩,⟨(R (R Z1048 u17 17) u53 53),(R u43 Z2080 43),(R u63 Z3269 63),(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨Z146,(R Z1366 u59 59),Z2349,Z3733⟩,⟨(R u43 Z528 43),(R u63 Z1572 63),Z2680,Z3912⟩,⟨(R Z749 u16 16),Z1962,Z2998,Z4105⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),Z3439,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2378,Z3774⟩,⟨(R Z588 u16 16),Z1791,Z2768,Z3938⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2019,Z3085,Z4155⟩,⟨(R (R Z1177 u95 95) u119 119),(R u43 Z2228 43),Z3525,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z357,(R Z1470 u61 61),(R Z2460 u16 16),Z3837⟩,⟨Z645,(R u98 Z1840 98),(R Z2881 u55 55),Z3971⟩,⟨(R Z966 u81 81),Z2047,(R Z3201 u61 61),(R Z966 u81 81)⟩,⟨Z1239,Z2268,Z3591,Z1239⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1319 82),Z2330,Z3684⟩,⟨Z460,Z1533,(R u123 Z2635 123),Z3885⟩,⟨(R Z693 u16 16),(R u34 Z1917 34),Z2947,Z4062⟩,⟨Z1063,(R (R Z2114 u97 97) u107 107),Z3318,Z1063⟩⟩,⟨⟨Z184,(R u123 Z1376 123),Z2358,Z3739⟩,⟨(R u43 Z532 43),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2693,Z3917⟩,⟨(R u80 Z804 80),(R Z1982 u55 55),Z3010,Z4113⟩,⟨(R u82 Z1113 82),(R u98 Z2163 98),Z3462,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1423,(R u63 (R u43 Z2388 43) 63),Z3791⟩,⟨Z621,(R u34 Z1800 34),(R u117 Z2782 117),(R (R Z3946 u32 32) u96 96)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2026,(R Z3096 u59 59),Z4163⟩,⟨Z1182,(R u43 Z2232 43),Z3540,Z1182⟩⟩,⟨⟨(R u80 Z399 80),Z1479,(R (R Z2482 u111 111) u128 128),Z3854⟩,⟨Z650,Z1854,Z2897,(R (R Z4019 u32 32) u96 96)⟩,⟨(R u18 Z985 18),Z2056,Z3223,(R u18 Z985 18)⟩,⟨Z1254,Z2283,Z3601,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1329 82),Z2335,Z3697⟩,⟨(R Z510 u66 66),Z1545,Z2652,Z3897⟩,⟨(R u80 Z701 80),(R u98 Z1937 98),Z2966,(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z1070 u81 81),(R u34 Z2122 34),Z3327,(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z205 1),(R u123 Z1383 123),Z2367,Z3758⟩,⟨Z544,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u117 Z2736 117),Z3924⟩,⟨(R u80 Z810 80),(R (R Z2005 u111 111) u119 119),(R u127 (R u123 Z3045 123) 127),Z4131⟩,⟨(R u82 Z1121 82),(R (R u43 Z2191 43) u59 59),Z3467,(R u82 Z1121 82)⟩⟩,⟨⟨Z310,Z1430,(R u63 Z2398 63),Z3816⟩,⟨Z627,(R u34 Z1811 34),Z2793,Z3955⟩,⟨(R Z940 u17 17),Z2032,(R u123 Z3106 123),(R Z940 u17 17)⟩,⟨Z1212,Z2240,Z3560,Z1212⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u117 Z2525 117),Z3864⟩,⟨Z656,Z1880,(R (R Z2906 u119 119) u128 128),(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z1007 82),Z2063,(R (R Z3227 u125 125) u128 128),(R u82 Z1007 82)⟩,⟨Z1264,(R Z2300 u61 61),Z3633,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1342,Z2339,Z3719⟩,⟨(R u43 Z521 43),(R u63 Z1566 63),Z2665,(R (R Z3903 u32 32) u96 96)⟩,⟨Z724,(R u98 Z1950 98),(R Z2990 u50 50),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u18 Z1082 18),(R u98 Z2145 98),Z3337,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1397,Z2371,Z3762⟩,⟨(R Z560 u107 107),(R u43 Z1764 43),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3931⟩,⟨(R u80 Z818 80),Z2011,(R u127 (R u123 Z3057 123) 127),Z4138⟩,⟨(R Z1153 u55 55),Z2223,Z3496,(R Z1153 u55 55)⟩⟩,⟨⟨Z317,(R Z1442 u96 96),Z2435,Z3830⟩,⟨Z632,(R u98 Z1836 98),Z2859,Z3964⟩,⟨Z960,Z2042,Z3196,Z960⟩,⟨Z1227,Z2262,Z3578,Z1227⟩⟩,⟨⟨(R u65 Z437 65),Z1500,Z2598,Z3874⟩,⟨Z660,Z1893,Z2912,Z4046⟩,⟨Z1023,Z2070,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1023⟩,⟨(R Z1285 u81 81),Z2320,Z3642,(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1302 18),(R Z2327 u125 125),Z3680⟩,⟨(R u65 Z450 65),Z1520,(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨Z669,(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z4056⟩,⟨Z1051,Z2083,(R u63 Z3270 63),Z1051⟩⟩,⟨⟨Z159,(R Z1367 u59 59),Z2355,Z3735⟩,⟨Z529,(R u63 Z1573 63),Z2690,Z3914⟩,⟨Z750,Z1965,Z3003,Z4108⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),Z3452,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1410,Z2379,Z3784⟩,⟨(R Z590 u16 16),(R (R Z1793 u97 97) u107 107),(R (R Z2776 u50 50) u53 53),Z3939⟩,⟨(R u82 Z906 82),Z2020,(R Z3092 u59 59),Z4156⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u43 Z2229 43),Z3536,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z375 u16 16),(R Z1471 u61 61),(R u80 Z2474 80),Z3841⟩,⟨Z646,(R u98 Z1841 98),(R Z2882 u55 55),Z3975⟩,⟨(R Z967 u81 81),Z2051,(R Z3202 u61 61),(R Z967 u81 81)⟩,⟨Z1247,Z2269,Z3593,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1322 82),Z2331,Z3686⟩,⟨Z472,Z1534,Z2636,Z3886⟩,⟨(R Z695 u16 16),(R u34 Z1922 34),(R u123 Z2953 123),Z4063⟩,⟨(R u117 Z1064 117),(R Z2115 u97 97),Z3319,(R u117 Z1064 117)⟩⟩,⟨⟨(R Z190 u66 66),(R u123 Z1377 123),Z2359,Z3741⟩,⟨Z539,(R u98 Z1735 98),(R Z2696 u114 114),Z3918⟩,⟨(R u80 Z805 80),(R Z1983 u55 55),(R Z3013 u114 114),Z4124⟩,⟨(R u82 Z1114 82),Z2166,Z3463,(R u82 Z1114 82)⟩⟩,⟨⟨Z306,Z1424,(R u63 Z2390 63),Z3799⟩,⟨Z622,(R u34 Z1802 34),(R u117 Z2783 117),Z3949⟩,⟨Z917,Z2028,(R u123 Z3099 123),Z4164⟩,⟨Z1186,(R u43 Z2233 43),Z3542,Z1186⟩⟩,⟨⟨(R Z402 u71 71),Z1481,Z2488,Z3858⟩,⟨Z651,Z1867,Z2898,Z4030⟩,⟨(R u82 Z997 82),Z2057,(R (R Z3224 u125 125) u128 128),(R u82 Z997 82)⟩,⟨(R Z1256 u17 17),Z2285,Z3613,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1331 82),Z2336,Z3707⟩,⟨Z512,Z1546,Z2655,Z3900⟩,⟨(R u80 Z711 80),(R u98 Z1942 98),Z2968,(R (R Z4070 u32 32) u96 96)⟩,⟨Z1076,(R u34 Z2131 34),Z3328,Z1076⟩⟩,⟨⟨(R u1 Z206 1),(R u123 Z1387 123),Z2368,Z3759⟩,⟨Z546,Z1746,(R u117 Z2745 117),(R (R Z3925 u32 32) u96 96)⟩,⟨(R u80 Z812 80),(R (R (R Z2008 u71 71) u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z4132⟩,⟨Z1129,(R (R u43 Z2193 43) u59 59),Z3488,Z1129⟩⟩,⟨⟨Z314,Z1436,(R u63 (R u43 Z2399 43) 63),Z3826⟩,⟨Z628,(R u98 Z1826 98),Z2794,Z3957⟩,⟨Z948,Z2039,Z3111,Z948⟩,⟨Z1215,Z2242,Z3572,Z1215⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3866⟩,⟨Z657,(R u117 Z1881 117),(R (R Z2907 u119 119) u128 128),Z4038⟩,⟨(R u82 Z1009 82),Z2064,(R Z3228 u125 125),(R u82 Z1009 82)⟩,⟨Z1268,(R Z2302 u61 61),Z3635,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1344,Z2341,Z3721⟩,⟨(R u43 Z522 43),(R u63 Z1568 63),(R Z2673 u50 50),Z3906⟩,⟨Z735,Z1955,(R Z2991 u50 50),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u18 Z1083 18),(R u98 Z2148 98),Z3339,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1398,Z2374,Z3763⟩,⟨(R Z562 u107 107),(R Z1769 u33 33),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3934⟩,⟨(R u80 Z821 80),Z2013,(R u127 (R u123 Z3062 123) 127),Z4139⟩,⟨(R Z1154 u55 55),(R u43 Z2224 43),Z3500,(R Z1154 u55 55)⟩⟩,⟨⟨Z318,Z1447,Z2456,Z3831⟩,⟨Z633,(R u98 Z1837 98),Z2871,Z3965⟩,⟨Z961,Z2043,(R Z3198 u61 61),Z961⟩,⟨(R Z1229 u96 96),Z2265,Z3579,(R Z1229 u96 96)⟩⟩,⟨⟨(R u65 Z443 65),Z1507,Z2604,Z3875⟩,⟨Z663,(R u117 Z1894 117),Z2920,Z4048⟩,⟨Z1025,Z2074,(R u63 Z3265 63),Z1025⟩,⟨(R Z1286 u81 81),(R (R Z2323 u111 111) u125 125),Z3651,(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3682⟩,⟨(R u65 Z452 65),(R Z1522 u32 32),(R u123 Z2622 123),Z3883⟩,⟨Z671,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z4059⟩,⟨(R u117 Z1053 117),(R Z2089 u33 33),(R u63 Z3272 63),(R u117 Z1053 117)⟩⟩,⟨⟨Z174,Z1369,Z2356,Z3737⟩,⟨(R u43 Z530 43),(R u34 Z1719 34),Z2691,Z3915⟩,⟨(R u80 Z751 80),Z1971,Z3004,Z4110⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3458,(R u82 Z1107 82)⟩⟩,⟨⟨Z262,Z1414,Z2380,Z3787⟩,⟨Z615,(R (R Z1796 u97 97) u107 107),(R (R Z2778 u50 50) u53 53),Z3943⟩,⟨(R u82 Z907 82),Z2021,(R Z3093 u59 59),Z4157⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u43 Z2230 43),Z3538,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z393 80),(R Z1472 u61 61),(R u80 Z2476 80),Z3842⟩,⟨Z647,Z1850,(R Z2883 u55 55),Z3979⟩,⟨Z970,Z2053,Z3220,Z970⟩,⟨Z1248,(R Z2273 u107 107),Z3595,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1323 82),Z2332,Z3688⟩,⟨Z491,Z1535,(R u123 Z2640 123),Z3895⟩,⟨(R u80 Z699 80),(R u98 Z1932 98),(R Z2963 u125 125),Z4064⟩,⟨(R u117 Z1065 117),(R (R Z2116 u97 97) u107 107),Z3321,(R u117 Z1065 117)⟩⟩,⟨⟨(R Z193 u66 66),Z1381,Z2361,Z3745⟩,⟨Z541,(R u98 Z1736 98),(R Z2697 u114 114),Z3919⟩,⟨(R u80 Z807 80),(R Z1984 u55 55),(R Z3015 u114 114),Z4127⟩,⟨(R u82 Z1115 82),(R u43 Z2172 43),Z3464,(R u82 Z1115 82)⟩⟩,⟨⟨Z308,Z1428,(R u63 (R u43 Z2394 43) 63),Z3800⟩,⟨Z625,(R u34 Z1803 34),(R u117 Z2787 117),Z3951⟩,⟨Z922,Z2029,(R u123 Z3100 123),Z4165⟩,⟨Z1189,Z2235,Z3543,Z1189⟩⟩,⟨⟨(R u1 Z417 1),(R Z1494 u95 95),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3860⟩,⟨Z652,(R (R Z1875 u33 33) u53 53),Z2901,Z4031⟩,⟨(R u82 Z998 82),Z2059,(R (R Z3225 u125 125) u128 128),(R u82 Z998 82)⟩,⟨(R Z1260 u17 17),(R Z2297 u61 61),Z3620,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1332 82),Z2337,Z3716⟩,⟨(R u43 Z516 43),(R Z1547 u96 96),Z2656,Z3901⟩,⟨(R u80 Z713 80),(R u98 Z1943 98),Z2971,(R (R Z4073 u32 32) u96 96)⟩,⟨(R u18 Z1077 18),(R u34 Z2134 34),Z3333,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1388 u95 95),Z2369,Z3760⟩,⟨Z550,(R u43 Z1751 43),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3928⟩,⟨(R u80 Z814 80),(R (R (R Z2009 u71 71) u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z4135⟩,⟨Z1135,(R (R u43 Z2195 43) u59 59),Z3491,Z1135⟩⟩,⟨⟨Z315,Z1440,(R u63 (R u43 Z2401 43) 63),Z3828⟩,⟨Z630,(R u98 Z1827 98),Z2795,Z3959⟩,⟨Z950,Z2040,(R Z3123 u128 128),Z950⟩,⟨Z1218,Z2243,Z3575,Z1218⟩⟩,⟨⟨(R u1 Z424 1),(R Z1498 u125 125),Z2594,Z3868⟩,⟨Z658,(R u117 Z1886 117),(R (R Z2909 u119 119) u128 128),Z4040⟩,⟨(R u82 Z1010 82),(R u43 Z2065 43),(R u63 Z3236 63),(R u82 Z1010 82)⟩,⟨Z1273,Z2309,Z3639,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z1363 u59 59),Z2343,Z3722⟩,⟨Z524,(R u63 Z1569 63),Z2678,Z3908⟩,⟨(R Z747 u16 16),Z1958,Z2992,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u18 Z1087 18),(R u98 Z2151 98),Z3341,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1402,Z2375,Z3765⟩,⟨Z569,Z1778,Z2753,Z3936⟩,⟨(R (R u80 Z824 80) u96 96),Z2015,(R u123 (R Z3068 u107 107) 123),Z4140⟩,⟨(R Z1155 u55 55),(R u43 Z2226 43),Z3521,(R Z1155 u55 55)⟩⟩,⟨⟨Z320,Z1453,(R Z2458 u16 16),Z3833⟩,⟨Z634,(R u98 Z1838 98),Z2877,(R (R Z3966 u32 32) u96 96)⟩,⟨Z962,Z2045,(R Z3199 u61 61),Z962⟩,⟨(R Z1234 u96 96),Z2266,Z3586,(R Z1234 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1509,(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨Z664,(R u117 Z1898 117),Z2921,(R (R Z4050 u32 32) u96 96)⟩,⟨Z1037,(R u43 Z2076 43),(R u63 Z3266 63),Z1037⟩,⟨Z1288,(R Z2324 u111 111),Z3661,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1316 82),Z2329,Z3683⟩,⟨Z455,Z1532,(R u123 Z2634 123),Z3884⟩,⟨Z680,(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),Z4061⟩,⟨(R u117 Z1058 117),Z2096,Z3317,(R u117 Z1058 117)⟩⟩,⟨⟨Z176,(R u123 Z1371 123),Z2357,Z3738⟩,⟨(R u43 Z531 43),(R u34 Z1723 34),Z2692,Z3916⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R Z1979 u55 55),Z3007,Z4112⟩,⟨(R u82 Z1109 82),(R u98 Z2161 98),Z3460,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z294 u66 66),(R Z1420 u32 32),(R u63 Z2385 63),Z3789⟩,⟨Z618,Z1799,(R u117 Z2781 117),Z3945⟩,⟨(R u82 Z910 82),Z2025,(R Z3094 u59 59),Z4162⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2231 43),Z3539,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u80 Z396 80),(R Z1473 u61 61),(R u80 Z2479 80),Z3848⟩,⟨Z648,Z1852,(R Z2884 u55 55),Z3980⟩,⟨(R u18 Z981 18),Z2054,Z3222,(R u18 Z981 18)⟩,⟨Z1251,Z2276,Z3596,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1325 82),Z2333,Z3690⟩,⟨(R Z506 u66 66),Z1536,Z2647,Z3896⟩,⟨(R u80 Z700 80),(R u98 Z1936 98),Z2965,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u117 Z1069 117),Z2117,Z3325,(R u117 Z1069 117)⟩⟩,⟨⟨(R u1 Z200 1),(R u123 Z1382 123),Z2363,Z3756⟩,⟨Z543,(R u98 Z1739 98),(R u117 Z2732 117),Z3923⟩,⟨(R u80 Z808 80),Z1985,(R Z3016 u114 114),Z4129⟩,⟨(R u82 Z1120 82),(R u43 Z2179 43),Z3465,(R u82 Z1120 82)⟩⟩,⟨⟨Z309,Z1429,(R u63 Z2396 63),Z3813⟩,⟨Z626,(R u34 Z1810 34),(R u117 Z2788 117),Z3952⟩,⟨Z935,Z2031,(R u123 Z3105 123),Z4167⟩,⟨Z1192,Z2239,Z3553,Z1192⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3861⟩,⟨Z654,(R (R Z1877 u33 33) u53 53),Z2904,Z4033⟩,⟨(R u82 Z999 82),Z2060,(R (R Z3226 u125 125) u128 128),(R u82 Z999 82)⟩,⟨Z1262,(R Z2299 u61 61),Z3632,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1341,Z2338,Z3718⟩,⟨(R u43 Z519 43),(R Z1552 u96 96),Z2664,Z3902⟩,⟨Z722,(R u98 Z1948 98),Z2978,(R (R Z4075 u32 32) u96 96)⟩,⟨(R u18 Z1081 18),Z2140,Z3335,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1394,Z2370,Z3761⟩,⟨Z555,(R u43 Z1763 43),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3930⟩,⟨(R u80 Z816 80),(R (R (R Z2010 u71 71) u111 111) u119 119),(R u127 (R u123 Z3055 123) 127),Z4137⟩,⟨(R Z1151 u55 55),(R (R u43 Z2196 43) u59 59),Z3495,(R Z1151 u55 55)⟩⟩,⟨⟨Z316,(R Z1441 u96 96),(R u63 Z2402 63),Z3829⟩,⟨Z631,(R u98 Z1828 98),(R Z2805 u114 114),Z3960⟩,⟨Z951,Z2041,Z3177,Z951⟩,⟨Z1224,Z2261,Z3577,Z1224⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),Z2597,Z3873⟩,⟨Z659,(R u117 Z1892 117),(R (R Z2910 u119 119) u128 128),Z4041⟩,⟨(R u82 Z1011 82),(R u43 Z2067 43),(R u63 Z3246 63),(R u82 Z1011 82)⟩,⟨Z1274,Z2311,Z3641,Z1274⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z1364 u59 59),Z2345,Z3724⟩,⟨(R u43 Z525 43),(R u63 Z1571 63),Z2679,Z3909⟩,⟨(R Z748 u16 16),Z1959,Z2997,Z4104⟩,⟨(R u18 Z1089 18),(R u98 Z2152 98),Z3399,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1403,Z2377,Z3773⟩,⟨Z575,Z1779,Z2767,Z3937⟩,⟨(R (R u80 Z829 80) u96 96),Z2016,Z3071,Z4154⟩,⟨Z1156,(R u43 Z2227 43),Z3524,Z1156⟩⟩,⟨⟨Z353,(R Z1469 u61 61),(R Z2459 u16 16),Z3835⟩,⟨Z638,(R u98 Z1839 98),(R Z2880 u55 55),Z3969⟩,⟨Z963,Z2046,(R Z3200 u61 61),Z963⟩,⟨Z1235,Z2267,Z3589,Z1235⟩⟩,⟨⟨(R u65 Z447 65),Z1510,(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z665,(R Z1900 u97 97),Z2922,Z4053⟩,⟨(R (R Z1046 u17 17) u53 53),(R u43 Z2077 43),(R u63 Z3267 63),(R (R Z1046 u17 17) u53 53)⟩,⟨(R u18 Z1290 18),(R (R Z2325 u111 111) u125 125),Z3665,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
