import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15369355310) (lf 155655) (lf 155655)) (lf 1876149) (lf 15906611405) (lf 942167)) (node (node (lf 43432789794827) (lf 131956025983066) (lf 43432789794827) (lf 43432789794827)) (lf 1360113478899417126) (lf 14832804051) (lf 3162411)) (node (lf 118208171532435) (lf 11946737814) (lf 139103053717661) (lf 3309929)) (node (lf 1288047087694594070) (lf 811075) (lf 62129722712141) (lf 16912449560))) (node (node (node (lf 9597689991) (lf 131953878499386) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 53331750412361) (lf 139104060407996)) (node (node (lf 113810124955783) (lf 16241279077) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688721) (lf 15101255881) (lf 3522875)) (node (lf 32437539397651) (lf 103366643826842) (lf 15101304993) (lf 3309941)) (node (lf 53328528793629) (lf 56630151012359) (lf 9298240007368016167084) (lf 10603487262))) (node (node (node (lf 5033287691) (lf 14362001475) (lf 5033287691) (lf 5033287691)) (lf 90068884532266470469812234) (lf 123709085556881) (lf 3178761)) (node (lf 7674638256168252833928) (lf 132504104607913) (lf 120960977617050) (lf 3375433)) (node (lf 120407060603027) (lf 106115557187757) (lf 2007269) (lf 86871082516496)) (node (lf 53330676293649) (lf 14027399305) (lf 16175177961) (lf 138549069316126))) (node (node (node (lf 24740957921293) (lf 133054732320846) (lf 24740957921293) (lf 24740957921293)) (lf 7315234859) (lf 120410953392339) (lf 3359007)) (node (lf 14161240211) (lf 3825639475) (lf 68725718556701) (lf 3473755)) (node (lf 1286173) (lf 9298023808194401697964) (lf 1925227) (lf 10469212184)) (node (lf 417827) (lf 120410416439435) (lf 134156727763122) (lf 1335398)))) (node (node (node (node (lf 1138823) (lf 133052584837166) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 1695823) (lf 1999080)) (node (node (lf 87420906365067) (lf 15369764960) (lf 87420906365067) (lf 87420906365067)) (lf 97318524510375) (lf 16443482325) (lf 3440943)) (node (lf 14429708439) (lf 1531963) (lf 9298167940976811344028) (lf 3506539)) (node (lf 88521357615255) (lf 11953940565911115726914) (lf 68727060930605) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 113262583201856) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 62127843434513) (lf 3187075)) (node (node (lf 7600842263877932630150) (lf 15704342630) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 106114751783085) (lf 1843401) (lf 3408193)) (node (lf 32437673615379) (lf 35738222026805) (lf 1859683) (lf 3449251)) (node (lf 35736342749201) (lf 118211393151111) (lf 1974507) (lf 105563719991326))) (node (node (node (lf 10403029131) (lf 15704342595) (lf 10403029131) (lf 10403029131)) (lf 129205167038635) (lf 132505178546321) (lf 3375377)) (node (lf 3422740499) (lf 1466419) (lf 53332555817045) (lf 3359055)) (node (lf 102815008776339) (lf 139100906021045) (lf 6913024071) (lf 105562780467216)) (node (lf 106113677910161) (lf 1663051) (lf 132507057856721) (lf 12885426211))) (node (node (node (lf 112709673787531) (lf 14362124374) (lf 112709673787531) (lf 112709673787531)) (lf 11879686315) (lf 120410953375891) (lf 3490079)) (node (lf 29139004497941) (lf 4094107701) (lf 139103322218715) (lf 3318163)) (node (lf 103914654638235) (lf 35738221944865) (lf 1630362445917470794) (lf 12482723864)) (node (lf 1466531) (lf 1053962173263995018) (lf 68727329415221) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 113262180548666) (lf 1335435) (lf 1335435)) (lf 11342766215) (lf 1504246261309030414) (lf 1711436585663037500)) (node (node (lf 96216999387271) (lf 133055940280416) (lf 96216999387271) (lf 96216999387271)) (lf 11745419407) (lf 1540278906820018198) (lf 3162419)) (node (lf 10330320810210796666888) (lf 1414163272303001626) (lf 1843297) (lf 3342701)) (node (lf 87971601793174) (lf 1876173) (lf 139104396091627) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 12885729344) (lf 13356032135) (lf 13356032135)) (lf 1400875) (lf 123709085573325) (lf 3293443)) (node (node (lf 1187857) (lf 131957099724906) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 1558296054712647754) (lf 3522881)) (node (lf 50031738740763) (lf 68723570860085) (lf 133056209641634) (lf 3391869)) (node (lf 35736342732825) (lf 7047028807) (lf 1925295) (lf 119857371365406))) (node (node (node (lf 11476787339) (lf 117661569302606) (lf 11476787339) (lf 11476787339)) (lf 129205167022219) (lf 8855378520966094717072) (lf 3375385)) (node (lf 5570453523) (lf 12148170899) (lf 68725718605909) (lf 3539279)) (node (lf 120409073901723) (lf 106115557138589) (lf 1908841) (lf 119856431841296)) (node (lf 123705863938193) (lf 99740291179273090748661770) (lf 64329148424243) (lf 14362001443))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 12685025453) (lf 1089988771796639890) (lf 3227941)) (node (lf 1237015) (lf 16443154611) (lf 139103053766861) (lf 3490145)) (node (lf 121508719763613) (lf 106115557105825) (lf 15906726115) (lf 14362001432)) (node (lf 1384611) (lf 6241787981) (lf 16443662517) (lf 16912769148)))) (node (node (node (node (lf 2617368583) (lf 12483076154) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 936862535504150670) (lf 139104664395965)) (node (node (lf 96217938911371) (lf 15704342629) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622121) (lf 118211661586583) (lf 3359035)) (node (lf 17044376608787) (lf 103916399648923) (lf 1585320401323032608) (lf 3457393)) (node (lf 1318945) (lf 47834058006599) (lf 139104396091597) (lf 128653330300956))) (node (node (node (lf 109962438189190) (lf 131954281152576) (lf 109962438189190) (lf 109962438189190)) (lf 32438747488267) (lf 132505178595529) (lf 3482023)) (node (node (lf 7674566190327676371080) (lf 138554572243056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766673) (lf 121510733439131) (lf 3227973)) (node (lf 87421711769739) (lf 68723839311917) (lf 958565) (lf 3539325)) (node (lf 53330676293661) (lf 1646791) (lf 1657386792527921232) (lf 10604036126))) (node (node (node (lf 13624500363) (lf 15369617486) (lf 13624500363) (lf 13624500363)) (lf 8633913991695749628042) (lf 50033618231379) (lf 3277083)) (node (lf 10403111059) (lf 16308986035) (lf 53332555767837) (lf 3424599)) (node (lf 8043492070650799079562) (lf 139101174472861) (lf 16175145161) (lf 128652524994576)) (node (lf 1008911880453079196) (lf 129207314784459) (lf 134706483585203) (lf 15033172003))) (node (node (node (lf 25840603766799) (lf 14630559834) (lf 25840603766799) (lf 25840603766799)) (lf 15906218125) (lf 7852499029) (lf 3162407)) (node (lf 47830836371475) (lf 1458342) (lf 123709890928797) (lf 3342691)) (node (lf 8117414157133615890572) (lf 12953452704) (lf 15772442795) (lf 835608)) (node (lf 1482921) (lf 15906480331) (lf 16980549813) (lf 113261375242286))))) (node (node (node (node (node (lf 548871) (lf 11677777966) (lf 548871) (lf 548871)) (lf 1026919682631073954) (lf 14832738445) (lf 843863)) (node (node (lf 25840603750407) (lf 133055537627226) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 16443416787) (lf 3244331)) (node (lf 14429642899) (lf 35737953542169) (lf 139103053652125) (lf 3359083)) (node (lf 1288047087694594062) (lf 598083) (lf 62129722712109) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 133053390143546) (lf 11208302727) (lf 11208302727)) (lf 11879653543) (lf 62127843434569) (lf 1139544861982818492)) (node (node (lf 113811198828687) (lf 16242221170) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446957) (lf 1843415) (lf 3277117)) (node (lf 50029725442067) (lf 103366643761306) (lf 123709890896033) (lf 3342709)) (node (lf 18144022437905) (lf 98530627489893313900199942) (lf 8855504637150434525356) (lf 10940039198))) (node (node (node (lf 2885902347) (lf 14630469699) (lf 2885902347) (lf 2885902347)) (lf 102816082665643) (lf 132505178579089) (lf 3211529)) (node (lf 1812111379) (lf 132503030800529) (lf 120960977551514) (lf 3162443)) (node (lf 102814874558603) (lf 106115557187741) (lf 7047274595) (lf 10939924496)) (node (lf 88521357631633) (lf 1908937) (lf 16175177905) (lf 11678277678))) (node (node (node (lf 9887797121271134789642) (lf 138552290541646) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094042157) (lf 133605092925651) (lf 3408159)) (node (lf 14161436819) (lf 4094074931) (lf 105180088500219139439820828) (lf 3490139)) (node (lf 51131384569883) (lf 9298010295745849426076) (lf 59930565173291) (lf 10603446296)) (node (lf 811043) (lf 129207314768011) (lf 1099011914909499570) (lf 15704342563)))) (node (node (node (node (lf 1204359) (lf 138550143057966) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 44535523139599) (lf 2072701)) (node (node (lf 96216999387275) (lf 15033221216) (lf 96216999387275) (lf 96216999387275)) (lf 11879702695) (lf 1761367) (lf 3457327)) (node (lf 14429642887) (lf 33539064422427) (lf 9298167940976811278492) (lf 3539307)) (node (lf 88521357615247) (lf 1679561) (lf 110016382146554406048989228) (lf 105563585773596))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 62128917192781) (lf 3195139)) (node (node (lf 7600842271574581174410) (lf 16107044966) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 97318524526737) (lf 123159665344712) (lf 3440961)) (node (lf 50029859659795) (lf 35738222026797) (lf 63229100089443) (lf 3187075)) (node (lf 53328528793617) (lf 113263121064070) (lf 1974479) (lf 10603749406))) (node (node (node (lf 11476770955) (lf 16107044931) (lf 11476770955) (lf 11476770955)) (lf 129204227498123) (lf 132506252353681) (lf 3457297)) (node (lf 5570224147) (lf 63225878437907) (lf 53332555817037) (lf 3408207)) (node (lf 120407194820755) (lf 103916399599773) (lf 6913024039) (lf 9664225296)) (node (lf 123705863954577) (lf 50033081294923) (lf 1085497268139327664) (lf 12886237248))) (node (node (node (lf 112710479093899) (lf 15369683030) (lf 112710479093899) (lf 112710479093899)) (lf 12684992683) (lf 133605092909203) (lf 3522847)) (node (lf 46731190542357) (lf 7852204085) (lf 123709890977949) (lf 3375457)) (node (lf 121506840682651) (lf 1441187618913452064) (lf 1630362445917470762) (lf 12885426200)) (node (lf 1859747) (lf 1053962173398212746) (lf 13724904574675183108148) (lf 16241279011)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 11745419399) (lf 1504245711217672206) (lf 1711436585662906428)) (node (node (lf 113809185431687) (lf 138553498501216) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 14430134471) (lf 3195187)) (node (lf 10330428900450345598996) (lf 1414163272302936090) (lf 193520556802128) (lf 3285391)) (node (lf 87971601793166) (lf 1876181) (lf 139104127639757) (lf 119857237147676))) (node (node (node (lf 13745036271623) (lf 15369502784) (lf 13745036271623) (lf 13745036271623)) (lf 32438747504683) (lf 132505178595533) (lf 3326211)) (node (node (lf 82209907429036952849072140) (lf 133056611369066) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783057) (lf 1558296054712647706) (lf 3547567)) (node (lf 85231410240267290920763402) (lf 68723570860077) (lf 827491) (lf 3416479)) (node (lf 53328528777241) (lf 4899528713) (lf 1695919) (lf 123155906297886))) (node (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (lf 8633913991695816810658) (lf 8855446076609906966672) (lf 3424537)) (node (lf 10134659219) (lf 16308936883) (lf 68725718605901) (lf 3277139)) (node (lf 120409073868947) (lf 139101174472885) (lf 62129454243913) (lf 123154966773776)) (node (lf 123708011454621) (lf 99740291233316286277107722) (lf 7718330451) (lf 14362632278))) (node (node (node (lf 112711552966797) (lf 133055269191766) (lf 112711552966797) (lf 112711552966797)) (lf 15906250925) (lf 1089990970819895442) (lf 3260709)) (node (lf 17044108140563) (lf 12685058197) (lf 121510733389981) (lf 3514795)) (node (lf 8117288054694580748428) (lf 12953551024) (lf 15906726091) (lf 14630469656)) (node (lf 1417379) (lf 7315628109) (lf 139104664576213) (lf 102266258800686)))) (node (node (node (node (lf 2617434119) (lf 15369453626) (lf 2617434119) (lf 2617434119)) (lf 3825541159) (lf 1712209) (lf 139104597410012)) (node (node (lf 113810124955787) (lf 15705350250) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688745) (lf 118211594469526) (lf 3391803)) (node (lf 17044376608779) (lf 103916399583387) (lf 193520556703776) (lf 3482023)) (node (lf 18144022470681) (lf 56630151028807) (lf 139104396091565) (lf 131951865233436))) (node (node (node (lf 1138699) (lf 133053792796736) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 114912858284177) (lf 3514795)) (node (node (lf 7674638247921714299016) (lf 138554706460786) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607917) (lf 121510733373595) (lf 3293509)) (node (lf 102815008792731) (lf 68723839311901) (lf 1876195) (lf 3383707)) (node (lf 35736342700049) (lf 13490512009) (lf 1657386792527921200) (lf 128653464518686))) (node (node (node (lf 7453250302387237781643) (lf 13825261646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 50033483997203) (lf 3375389)) (node (lf 12013723795) (lf 16308920467) (lf 68725987057741) (lf 3539287)) (node (lf 8043618172539944263826) (lf 139100905971869) (lf 16175145129) (lf 131951059927056)) (node (lf 1008911880453062800) (lf 120410282221707) (lf 133605898215603) (lf 15033720928))) (node (node (node (lf 43432789811215) (lf 15369715802) (lf 43432789811215) (lf 43432789811215)) (lf 8707709976289488486540) (lf 6241820693) (lf 3211559)) (node (lf 47830836371463) (lf 1458326) (lf 139103322218701) (lf 3359079)) (node (lf 1302559) (lf 581699) (lf 1062978719843958954) (lf 15704342552)) (node (lf 1876137) (lf 14832771277) (lf 139104664330421) (lf 117659421818926))))) (node (node (node (node (node (lf 155659) (lf 128654538260526) (lf 155659) (lf 155659)) (lf 1368103) (lf 15906480269) (lf 205616325640278)) (node (node (lf 43432789794823) (lf 138553095848026) (lf 43432789794823) (lf 43432789794823)) (lf 1360113478899384334) (lf 1810645) (lf 3359023)) (node (lf 10671546503) (lf 35737953443865) (lf 9298167940976811344076) (lf 3391851)) (node (lf 1288047087694561294) (lf 630851) (lf 68726792478765) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 62128917192783) (lf 1139544861982818492)) (node (node (lf 6420178585566483398790) (lf 16912449637) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62126769446953) (lf 1761481) (lf 3350935)) (node (lf 32437539397643) (lf 102816283967642) (lf 15101206689) (lf 3252619)) (node (lf 35736342749209) (lf 98531217785703672605851654) (lf 9298226494919463764140) (lf 95668115193886))) (node (node (node (lf 5033385995) (lf 15033172035) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 132506252353737) (lf 3293449)) (node (lf 3422724115) (lf 132504104607889) (lf 120410617757850) (lf 3293515)) (node (lf 120407060603019) (lf 139101174472891) (lf 7047274567) (lf 95667175669776)) (node (lf 106113677910173) (lf 1646729) (lf 16175145169) (lf 12482723875))) (node (node (node (lf 86321394720907) (lf 119861129461846) (lf 86321394720907) (lf 86321394720907)) (lf 7315267629) (lf 133605361361107) (lf 3440927)) (node (lf 15944596496403) (lf 3557187605) (lf 123709890978005) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 9298023808193998979228) (lf 59930564976683) (lf 1335320)) (node (lf 1368227) (lf 981897982156300426) (lf 133605831098546) (lf 15704809578)))) (node (node (node (node (lf 1335431) (lf 105565599039546) (lf 1335431) (lf 1335431)) (lf 10847144904496058220550) (lf 1504246261309063238) (lf 68726792364093)) (node (node (lf 113809185431691) (lf 128657893703776) (lf 113809185431691) (lf 113809185431691)) (lf 96218744414351) (lf 5839151127) (lf 3506479)) (node (lf 963857191810515078) (lf 11584825526706189451290) (lf 9298154428528259072156) (lf 3178861)) (node (lf 88521357582479) (lf 1745097) (lf 110016824868412175078228012) (lf 10469531676))) (node (node (node (lf 11208417415) (lf 119859653066816) (lf 11208417415) (lf 11208417415)) (lf 15637749897) (lf 62128917192777) (lf 3227907)) (node (node (lf 7600842271574581174406) (lf 16241279078) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 106114751783081) (lf 1794139) (lf 3473729)) (node (lf 32437673615371) (lf 35738222026781) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 53330676293663) (lf 117661167575174) (lf 1974447) (lf 113260301500446))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 8855446076609906966728) (lf 3522833)) (node (lf 3422773267) (lf 11289920812058490978322) (lf 68725987057755) (lf 3457359)) (node (lf 102815008776331) (lf 139100906021037) (lf 6912794663) (lf 113259361976336)) (node (lf 123708011454623) (lf 58829979639883) (lf 1990771) (lf 1335363))) (node (node (node (lf 112711552835723) (lf 14362132566) (lf 112711552835723) (lf 112711552835723)) (lf 11611234445) (lf 133605361344659) (lf 3178789)) (node (lf 46732801155093) (lf 4094074901) (lf 139103053766869) (lf 3408225)) (node (lf 121508719730843) (lf 1441187618913386528) (lf 1630362445917274154) (lf 548888)) (node (lf 368681) (lf 1679437) (lf 16980549875) (lf 16241680498)))) (node (node (node (node (lf 89070240874630) (lf 119859250413626) (lf 89070240874630) (lf 89070240874630)) (lf 783718705347707014) (lf 14027448523) (lf 1711436585126035516)) (node (node (lf 96217938927759) (lf 835685) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 14430134423) (lf 3326259)) (node (lf 10330428900450345582600) (lf 1414162721943142426) (lf 1585320401323032608) (lf 3375473)) (node (lf 87971601760398) (lf 125358554317000) (lf 139104127639725) (lf 123155772080156))) (node (node (node (lf 9740205152083120300038) (lf 12885737536) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 58827026571307) (lf 114912858316945) (lf 3350935)) (node (node (lf 82209907429036952849072136) (lf 138554169589866) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607919) (lf 1558296054712582170) (lf 3178821)) (node (lf 85232590957988797898440714) (lf 68723570860061) (lf 860261) (lf 3473789)) (node (lf 35736342732817) (lf 7047094345) (lf 131957100495022) (lf 10604027934))) (node (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (lf 8633859947400709554314) (lf 8855446076609906933904) (lf 3522841)) (node (lf 10403094675) (lf 133603213615283) (lf 68725718605853) (lf 3342675)) (node (lf 120409073868939) (lf 106115557073053) (lf 62129454243881) (lf 9664503824)) (node (lf 123708011454609) (lf 120410416455883) (lf 7718199347) (lf 14630469667))) (node (node (node (lf 1171471) (lf 138552827412566) (lf 1171471) (lf 1171471)) (lf 12684992653) (lf 1089990970954113170) (lf 3309861)) (node (lf 17044108140551) (lf 16443220149) (lf 139103053766813) (lf 3539297)) (node (lf 8117414157133615939724) (lf 12953551008) (lf 130307900137643) (lf 15033171992)) (node (lf 1482915) (lf 14027432139) (lf 139104664576181) (lf 105564793733166)))) (node (node (node (node (lf 4764917767) (lf 12483084346) (lf 4764917767) (lf 4764917767)) (lf 2751782921) (lf 53331750412365) (lf 139104597409980)) (node (node (lf 113811198697611) (lf 16107044965) (lf 113811198697611) (lf 113811198697611)) (lf 35737416622097) (lf 15101255893) (lf 3473723)) (node (lf 32437673631771) (lf 846779546229620890) (lf 1585320401323032608) (lf 3506545)) (node (lf 18144022470673) (lf 56630687948871) (lf 132507057627309) (lf 133051376877596))) (node (node (node (lf 1812062219) (lf 138551351017536) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 123709085573265) (lf 3547567)) (node (lf 7674638256168252850316) (lf 132503030833297) (lf 120960977617098) (lf 3342661)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 1908965) (lf 9663873040)) (node (lf 53328528744465) (lf 1712329) (lf 1657386792527724592) (lf 131951999451166))) (node (node (node (lf 1155085) (lf 128656685744206) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 50033618214931) (lf 3391773)) (node (lf 14161207443) (lf 133603213598867) (lf 53332555702301) (lf 3359067)) (node (lf 8043618172539944263818) (lf 139100905906333) (lf 15638012073) (lf 133050571571216)) (node (lf 319523) (lf 129206375243915) (lf 134156727894226) (lf 1335397))) (node (node (node (lf 43433863553039) (lf 14630568026) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 7852433429) (lf 3309863)) (node (lf 10256777027746147745798) (lf 11946737814) (lf 123709890863261) (lf 3178857)) (node (lf 17044242358287) (lf 614467) (lf 1941613) (lf 16107044888)) (node (lf 1482925) (lf 15906513101) (lf 9298262528114529304756) (lf 119858445107246))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003282983) (lf 8707854109071898132620) (lf 2007273)) (node (node (lf 43433863667727) (lf 15033213024) (lf 43433863667727) (lf 43433863667727)) (lf 1360112928808026126) (lf 2007253) (lf 3408175)) (node (lf 118208171532423) (lf 1405154423310975000) (lf 8265136760400524181660) (lf 3457387)) (node (lf 1288046537603203086) (lf 696387) (lf 68727060930637) (lf 95667980976156))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 53331750412305) (lf 3162371)) (node (node (lf 7600770206283894702214) (lf 16913309820) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62126769446929) (lf 1843413) (lf 3375425)) (node (lf 50031738724379) (lf 1548349) (lf 123709823778976) (lf 3342711)) (node (lf 53328528793625) (lf 118211393167559) (lf 9298240007367613317292) (lf 102265185058846))) (node (node (node (lf 9597722763) (lf 835651) (lf 9597722763) (lf 9597722763)) (lf 102815948431499) (lf 123709085524113) (lf 3195149)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 1810525) (lf 3342667)) (node (lf 120409073885339) (lf 103916399665309) (lf 7047274535) (lf 102264245534736)) (node (lf 123705863954589) (lf 15638012041) (lf 16175145137) (lf 12483584058))) (node (node (node (lf 95117487743115) (lf 123159664394326) (lf 95117487743115) (lf 95117487743115)) (lf 7315365933) (lf 133605361377491) (lf 3473695)) (node (lf 46730922074131) (lf 7852171315) (lf 123709890977997) (lf 3244381)) (node (lf 85837127663781805736280076) (lf 1581121) (lf 58830516477995) (lf 11677319192)) (node (lf 1400995) (lf 1053955576194228362) (lf 2007157) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 12482797626) (lf 1204363) (lf 1204363)) (lf 11745435815) (lf 1504246261309063182) (lf 1711436585663037532)) (node (node (lf 87420906365063) (lf 131956428636256) (lf 87420906365063) (lf 87420906365063)) (lf 11745452199) (lf 5839052823) (lf 3522863)) (node (lf 31337759285257) (lf 1414163272303001642) (lf 9298167940976408625308) (lf 3244397)) (node (lf 87421577519247) (lf 1745101) (lf 110016824881924623227781164) (lf 113260167282716))) (node (node (node (lf 13355901063) (lf 123158187999296) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957384) (lf 62128917192721) (lf 3260675)) (node (node (lf 7600842271574514024582) (lf 16912449638) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 97318524493969) (lf 51133398212635) (lf 3506497)) (node (lf 50029859659787) (lf 68723839311931) (lf 128658163130530) (lf 3375485)) (node (lf 18143888220177) (lf 1646665) (lf 1925327) (lf 117658348077086))) (node (node (node (lf 10403045515) (lf 16912449603) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 8265082710607389065360) (lf 3277079)) (node (lf 5570256915) (lf 12550840499) (lf 53332555816989) (lf 3490127)) (node (lf 120407194820747) (lf 139100906021021) (lf 13208337187768711561254) (lf 117657408552976)) (node (lf 106113677893777) (lf 99739700883462732043010058) (lf 7852679219) (lf 13825761358))) (node (node (node (lf 95118293082253) (lf 128657222615126) (lf 95118293082253) (lf 95118293082253)) (lf 15906218155) (lf 981902380739747986) (lf 3195173)) (node (lf 116560313360530) (lf 12685058227) (lf 121510733455517) (lf 3473761)) (node (lf 103914654638221) (lf 1441187618644951072) (lf 1630361895557480490) (lf 13825064984)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 16443662549) (lf 16912449571)))) (node (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 13893165199) (lf 139104664527037)) (node (node (lf 113810124972175) (lf 1876070) (lf 113810124972175) (lf 113810124972175)) (lf 35737416622125) (lf 14430036119) (lf 3211577)) (node (lf 1269787) (lf 103916399648939) (lf 193520556802080) (lf 3408241)) (node (lf 87421510402190) (lf 1630279) (lf 130307900154029) (lf 10469818396))) (node (node (node (lf 109960827576454) (lf 128655746220096) (lf 109960827576454) (lf 109960827576454)) (lf 58827831877675) (lf 123709085573321) (lf 3416479)) (node (node (lf 6493974569610265067656) (lf 133057014022256) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849681) (lf 1558295504352788506) (lf 3195205)) (node (lf 87421711769747) (lf 68723839311925) (lf 893029) (lf 3506557)) (node (lf 53328528777233) (lf 12101532530700077023240) (lf 1974385) (lf 15369224222))) (node (node (node (lf 13624369291) (lf 13825253454) (lf 13624369291) (lf 13624369291)) (lf 8633913990596238000266) (lf 1728595) (lf 3244315)) (node (lf 14161191059) (lf 12550824083) (lf 68725987057749) (lf 3359063)) (node (lf 6862900449933387776138) (lf 139101174472877) (lf 13282128667113555558440) (lf 9664512016)) (node (lf 1008894837821505680) (lf 113813212455051) (lf 134706483716275) (lf 14631067738))) (node (node (node (lf 43431850270727) (lf 123159932829786) (lf 43431850270727) (lf 43431850270727)) (lf 15906349229) (lf 7852433491) (lf 3326245)) (node (lf 47830836387863) (lf 12013854871) (lf 139103322218709) (lf 3195235)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 15772442827) (lf 1875992)) (node (lf 1417385) (lf 14832738507) (lf 16980549845) (lf 11677491246)))) (node (node (node (node (lf 4765048839) (lf 128655343566906) (lf 4765048839) (lf 4765048839)) (lf 7046766631) (lf 62127843434573) (lf 139104597278908)) (node (node (lf 96217938911367) (lf 16108003440) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446959) (lf 1761493) (lf 3506491)) (node (lf 50029859676187) (lf 103366643826858) (lf 15101305041) (lf 3539313)) (node (lf 35736342749213) (lf 47834057990151) (lf 139104127393965) (lf 138548935098396))) (node (node (node (lf 2885804043) (lf 13825065027) (lf 2885804043) (lf 2885804043)) (lf 90068884478223274941366282) (lf 132506252353741) (lf 3383707)) (node (lf 7674638256168252850312) (lf 106114751733905) (lf 990912328639266970) (lf 3211591)) (node (lf 102814874558611) (lf 106115557187765) (lf 1941733) (lf 85771570872336)) (node (lf 53330676293657) (lf 15638077641) (lf 1657386792259289136) (lf 133051511095326))) (node (node (node (lf 15944059559947) (lf 131955220676686) (lf 15944059559947) (lf 15944059559947)) (lf 3020251149) (lf 102158438002440724053245970) (lf 3522845)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 68725987057693) (lf 3391835)) (node (lf 8043618171440365453450) (lf 7084401006900703232156) (lf 1080992018976014504) (lf 138548129792016)) (node (lf 352291) (lf 129207314800843) (lf 134156727894194) (lf 835619))) (node (node (node (lf 25840603750411) (lf 128657491050586) (lf 25840603750411) (lf 25840603750411)) (lf 26941189349391) (lf 1745107) (lf 3326247)) (node (lf 10671546515) (lf 1360022) (lf 139103322218653) (lf 3211625)) (node (lf 10551681742394114621454) (lf 680003) (lf 68727060930667) (lf 16241279000)) (node (lf 1876141) (lf 14027432077) (lf 942183) (lf 123156980039726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22f63a982a10ffd 0x1fd22c6c5370b19 0x1d2245fc2a1054e 0x22fe45f8745053e) (w 0xe52460c4250819 0x1cec37d48c3877a 0x198639d86608df7 0x1cec35348c58d4e)) (q (w 0x2326462836c918f 0x292465c1310301 0x18f435848cd80a2 0xdbc31d86ae8d63) (w 0x4c440b48cf8cd2 0x234e39d868491a3 0x207246ac1ad0a35 0x1baa46bc87d0262))) (q (q (w 0x236e0c288d98cc2 0x1d5a34cc73b0d31 0x1d0246ec8ab085e 0x1a1246fc7bd085e) (w 0xfd44614685918e 0x238639d8714918f 0x238e21a843b0729 0x1c52335c63d0cd5)) (q (w 0xa7c1b748e591a6 0x2204267879a91cf 0x1a2c38d866691d3 0x23b6196879a91d7) (w 0xc02477c0f105f5 0x180c40e48f1840a 0x10bc0de851a91e7 0x23de098818291eb)))) (q (q (q (w 0x8ec14148f9835a 0x23f63d287a711f7 0x23fe0d681a90ea5 0x24060f482dd0029) (w 0x1a42481c1cb0329 0xb3433686918e56 0x4240cb490583de 0x24260118038920f)) (q (w 0x1872485c8eb0305 0x1a9a486c26b04de 0xdac187890f8d32 0xa12488c1ad065e) (w 0x199c489c6390d16 0x11fc4634915830a 0x245e26184c10a4e 0xe2437387250d71))) (q (q (w 0x17b42f044e389c6 0xdb446281848dcf 0x20f41a188249233 0xd641a7880c9237) (w 0x1ccc376491b9236 0x1f4c00a491d8e62 0x202c04c8014923f 0x1bcc37849218fe2)) (q (w 0x1464492c6af1247 0x1b32494c36d124f 0xb041bc46cd8e36 0x1a3437986ce9257) (w 0x24b614284110d9f 0x1aa2497c8d90a31 0x1b72498c7310e66 0x24d637589338e76))))) (q (q (q (q (w 0x1a6a49bc63b0d3d 0x24ee33189398e66 0x5249bc9370dc5 0x24cc39747d78fae) (w 0x24fe3f88014927b 0x523e5c7cb0029 0x1f1c00a47db8fb6 0xde413883628f8f)) (q (w 0x13dc1ca494186ea 0xf54261494389f6 0xdb24a3c4f1128b 0x18e43454949924a) (w 0x244e48986ac8d17 0x14fc2a0835f0c39 0x56a4a5c1ff0402 0xe520adc15d001e))) (q (q (w 0x53c00a415d8862 0xb24188494d8296 0x14fc2a0861a929f 0x1b6639486d892a3) (w 0x1c7a36bc73b0dad 0x1a3a4a9c5bf0c7a 0xaa41bb49558c7a 0x2566278839492af)) (q (w 0x1cc24adc6d70dd5 0x18ec33447318e66 0x19a604d81928c77 0x80a4aec2a90405) (w 0xe223e9c86b0fa6 0x150430e495f8d6a 0x1fc410149618a7e 0x18d433b47f1914e)))) (q (q (q (w 0x2640c9463583de 0x2576156895c8cef 0xd041b98269063d 0x2596028832492c7) (w 0x1baa4b3c14d0326 0x65a4b4c28511a6 0x26c3e5496b82a2 0x7940f4830092db)) (q (w 0x25c604c819692df 0x25b44144973829a 0x25d6051819692db 0x14724bbc2b506e5) (w 0x17b42ef451d923a 0x25ee489836c92f3 0x25f607f814b0321 0x1bac4bfc73b0d91))) (q (q (w 0x1b7a4c1c4111303 0x1b3433349858e66 0xdda4c4c411130f 0x7a417c498b8576) (w 0xbbc17c498d83ca 0x26344ae828b131f 0x56e0ad805a92bb 0x1e7a4c6c3e10979)) (q (w 0x1e5a4c8c32f065a 0x208a4c9c81d065a 0x6124cac79d065a 0x1f0c00a48cf919e) (w 0x25be4b78014932f 0x17723e7c7cf0029 0x8524ccc53b0a82 0x17fc439499b83ca)))))) (q (q (q (q (q (w 0x4743cb499d8c06 0xc7a4cfc81d0f72 0x18224d0c33f059e 0x1c624d1c53d0a82) (w 0x135443b49a58c72 0x1c0a4d3c7951126 0x8ec189473b8e76 0x238438149a9866a)) (q (w 0xf9a381c56b0b76 0x26ae26084c507ee 0x26b608381010029 0x1dc22d2c53f0b49) (w 0x1cac31349af837e 0x7bc003866d1363 0x26d611a823d1367 0xdb24dbc23b050d))) (q (q (w 0xcbc4dcc2830d0a 0x189c00349bb853a 0x1cc438b46278c52 0x26f62f386108c53) (w 0x1a6c4dfc7330d0d 0x243e48783129383 0xb044e1c36306e5 0x271e0fb81f9138b)) (q (w 0x1a8221cc4390729 0x14ec298463d8c7a 0x1a64397453183d6 0x6524e4c3110d43) (w 0x238436449cb8142 0x1c6431c86ac8d93 0x1c662c8861a8c73 0x12f4276c4ed12b1)))) (q (q (q (w 0x256638d870691c3 0x27362b683130d3a 0xc4a4e7c7330e09 0x18de31b83270d36) (w 0xa0a4e8c63d061d 0x26fc38248e591ca 0x1b0e39586c28e0b 0x26fe1c483cf0d6a)) (q (w 0x274e05080a3132d 0x2756403829d0eb5 0x27524ebc27d053e 0x15fc30a49d5917e) (w 0x276e1dc83aa93b3 0x119c26249dd8936 0x27862bf85bc93bf 0x1e2a4f1c4e70729))) (q (q (w 0xc424d49e5866a 0x12141ca49e7805a 0x20a4050896c93d3 0x27ae1ea839492db) (w 0x27b624383c50729 0x27be24e84a10729 0x126a4f8c27106bd 0x71c29349f38752)) (q (w 0x27de254839493eb 0x15ea4fcc23b1019 0xbbc1af49fb8a62 0x139627289e293fb) (w 0x1a6e34d87330d95 0x1a3a0aec43702b9 0x37c17d443792a6 0x254e07f81910d1f))))) (q (q (q (q (w 0x18523b2c7650029 0x2e231fc63f0e5e 0x22405e82bf0072 0x1c4d886b493c7) (w 0x16c429746b58712 0x7c60f880149363 0x64a222c4450729 0xb6418049ff8112)) (q (w 0x280e16c83249403 0x8560fc821505f1 0xdd2502c3410645 0x149a503c37904e2) (w 0x49c3c84a09877a 0x72c0c94a0b90ca 0xbd41b24a0d8112 0x14ec2974a0f8c32))) (q (q (w 0x25264a485168a5f 0x1426284838f0a15 0x1c72285c42f0a35 0xf642614a118de6) (w 0x12242ee4a1389e2 0x285e23284c1142b 0x126a50cc4e90c3d 0x236428b4a1b8772)) (q (w 0x131c50fc181143b 0x28864ef84bd022e 0xfdc2604a2388ce 0x3dc0c04a25898a) (w 0x28a616c85e4944f 0x60a515c7330cc5 0x24ec1894a2d9276 0x28c608e8a27145f)))) (q (q (q (w 0xf9a519c2770c35 0x28d626084bd00ae 0x1b7251bc1510641 0x144a31fc4b10c7e) (w 0x1b76212840f1302 0xe251cc57f0ad1 0x1b7a1ddc0250776 0x12d446586df9456)) (q (w 0x129c4fb4a2b8262 0x111621f844493ef 0x28ee1e6811f0969 0x12c4383871b0dc1) (w 0x146a383c3cd0ade 0x28fe0c18a3d91b2 0x1d82520c11d0301 0xe2521c73d033a))) (q (q (w 0x8606080bd0042 0x145a522c4cd0969 0x29262598a47926a 0x177a378ca110de1) (w 0x10b42dc4a1185b2 0x69c3b34a4b8aa6 0x146c4c0840c949b 0x294651e8180949f)) (q (w 0x1e1a529c4250b71 0x69c0d987a50272 0x295e1288a0294ab 0x1fea52cc2231335) (w 0x1bb428b4a5b8c06 0x293652687a494bb 0x65a35ec6bd0711 0x24c430a4a5f8136))))))) (q (q (q (q (q (q (w 0x298e301880294c3 0xc4246cc8d90301 0x298c3fd4a65866a 0x16e4378851294c7) (w 0x29a6160837294cf 0x1e940d3813114a1 0x126c07881090ece 0xbc17f4a6b8fe6)) (q (w 0x10942de4a6d8062 0x200c2518a5a94df 0xbec016899a94e3 0x37417d4a7385f2) (w 0x17c416985de94eb 0x1ae635c838894ef 0xb645358a6d0755 0x16bc3fc84250bca))) (q (q (w 0x29443d24a79900e 0x3c4084811714aa 0x54535849b14ae 0x29ae3b387c30756) (w 0x29ee4f3810b05fd 0x201c3fc842514d6 0x4c43f94a6b8b5e 0x1e9419281a714a2)) (q (w 0x3c406d810101b2 0x29ac00583ab0936 0x15e43fc84250ece 0x29ae53c88070b5e) (w 0x293253cc5ed0c35 0x288a4d6c7c3135a 0x253424d87a501e2 0x6cc53d87c30756)))) (q (q (q (w 0x13cc3c385af0ece 0x1ff451283d9097a 0xeae400839514d6 0xeae1d584a30ffd) (w 0x17923e1c1310629 0x139c25e494d8af2 0xeac52d4a2387b2 0x89c2af43ab9006)) (q (w 0x17c416985e0949b 0x29ae52682fe94b7 0xe2253ec1310969 0x16a41d546bb8d76) (w 0x103c4c085188757 0x260e4c1851a94ff 0x298a371c6f30dc5 0x13121d5c3ab093e))) (q (q (w 0x13dc30d46f382aa 0x133430d880a9503 0xb241874a83898e 0x2a1e4a1861a950b) (w 0x2a260c8804f0329 0x60a545c07b0305 0x23c24c4c07b1312 0x8944844a8d81e2)) (q (w 0x14be0f5852e9213 0x17f216fc1e905bd 0x79c12945fd8a82 0x95e0f3825684a7) (w 0x96212ac1e704a9 0x14fc2d1425983ce 0x157e29e855e8b47 0x16822d3c53f0b4d))))) (q (q (q (q (w 0xd9c4ea453f8a7e 0x274e04d89d28b43 0x26c24eac54113d9 0x77c11f49b183d6) (w 0xf4e1be83d2847f 0xf3a1e8c37d07a1 0x77c12043cf86fa 0x155e29a85568483)) (q (w 0xb322f5c5390bd5 0x77410542cd83c2 0x163e29b858e8417 0x117a2c5c5370b15) (w 0x774106445f86fe 0xe961bd83a4841b 0x14b21d1c37b0745 0x78448241e383c6))) (q (q (w 0x8560fa82148a5b 0x1a482c1df1369 0x18cc00346318c62 0x18ae31580068c67) (w 0x1a316c62d000d 0x19b40f740078c5e 0x19b633781ee8c5f 0x7ba337c67103dd)) (q (w 0x19d40f746718ce6 0xe2635b838883df 0x18121dbc6c1076d 0x1ccc32e46058e4e) (w 0x194e39486528cbb 0x1932325c71b0c95 0x1acc32a464d8d66 0x197e359865e8cab)))) (q (q (q (w 0x1a02339c72b0cf1 0x1cb437b46758e56 0x1a0639686928cf3 0x18aa323c72d0c8d) (w 0x1cb4336462b8e5a 0xe2639683888cdb 0x19ba316c7250c59 0x1c9435c466f8e4a)) (q (w 0x1e38980068d27 0x1912338c7130ce1 0x1ba436246458dd2 0x18c637486308d67) (w 0x19fa35bc6e90d75 0x1a9434a467f8d4a 0x18ce35286328d2b 0x520f2c1e50029))) (q (q (w 0x7ac00a41f583ea 0x79e0f3801483d7 0x520f4c1e90029 0x1f3400a41f383e6) (w 0x1ae63ee80148d4b 0x5235dc7a30029 0x1fb400a46c18fc2 0x1ba63f480148d8b)) (q (w 0x5237bc7850029 0x1d0c00a47138fca 0x360068202802b 0x80a008c0110405) (w 0xe040f140138026 0x14ec4d841e38a66 0x1c6e0cd8a308407 0x2992392c9850d95)))))) (q (q (q (q (q (w 0x1a843084727824e 0x266a395c3110e53 0x340f4472d8046 0x14bc2ee47338022) (w 0x1e1602a82548e87 0x1e8e190826b04a9 0x3c07087cd864a 0x1f86185856c8fbb)) (q (w 0x1f961b686390b79 0x130a3f4c20505fd 0x120450a47ed87b6 0x177c24185e49363) (w 0x26d64c381828907 0x45c0c949ed8826 0x28c636f84b6942b 0x299630f82770b45))) (q (q (w 0xce431a4a8f9502 0x185449e84b49523 0x2a4e19a84d5024e 0x2a561cf83990d69) (w 0x4e40c9804702e5 0x41407f81ea952f 0xcbc31c836c9533 0x2a7626a8a3a9537)) (q (w 0x11ba54fc0dd08dd 0x14a42f24aa181c6 0x34c17980ee9547 0x34e0c8817302ea) (w 0x13f422081d10a4d 0xbce028825482e7 0xc4a552c2210a59 0x344cb4a2d945a)))) (q (q (q (w 0x1782553c0110026 0x2aae1648aa988ae 0x1ec4dac9b5081d 0x2abe005815e955b) (w 0x2ac603d84291369 0x2a8e16484571545 0xbea559c1a31561 0xbea55ac2db01fe)) (q (w 0xd143104ab78592 0x40c08589969573 0x2aee11182f8932f 0x1e8e16c87a31405) (w 0x2af614a832706ed 0x18fa55fc6b106d5 0x200a31fc57f079a 0xdaa560c8090bfe))) (q (q (w 0x1032561c181118a 0x23ba364c5b90d92 0x23c0ca48ef8592 0xdd413882c6958b) (w 0x1cc43084ac786f2 0x2b2e2bf85b89593 0x186a566c1170301 0x2b3e2fb8a6594ca)) (q (w 0x2b461e481170985 0x12ca569c3c90979 0x29d256ac11f09aa 0xa541bb4ad781c6) (w 0x15a4130858e95b3 0x2a9e4008aa684c3 0x12c256dc1b91291 0x248c2894add879a))))) (q (q (q (q (w 0x1404281839495bf 0x1c4631a87108a03 0x183a570c1bf06d5 0x1c3c2c54ae38afe) (w 0x2b9622b84b28b17 0x1e1c1ac82c506ed 0x6f40d987f50e8a 0x177a3fac199037e)) (q (w 0xfe41f345f58bea 0x2ba6162837895cf 0x1041e94aeb839e 0x145a020c411081a) (w 0x1bd2576c613123a 0x277a55fc32f157e 0xf8c2614aef828a 0xd141914af182aa))) (q (q (w 0x2bd6497818095e7 0x94457bc1430645 0x130c070847095f3 0x2bf6222852695f7) (w 0x16e23eec0e30fb9 0x130a20fc41f0b0e 0x3c070858787ce 0xbe257fca3508e2)) (q (w 0x261c2074b0185b2 0x2c1631a87229607 0x13be27984ef0729 0x8fe3378683047d) (w 0x1d9c04481bd0e89 0x1e940c88193135a 0x1852341c1990ff6 0x137c19a8519123a)))) (q (q (q (w 0x2c262cc861a960f 0x2c2e252849f0729 0x230a586c6c707a5 0x12f2461c48507f6) (w 0xcbc1b54afb95f6 0x5060a084c0961f 0x293a588c32f06d9 0x2b4e1cb849315a6)) (q (w 0x1882589c5f90c11 0x15ea58ac595069a 0x284c2c986210636 0xb5c180431b87b2) (w 0x2c5e17a85fc9427 0x16fa58cc35d0c41 0x1cec51c4a9b9536 0x2c7619789489637))) (q (q (w 0x29aa58fc9350969 0x180c3fd84950b52 0xf0c1d588011006 0xbec2ec86089643) (w 0x1fec25283ab092a 0x2b0459088030c06 0xb64124831e8757 0x2c8e2768a789643)) (q (w 0x299e212857f14cd 0x1d12592c49505f5 0x109c0cc80730042 0x1c9c28985170f0e) (w 0x1b944c2863d0dda 0xb4c25887f3154e 0x177c22b82c905b2 0x14bc2e385c50bba)))))))) (q (q (q (q (q (q (q (w 0xf3456088011616 0x201c2ad86070786 0x2014266855114ce 0x2c6c375407394c6) (w 0x109453385130a86 0x1524185856e9637 0x1cc420684b50c26 0x1bb44bf89330e76)) (q (w 0x13341e685130dd6 0x2ca615e85ca964f 0x4c43414b2b8b3a 0x248c25a8517022e) (w 0x183c39787371266 0x2a9c16185cb0afa 0x106c21387451656 0x133458d8807164e))) (q (q (w 0xb645924b1b879a 0x17c458d87f31452 0x2c2c56086090bce 0x14bc24588031002) (w 0x202c5318073100a 0x2972039c7ff0756 0x12c42da89850fea 0x16642da47f588ae)) (q (w 0x14bc2ee87f51506 0x1d9c40283cd0812 0x2b042f688011616 0x1ffc1d5807314c6) (w 0x1fd6378851880e7 0x1d0a541c6070e85 0x1bb4398860f0bce 0x2c6e212857f0a26)))) (q (q (q (w 0x1e1c24d8145132d 0xc442068335072e 0x1bd4375863d12fe 0x45c56084670a26) (w 0x10041fc84bc932f 0xb0c5958aa687f3 0x106c21385cb0e8a 0xc542b2860e964b)) (q (w 0x1bd4376863d0e62 0x1fcc5928513132e 0x14bc2f282c905b2 0x201c3a185e70be2) (w 0x45c4028a831636 0x200458583f9144a 0x29e24cbcac108ce 0x265c4058b1b89e2))) (q (q (w 0x20042338b0b07f2 0xeac3ff8a631582 0x126a4cbc0730ffa 0x45c5698a5101e2) (w 0x17c45924ad38982 0x2b4c21288070e86 0x4f43d281a71506 0x2c2c26083f90ece)) (q (w 0x1c223a1c80108ce 0xe3c2554a839246 0x1d0c5314ad38716 0x2b0440584df0f0e) (w 0x1cc3fe83ab0ffe 0x2c2a3a1c997098e 0x146a1fcc46707f2 0xfe45314b259246))))) (q (q (q (q (w 0x265c263874314f2 0x2b0403987fd1002 0x1d0e1fd839480e7 0x2b2a4cbc2d90641) (w 0xfe458d4acb884a 0x166453c43f99616 0x2a842ef4b1b872a 0xd041b94aa18bba)) (q (w 0x2cb616c8a72964f 0x64a039ca7100e5 0x157a597c0970386 0x26b40ca4b318456) (w 0x1a0c3a28a55012e 0x6640d381bd0f4a 0x1fe4341c7670916 0x257c36183d08e8b))) (q (q (w 0x26b62ad899a8ecf 0xe5252ac5950c39 0x36c1904acf959e 0x2cd637885bc9667) (w 0x1fea59bc4ef0985 0x75c1bc4b398d06 0x1a0e34185169677 0x2cf615182a50c69)) (q (w 0x1d1259fc2e10a59 0xa542dd474580e6 0x2d0630483730aa2 0x1e9408489d3032d) (w 0x292408b87a58262 0x11ac16c87fd0fe6 0x17742ef845708ce 0x1cc430785e70a5e)))) (q (q (q (w 0x183e402857f0dda 0x298a402c1cf06e9 0x202c03987f90c1e 0x200c3018b388c1f) (w 0x183e03987f90c1e 0x1c8635b87210bd5 0x183c28b874514c5 0x201c56087ff0756)) (q (w 0xb643d287f28c1f 0x11ac3fe84b3022e 0x17742ef845708ce 0x1fe437589330a5e) (w 0x183c1d585ed00e6 0x1cc3fc86831582 0xfdc4f443ab8ffe 0xeae1d58a628c1f))) (q (q (w 0x1772341cb050bd5 0xbea231c4630bde 0x16ac3fc474585b2 0x10e21d5c3ab00e6) (w 0xb7419244338866 0x10e616485de85bb 0x1e962dc86f10a35 0x119c25e83d51615)) (q (w 0x1cc3fc84c71002 0x202c26687fd1582 0x5023f9c7ff0756 0x1fcc531414188da) (w 0x200e23f84728fe7 0xe2c24a8a6b0c11 0x187c2ee835d0b46 0x2b0426388010c36)))))) (q (q (q (q (q (w 0xeac26787870fe6 0x1fca403c52f0ffe 0x168a4e9cac10bda 0x201c1ae8aa1071e) (w 0x14bc4e9861b0c3e 0x1cc3fc85af0b56 0x1e1c3f98ac1098e 0x1ffc1d587fd099e)) (q (w 0x2b0440083f880e7 0x16fa039c0730fe6 0x10bc28583ab8de2 0x1ce0398a628f0f) (w 0x1ca3f9c9010641 0x3fc0c8407394e2 0x1ff649b83128ff3 0x2a9a400c2c905f1))) (q (q (w 0x201e15d82c11626 0x274e29384a91285 0x1872218c43113ed 0x121c2fe4a6384e6) (w 0x142a535c6090bfb 0x2bb2538c42f166a 0x146a553c4df036e 0x25c0ca4ac18756)) (q (w 0x2cd609384b2960b 0x2ce601680dd03c9 0xc8a58ec4cd1639 0x25fc2084b43849a) (w 0x2d1e02a81e6968b 0x249e26689271621 0x2c425a4c3350c29 0x9441924a6194c2)))) (q (q (q (w 0x2d3631c89e09697 0x2d3e094812d0c65 0x184a5a8c33706d5 0x2d4e19b836b05d6) (w 0x2d5614b82990c5d 0x2d5e197890f1621 0x2d66095812f0c61 0x2d6e27e84f90729)) (q (w 0x2d76194830306d5 0x2d7e14b829903dd 0x17725b0c1470645 0x18825b1c48708fe) (w 0xd3c1914b65869e 0x70414e892696cf 0x4c458f851296d3 0x2dae23f846e963f))) (q (q (w 0x64a5b6c0d10a59 0xf242094b6f838e 0x2a7e23f8a9e96e3 0x24d628b89350961) (w 0x149a5b9c981081d 0xd441ba4b75887a 0x2f411483ba96ef 0x3540bc43bb8172)) (q (w 0xf1c01040d582ea 0xde2010c0c1045a 0x37c18f4b798392 0x1bac28b4b7b8646) (w 0x2dfe09389a896fb 0x27625c0c11f0305 0x1a8619a89a90d42 0x24e1d480930831))))) (q (q (q (q (w 0x27621d4c4ed0981 0x101a28ec42f0a3a 0xa1202ec05d0afa 0x8ec4724437886e) (w 0xfd422748e593c2 0x2e16487836c9707 0xc925c3c2ef06c9 0x36c0f44b8985ee)) (q (w 0x130c24087429717 0x11a44ee4743898a 0x2e3e23385e4971b 0x119c2ee82f10bc9) (w 0x2e4e12e89b29723 0x2d361538b4d1621 0xdb25cac5af1119 0x27ca5cbc32d036a))) (q (q (w 0x10042d34b9988fe 0x27064e0830e9737 0x642382c7050ad9 0x53c0c94b9d8202) (w 0x7e416f82fa973f 0x26ca5d0c2ff1336 0x27825d1c209040e 0x100428347f58fea)) (q (w 0x1a825d2c61f0c3a 0xa843a34ba789be 0x19d633a862e9753 0x2c9a342c6850501) (w 0x186458b4bab8576 0x9bc13c805a975b 0x126c01589da84f3 0x2ebe200857a93b7)))) (q (q (q (w 0x169a5d8c3d90986 0xa417f4bb384ee 0x27041434bb59742 0x96602882589383) (w 0x130a5dbc29d1621 0x247a5dcc13d09ea 0x130a5ddc10501fe 0x2ef637984710902)) (q (w 0x20025dfcbbb032d 0x18f4140830f040a 0x4145c5480192aa 0x11c25e0c2ff05f2) (w 0x13bc0ed4bc38902 0xe5423283a8978b 0x7dc11189c28753 0x4144cd81f9178f))) (q (q (w 0x149a5e4c2fb05f2 0x167c310460f8c1e 0x2f3621885269797 0x2a062f68a811541) (w 0xeb25e7c57f0c21 0x4e40c94bd18772 0x17c03089b297a7 0x48c072816480bf)) (q (w 0x48e2f68a1080c3 0x20ac4d9c6031069 0x1f4043874097ab 0x1eb403c874c97af) (w 0xe742084bd797ae 0x2f6e21485be97b3 0x146a3d2c4250f49 0x2f762128b7396e6))))))) (q (q (q (q (q (q (w 0x1d225efc33b0f29 0x2f8641787a90356 0x20443d6811d0f1d 0x1ef408e879a97c7) (w 0x137c28b4be59042 0x2fa61de84aa97cf 0x103a5f5c6031155 0x180c4334bed884a)) (q (w 0x2fae5f5887097df 0x2fc641480870f51 0x228c008800d0d89 0xab4154800c97e7) (w 0xab4154873297eb 0x2fe6135825697ef 0x206c008800d0f8d 0x2ff60a8832497f7))) (q (q (w 0x2fea5ffc09f0329 0x5341914bfb8026 0x12e424084729803 0x3400886ba9807) (w 0x30163db80130f6e 0x301e04c809f0f95 0x217a604c48108dd 0x1e7a605c427085e)) (q (w 0x177a606c4cd099e 0x133c3c44c0f8406 0x25fc2074c11902e 0x10361e6840c9827) (w 0x5e25cec1371739 0x5e627e852707fe 0x5260ac46b13b9 0x305e04f80950132)))) (q (q (q (w 0x65a60cc80313cd 0x25ba60dc107013e 0x84c1804c1d8212 0x224047896e983f) (w 0x5441914c218212 0x309601581969847 0x2e2c613c0a9032d 0x30960838c249853)) (q (w 0x30343c984df1109 0x30ae2d4852e981b 0x1bf2616c5ed0c39 0x169a617c20d0ce6) (w 0x1445d8857b0b52 0x10042d145a780a6 0x2aa62f38aa89863 0x14361c5838d0a19))) (q (q (w 0x28224d3cc0d134d 0x15fc3dd450d8a1a 0x1874618861e981b 0x30ce04882929863) (w 0x30d622084470729 0xff41df85c90899 0x250c2768506877f 0x1726244850107f6)) (q (w 0x30de30483c31499 0xe2c22a4c398bfa 0x109428c445388a6 0x30ee2eb853088ab) (w 0xdca5b0c34f16c1 0x17243104c3d868a 0x17fc3dc45c98c3a 0x310602b8156987f))))) (q (q (q (q (w 0x1d8a621c5ff0f7d 0x30fc3df4c45837e 0x312630187ae988f 0x12d2625c3cd0f61) (w 0x2c2c5b54c4d879a 0xa0c01e8312989f 0x314611d88d30d32 0x1ec2629c23b0ad5)) (q (w 0x6cc3b14c55899a 0x25741bc4c578f06 0x31660f28bc092bb 0xb7a62dc2ad06f1) (w 0x317617885d901c6 0x317e1c6838f08a1 0x1aea630c3cd1169 0x440f24c638206))) (q (q (w 0xaa41ab837298cb 0xbe406d82de98cf 0xd446024c6985fe 0xaec6024c6b86aa) (w 0x7044dd4c6d8582 0x5340a4896e9377 0x2e2a637c109120e 0x31c61908323049a)) (q (w 0x31ce26384c1134d 0x19cc1c480030419 0x87c2ab86fd0dfe 0x7043d940038a6a) (w 0x245a29ac8ff0e82 0x109428d46fd89d6 0x17ee2fd839491ff 0x24a619681b91251)))) (q (q (q (w 0x2eb254fc495153d 0x38460144898912 0x14f629e8a4c975b 0x2f82526c1091775) (w 0x110c59545358a6a 0x1cce00987329657 0x2efa5ddc10b183d 0x14e43904bbf920e)) (q (w 0x1d9e1be87668e43 0x278a5f0c9a3186d 0x7745d149e38012 0x169e02785a69747) (w 0x2ae05580090159 0xc6a056c5b313b9 0x7244f1431b89e2 0x201e15a880693c7))) (q (q (w 0x10422d1c26f0b45 0x300e1ce842700fa 0xfa602b84bb07d1 0xbfa5fdc81b17f5) (w 0x2c0ab4c1f8426 0x23cc4094c378012 0x2fe65fc829298eb 0x145a557c009155d)) (q (w 0x31e626f8c779246 0x1d7a63dc35306e5 0x2a4a63ec863084e 0x2c1c43a4c7f879a) (w 0xb7a640c79110ce 0x115c4ee4c8381be 0xb7c005899a990b 0x322601382fe990f)))))) (q (q (q (q (q (w 0x322e376873113b1 0x320a646c1370ff1 0x320e0cb82fb05e2 0x4246348b630955) (w 0x2f842af82ff03f2 0x323e30483c30406 0x20b2648cbe105fd 0x6cc3c54c93827a)) (q (w 0x1ecc0ea8740992b 0x326604c8bd2992f 0xea61d484ed0fd9 0x31623f6c1c516ed) (w 0x84c0f24c59820a 0xbd43044c9b9782 0x1d4c2148854993b 0x240e04a8902993f))) (q (q (w 0xbea650c1bd0ec5 0x1822651c60905e2 0x4c3604ca58aa2 0xab41548bf50022) (w 0x1a3e07f868e994f 0x12da654c57f14e1 0xf342b74cab879a 0x32be09c81da995b)) (q (w 0x5fe0bf83cd1605 0xc821e3c3c70071 0xcfc0fe89a10f0a 0x32c629285ca9607) (w 0x2c02659c59b0c41 0x7aa65acb2d0446 0x14ec00680110026 0x32de16787328a77)))) (q (q (q (w 0x32e6008801303c9 0xdca65dc2a9164d 0xa2619f89a10512 0xdca4d0c6710d45) (w 0x15c0ac4cbd855a 0x17a65fcb7b0646 0x59c0b280e501d2 0x39623385dc80bf)) (q (w 0x137c660cc8b08a9 0x331607a86329987 0x2782663c1470985 0x32da314c9d90c52) (w 0x332619283230696 0x332e1a382cf0639 0x333615c82bf196d 0xbea667c2d9063d))) (q (q (w 0x334616c8b01005a 0x844669ccb705f5 0x128c0864cd5805a 0x126c1dc89e899af) (w 0x318e5dd8c6293d3 0x322265fc4bb197d 0xb642fe4c898052 0x182408682fb1946)) (q (w 0x50c6654cd98946 0x336e15087409997 0xdca66ec10305f5 0x253412a4cdf862e) (w 0x1254514494d9672 0x3c128810d0a5e 0xd1430485fd129a 0xbec113820f0422))))) (q (q (q (q (w 0x25361a0833f180a 0x2aa62598aa90c25 0x33642f38aed0f65 0x13541bc86090332) (w 0x36435d81550f62 0xc9c17d894d064a 0xd143e083430f06 0x301411382230422)) (q (w 0x253617c8341067e 0x311a66cc55b14d5 0x25364a68ce185b2 0x277a671c3490641) (w 0x1d92672c05500b2 0x1d92673c0ff020a 0x343bb80110026 0x123c0c24ce98eee))) (q (q (w 0x28ce519861e99d7 0x4c008800d0e25 0x15145ed489b9136 0x4c43338989134a) (w 0x262603d842911ee 0x79a5bdc24316f5 0x1f3a676c013001a 0x21640098011001a)) (q (w 0x33be2ff86c090b3 0x17fc43e4cf18d8a 0x23dc08e879299e7 0x17fc40e4cf58306) (w 0x8ec38288fa99ef 0x33e60f282f88e0b 0x1ccc0098011001a 0x1bd44aa88fa99f7)))) (q (q (q (w 0x109c18f85150f8e 0x79c00a87db00fa 0x44006889b10b2 0x6642fc87330026) (w 0x182440384c70a42 0x170c31089a306ea 0xaec2d485c70b56 0x29a41b98295058a)) (q (w 0x170e4d18cfa8a2b 0x201e28a835306ae 0x12ac0eb81011905 0x33fe08e879899fb) (w 0xe5422180a919f9 0x111421985ad077a 0x185c2f685f70b96 0xd14005800f0c12))) (q (q (w 0x156c1bc81fb06b2 0x2a640382c10a2a 0x75a219c5ed0c11 0xb0428a837906b2) (w 0x8ec4e64cfd900e 0x21541e68876939b 0x16c0c689dc9a03 0x309424d4d038012)) (q (w 0x11cc68181f1020e 0x1042612c1fb0e86 0x17fc4544d038a9a 0x320a683c8b31a0b) (w 0xffc61281890316 0x2e0c129844f0956 0x17dc2e585ad077a 0x33f42d586090c2e))))))))) (q (q (q (q (q (q (q (q (w 0xde42d48357068a 0x10cc05482c10a2a 0xe52054c8070ab6 0x172c227c3bd0886) (w 0x7ec28a86170bee 0x1824403855b0582 0x2a6403855b0152 0x2a430486171961)) (q (w 0x201c160855b06f2 0x147c30d40a98a2a 0x15042fb84448a2b 0x28aa28ac5cb0a2a) (w 0xd1418f4617879a 0x28ae2d68072900f 0x2e0e30086031159 0x1f6a612c07d10c1))) (q (q (w 0x32c60088013001a 0x33f60db81b30e79 0x342609381310f05 0x1da43d380f71025) (w 0x68c0d387529a17 0xa0c47588f69a1b 0x32c64448cb09a1f 0x44009800d0d81)) (q (w 0xd4c1ba4d11912e 0x2fce0098bf29a27 0x1b3e14186cf081d 0x8ec3ac80790f75) (w 0x345e03c8d0e9a2b 0x130268cc23b0356 0x346e2338a2513d2 0x347622a808711b5)))) (q (q (q (w 0x2e4a68fc0870825 0x34861428281007e 0x1dd2691c29f06d9 0x42c4334d25834a) (w 0x87c2ab4d278c06 0x21c42a4d298a8e 0x34b604389149a57 0xb342f586950e45)) (q (w 0xf3445442e785ce 0x1a56208840f073a 0x275e4eb88bf1071 0x1ee2697c57f18a5) (w 0x1782698c779034a 0x15e412a4d3385b2 0xae41bb4d358406 0x1ff63fe84b49a6f))) (q (q (w 0x34e609880790305 0x1eba68bc23b1a2d 0x135c35b4d3b80f2 0x2a4619b8a909a7b) (w 0x90269fcb3d0e45 0xbac390403f807e 0x18441b584db09ae 0x1af2120c57f13b2)) (q (w 0x17aa390c4db09ae 0x184426b82eb1a7e 0x1c5c49187310a32 0x10e22dcc5b90e3a) (w 0xfc14244398bce 0x136c69e403f8502 0xa0c00c820c8e2f 0x10b428d40198502))))) (q (q (q (q (w 0x34fe04387ae9a7b 0x26fa6a0c20f0fa5 0x133426d84d7084a 0x248c4ec89e11a7a) (w 0x1ab43578731134a 0x624dfc36d0d52 0x219a00cc62f0ce6 0x2540c94d3d935e)) (q (w 0xb6c53a85e49a87 0x3516266851894eb 0x1aa26a3c1310f5d 0x4e44ff4ac99592) (w 0x352e09686269a93 0x1e422c5c66f0b15 0x1c8c2f54d4d823a 0x45c5b78a0a9a9f))) (q (q (w 0x25d608b897496df 0x1dc26a8c2a717b5 0x35563a78d538376 0x1dc26abc5e7179d) (w 0x120c2374d598362 0x159425a446f8bca 0x26145544d5b8c2a 0xd543e94aa98e62)) (q (w 0x21c46ab886e9abb 0x355e2d685b1181e 0x61a6aec3511ab9 0x357e18981879276) (w 0x35126b0c1a30ee1 0x2d344374d45885e 0x16cc2d888711816 0x31dc34f4d638b5a)))) (q (q (q (w 0xcd408e84df0622 0x4c42668af49acb 0x1e440cd87709acf 0x1d3c0de87709ad3) (w 0xd6c1ae87d29ad7 0x28ee36f8a3a9adb 0x45c09884c310c9 0x35c62678b349adf)) (q (w 0x303a4fec27713f9 0x129c57e4d738bda 0x35cc4fe8a789aeb 0x35de2f6861e93fb) (w 0x35e634f84cf18ed 0x26f26bdc3570fa5 0x842e54d7d8afa 0x149c4fb84010806))) (q (q (w 0x21c43a781cb0896 0x21ac14a829f053a 0x36060e7874e9aff 0x27da6a5c1291a95) (w 0x133430944e789ce 0x361627e89f69b07 0x15442194d878a4e 0x35ee1a98d7a9b13)) (q (w 0x21426c5c2950509 0x36361e483df17da 0xe341c789b1159d 0x20c03f86309b1f) (w 0x16ec1da85569b23 0x155e13182670b7a 0xa7c6c9c5a910e1 0x1d3c0e88afc9b2b)))))) (q (q (q (q (q (w 0x21ac14f829d10e2 0x72c225852695fb 0x35dc27f87909b2f 0x3ba6ccc327065a) (w 0xff406a86250bf2 0x27dc253817907fe 0x1e4427f81c71b0e 0x3564358327065a)) (q (w 0x2aa20bcc8eb0505 0x1ff2312c4cd0262 0x253c3124d9b879a 0x356c18946258262) (w 0x1aa434c89330e62 0xf3453e4d5b8d4e 0x109459286ae9b3b 0x90459287369b3f))) (q (q (w 0xdac58885b90aa6 0x21bc212857f1b3e 0x16b42d8886d10e2 0xcbc3e888691082) (w 0x6b42e6881310ea 0x1ebc2d9885110ce 0x2e8c14c82808483 0xb8409681290a5a)) (q (w 0x234c34c830f0626 0x15b22dcc23b065e 0x8ec2bf8c51137e 0xa7c1b686a70e76) (w 0x16bc43749bf865e 0x21042d58871137e 0x6b4409887510d2 0x9043fd88670f5e)))) (q (q (q (w 0x11dc06882e6964b 0x1cc418884b30c26 0x23dc3318939130a 0xa1a628c4cd0262) (w 0x19844698185151a 0xdac48886a70592 0x172a488c1ad065e 0x12aa546c6091afa)) (q (w 0x113c6beca8d0ab2 0x28b44358117142e 0x21b448885b90e5e 0xa5414b874f1856) (w 0x21bc11d89b91376 0x219443488410b52 0x2c94428808718a2 0x1ebc0d682410ff6))) (q (q (w 0x219c43a832f0b9a 0x131c6b745b99026 0x248c0c18d8d08aa 0x1abc437866112fe) (w 0x10941b688e50d4e 0x21942dc8871053e 0x2c94428808718a2 0x1ebc0d682410ff6)) (q (w 0x219c43a832f0b9a 0x8ec18742419026 0xb0c15e87d28b73 0xa544dc807d0e9e) (w 0x137c20589289223 0x70c2a587910ade 0x1cec3a781930502 0x1d403e811711a6))))) (q (q (q (q (w 0xdb44dc8b570d4e 0x102e11d832f10ce 0x120c2ad8be91519 0x1cc418782c914e6) (w 0x24a635386a90d32 0x6440c980891499 0x1ff408b8a0b0386 0x204c43284cd079a)) (q (w 0x33459f49bb90ce 0xf9a066c313061e 0x130c0698443009a 0x4f40e18a171afa) (w 0x145c26384df0f22 0x1a7c34c89230e5e 0x24a41b589bb019a 0xa7414c82970e9e))) (q (q (w 0x21bc11d89110816 0x29dc3fd885110da 0x16b42d58c2b0b52 0x21d4197886710d2) (w 0x26bc12085cd1026 0x4e464d404d90ce 0x32040e18c8d0326 0x1d3c212857f012a)) (q (w 0x16c46b1885110de 0x204c43a88670b66 0x90602688710482 0x21bc2d78d9f10a1) (w 0x1fec14f836d137e 0x219c43488410482 0x21c44098875065e 0x13643389af009a)))) (q (q (q (w 0x90643985ff10d9 0x30e2026c82b009a 0xc421f3cbe105e2 0x198434c88cb11de) (w 0x102e098836d0d4e 0x2cc2477cd4118d1 0x1402488c4330786 0x24a62198d770786)) (q (w 0x2c4c4ddc3c30abd 0x17d616985f4945b 0x1b3a2c7c7110b1d 0x2a144bc46cf879a) (w 0xdb4353899d0d32 0x131c2be8a788e23 0x10cc2a889490b76 0x1ab42ff89a510e6))) (q (q (w 0x24a44ce4a8586da 0x21b429787109627 0x2a82592c3270e23 0x17b46c78d7709ea) (w 0x1c441968791133a 0xa7c435886d0a5e 0x2cc6437823b10e2 0x1e425f4c9cf0add)) (q (w 0x2a14193832d1626 0x1fec438886d053e 0x204c43585b10b52 0x1e942be8b22950b) (w 0x10cc55085510786 0x83c63485ed1b1e 0x21c44358d6d06b6 0x47464787ae9627))))))) (q (q (q (q (q (q (w 0x115437a863d0622 0x35cc4fe82c9098e 0x2c4c3c8899d0bda 0x21b41018813064e) (w 0x13454285b310a2 0x16b4438882b10ce 0x26946c48a529627 0x15f426384550dde)) (q (w 0x2c4c1208c2d1aee 0x16b42d9887110a2 0x2672589c04d10ce 0x31466b6855b0866) (w 0x29e449184c70a2d 0xd7c187859b0d3e 0xc9c4bc85f50592 0xa7c4388c51133a))) (q (q (w 0x8ec436852f0e22 0x21bc4098b130ff6 0x20ac433804d150a 0x17042194711864e) (w 0x21b4598899d185a 0x2c4c3fd87111026 0x1344158867150a 0x1364158867135e)) (q (w 0x23da388c6851621 0x7446c349af810e 0x1d3c4288a85887a 0x4c40c18d39010e) (w 0x13545544b1390d6 0xc443c882c918a3 0x2cd2647c1311626 0x1e4443985d509aa)))) (q (q (q (w 0x4c45898c8f0622 0x2db61708b6c9627 0x21c43a782a713c1 0x106c4fb843f0882) (w 0x13543c881c71b0e 0x21ac3568d5b134a 0x1e447d443f865e 0x744232874f15fa)) (q (w 0x1e4427589170982 0x1a641898117023a 0x2bf611d886b11a6 0x594309847d05cd) (w 0x1974398831100c2 0x135435386a90d32 0x21ac2cc89f688fb 0x16a42978a80991f))) (q (q (w 0x21ac6c78aa09503 0x83c6344d418bda 0x64c0e5874e9ab7 0x26e408b807500fa) (w 0x2d5a6b1c32f16ae 0x23da6a3cd631a8e 0x4c404383131276 0x8ec6a38d7f0f5e)) (q (w 0x16a43fd885110de 0x351e19785ad0b56 0x28e46b6c5430b75 0x1a9c356873b134a) (w 0x27da6b7c57f1622 0xa9c3a78d7382e6 0x15fc54987911ade 0x21b4428886f079a))))) (q (q (q (q (w 0x21c443585b30b62 0x12bc21f4d7d9a8e 0x21b44378d6f13b2 0x2c4c3d787310b5e) (w 0x1984354832f1266 0xa7c58886a70d32 0x351c4388d7d0ff6 0x1e44505847c887f)) (q (w 0x149c0e3847d8ee2 0x27da257c8651026 0x1f43a78d6f8882 0x106c54d8547050a) (w 0x234c197886b095e 0x21b42ff8b110d4e 0x21946a38871053e 0x204c415804d10ea))) (q (q (w 0x27dc27e847c895f 0x12bc432881310d6 0x10fc428886d0bfe 0x1a644998b130f5e) (w 0x2c4435386a90cc2 0x21c46be87fb053e 0xcbc02688651a8e 0x10fe415881310ea)) (q (w 0x1a9c2a5873b1a5d 0xa7c11d8b110e22 0x1fec438886d10de 0x11f62d985ab0b5e) (w 0xcbc6b18d3f1371 0xcbc57e899c895f 0x81407882fe89fb 0x1a2c31d8287030a)))) (q (q (q (w 0xb24187869d0d3e 0x1cbc546855b14e6 0x1d3c043844b09fa 0xa546bf829d0f5e) (w 0x21b4437823b095e 0x1342d685a90ff6 0x11f4428843f065e 0x112e409882b10ea)) (q (w 0x18cc20f8b0d0825 0x31c10485470a9a 0x21c48c8183050a 0x151c142441f853e) (w 0xa7c03e8d5109fb 0x35bc27385268e23 0x1c443a781cb151b 0x25fc4d2841f0f5e))) (q (q (w 0x1ab411c866111a6 0xa7c58884af0d4e 0x15842d887fb10da 0xcbc3e8886b1082) (w 0x107e23e8851095a 0xc4406485cf05cd 0x72c3d7811d1482 0x10a429384e30e9e)) (q (w 0x11e41f8841b076a 0x18444f085bb098e 0x1a6439889a513b2 0x1a9c35486ad0cc2) (w 0x144443488411622 0x11f442884ad065e 0x10fc20f886f0afe 0x21d4409882b009a)))))) (q (q (q (q (q (w 0x1e4223ec44b10e2 0x45c08e891703a2 0x276416484c70622 0x1a644ce87311aae) (w 0x21b443586a70d52 0x32434882cc895f 0x474520862f0622 0x7443b8879116ba)) (q (w 0xcbc02687d110d2 0x1a64330882b1026 0x1a466b7852689c7 0x184459e84791a9d) (w 0x138c3978b5d13b2 0x1f4443484af0bfe 0x107c437857f065e 0xa8c15288751026))) (q (q (w 0x1dc414f87fb10da 0x1d3c435843f151a 0x21c4415847d054e 0x1eba20fc04d0896) (w 0x1d3c546841f0396 0x112c438847d054e 0x134415886b087e 0x16c46a08240883f)) (q (w 0xc4a120c5ad0406 0x21c3d780d516de 0x255431e88fb00ea 0x21cc295856f0e16) (w 0x21bc54083cd0476 0x16a4647885110da 0x107c026882b0b56 0x250a06ac81310ca)))) (q (q (q (w 0x72c4e98691088e 0x1c443a789af0f5e 0x1ab433088d3134a 0x10fe435836d0d4e) (w 0x21b421f8d991339 0x2cc221fc5af10a2 0x111e437823b164a 0x1fec06a8871087e)) (q (w 0x13441588130482 0x2fa206ac865083e 0x26bc43986630a56 0x21444368a81079a) (w 0x1ebc2d58c8f0476 0x36546bf887110de 0x35412087fb053e 0x134415881310ca))) (q (q (w 0x1c2c2b740d5883e 0x14ac57d83c91002 0x8ec19388730bee 0x21bc3108a790c36) (w 0x16a464787fb10da 0x90627488130b5a 0x26942be8d890b75 0xdb44ce86ad14f2)) (q (w 0x2bfc2cf88ee887f 0x286431085f70bf2 0x21b421f83271b32 0x20ac40985b30b62) (w 0x354120887109d2 0x2bea225c04d083e 0x286431085f70ae6 0x10fc27483271b32))))) (q (q (q (q (w 0x13a4415881310da 0x107c06a824110e2 0x112c3fd8447009a 0x13441588130482) (w 0x186a120c0d5083e 0x323c28a843f8c0e 0x26744fe8d76888f 0x1fec54681d110da)) (q (w 0x21c4153829f0e9e 0x13a41208295088e 0x134415886b01aa 0x11146c340d5883e) (w 0x1a446aa41d189f2 0x20aa120c19910d6 0x30d46c3441f9aa6 0x20ac120804c888b))) (q (q (w 0x13e4222424181aa 0x6ec0d8874f0f22 0x13443582410ee2 0x13606a882b0332) (w 0x3562668a1d1a71 0xdd41bc82bf1ab9 0xad45394241809a 0xde415f8d7a888b)) (q (w 0x146a223c04d06ea 0x93457b444b91b6 0x9b6136817688f3 0xc84192826b06c9) (w 0x18b432b813488fb 0x6144758286895f 0x145c24688d889c7 0x33ac208448d9492)))) (q (q (q (w 0x1bd4375866b12fe 0x268419e44f98a36 0x14ae21788b88a2b 0x1e3a2b9c0791231) (w 0xa742b9461b8676 0x1d34212875a8ae7 0x47c50f46919816 0x1f460418b588e23)) (q (w 0x146c266842710a5 0xf0c25547fb8a2e 0x1b3a434c609090a 0x43417f46cf80fa) (w 0x236618281ee90e7 0x3dc475c0870309 0x245e30088ac91df 0x2a824d0c01119d9))) (q (q (w 0x18e42dd49d38bda 0xaf4161873293fb 0x1d7453888b69433 0x1c462678710943f) (w 0x26e2540c8a317e5 0x32ca546c29d00fa 0x15d45734a9b869a 0xa7c537457580b2)) (q (w 0x20a403e874894df 0x29bc378845495cf 0x11543788a5295ef 0x10941d5845495f7) (w 0x2bf61e68a448757 0x2bfe3af84cd0ea1 0x239a586cc550f81 0x2e02492c455124a)))))))) (q (q (q (q (q (q (q (w 0x136435e4a3b9476 0x131c28c44dd89ba 0x1236098848c9627 0x1232592c42716d1) (w 0x1d4a598c75115fe 0x1fa41424a8b9516 0xdb413f831296d3 0x16ea13fc6af0d3e)) (q (w 0x7ac2374b6f934a 0x2fce65b8a7297d3 0x566004800b02b1 0x302e0088cb719c5) (w 0x31560aa81530f9d 0x33e2647c29d1a2d 0x13342464cb383d2 0xbae175861099c7))) (q (q (w 0x33c31686570265 0x4ce1e68798819f 0x18b642e857f10bd 0x195e4ce891710d9) (w 0x1ba248bc4f50c41 0x2676008800d0026 0x1cb2676c1b90f1d 0x133443f4225844a)) (q (w 0x17c4304472d916a 0x35060d0878a9a7f 0x1e2a3e1c23b0f85 0x9a44d04d47899e) (w 0x1eb45ec87b89a9f 0x354e08e81829aa3 0x2ac61e6811f1561 0x207c3dd8d390eb1)))) (q (q (q (w 0x21c0d08cf49aab 0x205442987b10f26 0x2074601874699eb 0xd5c1a9853a9807) (w 0x60c6a887ae8a77 0x1bd4375866b12fe 0x336e66d87bc9aa3 0x33d26abc2f50bbd)) (q (w 0x8ec4584d639702 0x23dc3e04d6f9042 0x8ec4e84d7d904a 0x7f416349d18dea) (w 0x21c3d34d7f83f2 0x8ec4e04d899022 0x2ea65d488209383 0x363642f82a10e99))) (q (q (w 0x1e226c7c1a11481 0x47439f4d639ac6 0x36565f282a10e8e 0x7c26a6cd4d1025) (w 0x355443f4d9987c6 0x36861a08d369aab 0x3526d1cc6b06e9 0x6fc41c40d58356)) (q (w 0x69c3b54da58efa 0x6b46224da7835a 0x23d403c88da988b 0x236e30088b70eba) (w 0x4c008800d0fad 0x36a630187b88faf 0x6843b04dab8f5e 0x315e62b8dad834e))))) (q (q (q (q (w 0x28f24cec89f1339 0x28fa6d7c8ef084a 0x1da40438425023a 0x36c63b0877d0ede) (w 0x36ce42d85ff10c1 0x1f5a6dac1cf0d21 0x17fc41a47d790f6 0x1d840de873e90f7)) (q (w 0x36246b14cfd99fa 0x2f8c5134d638f4e 0x137c4314db78ede 0x1e40c24db98f1e) (w 0x36f630187569b77 0x36fe432860310f9 0x36bc45c84df0f35 0x370628b8db11b72))) (q (q (w 0x1cf26e1c0f71b75 0xde26e2ca2700f2 0x372615f8dc7839e 0x19ac3988d831af9) (w 0x29aa6bec6f50dda 0x7e4111822b1602 0x373601a81109b97 0x1cf2650c1ab1941)) (q (w 0x373e6508741034e 0x21d46e8c603115d 0xd8c1778bc89ba7 0x375e4c78c689bab) (w 0x3766431862d0c29 0x376e0c186df1899 0xdd4503835110b1 0x29dc3994ddd839e)))) (q (q (q (w 0x2dda6efcc2b14e6 0x3704348899d039e 0x9f44d18ddf0f7a 0xd541b94de18a36) (w 0x37026f1c2bb0f2e 0x281c6f187bd1b6a 0x180c42d84251bc2 0x137c24586570a36)) (q (w 0x6146ee8bd69b6b 0x36de3d68db701ee 0x19ac6db88ef1b51 0x36d66da8db78dea) (w 0x23726e0c9a30e65 0x37041aa83730572 0x2a026eeca7305a6 0x73c1ba835506a2))) (q (q (w 0x37743df80f711b6 0x1e5c301860104fa 0x36d426f86030b56 0x2264629881891b7) (w 0x19e41c481e30a6e 0xe541d783a50d7e 0xdec1698dc103fe 0x115c232849114e6)) (q (w 0x130c26083df07aa 0x180c300840904fa 0x22cc0f18d2e8713 0x22dc5a785af0df2) (w 0x78e411884d0fd6 0x45c04185ab0712 0x180407b8a27030a 0x1cec30187b90c06)))))) (q (q (q (q (q (w 0x1bd4375866b0dae 0x135c26388db0a36 0x368a1c4cdb509b6 0xe960cc8c57034e) (w 0x36dc28b43898712 0x73c50343df8712 0x1d5c16987330cf3 0x78c4d18a73133e)) (q (w 0x9f430086030b56 0x289c0c280790106 0x1cec37a866b01ee 0xf7c1c485170dd6) (w 0x78e6e883a51b52 0xe261aa83510fad 0xdd21d2c4cd1b7d 0x2cc43c981cf0712))) (q (q (w 0x1e440e848d1b1e 0x145c37a866b030a 0x180c07b848b074a 0x180c45781a703c6) (w 0x1d5c21384f883c7 0xd8c5758bd710b6 0x7e430182c106e6 0x1a44225438983ee)) (q (w 0x37244e143a597ae 0xe9436bc2bf07bf 0xe260fb81f90712 0x22a437cc2a11951) (w 0x180c0d388ab0eae 0x7dc0fc86d70b5e 0x69c1c4860b0b56 0xe2630581e301ee)))) (q (q (q (w 0x2bfc39686f91101 0x201236bc60b099a 0x1ccc4bc480586b2 0x35dc51983530a76) (w 0x17b443488db8bda 0x122c2888657112e 0x22aa0f1c1e30c06 0x69c054885b1b5e)) (q (w 0x270e1c48dd10c06 0x2d8c598c55d0955 0x195c2978ca98866 0x78c6e889c30b5e) (w 0x78e24585110712 0xb7451485790f45 0x4340078ad701b2 0xb7616c8cd105f6))) (q (q (w 0x122c13e81e30cae 0x12ac29d8b6283c7 0x10cc43483c31aee 0x245c0eb43898bda) (w 0xdd41b982b904e6 0x1e8e0138a008a77 0x131248bc601116d 0x43456b89c381b2)) (q (w 0x368e17c82fb0422 0x1794108846d0219 0x1e426d7c2f905f6 0xaec6b2837306aa) (w 0x36d63e988751026 0x118c1ca86071655 0xd540eb8541094a 0x2cae15d8a0706e6))))) (q (q (q (q (w 0x36d407285410e66 0x144453982c905a6 0x12f26dbc5a90a5e 0x15dc2eb85db10d2) (w 0x37461e48bdc8baf 0x9a413985d70af6 0x21c3c88d5d06e6 0x204c42888711aca)) (q (w 0x69c28887d310ea 0x129401c4ddd8592 0x3c457a841b0176 0xae4033804f13ba) (w 0x5ac0eb8157186e 0x131425e8117098e 0x29ec0f94de18a22 0x1ccc5038de107c6))) (q (q (w 0xb6c6ee84671332 0x78c6db8a7305a6 0x27726eec27d034e 0x378617f849b0062) (w 0x2f8a6f1c27d0b69 0x37960c28181010e 0x78c6db8ddd1bc5 0x103a6eec27d034e)) (q (w 0xb24213830f0d36 0x21bc6d7874f0476 0xf24233881310a2 0x5c45eb84c30982) (w 0xc9c1b18aeb02d2 0x16a41bc83730a5e 0x1a6e0fb81f90582 0x2bae6d785771b45)))) (q (q (q (w 0x119462e8b310c11 0x131c6a885189663 0x374426284bd022e 0x21c0d385111662) (w 0x2bac0f18851084a 0x78c6ee869b10e2 0xa846c0837895d7 0x15fc4728c81052a)) (q (w 0x21c2128aeb10de 0x21d4409885110e2 0x377434d81a70a22 0x36645104aeb83c6) (w 0x3784078810b0206 0x2bac6f18a2188ce 0x78c0d38ddd0d36 0x1e421788e495d7))) (q (q (w 0x73c1b9874f052a 0x359450387911aba 0x29cc16482d30e66 0x2392598c86b04fa) (w 0x320603c842f0542 0x1d3c120c1cf0481 0xb246b287911902 0x21bc2978b311b5e)) (q (w 0x21d440988710b5e 0xae405d4b318b56 0x230c024804f0072 0x5ac0ab8c3703ae) (w 0x27ac23389df097a 0x281c16d84a508c6 0x119c4cc8b8f0e66 0x14442d7852f1722))))))) (q (q (q (q (q (q (w 0xdcc15f81d682af 0x7dc0fc836306ea 0x5ac0b683749723 0x27ac23389df097a) (w 0x14bc5b184a51722 0x55c23389990b5e 0x69c2888aeb1662 0x364c437415783c6)) (q (w 0x26143758c4d08aa 0x13344d786630cc2 0x21d440988510262 0x12942af49eb90ca) (w 0x232c67a4aeb8c12 0x145c37a866b1ac6 0x3c41d281cf134e 0x281c5758c5d1bc2))) (q (q (w 0x268c53982d30e66 0x2cc62d4851104fa 0x15ec13b827306e5 0x2cc44f5424b8496) (w 0x2cc60d381e302ae 0x101c4cd800907d5 0x313c2e2850905fe 0xd5413a8277092a)) (q (w 0xaec62e83730c12 0x11ac4d18ddf14e6 0x2cac2ee43eb8b6a 0x268c2888c2b1bbe) (w 0x2cc428883eb0b6a 0x78c0ab89eb04fa 0x30ac2f24b2b834e 0x3c424a83a51663)))) (q (q (q (w 0xb042ad822e9aa3 0xbdc2528037074a 0x3546078810b1aa2 0x89c6b1cc5d0c11) (w 0x360617d82ff1bc2 0x14445c88dc91aa2 0xafc6e38b909aa3 0x27ac6a88b2a9b27)) (q (w 0x27ae0ab81e3034e 0x13340d38a1d1195 0x248c6a2874e9657 0x1e4434f88710cf2) (w 0x1ccc6b287c31b6a 0x3c417d82c905a6 0x204c2d7886f1656 0x69c432887510d6))) (q (q (w 0x2bfc36b852a9aa3 0x1d62295c51b0a2e 0x1e43a887470f86 0x1bd4335863d030a) (w 0x4c4442452b8a56 0x60430986d7904a 0x1bd4376866b0e62 0xdcc4d383270a2e)) (q (w 0x179c29582b90cf2 0x2bac16482d30e66 0x144413e85ab14e6 0x368e4d185af01e2) (w 0x368a6d7c27d14e5 0x55c4f58d51034e 0x16ac5754da383c6 0xbfc4cd89f318ba))))) (q (q (q (q (w 0x9f46a88da305f6 0x35464f5815703c6 0x219443a8b2b1025 0x368e24a85e49657) (w 0x14aa6dac5af0a5e 0x16bc6da82c90b56 0x69c0788b2b01e2 0x364c4f5815703c6)) (q (w 0x1d3a295c5111aa2 0x219443a881301aa 0x126c20b805a81ab 0x2f845858c5d07ae) (w 0x5a406a81fb0b56 0x25bc1bc837302de 0xbfc16d82110446 0x364c129852b05f6))) (q (q (w 0x144413e85af1722 0x7dc4f5815703c6 0x2b3450140d59aa2 0x28a437a85790cd6) (w 0x269c07884950a2e 0xb7451083730686 0x14442d78b2d196a 0x2a7a0abc2d905f6)) (q (w 0x14bc51482dd08ce 0x55e16c815705f6 0x3560d3827d01aa 0x2baa129c5a915d5) (w 0xdcc30486570b8e 0x36c16f82ef05e2 0x29aa16ec0d51b5e 0x109c3ae452b9946)))) (q (q (q (w 0x171c1b949eb90c2 0x26b400582df05de 0xbfc29583e704fa 0x36e2295c9a305f6) (w 0x2cae28b851b084a 0x2e46412823b1169 0xb7606a82dd0a55 0x7e4634822714d5)) (q (w 0x2fca16ec2dd01aa 0x9f4295c9a31756 0x10942254bf385ba 0x21446d7c0871aa3) (w 0xb3c5814db590e2 0x32dc6668b269607 0xbe44b18c649b73 0x362c1b94c659b72))) (q (q (w 0x75c37a834312aa 0x2f5c3488ac70a36 0x29aa6c5c51104fa 0x29cc1678db99376) (w 0x3545f9827d1ba3 0x7e466c4bf385ba 0x377e2ff88aa9bbb 0x23ac6d94de7916e)) (q (w 0x379c59586f50cd6 0x322c28b4b2b81e2 0x22cc3ce8c8b89be 0x322c3cb4de99176) (w 0x37a42ff88af1152 0xd0c59585af1bce 0x30e41b982ff064e 0x37740fd81f91b96)))))) (q (q (q (q (q (w 0x69c06a82dd17e6 0x1bac2138c1281ab 0xb762ff88ae83f7 0x562595c0871381) (w 0x3525f9c16b0972 0x1c443c74c138152 0x23a6474842510a6 0x14ee6bd853b0fa5)) (q (w 0x21c6c4813110a5 0x236a645c1850302 0x23a44a885b51442 0x1bac28b851b098e) (w 0xe944028de50cc2 0x236e078827d1b6a 0x14bc2fa8ca90a75 0x1e441ac89288a77))) (q (q (w 0x21ac29d88650e22 0x17b4072453b8a22 0x298e5318c309443 0x35ee2f68a9f0bb9) (w 0x37a63cb871110f9 0x14bc29d8a211af5 0x14ee07888db0b5e 0x35460981e3034e)) (q (w 0x28861ab8a5491b7 0x2f8252acc5d17c1 0x304c17f8deb8bda 0xdca46dc8db01aa) (w 0x37b617c8a730446 0x1bac28b88e90a35 0xe9464588050cc2 0x94c17882de91d3)))) (q (q (q (w 0x125425e425394e6 0x145c26382531b32 0x20146f286610dd6 0x42c08183a511d2) (w 0x94a474c27d01e2 0x23a46c08de115ae 0x195c13e85b504fa 0x236c60980d5034e)) (q (w 0x2bac2fc82de84a7 0x26340f248e994e6 0x220c388879c9b33 0x12246cc8de90bfe) (w 0x2f84111837306b2 0x125447481f918d2 0x23a6078810b0206 0x1e746bccd790b71))) (q (q (w 0x21f26ccc8231106 0x17fc40e87971af2 0xc9c1ac8d071b32 0x266c4a3822306e6) (w 0x317416f89f301be 0xb245f08b0b0bf2 0x195c47482fb05fe 0x9f40d389a30b5e)) (q (w 0x3046608881491d3 0x35446d88e904a5 0x33440f342539826 0x16d42bc8a2915ae) (w 0x333c16c832100aa 0x79a46dc27d068a 0x2b5c55c837717e6 0x954514826f04d2))))) (q (q (q (q (w 0x15446d85af0a5e 0x9f416c8ccf0642 0x35412983451826 0x33240b58ab884ab) (w 0x32dc0eb826904e6 0x8141118d8a84df 0xdde17d82ff199a 0xafc666821518c9)) (q (w 0x36d41d2810b0206 0x9f41b9837701e2 0x32da1bbc34512c2 0x30f417d82ff0446) (w 0xdda1d2c34512c2 0x94c60981e3034e 0x319413741e381aa 0xdd41b9896114e6))) (q (q (w 0x17fc3ab426f868a 0xdde6f38a1f14e2 0x236e1a289610a01 0x236c55c857d06ed) (w 0x9bc15f81d7094a 0x2c0c288810b0206 0xdcc14a83750b5e 0x140455c426f868a)) (q (w 0x333413981d7094a 0x195c13782fb074a 0x2584288837306ea 0x304c12a827d068a) (w 0x3540f18253034e 0x1a7a0f1cda901ab 0x31ac2dc878318f2 0xb4c6368373064e)))) (q (q (q (w 0x1eec13e8a730592 0x35f43fd42538b52 0x2f5c3d883270bce 0x1a6c1b986090e82) (w 0x94c160855b1b26 0x78c3e087a70a22 0x78e06a8c4701aa 0xa5466d8dc70f05)) (q (w 0x1ef42bf89e1160e 0x16fc2a2841084a7 0x1ef43d68cdb17ae 0xe541ee824a84ab) (w 0x3784252810b1716 0x17bc62e8c3b180a 0x364c5758a730be2 0x1ee430187af04aa))) (q (q (w 0x1eec62387b704fa 0x1f043d3851104a6 0x3543d687bd084a 0x1bac377897f134a) (w 0x78c3de84250a36 0x31aa0f1c0d50f5a 0x31aa125c3751b92 0x35428883751b26)) (q (w 0x66462b8ca10e82 0x92a0f1c0d503c6 0x32843a0824b839e 0x16ac0f1425398ae) (w 0x336c538874084ab 0x274428b426f8f7a 0x1e0c16484df066a 0x9bc6c9824b14e6)))))))))) (q (q (w 0x1f04288827d0afe 0x35412a87bd0f4e 0x92c2d787ba8497 0x35412981e301aa) (w 0x92e684831083c7 0x1bd4591863d0f62 0x10943d2851b0afa 0x32a212ac7a70f6e)) (q (w 0x14bc137cd7b07f2 0xb2412a87ad0b5e 0xbe42af832706b2 0x32941e1837305fe) (w 0x17b421989111bd6 0x1ef412987b70a22 0x3543dc8c430152 0x1e383c6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874275668825586860071),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,50180425894263872336332128754988285986),(16,8597119583838905966732),(31,747805852612901954708832616486),(32,827043686533867342118183862342),(38,117660630597718),(46,8117504253868194504717),(47,25942769225118331704186684376394212782683042488326),(48,703177750965524787600633831443),(57,1425454),(73,7933036814230610911367),(84,16980517057),(85,927837191354318991),(86,968389380350853254),(102,6368958896100940945220405467365416),(103,1683603422718953213516427619811334),(105,66498742218955219549765772),(106,7121154834522479779865),(114,1099011914909573335),(145,139104530219195),(153,8633778838071021232156),(160,1094495670428213395),(171,5111768917316884304050936441208863),(172,981871590655615111),(173,4422065477593258662771390460035211),(174,1026944424327389391),(185,123708816728209),(188,1292559484488859662),(191,2170443156859309796560849382588430),(195,1418650926796947470),(232,8892357587952934846621),(241,7121280968850506375193),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(253,13023838208638473871374),(257,1859759),(261,1324083581899038726),(262,1324114368224616454),(266,99517749117062),(274,11678310537),(287,2150183021712667094620374800023562),(288,7896075760540889260118),(293,94906506713487256108621874),(299,1053944578930204810),(300,1053944579064422543),(304,7383693401798483610300883088785451),(310,66497856833793073716871316),(311,76473524235190093030432919),(316,8744666513181148037259),(319,1059696320886729280101571313679),(324,869297544567840935),(358,1378164161628233746),(366,16912449651),(367,1089973376486105234),(371,526983834202693650),(373,14020088505350335438901),(377,1053937981860438159),(397,9335110971468977643707),(452,9335146999166149337256),(465,12027664488512367419398),(466,1139516821147582614),(468,76473524235186243129000075),(469,34155991763780352463994912),(475,15200585535083281694728),(477,7674741838959682371724),(479,1067481219825541326),(483,128104380047494),(487,12175256455500821782538),(488,12175328513094859710474),(489,12175328519691929477130),(495,623980117333627604528285425809),(499,9298249016216135295143),(500,1053963822531436699),(501,2810224688359968344286838835767370844126691496),(508,1139544311690125527),(517,27505460743210812423012383),(518,12322906976431257542726),(527,963875879145185297),(536,125359426773199),(537,16980533480),(539,34155991687194967395319822),(540,133605830336563),(543,139104060514524),(546,1085473625015197864),(547,9335016373882610393174),(549,3579028655864109252622),(551,1085492868750647441),(553,1080987069898670224),(554,12987016787981905813536),(559,12470512451469814947858),(561,133605831139541),(567,8966135553199758000274),(572,846779546028187787),(574,76169411027718040785748122),(577,133605831123122),(580,134706416558269),(582,29319845736439718850330655),(599,1825580289944514897476308764278790),(622,123314123386407213708361757),(625,14206428078128464511811598),(626,1026944424931451080),(627,125359426871515),(630,1139536064883155144),(631,1026942225773822109),(636,29319661219454985995280398),(638,11142306355109513519118),(640,1139536064882999453),(644,1135030266232520860),(645,1585329197751205905),(646,9298172442926029996188),(650,2515266397298923014271456770277404),(654,309519165923789313518227161105),(661,1085473625619153064),(662,34458075442046894512341010),(663,1917155),(664,1982691),(666,1008911880251637793),(669,2821375061955525818753188476504321858285600799),(670,131957033336999),(671,1135039063399415980),(683,111234457569241792030023720),(687,131957033337000),(697,19647258389713345988182033),(698,130305953980587),(707,70730278001249820706291850),(709,2271899778577775211286597128749090),(710,13429788191944845393964),(711,2515296122368525333366585419956258),(720,1080959577744744497),(721,1080994218401956011),(722,1135037413930401964),(723,76170997623370205348618379),(732,11585037196439035723823),(737,12081004712),(740,9335115476167445512380),(747,73450914533743641266667699),(757,1675403390463148084),(762,139104530219189),(765,9335156008563756302517),(766,138554908754100),(770,224308023312470),(775,8412728721890547925152),(779,264946977058585753522872246294),(781,7600761188634916823101),(786,8458542304514273450104985848602655),(787,14351864145614343323654),(788,37783101309053563100954672),(789,14499438098204019736582),(790,8855491110951476633678),(791,14315123789751604543522),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,1878104952422088730),(796,3023169),(797,3514655),(798,3547451),(799,309519165923766794971811274812),(802,3318025),(803,3219725),(805,3481873),(806,3547409),(809,3449113),(810,3547417),(811,1982678),(814,3416349),(815,3547421),(816,3383583),(820,932333094467485835),(821,3547423),(822,14499591230488700059682),(823,14647165183078376472610),(824,14794739135668052885538),(825,3186983),(826,11031603344631304355874),(827,788217906391629963),(828,106114483200145),(831,3350823),(832,3219763),(833,289712427268365146958739079202),(834,1445681871819456550),(837,3481903),(839,10671579283),(840,1080977169931051089),(841,14647165200672710262850),(842,100953939423923432374001678),(844,3383611),(845,2810224689522941398833411008845219108458512431),(848,309519165923766777377276010522),(850,80273610948675),(856,3547457),(857,3318091),(858,2028448957264014187361744988487686),(859,14942313105852063088706),(860,80273610948709),(861,711649014735487006),(862,15052993570294320398402),(864,80273610948710),(865,3187019),(866,1089951383434608754),(868,34156139369251542462447686),(870,3481935),(871,264946674421302474197661204497),(875,9298140900131283918875),(876,3449175),(878,4169401060405050687502),(879,2842911),(881,3514715),(883,139104530088114),(884,1080944184179867760),(888,3023201),(889,986403780672577675),(891,702641815480746012),(892,37783101309056309665202193),(893,3383655),(894,8412728727934975844506),(897,34156139382775536758947882),(898,32644945066125572801159182),(899,32342381650910976496230442),(904,3579078195460010385430),(905,1053922586415644778),(907,122408351372412926619615298),(908,1139544862318485724),(909,26296350451642499535708185),(912,123315045737123898500644930),(914,2842959),(915,11585118278274758623261),(916,1418702609883955260),(917,37783211994004011390222362),(918,9298212975316300472413),(920,3416445),(921,1026919683100868776),(925,3383659),(929,8412701700842472407194),(930,16308986006),(946,80273610948632),(947,262473514573395310948597170186),(962,1053937981860438171),(963,4169432588349140631569),(977,1094477524929470599),(978,4169450606599229530144),(993,94904624852840169098043423),(995,837749804301860922),(997,864771402066083904),(998,8633918497494601515146),(999,927821796849270862),(1000,1002758937318736161087940681743),(1001,963869287847886934),(1003,981883686357368922),(1005,1008886590141939808),(1006,1053958323832209555),(1008,109411771653769707727052827),(1010,34156139261156903793066016),(1012,1228839),(1014,106115020087453),(1016,1135006073687965820),(1017,8965964399367460831366),(1018,309519165923789313519569469472),(1020,87971601793171),(1022,27808651491857247890653210),(1024,15975150616248928559146),(1025,133055538421906),(1026,139101174210705),(1027,1139516821147631786),(1068,927840490828922958),(1076,134155452784854),(1081,963861590326788230),(1085,12885844032),(1101,1053941280395296874),(1118,8264925050529462878257),(1119,864786795631353905),(1120,12322934001327489499206),(1121,15302631633),(1122,2629919),(1123,125358554357963),(1124,1292568831210160160),(1125,10551947470165694996502),(1126,6420237140058287759494),(1127,19647110820264355939139598),(1128,8264979067335235330075),(1129,3383599),(1130,1585320400517603359),(1131,981886980193509403),(1132,1000285777286411091199117246489),(1134,1080943082252017745),(1135,8855148803293056737310),(1136,9335079442422691348680),(1137,1026937277300465809),(1138,309519165923712734181814820878),(1139,11806425149669892284448),(1141,10551893420373096783894),(1142,8855139778499468304443),(1143,86441406191725022686732313),(1144,11946606631),(1145,12482961466),(1146,1585329197751148561),(1147,10551947470165694996494),(1148,86441775180659589822799886),(1149,11142315338119512449038),(1150,747772005199160331514836926478),(1151,1585329197751590944),(1152,1094477525801844870),(1153,1013406134097330321),(1154,2170465435547780508135207559380998),(1155,118208171557006),(1156,13423141001),(1157,1364608281359892494),(1158,139104596893867),(1159,1445688469694529562),(1160,139104530333873),(1161,1445681871819423758),(1162,14508844000472858901004302),(1163,133057014005847),(1164,19647258394216945615552526),(1165,851266649557827642),(1166,3121505),(1167,963850593868234838),(1168,76168193357941247314985006),(1169,3514721),(1170,279803768724178326555694850080),(1171,309514329630138468605683433504),(1172,1139544311689871517),(1173,132504104542368),(1174,24181431293134594952708110),(1175,1292586425543950368),(1176,3121473),(1177,3383643),(1178,3579082731498653696032),(1179,2842939),(1180,3416379),(1181,2580767),(1182,3121499),(1183,1134987379708313724),(1184,9298028310144358809756),(1185,1139536065151606984),(1186,990912328437964954),(1187,1139531116141191322),(1188,3579082717203525926944),(1189,1139536612692541596),(1190,869298644481982494),(1191,1414228693312036890),(1192,16980418780),(1193,10738720915),(1194,3547439),(1195,869298093920985248),(1196,3481963),(1197,2892119),(1198,1026926830597562528),(1199,14315123807345938333762),(1200,16980418748),(1201,106115422896301),(1202,842270997189091467),(1203,842270997591875723),(1204,1589797059895279630),(1205,986391133402873998),(1206,7084265876919165763648),(1207,82473171107974),(1208,788217356300238987),(1209,842269348257251467),(1210,932341340804661275),(1211,132504104698031),(1212,139104530219186),(1213,19647258394225192422604814),(1214,120407261962387),(1215,3383631),(1216,2892111),(1217,3579028681705249832974),(1218,3416411),(1219,2744607),(1220,2292167328366708793777896890294289),(1221,1085473625686253728),(1222,990912328639307915),(1223,12685058214),(1224,1134992872366907451),(1225,837755299443515453),(1226,8929061886975671803965),(1227,133603280773274),(1228,16309330130),(1229,95668787273862),(1230,1080962878159519856),(1231,837756402579324955),(1232,1026919682631098536),(1233,229),(1234,3481969),(1235,1135030266030686301),(1236,94905289007684416478355482),(1237,8634062630277010899082),(1238,1085495614979235974),(1239,86441553765684210439553055),(1240,133605831188693),(1241,12885614656),(1242,24181431311140196295327758),(1243,11142315338119445266446),(1244,19647258394225192691040270),(1245,16108036264),(1246,1711502556964683836),(1247,20771479611373918284407259527203119136),(1248,32340979549720044529565710),(1249,986403780672282771),(1250,623994624701744420907103101084),(1251,9298244486775166017692),(1252,1715904447336824858),(1253,932333094467453063),(1254,32644945066126123295170586),(1255,3416427),(1257,9335147000265929572564),(1258,16443342985),(1259,8855301942176215605295),(1260,14020088508102268911676),(1261,968389382431228047),(1262,968389382431228038),(1263,1094495120404332698),(1264,13577366650333239574576),(1265,62871522186872349894213771),(1266,7084252354570109820987),(1267,118211594215559),(1268,8412710711340798935190),(1269,8929151952371149709393),(1270,23879015370781403396653070),(1271,125359426822348),(1272,7084401006900703273116),(1273,968389382498336903),(1274,1013430876397363357),(1275,15302664396),(1276,7084387452663326171179),(1277,1090000867967975594),(1278,1445717610041507888),(1279,720663361889640587),(1280,133603213492374),(1281,133603213525146),(1282,869297544030929050),(1283,12953428128),(1284,123709823721632),(1285,8043744272225300602907),(1286,1013397337668722827),(1287,9039899997201130422428),(1288,134156727894203),(1289,102815478497427),(1290,87971601694747),(1291,1094498968963555482),(1292,8892357563211104788625),(1293,118211594494102),(1294,157786428899360),(1296,1139544861915488429),(1297,1058469622188753101),(1298,120410617782426),(1299,10551929440923711389721),(1300,133605831098555),(1301,1974318),(1302,139104328523944),(1303,1292566082363932698),(1304,1292583126337929242),(1305,139104597278893),(1306,8634067138824709456076),(1307,986391685037965471),(1308,13356005721448725102666),(1309,264946977058585738679398146062),(1310,157786428801056),(1311,3579028655864109285390),(1312,10551803340134145040406),(1313,702640708921843736),(1314,12765709902292852490266),(1315,190771777732640),(1316,3579082731498653351962),(1317,13577312604388663763017),(1318,87421308977238),(1319,3579028681705518579744),(1320,3579028655864109285398),(1321,13577312604388730871887),(1322,1080979921529364647),(1323,1094503914617913483),(1324,97318457368710),(1325,16309174453),(1326,228704928890912),(1327,932332544376094859),(1328,309517654212968340240143351840),(1329,9335151511563211866289),(1330,9335151511563212128460),(1331,37783101309060161311834191),(1332,132504104698025),(1333,138554707345588),(1334,1630343),(1335,111225344855148633803726895),(1336,4169450602747650113553),(1337,11946803368),(1338,16309305491),(1339,16309305525),(1340,139104530301148),(1341,14430126215),(1342,12765561280205473407007),(1343,29319845686895725909377038),(1344,1089970077414260850),(1345,2974049),(1346,1026944423991419025),(1347,9335151509363786260680),(1348,87971601760395),(1349,708169407630230618701518069786),(1350,23878683284360327426474001),(1351,626471413208890032881827225804),(1352,123617277192009961460531234),(1353,4612172457219889520669),(1354,16617114724944771795730637837180223498),(1355,8117288055794293702795),(1356,124805241299082),(1357,1139543211641364653),(1358,104576695564619044209549341),(1359,14631461015),(1360,9003105606939157643476),(1361,133597307232307),(1362,282280554205720108030715330578),(1363,4612208489314503598097),(1364,1032515441575152628765896966170),(1365,134156726722611),(1366,24181431311140196295327761),(1367,981886983818403975),(1368,279806791001833856837592784913),(1369,34155069322960336895287313),(1370,16308756627),(1371,1228851),(1372,1139540462862344379),(1373,11946827945),(1374,106113609998385),(1375,13023964301730452537376),(1376,4169432588351288246304),(1377,19647258430245742634549270),(1378,720663361621205127),(1379,8855306445777454497936),(1380,1445724207648178236),(1381,111225787599529900205940815),(1382,1288114707726852118),(1383,76473413581748347780825288),(1384,120960976511003),(1385,15034138829),(1386,12765709898993713274909),(1387,1728659),(1388,106115489857585),(1389,3579082717203525926941),(1390,12765628834750780817487),(1391,235851754471504),(1392,11806353092076122865689),(1393,14020088509751939129436),(1394,1558361475721682970),(1395,7600923328665922953231),(1396,132504104468625),(1398,4612208489316651335712),(1399,8966104026352293486731),(1400,1058466873409495179),(1401,1139516821147566234),(1402,29319845686869884500394006),(1403,279807093454708262015361998880),(1404,1058449279075721355),(1405,34156139369260889183739936),(1406,104576695564622343550132250),(1407,9298140877039728304144),(1408,16308986022),(1409,1053948428227616942),(1410,932333094467453073),(1411,37782916796570231252451357),(1412,1139544862318362829),(1413,15302582476),(1414,9298140884736309698590),(1415,11806479192865622130720),(1416,11806479192865622065184),(1417,1585388571379499040),(1418,1139539913106481325),(1419,1135041812513849533),(1420,1139540462862180509),(1421,76473524293737987429793992),(1422,37782510941170765541015584),(1423,29319845736435871566487583),(1424,1094503914685292717),(1425,9335147005764158841032),(1426,309514329630133965006056054801),(1427,106115422879917),(1428,8892393620597372199057),(1429,264943046905883796468719206431),(1430,133603213557928),(1431,932332544577454225),(1432,133606837731506),(1433,846779544618852499),(1434,12765561280206010277917),(1435,8412701696994047139994),(1436,116009685147786),(1437,8265010636517589352592),(1438,123616834470152191827386402),(1439,34458075464564892649193490),(1440,13577902622674797863020),(1441,846779546028163211),(1442,1860030631871299598),(1443,94018647244934),(1444,14020088505352482938909),(1445,1058448728715903115),(1446,309519165923712737481087778833),(1447,123615100291544634567647238),(1448,11806479192865420779552),(1449,114859759342597481028821024),(1450,117269494144196338226946082),(1451,37781330205425513064038426),(1452,122407096840658888262115334),(1453,1026944424931295389),(1454,11806208973589042167833),(1455,122105197422654854925770786),(1456,1139531114798727325),(1457,16309305557),(1458,1139540462862295197),(1459,1139513521471725722),(1460,1360169554059583502),(1461,119861130453138),(1462,34458075581661781965504552),(1463,1914091971288039472),(1464,1504313881274138638),(1465,3579028681705518268430),(1466,1013430876330262673),(1467,106115020095645),(1468,106114684543121),(1469,846779546028318867),(1470,226505905635360),(1471,94905289007702009469853725),(1472,10551947455322220896270),(1473,1982551),(1474,19647258443765338347929626),(1475,9298023808193931870364),(1476,842266600015085719),(1477,98416425255046),(1478,8080642291464433459334),(1479,1094498968963571890),(1480,9298212957725321977899),(1481,16616688737389691836617105506075492358),(1482,123159194714208),(1483,11806208973588706598929),(1484,968391031765778567),(1485,1135039063399309484),(1486,968361891486474387),(1487,986376289995833483),(1488,8929061896873693036678),(1489,2089335797133173826439968242941962),(1490,76473561110659443088392348),(1491,309519165923789295375412863002),(1492,8855274904080005603375),(1493,132504104689837),(1494,133055739748507),(1495,8670987649669068832938),(1496,8670987648569556943002),(1497,1135039063399170237),(1498,8929061896873693036687),(1499,96718677547955175890878481),(1500,1139531115805270173),(1501,118209446797447),(1502,599229175598864247485581377675),(1503,716157012677836886),(1504,11141374090),(1505,1089992620221554834),(1506,564568365914479103449849143440),(1507,76169447916702587973591196),(1508,76169447916701488797442204),(1509,1139531665762648237),(1510,1026944424864243872),(1511,14020088509751939129404),(1512,14362927238),(1513,720663362090942603),(1514,14362869824),(1515,927828394320977935),(1516,12322888959833724805134),(1517,13577312602188029493265),(1518,4169401053257889218574),(1519,8264843975289668640829),(1520,16376529063),(1521,7600896314770914394139),(1522,8855274911783164182555),(1523,1585335794820972573),(1524,73450287285873046319087750),(1525,16107880560),(1526,12322934001327489499150),(1527,123159664451680),(1528,7600923336362504347663),(1530,8412584591307564245127),(1531,68915892971992665942253714),(1532,579413066993516285054074077322),(1533,837768498281513018),(1534,986391134678106271),(1535,788217906391597191),(1536,846779545692659851),(1537,827000166606345294115502506031),(1539,7084337941660231131200),(1540,995415378779332754),(1541,76472970648190606449524875),(1542,8633787863964255625246),(1543,134156727500975),(1544,8265123232005697019962),(1546,8966086007002491936902),(1547,788217355763310608),(1548,8929206034602898112647),(1549,968370137823658119),(1550,968361340858089606),(1551,11745280135),(1552,968361340858146959),(1553,986391685037899935),(1554,8929151935873978343439),(1555,510083890325488161882828259462),(1556,510085402036187522577743298694),(1557,1974499),(1558,139104530301116),(1559,1625855543258439686),(1560,9335151511563211866284),(1561,6494042137350181625991),(1562,1026944424327389329),(1563,837756402579759239),(1564,9298249016216135303335),(1565,16443531443),(1566,139101174456496),(1567,10604142622),(1568,7490215850328657715346),(1570,86867928686625),(1571,16241639454),(1572,117658348216350),(1573,8043492043707663343646),(1574,12765628834750780792858),(1575,1026940575969542290),(1576,1032515441575152628214060523546),(1577,13355929156955920621615),(1578,8080601748622762098766),(1579,86871888371745),(1580,87421309042826),(1581,106114617516192),(1582,134704335896755),(1583,1080981022584717456),(1584,9298212923638247186507),(1585,64986330633393365083832350),(1587,139101174358189),(1588,133053390684326),(1591,968376734893326470),(1592,6936818041062713122950),(1593,9298167934925336166493),(1594,14362820666),(1595,235851754471456),(1597,139101174407344),(1598,9298086833846011830353),(1599,37782916841612276182507549),(1600,309519165923789295375412879377),(1601,9039994569492756873358),(1602,968387179649744979),(1603,73146875086226835918618791),(1604,1171591),(1605,5801308950768048777592174132060182),(1606,87971601817747),(1607,264946673867810079443064709137),(1608,16376529046),(1609,7084265882967285121088),(1610,7084252339176946802713),(1611,7121168378859754864656),(1612,788217906391654539),(1613,96217938935946),(1614,15570804917),(1615,8265069165717538734161),(1617,15570739350),(1618,1998953),(1619,8412584591307564245094),(1620,9335147000266332225705),(1621,12765628834200420999194),(1622,13355924648408021327914),(1623,67706930173310499835478155),(1624,1008905284121591904),(1625,9799024774),(1626,133603213582510),(1627,1026923531391565992),(1628,8412526040113757872262),(1629,106115422871725),(1630,106115489980585),(1631,547230857286301562250231775387),(1632,309519165923789313519502458912),(1633,309519165923789306371401580573),(1634,1012654900665982928595003260938),(1635,990912328102273181),(1636,8412557564211637756058),(1637,842272647530389643),(1638,8412584595155989176465),(1639,133603280773290),(1640,16308985991),(1641,1026923530921771158),(1642,1026923530921762951),(1643,1013396787711590534),(1644,1135040163179036841),(1645,8855148803289835233310),(1646,14429864083),(1647,869297544433631403),(1648,102816350978078),(1649,37782510941182860168790047),(1650,1094495120404078731),(1651,87421308977176),(1652,98967590600728),(1653,10551929462364255281166),(1654,7600761173241754034209),(1655,80273610948723),(1656,133050705985670),(1657,14630674522),(1658,5801308950768048777652101878333487),(1659,12483190842),(1660,97866333896838),(1661,125356406571176),(1662,85771571437601),(1663,8633778846316015902747),(1664,8265123242997524987979),(1665,12322888955985366671374),(1666,15704416362),(1667,16242262122),(1668,711654509138894875),(1669,963872585442344983),(1670,1008885483583037465),(1671,225322920576877649162462814222),(1672,98967590600806),(1673,139101174407328),(1674,70727990267133884027461647),(1675,264946673646399610962649014289),(1676,264948488215770193770485899281),(1677,8966144560948835467414),(1678,279803768724178316658479456278),(1679,12322780866295170981919),(1680,3367548648892260790728930442054176270729756678),(1681,11806425149670160719904),(1682,1008859097451470879),(1683,1008889338719428704),(1684,197919140020263),(1685,8265069139324829949967),(1686,23878056036510077672480790),(1687,109412398870107956040917039),(1688,86868264230945),(1689,134156727763131),(1690,124806113878154),(1691,869298093786661009),(1692,86441553675605619815735313),(1693,7895918079570966880271),(1694,1008923970047057953),(1695,16309354677),(1696,7084252339176946802719),(1697,788217906391629969),(1698,106390084321065885076029457),(1699,7084252339178893434944),(1700,720663362090967179),(1701,117570471193471488694116358),(1702,7896044218846057586715),(1703,1026919682966642856),(1704,34155733428265538667331598),(1705,10551803340134145040398),(1706,5801348568476083368658189708288032),(1707,1094498966950027442),(1708,963817603619627037),(1709,1089973376486072489),(1710,7896075762190894997590),(1711,18136064199188363872485390),(1712,963817601472126993),(1713,127557510316211),(1714,37782510797047329315872797),(1715,309514329630138465305336471574),(1716,963856087935885343),(1717,963849491604750369),(1718,13577312604388663779376),(1719,8855491099955487432747),(1720,12765583798204147130397),(1721,125359426347153),(1722,1085492869623152800),(1723,139104530170044),(1725,1139544311555899543),(1727,1080963428250927248),(1728,968387182065950870),(1729,14020088509750865256508),(1730,125359426871453),(1731,1026944424058552477),(1732,7600896314764337471503),(1734,8855364976073895190575),(1735,10551974491763392094230),(1736,122406174417886809864421391),(1737,76170591646363653892194449),(1738,4868238866329340970683740094455835),(1739,1085491220019667089),(1741,264946977058585754074440089626),(1742,104576031414278396255363103),(1743,1445717609303105568),(1744,869297544030847121),(1745,1094498968694833303),(1746,1080969471202172961),(1747,105559626096671),(1748,10603913246),(1749,14362591262),(1750,85768416796703),(1751,34155733428273785071722518),(1752,4868288392393392911526857277693976),(1753,16242032718),(1755,23021360656571935675554643349623971769294336032799),(1756,1135040163111927976),(1757,10551749296938616537105),(1758,9664389136),(1759,14631485530),(1760,98968060395688),(1761,86441406047601588206510097),(1762,708145227010688799494803505167),(1764,106114214764689),(1765,138551015907497),(1766,46528334586882875688620297865438298118),(1767,86871083065377),(1768,9298249016213383790760),(1769,16913186940),(1770,623980117444335089468795248796),(1771,133053592060070),(1772,940910601039015841510602686524),(1773,264946977058585738679398121486),(1774,138554707419305),(1775,16107069552),(1776,118211594535062),(1777,131957100494895),(1779,16242311280),(1781,139104530333863),(1782,106115490005166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c17d80d9168d 0xb64668894d0642 0x9566ee852a84a7 0x3540f18253188d) (w 0x33a41a88c5681ab 0x9c4288873d1b26 0x78e0cc837506f2 0x1e428582a112d1)) (q (w 0xdde13982c684a7 0xa54331863706e5 0x8ec0d58d171a72 0xbd41b943dd8262) (w 0x320439e46379afe 0x1da43c0877d0ef6 0x1fee2ff877e8f6f 0x6ac12985470f0d))) (q (q (w 0x340c14248db8542 0x1c7c38a895512fe 0x25361508bdb11d3 0x1df24e8c5af0edd) (w 0x1cf43bc85a911b6 0x30e463448db81aa 0x2ddc6744a1f9346 0x35943b08679039e)) (q (w 0x78c6c98a730592 0x2c428887690f02 0x35413e88db03c7 0x236e018899a8cf3) (w 0x2bae5398c8718d1 0x1de413e86031b6d 0x1cf41ee87730356 0x19e43db87690ef6)))) (q (q (q (w 0x180c34d4b4781aa 0xf743b985ab168e 0x1dec3b487b70e7a 0x78c06a87790cf2) (w 0x1de43fd80d504fa 0x78e06a876301aa 0x1ddc49443dd8152 0x19e60f1835901aa)) (q (w 0x19e4634820504a5 0x20140cc873d1afe 0x1d8c13e837506e6 0x78c1ac83dd0efa) (w 0x122c654425381aa 0xbfc2d7853b0a5e 0xf0c5f08db10abe 0x78c28884330bda))) (q (q (w 0x94c06a87631b5a 0x17fc3bc41e387ba 0x3540f182538efe 0xf76150878683c7) (w 0x14ee52088cb0f25 0x9f43bc81570ff5 0xdd20abc1e301aa 0x55c0cc8dad0686)) (q (w 0x242c141415783c6 0x2ae40b58af28cf3 0x2a4163837704d2 0xd141ba81d7187a) (w 0x88c5808252858f 0x354288827d058e 0x94e0f18157187a 0x45c33c808713a1))))) (q (q (q (q (w 0x201c1908b030462 0xae415f8ccd19d2 0xdd414a819904a6 0x258406a827d187a) (w 0x1d8c0ab81e3068a 0x370453940d581aa 0xdd41bc83550582 0x55e13e81c50fda)) (q (w 0x78e454860310dd 0xe5451a85591ac5 0x7cc02d83db0a1e 0x4140c68189142e) (w 0x2702129c9a3156a 0x1d5c42d82c780fa 0xb1c428469b903a 0x1a6c30188130e9e))) (q (q (w 0x1e5c55387568d37 0x366a3bec603115e 0x204c4288a0b0476 0x36fc2ee85e70efa) (w 0xbfc1298a9f134e 0x14440f1869b040a 0x2f2416485a90a5e 0x9d4193837904fa)) (q (w 0x16ac15d837304d6 0x378423383ea84a7 0x14442d582530212 0x55c5e482d31b82) (w 0x94e06a827d0b52 0x24644815f177d 0x378417f84671336 0x57e55a848b0212)))) (q (q (q (w 0xb4c12981f71389 0x35413e81571792 0xde41608aea82af 0x1822129c1c50fda) (w 0xbbc1b982f10b8e 0x94c5e489c715d6 0x55e0ab80d504fa 0x94e39f842f0f35)) (q (w 0x14121f5c9d91101 0x4e454b81930b4e 0x12ac077838b1782 0x2ad430485ef1876) (w 0x7141ba83550fda 0x88c17c82ff0212 0x2b1c1bc822b0a22 0x9f40ab80d5038a))) (q (q (w 0x19a609c86688b4f 0x169c0e285b51782 0x7141bc8ac70446 0x169e13e815701aa) (w 0x1a6e3cb86030f21 0x15ec5f083e31781 0x36fc11885e70bae 0x1c9c18786130afa)) (q (w 0xb242888335160e 0x1bb439886f50c7a 0x300c40845d789be 0x175c6e9477d9026) (w 0x2f243be851b0d36 0x1bac4bf80d504fa 0x55c2d786910a36 0x57a2ebc5a719fa)))))) (q (q (q (q (q (w 0x16bc2eb81091b02 0x175e13e80d50b4e 0x2fac301851d0e9d 0x94c26f833503c6) (w 0x15fc583425391ba 0x78c5f5869b0a3b 0x1be4410425384a6 0x374c1298747103e)) (q (w 0x2f1c4cd425399fa 0xbfc5f08c5d13e6 0x55c6f182530212 0x9f42d38bc905a6) (w 0x31a2129c5d701aa 0x1fb41bc8ac70446 0x55c06a827d038a 0xbbc1b945a784a6))) (q (q (w 0x169c50f8bc91afe 0x35413e815704a6 0x4e46448cb282af 0x424129c191032a) (w 0x316412945a7991a 0x2245cf4253956a 0x1be60828ac48baf 0x323437c8d491965)) (q (w 0x1df606a81570392 0xdd41bc82b91ba9 0x4240ca47878392 0x1e1a3fdcc210f6f) (w 0x55c06a877d04fa 0x2f41e0803882af 0xd544c543c1816e 0xef42d285ca8efb)))) (q (q (q (w 0x32d42ad84ab0716 0x120c084852b1756 0xb642d48c2b0e8a 0x2016612875c8f0f) (w 0xf1a1f4c3f707d1 0x9f44eb43c7845a 0x906120804c900f 0x3522485c897194d)) (q (w 0x42463149298386 0x11162ad84449317 0x2a3a4e0c0a91bb9 0x14dc2c549c589ee) (w 0x15ce0d485728b17 0x336a0cec19d1561 0x14dc2c749d19b2a 0x7b60f685568b1f))) (q (q (w 0x30e22abccbf0645 0x268c1f349d79346 0x17e0d7805e87cf 0x1c422f9c5f31389) (w 0x14c5de47118342 0x55c3c38254938b 0x95613e851101aa 0x295c02c84190b69)) (q (w 0x12ac1dc83bd1966 0x2c046688be10bde 0x6340c482d9064a 0xee616c82fb156a) (w 0x1e1e59382691409 0x55c12a83b90cad 0xee613e851101aa 0x282e08280ff03cd))))) (q (q (q (q (w 0x11c4240838f0b0d 0x372c6e844819356 0x9540ab827d06f2 0x32d41bc45878772) (w 0xee40ab827d0b0e 0x54460c8c6e8773 0xb3c4eb418b8316 0x35408482fb05fe)) (q (w 0x1d141dc825502ae 0x3540ab83b90212 0xd4c6bf837282af 0x29e42b8852e84ab) (w 0x17b41c488691952 0xe260ab86570a22 0xc421dcc2bf06f1 0x62c3c345878c7a))) (q (q (w 0xbfc17d83a505ae 0x105c24d4a178212 0x37c07189071852 0x285c16f800b001e) (w 0x2a412a810905f6 0x2a417f8deb0392 0xe24084815704fa 0x32244b740e381aa)) (q (w 0x6440ca804f12a6 0xe2407184178212 0x15fc44640e381aa 0x271600789c48713) (w 0x222a50bc0f71481 0x38c547c8670c06 0x35bc1508758954f 0x24a43ed4ab18476)))) (q (q (q (w 0x2e7e08289ca968f 0x1cfa5dfc1270f3d 0x290c3b14bc78346 0x2f260cd8a409487) (w 0x2f1e521819b178d 0x268c19f8dcb19f5 0x8ac5354bf384e2 0x11143044c0383f2)) (q (w 0x21f2222c2ef05ea 0x10a45ec4c05873a 0x239621488e497b3 0x21f2609c1270d41) (w 0x149a60cc797024e 0xb5c0f44c2589d2 0x1e5c50b87b89853 0x30e6436881d0ef2))) (q (q (w 0x2672621c4cd0a2d 0xdd415682a906a2 0xd544ab4c5786f2 0x73445e888e92af) (w 0xa843ab4c598392 0x47c0bf4c639156 0x3196045829282ff 0xa841bc81d50ebd)) (q (w 0x179c0724c6b852a 0xc445558b3498db 0x356a63cc6991266 0xaa41b94c8183f2) (w 0xa84472435586aa 0x321e23384bc91cb 0x273426389a70792 0xcd408e857f0d42))))))) (q (q (q (q (q (q (w 0x1e5440b87b3111a 0x328608e8310939b 0x13546094ca7866a 0x1e9c3dd87830f62) (w 0x27344474c138f7a 0x38c44949cd9126 0x4106480b9016 0x784336852d0cf6)) (q (w 0x14cc29b8c528003 0x98c17182190002 0x23ec3e18313050e 0x24e44e7868b0476) (w 0x609886630cce 0x29ca0f0c8fd0f75 0x6bc3a042199576 0x98e5e38a430f06))) (q (q (w 0xb8e3dc8a410f2d 0x60438001135d 0x3372299c3571a6d 0x31143d4453785b6) (w 0x6f43a4467b9b4e 0x2fc0b780ba91fb 0x20340df87689487 0x1fe60e187f89577)) (q (w 0x23fa5e3c2d719b9 0x51459b4c539246 0x11bc30c84c2997f 0xc9429780591422) (w 0x302a30cca570642 0x1862674c323069a 0x10ec20c461985b2 0x1314261849909da)))) (q (q (q (w 0x302a67dc08d07c2 0x1862605cce9048e 0x15f43114619801e 0x1445b381da8c47) (w 0x2d9e0cb81910112 0xc8c19082d703cd 0x1a16342836c99d3 0x1ea247ec8fd0ed5)) (q (w 0x29344b74d039a82 0x4e43b0414b8296 0x12cc23b87669a6f 0x3dc3bc4767896a) (w 0x351e6a3882c9a83 0x340c0dc81ad0f05 0x20a40d687ac9a07 0x356e27a84c09a93))) (q (q (w 0x20dc4168cab1051 0x15142a3892c9ac7 0xdaa6b2c94d125b 0x26448342eb85d6) (w 0xb6c23685e49af3 0x1c96392840c9afb 0x2ef26c0c80313b9 0x308c6748059001e)) (q (w 0x2d0e5a18ce89b17 0x52a674c17103b5 0x17920a5c48b029e 0x1cf26c9c0df01c2) (w 0x241a6cac1c1037e 0x308e6c58c2300a2 0x362e49c832f0c49 0xc426ccc1031a35))))) (q (q (q (q (w 0x369e34f8d9b956e 0x27da6d6c2c90b71 0x243c5cb4db187aa 0x165c4fd490f8476) (w 0x11cc4f945978492 0x2a1a5ccc00b1732 0x297a543c38b0b26 0x9341924db5829e)) (q (w 0xb6c23585e49b6f 0x372e1af8c309b8f 0x375600781551779 0x2e326eec3db0979) (w 0x5542614b8d8206 0x18f41894de587b6 0x239c14f89129bd3 0x37766ee8a349227))) (q (q (w 0x31bc16c814d12c9 0x1e3c653881092cb 0xf846ea4def8f5a 0x158e2b182809bab) (w 0x2666233899913dd 0x23926f8c4291699 0x6d439e48e580fa 0x2b160838ac4836b)) (q (w 0x48609081250c4d 0x4961c784651469 0x28d60d881bb0e7d 0x18a20dac1b50ec1) (w 0x5343744629854e 0x2af44f04df38292 0x37d644f8394957b 0x65a06bc0d701dd)))) (q (q (q (w 0x28d40da40a18142 0x22145c886ce836b 0x1b3e45a875f10c6 0x2212392c7251899) (w 0x37de45a8863189a 0x21fa5dfcbbf1109 0x37dc25983eb87d6 0x19c26fcc731130a)) (q (w 0x96c29c86d30442 0x11dc22f8b1116a6 0x31fa369c36b0c26 0x20dc414883d0afe) (w 0x31fe41c878b105a 0x1b7c6fdc1310965 0x34643a646df9196 0x21543d6885d10a6))) (q (q (w 0x37f611d8d0e9a33 0x373c3ba8d0d0f65 0x35266a488549a1b 0x373e44681ad106d) (w 0x1c926ffc1ad1059 0x327c31447258262 0x223c4468753065e 0x3242964629905e)) (q (w 0x24f44ec4e0185c2 0x34043d9832f14fa 0x20bc4478877111a 0x38163718da69c07) (w 0x37fc3d84e0781e2 0x373e6e787ba9bff 0x1ea2704c1a70edd 0x382e3c5876b0336)))))) (q (q (q (q (q (w 0x1ff2706c1a50ec1 0xf34707c127066a 0x384e0df876e9c23 0x15b42c783050f01) (w 0x1cec1b78df70616 0xcac19486b11266 0x145c4a486f50dd6 0x145a2c7c7ef116a)) (q (w 0x376439b89231c26 0x1fd2709c829065e 0x385658e8839084a 0x227423b85850d05) (w 0x360c30a82210fce 0xcbc5a98b0f13b2 0x27642bf87e088ef 0x12c470a84771072))) (q (q (w 0x1bd43588c4d079a 0x1cc4375873b1266 0xfaa23bc5170dda 0x1cda2c2c82d065e) (w 0x1614212868395be 0x36743d447379102 0x24cc588882d106e 0x145c37a86eb0d62)) (q (w 0xc4c06586d28fc3 0x4c44658dfb065e 0x11dc3dd87e3106e 0x19ac31e89330e62) (w 0x1bd437586ed0d62 0x1a0c4ec46d38a2e 0xcbc0d687bd084a 0x1ea42128b1e8d07)))) (q (q (q (w 0x373c1e686831072 0x1a0e28887370da6 0x3764369c32706e9 0x1f9e28b86ed0e62) (w 0x1fd61938ad90fe9 0xdca44ecabd07d5 0x26942de8abd852a 0x5c40e786ef0d22)) (q (w 0x142426387e70a2e 0x217c431862d0a22 0x1ef23f3c7ad1c12 0x278256cc8811b3a) (w 0x5c40e78691157a 0x384255ec6ef134a 0xcbc5464adf8476 0x2aa26cec23b163f))) (q (q (w 0x8ec5464dcf929e 0x15bc55184b09c13 0x1a641e6823b0b72 0x2232551c73b1266) (w 0x2c443538aa3163a 0x7ec28c4e15865e 0x1d220fdc42700fa 0x6ec3a94e178ff6)) (q (w 0x1b3a6cacd950eea 0xc2463e875f053a 0x19ac4d78a2a8d9f 0x31f60988c4d0dca) (w 0x1a9c35486991b9d 0x386607180729b9f 0x55c5154e1b8b5a 0xad468c80729c3b))))) (q (q (q (q (w 0x32c2162c295058a 0x1df6495877d16ee 0x184a68cc1a50e79 0x223a21cc3110872) (w 0x1bb422a4e1f9b4a 0x2764551872e9c43 0x276449e8c4c9c47 0x37a66f48738927b)) (q (w 0x198c712c9390c49 0x303660687bc9c4f 0x1ca714c0e310a9 0x38b614f8e2b8b62) (w 0x3832717cbbb00e5 0x1a0c7014e0d833e 0x380e70988548d07 0x22321c4c389111d))) (q (q (w 0x21da709c88f1c46 0x25450a47378e6e 0x18a4446893d0386 0x362c52e4629911e) (w 0x36b250ac7ad1a92 0x1bd403985df0c7a 0x2bb428b85ad0bce 0x352619781bf14bb)) (q (w 0x20a43b7885d1c06 0x24dc2dc4d8b90aa 0x177c22b82c90962 0x1cbc30985e70bba) (w 0x223419783cd1546 0x30844834dad905e 0x45c28b8d951b8e 0x2a8c11d87fd0dd6)))) (q (q (q (w 0x70c0104aa3879a 0xa5414e85cb0eb2 0x2a8c3bd81bf1c2a 0x1dee2978dad065e) (w 0x24d40cc81bd1c2d 0x4246e38de108ae 0x1dec3b58837079a 0x362c2d680731b5a)) (q (w 0x18a4039477b8a5e 0x18a64178dad065e 0x2bb42f381091921 0x371c3fd4aa3865e) (w 0x2a8c0cc8d951c07 0x1eda551c52f098e 0x11dc36e819900ea 0x2a8c41b8839079a))) (q (q (w 0x14242e6877b0c52 0x1414201840107f6 0x128c2978d8b090a 0x352439b4477898e) (w 0x1dcc416887710fe 0x128c2638d8b08ee 0x285441444778a5e 0x28aa314c85510a6)) (q (w 0x2b743dd47379b5a 0x1cc2ee89af08ae 0x24cc2e585ad0c0e 0x1bd437582950cd6) (w 0x1cdc33d85170fc2 0x297239bc4c70c52 0x21dc43f8dff065e 0x18a43418737105a)))))))) (q (q (q (q (q (q (q (w 0x131c245852f08ee 0x141420083fb0b9a 0x15ea23bc4a3090a 0x378417d82310bb6) (w 0xc1413280cd0212 0x18f43988ae10c2a 0x252437a86ed0d62 0x1dbc19781bf0a2e)) (q (w 0x173442a88571052 0x25ec2ed88f08d07 0x45c0cb807513b6 0xa7c5888dcf0212) (w 0x30843a945db865e 0x371c08b8a8d032e 0x15ec6e782310212 0x1cc14f85db1622))) (q (q (w 0x1fea2edc32f0b62 0x6646ca8737991a 0x16a444785db0ef7 0x176e2638683105e) (w 0x3340ef8e2d0b15 0x2d4c30a822104ca 0x1ac431e8731161e 0x2bb437a86ed0a72)) (q (w 0xcbc2b085171292 0x1dee263877b0b17 0x424483816b0329 0x308445f828482d7) (w 0x276c208846b0a9a 0x16c4039816b00ea 0x4242d48839084a 0x1bd4375895512fe)))) (q (q (q (w 0x11ae41a84c70a2e 0x6640de87370e91 0x176c3bd876b08d6 0x1a0c1f685090b9a) (w 0x10041fb8477098e 0x11ae24284a30a0a 0x16a4039829f1101 0x6fc19789490b62)) (q (w 0x11ac3b9882d10ee 0x11ae23b84a3098e 0x2c442d48e2d111d 0xcbc09881a51b9e) (w 0x21dc41787b30eea 0xfb42c545db898e 0x26bc715458b898e 0x162c41687a90d07))) (q (q (w 0x19ec28b86f50cd6 0x11dc23586290bb6 0x128c28285cd098e 0x1b4c709446b890a) (w 0x32c223bc77d10aa 0x11dc039895718b6 0x2a2a23bc1c50fda 0xc9c1ba8199039e)) (q (w 0x18f4397852f0872 0x29f437289330cd6 0x131c23b87b30262 0x21dc42a888d079a) (w 0x191c37f44398a12 0x169a031cd2900c6 0xb143f34477838a 0x18f4312832706e6))))) (q (q (q (q (w 0x69c28b86f50dda 0xb16263876f0f5a 0x315c4ce81711979 0xa544f0458b86aa) (w 0x169e65e83731136 0x26942d3817112b9 0x162c21285130dde 0x131c101835514ee)) (q (w 0xb1470d80d500e6 0x14141c8850908ee 0x2272162c439090a 0x1bbc37689a50e62) (w 0x387444084250a26 0x162e43f84c7038a 0xfac2128abd0fe9 0x1bb43988e1b1102))) (q (q (w 0x162c3d881a70a2e 0xb14429877310fe 0x128c28484c70872 0x109444042c588d6) (w 0x22f44c443eb90a6 0x66421cc1cf0ea6 0x1d4c68689888b17 0x281c14a8cb11b92)) (q (w 0x16c42c58b7706f2 0x1ecc44585a9111e 0xb1443b885508ee 0x11de23584a30a12) (w 0x38aa2c5c5b11c31 0x162c23b45a781aa 0x22c2162c46b058a 0xf3451c446b95b2)))) (q (q (q (w 0x21dc4d787b288ef 0x177430385ca8bb7 0x16dc2c7852f052a 0x22d41e684b108ae) (w 0x1bac499888510c6 0x131c3c081bf0a2e 0x1b7403a89068b1f 0x4c43e0858f1172)) (q (w 0x22d46fb83cd022e 0x1bac499888510c6 0x131c3c081bf0a2e 0xa7c27e85be8b1f) (w 0x16c40b5807300ea 0x181c34187c08c0f 0x22142d488b9084a 0x1bd433589550a12))) (q (q (w 0x6fc28b86ef134a 0x22bc263878110c6 0xfb4200883d0b1e 0x230c44984850a0a) (w 0x141616284a3114e 0x64c49981171bed 0x1b7428980750dd6 0x71470e88b9084a)) (q (w 0x221445a83cd098e 0x69c523458f90c6 0x131c2c787c114fa 0x218c44288b5079a) (w 0x16c440541a78f02 0x14244498505034e 0x18720d3c2c50946 0x1872162c5cb13e2)))))) (q (q (q (q (q (w 0xcb46d3450584ea 0x49c19687fc8b1f 0x214c6b8878e8c0f 0x67c3d9461d90aa) (w 0x1896681882f0f2a 0x19ec4178d250f65 0xb242c386f48c53 0x365447e882e8b0f)) (q (w 0x355411d83148c8f 0x12cc372866b0c7a 0xc52341c3091a12 0x8ec38346d39276) (w 0x1bfe25089428dbb 0x1bfa383cced1051 0x23b441c477b9296 0xb2429789788efb))) (q (q (w 0x3134372863d0622 0x21544468795024e 0x30434147b78946 0x57c484862503b2) (w 0x9c42d6807305fe 0x2a7c162835f0ab6 0x177416482ef08ae 0xc24263852f12f2)) (q (w 0x69c2f68ba5094a 0x141c201840107f6 0x3692060c4a3090a 0x145c2898707084a) (w 0x12c4099861c858b 0x14bc2ee8457166a 0x30416286eb1266 0x12145d283270f6e)))) (q (q (q (w 0x131c0d384a30bda 0x4ce0938c788183 0xfee2978d7b1921 0x69c06085ed0152) (w 0x1cc0af8cf48183 0x19ac184855b0b5a 0x6cc28b86f50866 0x69c43b84c70f26)) (q (w 0xfec0afc7730946 0x30606081a70bda 0x3041fdc9a30a01 0xeda060c4a5034e) (w 0x1af4211839b0aa6 0xdb41b58b3d021e 0x3a407585a9111e 0x31e4353865b02ca))) (q (q (w 0x222c41781270362 0x1f6442a87750f2a 0x17b42518887108a 0x6fc4a440eb864e) (w 0x1e2c3cd810f853e 0x16c403981330ec2 0x3ac2d482c50dd6 0x17a075c3270bda)) (q (w 0x327c03e80b50066 0x6640e48c590ea6 0x1f64422888706f2 0x37ea019c88f10aa) (w 0x24e44c2824b1556 0x1ecc0cd85db0cc6 0x49c42a80730066 0x1e54099865b0c92))))) (q (q (q (q (w 0x32c410b89110b62 0x17b451080a90eea 0x128c07583530b16 0x38b44404033864e) (w 0xc9c416815f1292 0x21dc3b987930366 0x2e9428383ed0066 0x69c06085ed090a)) (q (w 0x59202fc4a3098e 0x10407483a10242 0x1c3438786c30cde 0x294c1d582650b1a) (w 0x197c4bf89a50aa2 0x1bd437586ef0866 0x1f5c2128455042e 0x2a451083531102))) (q (q (w 0x1e4c43e81b300be 0x1f5442988770ee6 0xc9c019884310f2 0x131c2838ba507da) (w 0x17b425184850c16 0xce0608561034e 0xd64039810f1065 0x25846fa85b1064e)) (q (w 0x14042d488890eee 0x129406080330a06 0x131c0d384850946 0x1d8c0d887828067) (w 0x218a020ce0b1c1a 0xf1c2e5405f8c36 0x4244b2896e8183 0x3ae4988d2281d3)))) (q (q (q (w 0x7ea087c4a30a11 0x1cc3a38817079a 0x1fca090c811103e 0x2d4c5aa413388f2) (w 0xf403b80ce82bf 0x24cc20784b1189a 0x109c28c86eb12fe 0xb0c5fd403d879a)) (q (w 0x4fc0f34077857a 0x33e667899700aa 0x380a0cdcabb102d 0x66c29781210386) (w 0x115c49a4121898e 0x23ac0788de10337 0x4843d381ad143a 0x1cc1e684a3102e))) (q (q (w 0x131c408881f101a 0x4862d6810f0066 0x28a40d3ca9f05f5 0x14bc090824b85b2) (w 0x48412588148243 0x205a090c0330a5e 0x99603984a302ae 0x9941a18a690a55)) (q (w 0x48408780330b5a 0x99649487648243 0x2782162c4251161 0x248c38a845506d2) (w 0xd4e21287090e76 0x240409f81e7063d 0xb12099c4790266 0xb162098411079a))))))) (q (q (q (q (q (q (w 0x22e21b4c3891125 0x2bda1c4c83d1a46 0x205c039857f1576 0x207c412880d1042) (w 0x3ac4ec43b79022 0x100e14f83aa81d7 0x5ac55d803d182d 0x1f140b084c702f6)) (q (w 0x152423b403d901e 0x1bac4bf873b1182 0xf43d381ad08aa 0x131c40683b71b8e) (w 0x2084408881f079a 0x316a01ec817104a 0xd545fd8cbd02e2 0xf453b815700e6))) (q (q (w 0x14bc40e84a3102e 0x5ae12681e6807b 0x2eec067816d064a 0x371c2da80cf85b2) (w 0x43c090803d0a5e 0x371c067403d8066 0xcc01e8815021e 0xf609085b50a5e)) (q (w 0x10a46b240cf8b52 0x151c33a803e8243 0x25542c483050606 0x1bd457b89250756) (w 0xa7c28987691576 0x158426385b100e6 0x203440e88190f8a 0x33c4088821084a)))) (q (q (q (w 0xf40198825102e 0x5b4501403f8946 0x43c1258579199e 0xfe01f80cf807a) (w 0x33c40b81571c55 0xf401984a3007e 0xfe32986aa807b 0x1eca067cc4b0f75)) (q (w 0x22344478753033a 0x333a087c8770f2a 0x348a0b6c99700aa 0x92e0c0819d918a) (w 0xeae41487ad10be 0x17721dbc34d1641 0x1e240dc852f0336 0xf3440685ed098e))) (q (q (w 0x205c4088815103e 0x66e019803d0946 0x66c211c5031615 0x66e019881b007a) (w 0x2084281c29f1291 0x12145d283270b52 0x1e243bd88170372 0xcc40685ed098e)) (q (w 0xf40cd85b100e6 0x66c40d84228337 0x34ca0cdc03d0066 0x108e2f682d9034e) (w 0x1cc64882031af5 0x2a437f881701c6 0x17b4211881b0336 0x22da019c033007a))))) (q (q (q (q (w 0x254458d403d8b5a 0x108e1698dc08337 0x383a0d3c1a70bc5 0x12161e6823b09aa) (w 0x1ff2283c9851539 0x30ac5504509824e 0x128c2f684f709d2 0x1e5c19a881c89ef)) (q (w 0x207c51d87888a27 0x1e5a2bcc8151022 0x1de440e87b90e36 0xf3434a886e8b13) (w 0x1c9c49d8b808b17 0x21943c887af1026 0x34ec3a7458d90ea 0x186e03d81848bc7))) (q (q (w 0x246230ec2051229 0x1b12324c07b054e 0x6540c880e1009e 0x19be25186568cb7) (w 0x17233ac5b300e5 0x12d40b386150792 0x261432e811f09aa 0x3c430d405d8e62)) (q (w 0x1c7c102866b05fe 0x10de0438bdb086e 0xbfa2e4c3fd0b91 0x116417346838062) (w 0x27dc22089e285cf 0x23140c144418a1a 0x337222cc11d172e 0xa7c41d42d185a2)))) (q (q (q (w 0x1a56337889101c6 0x1b141e68b8d1105 0x1d4045809117ba 0x246430866f1122) (w 0x40c361cad713b9 0xa4c1268c808dff 0x1a405d89090072 0x307a37fc6ff0d8a)) (q (w 0x24437f87078216 0x6644518b0b094a 0x16c42d98de71166 0x16ac45b40918b5a) (w 0x14641f985bc8dff 0xfce21586eb0e2a 0x22ea386c1d9016d 0x21c208476999f6))) (q (q (w 0x21c2d588608eef 0x1e4e1828a908ef7 0xbe23dbcc671501 0xbd417883730516) (w 0x224441d80e300e6 0x1edc2fe47d78cde 0x12942af86090fae 0x224407180730cae)) (q (w 0x1ede41d85b70cde 0x2e2c18b8c6503ad 0xbe41a181090216 0x320465e865705fe) (w 0x1edc10782ad06f2 0x224441d80e300e6 0x38c039803d0cde 0xf633788911076)))))) (q (q (q (q (q (w 0x19bc44880f10895 0x248c6d3444b8f7e 0x1f5e08186c48f6f 0x2740c289eb1479) (w 0x19bc44880750116 0x1d0c1fa844c8fc3 0x1941e08091077a 0x4c4640879d1106)) (q (w 0x1f844518309023a 0x45c08581030d8a 0x19ac30d875d14a2 0x22dc21288d50dea) (w 0x1efc2d988610b5a 0xf41b3867b01e2 0x19bc44886570212 0xfd65c482928123))) (q (q (w 0x45c0488823049a 0x40c36287e114a2 0xf41b3867b0216 0x3c432b81090f7e) (w 0x22442d98861084a 0x2462d688b70cde 0xfd6126815507e9 0xb7c226c2f117c1)) (q (w 0x24417d82ff0b5a 0x55460547e1801e 0x1f842d98d8107ce 0x195c17d85ad1146) (w 0x24417f8213041e 0x2b5c05647e1801e 0xbfc10987e103ca 0xbfa048c6570122)))) (q (q (q (w 0x42432b40ad8516 0x1f9e04880ad0fc3 0x195c3ebc10b0fad 0x1fce0618dcc8fdb) (w 0x154c0f786310c8a 0xba4182808504ce 0x61430d85bd0b7e 0x19544d2836d06de)) (q (w 0x1bd437786b10cd6 0x10940d68a5111aa 0xa543f5884d1142 0x224401e87bf0122) (w 0x1dfc01d88610cde 0x1f9c07885b30fda 0x1ec22545bd915a 0x22dc15b875d13d6))) (q (q (w 0x2442d988610b7a 0xf43f387bf035a 0x24215bc66f1122 0x3322048c2b7015a) (w 0x19ec46740ad828e 0x224407881090f7e 0x51e01e83670cde 0x1e40bcc1790309)) (q (w 0x24007810c856f 0x16f60df877e8897 0x19ee01e866f1122 0x106c2be80c10175) (w 0x15342a587770ad6 0x22dc2d488ad1166 0xa5414e86950eba 0x273c34586cd0506))))) (q (q (q (q (w 0x23ac27186630cce 0x244404803d010e 0x144085823101e2 0x19ec32b87d70096) (w 0x1acc5ac83ce8183 0x15ac2b7826703de 0x2d6467d8882879f 0x99c2bf81ef1176)) (q (w 0xc141e785430b76 0x6041b7836d05d2 0x18ec353871507e6 0x1a1c34688d3139e) (w 0x1fac42688a11146 0xec01e866f1122 0x1dfc32b87d700aa 0x1d742d788b3115a))) (q (q (w 0x1a540bc8083056e 0x30443085ab116e 0x2024078867b0462 0x14045b242678122) (w 0x47c098879d1046 0x22ec67d8883094a 0x22cc451857d0afe 0x47e2d588b70b5e)) (q (w 0x18841dd850103b1 0xdb420d83270832 0x12944d286a70b7e 0x22ec0c086670cc2) (w 0x1c0c2be857f023e 0x99c140854b0a8e 0x22dc34a82b70eba 0x16bc2d588ad1166)))) (q (q (q (w 0x15402c80c110c2 0x195c3eb80510096 0xd9c33788a302f6 0x3c40488809007a) (w 0x1efa025c67b0462 0x12e02580c18fc2 0xa0208fc3050efd 0x46428a42678436)) (q (w 0xba4690825d0616 0xdbc1b6828113c2 0x15543588955134a 0x2b0437a86ef0a8e) (w 0x364208cc51b14a2 0xc2e04186450fe6 0x7bc19583231045 0xc1419381170616))) (q (q (w 0xdbc1b6818105d2 0x2284358866b0caa 0x202401e87eb109a 0x12c33d80f10122) (w 0x12e060877f0162 0x8d42c18d6d0ad5 0x1c5c3b48882846b 0x213445088a316b2)) (q (w 0x1ad21ddc1170fd6 0x44a1e7c47b0186 0x236201fc8e7007e 0xeec1e7803f0606) (w 0xf43f5884d1142 0x20c3eb803b01e2 0x1bd428b808710c2 0x24440486950096))))))))) (q (q (q (q (q (q (q (q (w 0x224406086570efe 0x44201fc67b0cde 0x364435b803501ce 0xc0c18281ef0c8a) (w 0x198432986a706de 0x8d401f81810cca 0x10ac025870b0e3e 0x228434a8119085a)) (q (w 0x19bc44887eb109a 0x2c433d80f1007a 0x16bc45980830efe 0x244404808710c2) (w 0x218445686ff0182 0x3040488809010e 0x44c1768b5e807f 0x51424a8d5a8097))) (q (q (w 0x135c441879d1176 0x195c3eb84c909b2 0x61433086eb0a2e 0x224406080f1007e) (w 0x5e21ddc67b0cde 0x2d7c0f7891904ba 0xdaa1e7c303060a 0x22841e781470096)) (q (w 0x244404803d0fd6 0x199432986570efe 0xfc0c286610d4e 0x12e060867b01e2) (w 0x108421686ff10c1 0xfc41dd804b0d6e 0x2134450851b0a2e 0x1984375866f1122)))) (q (q (q (w 0x19ec078803f030a 0x16ac4f5403f8182 0x1bac33788910a36 0x1d7403c81850cc2) (w 0x3c40488809007e 0x2242025c0c10cf6 0x1984375866f0a16 0xfc3ae8079030a)) (q (w 0x19ec07880911012 0x12c45b403f8182 0x86c5c9403f807e 0xa0c06380430036) (w 0x25540c28183050a 0xc1a025c2e90cd6 0x19b4313869701e6 0x1fac42688a10c5e))) (q (q (w 0x9743f482808183 0x51e01f80911012 0xdbc1b6877b0095 0xf43f5884d1142) (w 0x1bd435880911012 0x86e33788910a36 0xbb408a83b30069 0x193c07e830306d6)) (q (w 0x189c003864116aa 0x31c675801d008a 0x23ac3bb840f0306 0xa642d58861010e) (w 0x19544bf821b053a 0x1bd437586b10cd6 0x1fac42688a10a36 0x202401e866f1122))))) (q (q (q (q (w 0x1fa4143401d8122 0x208c191823101fb 0xf4043803f0652 0x2444048955022e) (w 0x2604209421b864e 0x834390854d0a2e 0x46c02282870a2a 0x21c6a586310086)) (q (w 0x19ac47580c712aa 0x1dfa022c6730c6a 0x2d7c5aa804501ea 0x2134450836b0436) (w 0x224400e84210fd6 0xf414b82990cde 0x244404866b11d6 0x10c07e404590c2))) (q (q (w 0x1a5c18380f50c62 0x21344508b5f0cda 0xa5c14c803f0fd6 0xf406380911012) (w 0x46e181877e81fb 0x19ac475804501fa 0x2024043803d12aa 0xf2022c8610122)) (q (w 0xfc17f40fd8236 0x1e740378cd48237 0x18d46a584dd1046 0xa405d80fd16aa) (w 0x46c4cd8023002e 0x1fac42688a11146 0xa5c14c866f1122 0xa5401e80911012)))) (q (q (q (w 0x1c458540178ab6 0x266c01180290176 0x46c32b80911146 0xdac0b1879d0047) (w 0xa5401e855b002e 0x2c2c2cc85fc802f 0x5c2e58ca30c12 0xa5401f88a30cae)) (q (w 0x106c02286f50a2e 0x74430842113d6 0x8a00bc66f1122 0x8e14a85cb0ab6) (w 0x18442f385c10c11 0x2a443ce80230afa 0x2134450872117ce 0x24440482990fd6))) (q (q (w 0x19bc4488517007a 0x1162cc8b0a8047 0x1be32b88a30b96 0x1bc07ec5c1087d) (w 0x145c26380231176 0x1aa435787311246 0x10844f5841b002e 0x19bc448801d10c2)) (q (w 0x2a441754017852a 0x22ea037c7210c6a 0x145c26380fd0046 0x22ea011c66f1122) (w 0x172c2be806f008a 0x1bac28b86570046 0x198c33087310d4e 0xa6414b80170306)))))) (q (q (q (q (q (w 0x213445088a3052a 0x27ac20d803d0fd6 0x10840488809010e 0x19bc448801d10c2) (w 0x1c145688678802f 0x132428a88830476 0x224431a86bd09ba 0xba430584c70cde)) (q (w 0x202401e836f06da 0x228442687eb0122 0x11608f803c8047 0xf241e684c31105) (w 0x97433c856d022e 0x12c38580450046 0x2134450836f06da 0x2024043803d0fd6))) (q (q (w 0x4d2011c4c70122 0x196435e84dd0992 0x10c003c0070c66 0xa0c47d80c70036) (w 0x234c4758183050a 0x22cc01186a70cc2 0x1fac42688a10b22 0x2024043866f1122)) (q (w 0x18ca011c57d0122 0xa0c063801b0086 0x234c4758183050a 0x2a42022c0870cc2) (w 0xdbc1b6806f823e 0x22ec39080450d4e 0x1fac42688a10046 0x10840488809007a)))) (q (q (q (w 0x224400e8861083a 0x1ba011c0170cde 0xdbc1b687eb1142 0x188445d8721007a) (w 0x2134450836d064e 0x131c01e866f1122 0x23ec2d488b280df 0x6c02184c9095e)) (q (w 0xa0c35e84dd018e 0x1144758183050a 0x1bc353866111a6 0x1fac42688a10046) (w 0x10840488809010e 0x224400e8861083a 0xdba00ec0170cde 0x252437a86b10096))) (q (q (w 0x21c00b801d0a2e 0x1fac42688a110c2 0x202401e866f1122 0x5e3df85ab0122) (w 0x1e7200ec00b0d85 0x369c09e892317ce 0x65c4f3811708e6 0xcbc5d08bb505fe)) (q (w 0xf433788911046 0x195c2d5801d093e 0x8e048803f002e 0x654021c18b05fd) (w 0x1be01f8c89032e 0x30845e240fd802e 0x36043628c6f1bca 0x8c07e89dd0cb6))))) (q (q (q (q (w 0xd9c33785ab003a 0x2c2c00b803f007a 0x8e32b84a51146 0x2e84362814d16cd) (w 0x24401e83670cde 0x22ec03780fd807e 0x1be00b86570046 0x279c5d68c831611)) (q (w 0x1bc5da82ff032e 0x5c01f809101fa 0x22ec32b88a31616 0x16ac00e40178046) (w 0x5e01f8657002e 0x15f430686211175 0x62011c4c7064e 0x151c4b4406f84ce))) (q (q (w 0x3f647a83dd00f2 0x1ac41b7804b06d9 0x352c31d81808097 0xa0431780c10d1a) (w 0x2134450823b0656 0x22dc34a803d0fd6 0x46e0488809002e 0x10b408fc30b0301)) (q (w 0x8d428d81ef0182 0x194c31d89230e2a 0x1a2434688d3139e 0x1fac42688a10d0e) (w 0x22dc34a88ad01fa 0x20c3378891002e 0xc0c048880900fe 0x145209ac03d060a)))) (q (q (q (w 0x60428b81630e42 0x194432a86610dea 0x1af401a80e70222 0x3043228119085a) (w 0x51c690863503de 0xbfc102811b026a 0xdbc1b68303060a 0xf43f5884d1142)) (q (w 0x1fc04183ed007e 0x1dfc07e85af1166 0x5c45b8695115a 0x19bc44880911012) (w 0x39e32b88a31616 0xc140f780c1023d 0x1fac42688a10606 0x1a5445680fd007a))) (q (q (w 0x19bc4488017116e 0x244404807f0106 0xd407681148223 0x18cc0f786430d7a) (w 0x1fc0418d910c56 0x44c0618180806b 0x158c2dd40c381e6 0x155410383a30a9e)) (q (w 0x30c31580350d7e 0x8d428d842d0222 0x1cec32989a51246 0x1abc33088d30df6) (w 0x39c35386ab0d5a 0x20c03f85af1166 0x1fac42688a101fa 0x22dc34a866f1122))))))) (q (q (q (q (q (q (w 0x180c0488809002e 0xfb43bf8409115a 0xd632b88a31616 0x220c0a583d50125) (w 0x1d740e1879d099e 0x146c28b850b0836 0x5c45b866f1122 0x328c16f40938cae)) (q (w 0xbec347853d0316 0x1efc483819505fe 0x5c01f8075006a 0x2da201ac657094a) (w 0x24c0ca40c392aa 0x228c5858097120e 0x1bd4285875d0cae 0xfc34a80350186))) (q (q (w 0x5c45b80911012 0x16ea049c66f1122 0xa141b680230a8e 0x199c330868b0d4e) (w 0x22dc34a803d0306 0x22b40488809002e 0x3d409680c08047 0x1a8c3908915067a)) (q (w 0xbfc3388635040a 0xdb4181830502c6 0x1fac42688a106de 0x8d428d842d0efe) (w 0x22cc01188ad0e16 0x145c04987bf0b5e 0x1c7c33788910dea 0x5c45b86950186)))) (q (q (q (w 0xf40488809007e 0x8f400340c1806a 0xa0c47d80f501e6 0x1a9c33088d3030a) (w 0x16bc45980230182 0x1dfc3f5884d1142 0x195c4518b0b07da 0x146c21685170e3e)) (q (w 0x1a5401a80c30dea 0x22dc0488809007e 0x1efc3378891002e 0x1bd428d40078126) (w 0x1efc043804b0047 0xf43f5884d1142 0x218421288090d2a 0x5c45b8891000e))) (q (q (w 0x265201ac66f0122 0x65417f81c30316 0xdb403a8805120e 0x146c37a86b10186) (w 0x21842128035003a 0x22dc34a8657000e 0xf43378891002e 0x16f401f80911012)) (q (w 0x1e3378891007a 0xe200bc14d1695 0x10944c14035878a 0x29bc1938622807b) (w 0x1bbc35889a506da 0x109414f851b0dea 0x24619d8d22807f 0x27ea049c4cf0a05))))) (q (q (q (q (w 0x54426140c18aae 0x3b626684b081cf 0xc9207ec98717b1 0x792088c2d701b2) (w 0xbfc17d821305ae 0xd940b884c28227 0xb64297861908de 0x16bc1f44115932e)) (q (w 0x46e29181198832 0x41c0a48cd10085 0x47e1fc8d7a8087 0x1e0209aca8308ed) (w 0xfdc1f24147834a 0x86e14280728317 0x1d4c4468d170f65 0x97608b84b2846b))) (q (q (w 0x149a133c34d0645 0x23ba141c1cb186a 0x166c58c42eb834a 0x4c451888f685db) (w 0xcf6276861e8617 0xe8e44585ff1121 0xece67e8d95105d 0x21441ddc60310b5)) (q (w 0xf761a68bca879f 0x1dc21f2c58b081d 0x6cc3b843e9835e 0x11020d9c2410f22) (w 0x247c50680490bae 0x6cc43386f912a6 0x9042238d690f5e 0xdd20d9c19910d6)))) (q (q (q (w 0x9060cc81b3067e 0x368412083b90fa5 0x20aa0d9c1990366 0x35ca120c1b31ab2) (w 0x34f4120879110d6 0x219a0d9c1b31056 0x652120c1b31ad6 0x1ebc52683ed9912)) (q (w 0x66400487710346 0x34a1f9c1b30e9e 0x26c6c3851f18be 0x247c5e9804f008e) (w 0x1dc40d78791191a 0x9040d9874f10d6 0x11e0cc892b07e6 0x1d3c0238d610f5d))) (q (q (w 0xfa43c840478366 0x6cc3a780471aba 0x1d3c20f819906ea 0x30442bc40478366) (w 0x90633081828367 0x12d21f4c42f0a31 0x17e461843f3899e 0x1e1418f441f83fa)) (q (w 0x30ac6ab83218642 0xb5616a81fd0b52 0xa141438ab11751 0xfce09383f2887f) (w 0x110625e8c410981 0x217c34883cd1559 0xa4a223c75b1162 0x333c6f3447b809e)))))) (q (q (q (q (q (w 0xd241a6899c895f 0x83c44f8cd2896b 0x137618c82fa89b3 0x1374281ca031bcd) (w 0x379a26cc4d904d6 0x12ba26ec4d9132e 0x137426c811300aa 0x13645008de689b3)) (q (w 0x2ce42978a2889b3 0x93e126824f1602 0x334412781110dd1 0x42c37444dd89b2) (w 0x180443845158206 0x137445b84d90a2a 0x21c4501891689bb 0x2426c81091be6))) (q (q (w 0x379a28fc4dd049a 0x13c28145239602 0x198a281c4dd049a 0xd340c088b90a0e) (w 0xbd43cd899d033e 0x22c408b81431102 0x217c19283f517c2 0x93407885b30b62)) (q (w 0x136417b87bd09ba 0x147c41c8523041e 0xbd45f044d98a06 0x1364138899d0a07) (w 0x9342578523041e 0x17c46f344af89ba 0x12bc65d8be1133a 0x2082257c523041e)))) (q (q (q (w 0xa0226cc8810262 0x2fcc1bc44dd853e 0x24ec653450786ea 0x329c08e81868a3f) (w 0xe042b48848830f 0x17fc003452386fa 0x158e22b84b68aaf 0x348a2b4c63914dd)) (q (w 0x1f744d5456b8d4e 0x2cca2b6c00f02a6 0x15a4691457981b2 0x160e0e38a088ad3) (w 0x24522c5c2511801 0x6a46dd45bd80f2 0x14c2038b0a8b83 0x29c29f8453021a))) (q (q (w 0xa4c2d885b3004e 0x5bc0e281d302e2 0xd846e48c5b17ee 0xbfc06d85ad06c6) (w 0x29e4d18733041e 0x13120b7c1a90c91 0x5fc4428bbd092a 0x246c62d879f0332)) (q (w 0x1d7c214816f107a 0x2e2c3e0808b00a6 0x9f403a80271242 0x22e406d80f1064e) (w 0x22d418c82d90612 0xa4c2d988630b62 0x29c16c8a6b0456 0x1ccc10782ff0b5a))))) (q (q (q (q (w 0x19243ab40a79346 0x5be2ab8db3106a 0x1eb40bfc7a50f65 0xd8629a816f181a) (w 0x335c1b0808b19e1 0xd863f0802701e2 0x1f3c3898a670fb5 0x75c24a808b18e6)) (q (w 0xd0c0c68cd7021a 0xc9c2a8836118b6 0x9c2ad84af0b62 0xd86535822705fe) (w 0x55e03981570745 0x2940278af31ba1 0x32ec5d58269199a 0xb3c16c8733164e))) (q (q (w 0x2bca203c9a3004e 0x333446680a5009e 0x335c0ab40a5987a 0xb5c01389a3014a) (w 0x16cc1b040a585b2 0x30f418b8319014e 0x7dc05282ad197a 0xb3c16b82d9080e)) (q (w 0x2d0c1b080a6814b 0xb5c126804f0b66 0xb6416781f7004e 0x29e0b78c46804f) (w 0xb646dc416f864e 0x9c2d68361859e 0x101e4e0852a804f 0x42c229c2d90cad)))) (q (q (q (w 0x10a44a6452b9852 0x18a466683788a7f 0x360a306c1991a1a 0x1f0230cc36d1262) (w 0x1eec3d687bd1596 0x2fdc66f82928c47 0x18be60183608c57 0xf7231cc22b06c1)) (q (w 0x16ac6d943dd89f6 0x21f40cf80791bb6 0x341c3cb88350eae 0x1cc13d82bd0aae) (w 0x5540248143098e 0x302c31085ad022e 0x7dc2cd834d048e 0x1d5a15ec0a91346))) (q (q (w 0x106c21385cb0586 0x23ac33086eb11aa 0x222c2cc85ab1b66 0x20d42518b0b1a62) (w 0x2a407885570cae 0x110c2e542c38ab6 0xf144ea80370b32 0xb0c0394037845e)) (q (w 0x156c30480370562 0xb3c16c82bd0e66 0x268c295800905ee 0x43201bc5a919c2) (w 0x7ec445422f9616 0x155c6d983c90eae 0x8463980ab00b6 0x2408681d9092a)))))))) (q (q (q (q (q (q (w 0xc641a5862500e6 0x1b466b8407048e 0x17142d5855b0e66 0x268c2d6822f0b8e) (w 0x29ac16b852b0012 0x8616782d9006e 0x171c010859d04f5 0x2416b822f00da)) (q (w 0x29ac2ad8733048e 0xb3c4d182d9006e 0xcec2b940218a56 0x20d445787970eae) (w 0x42422940378aae 0x1bca010c02100db 0x2ae2958053092a 0x182411784891bc9))) (q (q (w 0xfd413887330456 0xb640aa8b430156 0x14ac00482cf05ae 0x29a055c9a300da) (w 0xc9c1388733055e 0x8416c84af01e2 0xb5c16789a30c56 0x14ac126829300da)) (q (w 0x29443dc40a785ee 0x36cc08784250aae 0x2bd4623427b855e 0x131c6d9810f084a) (w 0xd8413982ab0c42 0x11e408b827b0e66 0xb3c14980a718e2 0x1b400482f701e2)))) (q (q (q (w 0x14ac12684af1346 0x29e01082d90156 0x294045816f1685 0x2407880a7009e) (w 0x84257806d0a56 0x16c44d1860d05b2 0x1b42958009021a 0x2408684a305ae)) (q (w 0x1cc16b806d0a56 0x9c31c8292814f 0xbdc16782d914d6 0x9e295824d0042) (w 0x5d419184050b45 0x2be427f81430c42 0x1b4010852b0082 0x8ba055c19906ea))) (q (q (w 0x50c5ad817500d6 0x268c2ae80410012 0x2ac53583610332 0x14ac16782d705b2) (w 0x6641ba802100da 0x1ae4d1806d0c1a 0x10042da825113f5 0x164c2da40ab87ee)) (q (w 0x2411780ab0c42 0x846f180a68157 0x29c13e80aa821f 0x14ac010806d1346) (w 0x302055c2d905ae 0x17c48c40c184a2 0x1ef202fc7ad1052 0x2f5c02f803702fe))))) (q (q (q (q (w 0x8b41b980bb100e 0x15f41df83610456 0x13c02b804913f6 0x43c1288af90646) (w 0xb640558a6b0aa2 0x1b429580f1059e 0xde0358021014e 0x15e45c829f1079)) (q (w 0x14ac00482d719ad 0xde01b805f80da 0xfdc20089fb0b69 0x1ae4d18009045e) (w 0x1ea2055caf10b69 0x1ef43d687b30806 0x1e6c3888880821f 0x7dc1b0416f911e))) (q (q (w 0x55c0108037170e 0x55e16c80a704fa 0x36bc330856b105d 0x1c44429417591d6) (w 0x5bc0ba878f10aa 0x1e0c04987b082df 0x5bc3de87b30f52 0x3c40ab83450c4a)) (q (w 0xc5c03580ab064e 0x1b4053827d006e 0xb6416b852b0042 0x1ecc586810e8127) (w 0x55e68e8db2821f 0x155c3538d231069 0x55a0b7c8eb0cc2 0x218c4298855099a)))) (q (q (q (w 0x18340878de702de 0xd0c1a78a6b0aa2 0x3c416780ab0126 0xc5c03583271346) (w 0x1b4053827d006e 0xb6416b852b0042 0x2c343d9403780be 0x23ac4c38d1e80d7)) (q (w 0x29e5ef882e8127 0x2ae3488c9f111d 0x43e0aa8143134d 0x268c036805f0c19) (w 0x1cc06a83a280bf 0x294315800919ae 0xbdc29589a300da 0x29616782d905ae))) (q (q (w 0x106206ac4970759 0xe2c1eb80d50b92 0xdc4d18009045e 0x55e16b852b00da) (w 0x35402d83ff0831 0x24117838b07ae 0x1ee42b9875681ab 0x5fe2ab8175906a)) (q (w 0xc5c18c89a301a9 0x14ac036803702ae 0xc9c0bf40d585ae 0x274191807302af) (w 0x3540278051011a 0xdc29580f105b2 0x55a06ac06d014a 0x144191808d05b2)))))) (q (q (q (w 0x1cc29580f1009e 0x9c01b806d014a 0xf8443e415781aa 0x1941188b5900b6) (w 0x45c3ab801903de 0x20c3cb83370672 0x2441b681810b82 0x1ac44aa866b0096)) (q (w 0xa7c2bf85bb0e3e 0x1ee442387df112a 0x379c6838835115e 0x3c41b082170aae) (w 0x29ac2a8805f0a56 0x1b40528073059e 0x9c01b85af05b2 0x660ab802101aa))) (q (w 0x8600480670781 0x1ccc66c83e705fd 0xde00c82cf05b2 0x17e3d285450079) (w 0x31a2036c3cd1369 0x48c2231222 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(1,3874275668825586860071),(3,1982578),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,1058448728715944075),(12,12550824087),(14,118211325640851),(16,53199119393185895252344971),(17,237501021814816),(19,1135009922448482455),(25,1094496220117393614),(26,11275411590),(27,1135032462973755564),(30,4169401053257620783118),(31,5132053810958133362690667242184736),(32,105563720744993),(33,7932942213346783092871),(34,8377647825138995449960361045000223),(35,14362001441),(37,71946493676246668789299004826024402958),(38,117660630597718),(43,9298239982621621100591),(46,69290471925446561645673534496610443293),(47,34156139364757288683569166),(48,703177750965524787600633831443),(49,259990380497031862123271135242),(53,9298167939323516395550),(54,264946674421302465400494309390),(55,50180425894265383641185104880162127906),(57,1425454),(59,8892168412026620747834),(72,9335133467474264465577),(73,23879015370789649801011222),(80,932332544376094855),(83,8265006121920630620221),(84,16980517057),(85,1080987069696835665),(86,8412701688745696755869),(96,4908927502814793152104575720980619),(97,1950141105245118478),(102,6368958896100940945220405467365416),(103,8634058098081557733406),(105,66498742218955219549765772),(107,116562393989269),(113,12952805423),(114,1099011914909573335),(115,990912328102273183),(116,8966085996557735444614),(117,309519165923766780676683456544),(118,12765709902292852555850),(126,86744596985428897320542222),(135,9298167922280885215325),(136,102815746941075),(137,102816082477194),(138,2709859081477855119510327735617391932831056011),(140,8154397743114857177230),(141,68010231746557456021676174),(143,9335147001365978079383),(144,34155954789203220348674062),(145,139104530219195),(146,8966171583096624423118),(153,8965964399368870273158),(154,106692315775975040398090319),(160,1094495670428213395),(163,1134975280180633631),(165,986406526565703814),(172,981871590655615111),(173,4422065477593258662771390460035211),(174,1026944424327389391),(175,528181378281776867204016186337521666637856),(181,842269349062525062),(182,133603280773259),(183,4908818527213859088539534682742806),(185,123708816728209),(186,58034269161203918065491990),(188,14508844018487257410486286),(195,37781108803954885181751310),(197,995415378242396298),(205,9335147008512400982216),(206,10588940040805330313248),(211,1099011914909565106),(217,38884462676264130927638662805811617806),(218,85771571175457),(232,8892357587952934846621),(240,747786512751789650465547075598),(241,15705227370),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,13578424996245335941165),(247,14905419600110310195234),(248,92918531571846),(249,95117554827398),(250,99515601338502),(253,29319845682389375690997777),(257,1859759),(261,1324083581899038726),(262,1324114368224616454),(266,99517749117062),(268,11946827950),(269,1360182748199043086),(274,11678310537),(279,8412634118807092347014),(282,38884462527692584542482336373040078880),(287,2150183021712667094620374800023562),(288,1860004240370647054),(293,279794096136885655473190289430),(295,1094477525533679767),(297,1094462681052848266),(298,9335133471322622247056),(299,1053944578930204810),(300,1053944579064422543),(302,1558330689396105298),(304,7383693401798483610300883088785451),(305,86871888756769),(306,5866771760855215292440),(307,1139513521673158810),(310,66497856833793073716871316),(311,76473524235190093030432919),(316,8744666513181148037259),(319,1059696320886729280101571313679),(321,8412728728488221335697),(324,869297544567840935),(347,14508844018487257410486289),(354,827016490425324027076103684110),(355,264943046905883796468719206417),(358,1378164161628233746),(360,14429888659),(362,1094507213153018030),(366,16912449651),(367,1089973376486105234),(369,86444025976190899132301334),(371,35365286491252109554901010),(373,86441406191734919298015257),(374,1139543211641249949),(377,1053937981860438159),(389,27506087995559712257204238),(397,9335110971468977643707),(400,8633923006042299809964),(414,9335151504965135564988),(425,7362824205291480153206371719323709),(426,106114617548957),(432,1135039060043522216),(436,9298240005718076661856),(443,8855504605810728960144),(452,792357796324581012256233742368),(465,16242180192),(466,1139516821147582614),(468,76473524235186243129000075),(469,39881018525342558964644665672843083798),(473,1008911880117420065),(475,1139544312159625389),(476,106114214789265),(477,13825138766),(483,15637487750),(487,14362984526),(488,12175328513094859710474),(489,12175328519691929477130),(494,1139534414541709485),(495,623980117333627604528285425809),(498,100953939977868385563828238),(499,1135040163111919783),(500,12987016787981905428497),(501,8855419053355559501905),(502,87971601760391),(505,12765583798203610259485),(508,1139544311690125527),(509,139103053611165),(517,27505460743210812423012383),(518,12322906976431257542726),(523,14429716639),(527,1139542662825083061),(529,133602676670632),(536,125359426773199),(537,16980533480),(539,2292169800922241311058070801211409),(540,20463175181407580334991201212864981043367096090655),(543,747788327911460538984306098190),(544,66499000698567076326113426),(546,1085473625753428145),(547,39881586467469552325583787078661169178),(549,117658348609675),(550,131953543504039),(551,1085492868750647441),(554,12987016787981905813536),(556,160950038533970314825782403086),(559,12470512451469814947858),(561,133605831139541),(565,7018308004812538888719964559761467),(567,8966135553199758000274),(571,109412398870107956041179215),(573,6494042137350181707915),(574,76169411027718040785748122),(576,599233709255209296722970951818),(577,133605831123122),(578,37782879876059936313434141),(582,29319845736439718850330655),(599,131953946124400),(602,9335133469124001595504),(620,8855419042361449373723),(622,11142342363015744405542),(625,14206428078128464511811598),(626,1026944424931451080),(627,125359426871515),(630,1139536064883155144),(631,1026942225773822109),(635,1139544312562589917),(636,29319661219454985995280398),(638,11142306355109513519118),(640,1139536064882999453),(641,131954080391335),(642,1139544861982433421),(643,138551418642592),(644,27808651491857247890653213),(645,1585329197751205905),(646,9298172442926029996188),(649,837755300987322429),(650,1080982118203474032),(654,309519165923789306921090285597),(655,10588994080701652656157),(657,199027308986435),(662,34458075442046894512341010),(663,1917155),(664,1982691),(665,1139516820207960209),(666,1008911880251637793),(667,16309215379),(669,86446239585456102966550550),(670,131957033336999),(671,34155991790794801254899726),(683,1982567),(687,131957033337000),(689,1558361475654434842),(692,279807093454649707523289243680),(694,8634062628076712738963),(698,130305953980587),(700,103366643605651),(705,1013430875927601309),(706,7707909931336695836263705259753531),(707,1589869078779486234),(708,56220880485825171643924522),(709,1058449279075737739),(710,41875103962413003755250916929504018446),(711,15791088502777569320986),(715,8929282590301354418349),(720,1080959577744744497),(722,1135037413930401964),(723,129205569568865),(732,11585037196439035723823),(734,14508844000472858901004305),(737,12081004712),(747,986376289995858059),(749,5801323809674264364125649811922976),(753,7895918111459421577231),(757,1675403390463148084),(761,76473524289237686672859340),(762,139104530219189),(765,9335156008563756302517),(766,138554908754100),(770,224308023312470),(771,27808651491859996669722653),(775,8412728721890547925152),(779,264946977058585753522872246294),(780,309520072249192106574746091552),(781,10551893412126692392977),(782,50474424068028620913950734),(785,7464550728467797728603775821422622),(787,14351864145614343323654),(788,123158188507169),(790,8855491110951476633678),(791,9298249016213383831729),(792,14942159955973048975366),(793,15089733908562725388294),(794,15089887040847405711394),(795,9039985566143269421200),(797,3514655),(798,3547451),(799,309519165923766794971811274812),(803,123158188392481),(805,3481873),(806,3547409),(811,1982678),(814,3416349),(815,3547421),(816,3383583),(820,932333094467510411),(821,3547423),(823,1982689),(825,3186983),(826,1695790),(827,788217906391629963),(831,3350823),(832,3219763),(833,13355892871),(834,19647258394225192691089440),(837,3481903),(839,10671579283),(840,1080977169931051089),(841,14647165200672710262850),(844,3383611),(845,14362574876),(848,309519165923766777377276010522),(850,80273610948675),(856,3547457),(860,80273610948709),(861,711649014735487006),(862,15052993570294320398402),(864,80273610948710),(868,34156139369251542462447686),(870,3481935),(871,41875428490876226608705872226968625199),(873,1292565532004139034),(875,9298140900131283918875),(876,3449175),(878,264948790484262719457119920175),(879,27808651527885493341773846),(881,3514715),(883,139104530088114),(884,1080944184179867760),(888,3023201),(889,986403780672577675),(891,702641815480746012),(892,87971601719431),(893,3383655),(894,8412728727934975844506),(897,34156139382775536758947882),(899,14429839495),(902,4543735173391625697801987450568840),(905,1053922586415644778),(908,1139544862318485724),(909,26296350451642499535708185),(912,123315045737123898500644930),(914,264946977058590268120166260767),(915,11585118278274758623261),(916,1418702609883955260),(917,37783211994004011390222362),(918,9298212975316300472413),(920,3416445),(921,1026919683100868776),(923,968361891486474385),(925,3383659),(929,8412701700842472407194),(930,16308986006),(946,80273610948632),(947,470970237928200221631537325737655631298570),(955,12322785372643577421855),(958,8855301932278463569979),(963,106115422855322),(969,1012672734756945604285812719641),(977,1094477524929470599),(987,1589853135860883482),(993,94904624852840169098043423),(995,837749804301860922),(997,864771402066083904),(998,8633918497494601515146),(999,927821796849270862),(1000,1002758937318736161087940681743),(1005,1008886590141939808),(1010,34156139261156903793066016),(1016,1135006073687965820),(1020,716158662750658705),(1021,968361891486384273),(1024,15975150616248928559146),(1025,133055538421906),(1027,1080969473349263407),(1068,927840490828922958),(1076,134155452784854),(1081,963861590326788230),(1085,12885844032),(1118,8264925050529462878257),(1119,864786795631353905),(1120,12322934001327489499206),(1121,15302631633),(1122,2629919),(1123,125358554357963),(1124,1292568831210160160),(1125,10551947470165694996502),(1128,8264979067335235330075),(1129,3383599),(1131,981886980193509403),(1133,109413085282471),(1134,1080943082252017745),(1135,8855148803293056737310),(1136,9335079442422691348680),(1137,1026937277300465809),(1138,37783101309046414865981457),(1139,11806425149669892284448),(1140,111527207249060129654824974),(1141,10551893420373096783894),(1145,12482961466),(1147,10551947470165694996494),(1148,86441775180659589822799886),(1149,11142315338119512449038),(1151,1585329197751590944),(1152,1094477525801844870),(1153,1013406134097330321),(1154,2170465435547780508135207559380998),(1155,118208171557006),(1156,13423141001),(1157,869293696008708198),(1158,139104596893867),(1159,2170378777931900061016850704842769),(1160,139104530333873),(1161,34154552733070276633559054),(1162,14508844000472858901004302),(1164,19647258394216945615552526),(1166,3121505),(1167,963850593868234838),(1169,3514721),(1171,309514329630138468605683433504),(1172,87421711687819),(1173,132504104542368),(1174,31738103154494604124217358),(1175,1292586425543950368),(1177,3383643),(1178,3579082731498653696032),(1179,2842939),(1180,3416379),(1181,2580767),(1182,309519165923766794971609792538),(1183,1134987379708313724),(1184,9298028310144358809756),(1186,990912328437964954),(1187,1139531116141191322),(1188,3579082717203525926944),(1191,1414228693312036890),(1193,10738720915),(1194,3547439),(1196,3481963),(1197,2892119),(1199,14315123807345938333762),(1201,106115422896301),(1203,842270997591875723),(1205,986391133402873998),(1206,7084265876919165763648),(1207,82473171107974),(1208,788217356300238987),(1209,842269348257251467),(1210,932341340804661275),(1211,132504104698031),(1212,139104530219186),(1213,19647258394225192422604814),(1214,120407261962387),(1215,3383631),(1218,3416411),(1220,2292167328366708793777896890294289),(1221,7932901688646181142558),(1222,990912328639307915),(1223,12685058214),(1224,1134992872366907451),(1225,837755299443515453),(1227,133603280773274),(1228,1094498419207758028),(1229,95668787273862),(1231,837756402579324955),(1232,1026919682631098536),(1233,229),(1234,3481969),(1235,1135030266030686301),(1236,94905289007684416478355482),(1237,8634062630277010899082),(1238,1085495614979235974),(1239,86441553765684210439553055),(1240,133605831188693),(1241,12885614656),(1242,24181431311140196295327758),(1243,11142315338119445266446),(1244,19647258394225192691040270),(1245,16108036264),(1246,1711502556964683836),(1247,20771479611373918284407259527203119136),(1248,133057081778345),(1249,986403780672282771),(1250,73148092724462484783751307),(1251,9298244486775166017692),(1252,1715904447336824858),(1253,932333094467453063),(1254,343045006025035666513286353274002941411375),(1255,3416427),(1256,594267439737468380210417491995),(1257,9335147000265929572564),(1259,1135040163111927975),(1260,14020088508102268911676),(1261,968389382431228047),(1262,968389382431228038),(1263,1094495120404332698),(1264,13577366650333239574576),(1266,7084252354570109820987),(1267,118211594215559),(1268,8412710711340798935190),(1270,23879015370781403396653070),(1271,125359426822348),(1273,968389382498336903),(1274,1013430876397363357),(1275,15302664396),(1276,7084387452663326171179),(1277,1090000867967975594),(1278,1445717610041507888),(1279,720663361889640587),(1281,133603213525146),(1282,869297544030929050),(1284,123709823721632),(1285,94018915721354),(1286,1013397337668722827),(1287,9039899997201130422428),(1288,134156727894203),(1289,102815478497427),(1291,86441406101644783734988825),(1292,8892357563211104788625),(1293,118211594494102),(1294,157786428899360),(1295,1135040163111977140),(1297,1058469622188753101),(1298,120410617782426),(1299,10551929440923711389721),(1300,133605831098555),(1301,1974318),(1302,139104328523944),(1303,1292566082363932698),(1304,1292583126337929242),(1305,139104597278893),(1306,702640711069343769),(1307,986391685037965471),(1308,13356005721448725102666),(1311,3579028655864109285390),(1312,10551803340134145040406),(1313,62871116281940435107168392),(1314,12765709902292852490266),(1316,3579082731498653351962),(1317,13577312604388663763017),(1318,87421308977238),(1319,3579028681705518579744),(1320,3579028655864109285398),(1322,1080979921529364647),(1323,1094503914617913483),(1324,97318457368710),(1325,16309174453),(1327,932332544376094859),(1328,309517654212968340240143351840),(1329,9335151511563211866289),(1330,9335151511563212128460),(1333,138554707345588),(1334,1630343),(1336,4169450602747650113553),(1337,11946803368),(1338,16309305491),(1339,16309305525),(1340,139104530301148),(1341,14430126215),(1343,29319845686895725909377038),(1346,1026944423991419025),(1347,9335151508814030446797),(1348,87971601760395),(1350,23878683284360327426474001),(1351,15034138720),(1352,123617277192009961460531234),(1353,4612172457219889520669),(1354,16617114724944771795730637837180223498),(1355,8117288055794293702795),(1356,124805241299082),(1357,1139543211641364653),(1359,14631461015),(1360,9003105606939157643476),(1362,282280554205720108030715330578),(1363,123159665188911),(1364,1032515441575152628765896966170),(1366,24181431311140196295327761),(1367,981886983818403975),(1368,594281947880267333963476230187),(1369,34155069322960336895287313),(1370,16308756627),(1371,1228851),(1372,1139540462862344379),(1375,13023964301730452537376),(1376,4169432588351288246304),(1377,19647258430245742634549270),(1378,968361891486376071),(1379,8855306445777454497936),(1380,1445724207648178236),(1382,1288114707726852118),(1383,76473413581748347780825288),(1385,15034138829),(1386,12765709898993713274909),(1387,1728659),(1389,3579082717203525926941),(1391,309517351981630540618521763869),(1393,14020088509751939129436),(1394,1558361475721682970),(1395,7600923328665922953231),(1396,132504104468625),(1397,1089973376486064296),(1398,4612208489316651335712),(1399,8966104026352293486731),(1400,1058466873409495179),(1401,1139516821147566234),(1403,279807093454708262015361998880),(1404,1058449279075721355),(1405,34156139369260889183739936),(1406,104576695564622343550132250),(1407,9298140877039728304144),(1408,16308986022),(1409,1053948428227616942),(1410,932333094467453073),(1411,37782916796570231252451357),(1412,1139544862318362829),(1413,15302582476),(1414,9298140884736309698590),(1415,11806479192865622130720),(1416,11806479192865622065184),(1417,1585388571379499040),(1418,1139539913106481325),(1419,1135041812513849533),(1422,37782510941170765541015584),(1423,309508888504624925452580159505),(1425,9335147005764158841032),(1426,309514329630133965006056054801),(1427,106115422879917),(1428,8892393620597372199057),(1429,264943046905883796468719206431),(1430,133603213557928),(1431,932332544577454225),(1432,133606837731506),(1435,8412701696994047139994),(1436,116009685147786),(1437,8265010636517589352592),(1438,123616834470152191827386402),(1439,34458075464564892649193490),(1440,13577902622674797863020),(1442,1860030631871299598),(1443,67705712670180088998838368),(1444,14020088505352482938909),(1446,309519165923712737481087778833),(1447,123615100291544634567647238),(1448,11806479192865420779552),(1449,114859759342597481028821024),(1450,117269494144196338226946082),(1451,37781330205425513064038426),(1452,122407096840658888262115334),(1453,1026944424931295389),(1454,11806208973589042167833),(1455,122105197422654854925770786),(1456,1139531114798727325),(1457,16309305557),(1461,119861130453138),(1462,34458075581661781965504552),(1463,1914091971288039472),(1464,1504313881274138638),(1465,3579028681705518268430),(1466,1013430876330262673),(1468,106114684543121),(1469,846779546028318867),(1470,226505905635360),(1471,94905289007702009469853725),(1473,1982551),(1474,19647258443765338347929626),(1476,842266600015085719),(1477,98416425255046),(1478,986406529719754886),(1479,1094498968963571890),(1480,9298212957725321977899),(1482,123159194714208),(1483,11806208973588706598929),(1484,8929206034605582499975),(1485,1135039063399309484),(1486,968361891486474387),(1487,113810192195719),(1488,8929061896873693036678),(1489,2089335797133173826439968242941962),(1491,309519165923789295375412863002),(1492,8855274904080005603375),(1493,132504104689837),(1494,133055739748507),(1495,8670987649669068832938),(1496,8670987648569556943002),(1497,1135039063399170237),(1498,8929061896873693036687),(1499,96718677547955175890878481),(1500,1139531115805270173),(1503,9298140883638609731611),(1504,11141374090),(1505,1089992620221554834),(1507,14429937811),(1508,10551803339584254976022),(1510,1026944424864243872),(1511,14020088509751939129404),(1512,14362927238),(1513,720663362090942603),(1514,14362869824),(1515,927828394320977935),(1517,13577312602188029493265),(1520,16376529063),(1521,7600896314770914394139),(1522,8855274911783164182555),(1523,1585335794820972573),(1524,73450287285873046319087750),(1525,16107880560),(1526,12322934001327489499150),(1527,123159664451680),(1528,7600923336362504347663),(1530,8412584591307564245127),(1531,68915892971992665942253714),(1532,579413066993516285054074077322),(1534,986391134678106271),(1535,788217906391597191),(1537,138554706895017),(1538,981834202629136455),(1539,7084337941660231131200),(1540,995415378779332754),(1542,8855491084563197567006),(1543,134156727500975),(1545,4868357726708106529163214493966366),(1546,8966086007002491936902),(1548,981870487519322139),(1549,968370137823658119),(1550,968361340858089606),(1551,11745280135),(1552,968361340858146959),(1553,599229174639565986265111289990),(1554,1139534415481405600),(1555,510083890325488161882828259462),(1556,102816350814342),(1557,1974499),(1558,139104530301116),(1559,1625855543258439686),(1561,6494042137350181625991),(1562,1026944424327389329),(1563,837756402579759239),(1564,86446092146665936258908192),(1565,16443531443),(1566,139101174456496),(1567,10604142622),(1569,1585335794821455904),(1570,86867928686625),(1572,117658348216350),(1574,12765628834750780792858),(1575,1026940575969542290),(1576,1032515441575152628214060523546),(1577,1932106369059119136),(1578,8080601748622762098766),(1581,106114617516192),(1582,134704335896755),(1583,1080981022584717456),(1584,9298212923638247186507),(1585,1080943082251624495),(1587,139101174358189),(1588,133053390684326),(1589,76170628539817712691847215),(1590,1094498968963571829),(1594,14362820666),(1595,235851754471456),(1597,139101174407344),(1598,596719441095838764395118460959),(1599,5111761502069282085085689812615227),(1600,133053390643369),(1601,9039994569492756873358),(1602,968387179649744979),(1603,1094495670428688586),(1604,1171591),(1605,5801308950768048777592174132060182),(1606,87971601817747),(1607,264946673867810079443064709137),(1608,16376529046),(1609,7084265882967285121088),(1610,7084252339176946802713),(1611,7121168378859754864656),(1612,788217906391654539),(1613,96217938935946),(1614,15570804917),(1615,8265069165717538734161),(1616,11584825526706189361181),(1618,1998953),(1619,11585118260681968443421),(1620,9335147000266332225705),(1621,12765628834200420999194),(1622,13355924648408021327914),(1623,67706930173310499835478155),(1624,1008905284121591904),(1625,9799024774),(1626,133603213582510),(1627,1026923531391565992),(1628,8412526040113757872262),(1629,106115422871725),(1630,106115489980585),(1631,8412701696994047139979),(1632,309519165923789313519502458912),(1633,309519165923789306371401580573),(1634,1012654900665982928595003260938),(1635,990912328102273181),(1637,842272647530389643),(1639,133603280773290),(1640,16308985991),(1642,1026923530921762951),(1643,1013396787711590534),(1645,8855148803289835233310),(1646,14429864083),(1649,37782510941182860168790047),(1650,1094495120404078731),(1651,87421308977176),(1652,8265136746105329164432),(1655,80273610948723),(1657,14630674522),(1659,12483190842),(1660,97866333896838),(1663,8633778846316015902747),(1664,8265123242997524987979),(1666,15704416362),(1669,963872585442344983),(1670,123155906691105),(1671,225322920576877649162462814222),(1672,98967590600806),(1673,139101174407328),(1674,70727990267133884027461647),(1676,648554082684100624),(1677,8966144560948835467414),(1678,279803768724178316658479456278),(1679,12322780866295170981919),(1681,11806425149670160719904),(1683,1008889338719428704),(1684,197919140020263),(1685,8265069139324829949967),(1686,23878056036510077672480790),(1687,109412398870107956040917039),(1690,124806113878154),(1691,716157562231423000),(1692,86441553675605619815735313),(1695,16309354677),(1696,56080931741719),(1697,788217906391629969),(1698,106390084321065885076029457),(1699,8043645193034236928064),(1701,117570471193471488694116358),(1702,7896044218846057586715),(1703,1026919682966642856),(1704,34155733428265538667331598),(1705,10551803340134145040398),(1711,18136064199188363872485390),(1713,856725237389638869256136818714),(1715,309514329630138465305336471574),(1719,8855491099955487432747),(1720,12765583798204147130397),(1721,125359426347153),(1722,1085492869623152800),(1723,139104530170044),(1724,968370137823658123),(1725,1139544311555899543),(1726,133605831172243),(1727,1080963428250927248),(1728,73148055835488382084071558),(1729,14020088509750865256508),(1730,125359426871453),(1731,1026944424058552477),(1732,7600896314764337471503),(1734,8855364976073895190575),(1735,10551974491763392094230),(1736,122406174417886809864421391),(1737,133605830647955),(1738,123154966519841),(1739,1085491220019667089),(1740,8966144560948835467411),(1741,1414212750393434138),(1742,309517351501898090115840081937),(1743,1445717609303105568),(1745,1094498968694833303),(1747,1927623107913670682),(1748,10603913246),(1749,14362591262),(1752,1026944424797135051),(1753,16242032718),(1754,986402128519151755),(1755,842270998598467723),(1758,9664389136),(1759,14631485530),(1760,98968060395688),(1761,86441406047601588206510097),(1762,708145227010688799494803505167),(1763,133605831139475),(1764,106114214764689),(1765,5132053817007227000730447018033308),(1768,9298249016213383790760),(1769,16913186940),(1770,8929210537655454359691),(1771,133053592060070),(1772,940910601039015841510602686524),(1773,264946977058585738679398121486),(1774,8634067138824709456011),(1775,16107069552),(1776,118211594535062),(1777,131957100494895),(1780,1715904447336759322),(1781,139104530333863),(1782,106115490005166),(1783,777488611213829415970521333810),(1784,309519165923708233881460408337),(1788,69291121041790809157195973726378098714),(1789,12765561280206010277919),(1790,264946673646399610962649014286),(1792,34458075464564892649193495),(1794,1562831538096660506),(1795,1562782060006031383),(1796,264943047090355745753244368913),(1800,309517351981630540618521722909),(1807,1080987068757049377),(1808,15348200029416728420384),(1810,1032515439619671655611281924127),(1811,710651029405472784137509625887),(1812,1008919579181301807),(1813,1925166),(1815,118209446469678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2966f580e30745 0x1d4c45e8d0d0b79 0xb1c44640d582f6 0x21da0abc8170ea6) (w 0x2b7c3ca417f846a 0x21dc446889310aa 0x2452116c9a7102e 0x10a4208423597ae)) (q (w 0xb4c2f881a684f7 0x242c2af8d3e834f 0xac61bc8c5b056a 0x1a6c289852500b9) (w 0x27dc158852103a6 0x180c44b8b830952 0xb9c309405d8916 0x13540308ca715aa))) (q (q (w 0x122c184869b0a26 0x24e432e86030c02 0x289c3318731130a 0x253c10c40618262) (w 0x74c1ba8379064e 0x198c49c805d00c2 0x4c41848779144e 0x1763018ce31116)) (q (w 0x1594248839907a1 0x134c2f586bd0c22 0x11746fd84b709a2 0x14b43638723000a) (w 0x2d74110825b0c6a 0x1b643538b0f1622 0x199433089850e62 0x180407b8a270cc6)))) (q (q (q (w 0xc4c3bc832f0262 0x4c444a88470fbe 0x180c02e8835065e 0xb3434086968563) (w 0x3e411082e1060e 0x232c5138b0f1622 0x1a7c34c863b0d4e 0x20d409886010562)) (q (w 0x1de207cc60300ba 0xc4434f863b144e 0x20d4197813101f2 0x180c3dc860300ba) (w 0x16408a819280bb 0xdd41a2850681f3 0xac624b8bd0822b 0xbec65d820f196d))) (q (q (w 0x322408d42bd85fe 0x374452c88db1572 0x2c9c0fb8115140a 0xb0e30188508237) (w 0x31742d9885b13ba 0xbfc17d8c910426 0x6340c387ac858f 0xb2417b829300ea)) (q (w 0x14ec3d6418781e2 0x21443358109171e 0x179c30886030e72 0x14bc0c382f917c2) (w 0xc9c13585b10c5a 0x218c3c7819910b6 0xd541bc8373143e 0x3c40fe82a918ce))))) (q (q (q (q (w 0x155a0c3c811058e 0x2f8442d88590be2 0x1822154c187041e 0xb5e17882cd9376) (w 0x36c4d182ad17ee 0x119c16142ad85f2 0x1a446b388530982 0x74c0b887ad10aa)) (q (w 0xd8c0e781c502d2 0x5a60cc881110c6 0x14bc0b4811f0585 0x216c4c78dd70b62) (w 0xaa4156837906e6 0xb1c07889a3030e 0x21d45e7886e82d3 0x36fc02e88ae830f))) (q (q (w 0x16cc0b442a98c06 0xd8c6f583a282d3 0xde40fb8dc903aa 0x1ecc0848bee855b) (w 0x1cc445888f01aa 0x37ac32b40d581e2 0x3540e984a306c6 0x29cc1bc81f7055a)) (q (w 0x38c10a8ded14b2 0xbdc016820500e6 0x22f448a87b281ab 0x108c6eb4215911e) (w 0x72415f82b906ea 0x108a156c2f916f2 0xdd41bc8dd704e2 0x2e52163c2f90772)))) (q (q (q (w 0xb9e40b83270b72 0xae4183c4230745 0x24e41738373057e 0x205c3ca8a410cc6) (w 0x6640ea81cf192e 0x38c05882ad058e 0xafe17c82c901e2 0x2d0218bc5ed14c5)) (q (w 0x200438f8739137a 0x1e544498369066a 0x8ec15b87b3038a 0x205c3a9888f111a) (w 0xdcc14a819901c6 0x304c29084408633 0xefe28f8a408687 0x1cfc3cc823b056d))) (q (q (w 0xd0e0cc8343077e 0x2454333854716dd 0x1e9c2bf8079030a 0x208440e881f0e8e) (w 0x1f021a1c1990686 0xf065c8875f056e 0x148454f8c371289 0x268c1a18cd713ee)) (q (w 0x74c06d82c901e2 0x7341a1c3c1039a 0x31a42d783170632 0x3c41b982951afe) (w 0x1cc06a82bf05f2 0x1b4c0c043198332 0x336c5d489d11562 0x66416480f10686)))))) (q (q (q (q (q (w 0x130a1a1c1cd03a6 0x335c2908db1186e 0x73429783431af6 0x16bc06d89a303a6) (w 0x1ecc0848a8e8687 0x22f4446823b056e 0xd0c40b8753111e 0x66418c8dd70b5e)) (q (w 0xafc17c80f101c6 0x1ca218cc07301aa 0x38c173889306d2 0x16bc19382f90592) (w 0x184c2638bcc85cf 0x278420d8d868687 0x1cd44d28beb03c6 0x128c6e984a30686))) (q (q (w 0x10cc2f3836305ce 0xa5411585af0c12 0xc9c6eb898f04e2 0xc641ba8379158e) (w 0x1cc4d180d5057e 0x1a2c635828081ab 0x209445c830f0d3a 0x31b43a842bf9722)) (q (w 0x135429486110bc6 0x1a84697857f142e 0x1d6c3ac873f0e7a 0x18ec397828700f2) (w 0x1a7c34c868b12b2 0x2ac44e8830f0d3a 0x10fa173ccdb1752 0x1eea18cc2811a2a)))) (q (q (q (w 0x24e42dc831119fe 0x342a1a1c3190d0e 0x1e9c03c89150946 0x73417383430e8e) (w 0xb9e0cc81d503a6 0x88c1e0c2711b81 0xc9c15f82e706f2 0x16f215fc2c9040a)) (q (w 0xb9e3a387a71a16 0x1cfc3b08dc30f21 0x285c43a43d18f06 0xd0c19a87810f82) (w 0xc64346863b07a2 0x7540e981cd05ce 0xdcc1ba82950332 0xbbc15f83e68633))) (q (q (w 0xbfc10280730632 0x35425182fb0592 0x1d3c1508342857f 0x3714143431990e2) (w 0x1a7434f868b0c76 0x336c55889d1061a 0x98e13183190686 0xc360e9835906e9)) (q (w 0xdcc111831715d5 0x1cc12a8263064e 0x128c17d82c9040a 0xafc18680d505fe) (w 0x14cc6898dc084ab 0x2b1a131c1d50772 0xb9a18bc3790446 0x6640e682551752))))) (q (q (q (q (w 0x1cc15f8263062e 0x128c17f820505f6 0x224a12ac5af01aa 0x24e46f5830f066a) (w 0x8ec14086870aae 0x1e545ca888b040a 0xbfc18b88bd038a 0x205c06a82fb0592)) (q (w 0x1cc0718255111e 0x98c0e48b0484c7 0xbbc1e0426381aa 0xafe1ba83790772) (w 0xb9e11182b91b81 0x219c57585af1399 0xd5c44983bf01ee 0xbec16480731b82))) (q (q (w 0xbbe40b87b30f2a 0xd8c44584330aad 0xdcc17781f7044e 0x66413182ff05ce) (w 0xbec15f8775039e 0x1cc071825501aa 0x35417d82ff089a 0x219c68d83a2857f)) (q (w 0x45c43b877501ee 0x1a3431d81831a72 0x66403c8915050a 0xafc18b8753117a) (w 0x205c44782630f66 0x35417f820504aa 0x35603980e31346 0x35442a84a3079d)))) (q (q (q (w 0x3560b4807301c6 0x5a60e682350f59 0x8d61ab82b906e5 0x66442a8d8d02d1) (w 0x9560e68cd682d3 0xc5c1b981d306c5 0x7dc0fc820f0446 0xb2407883be84c7)) (q (w 0x216215cc2f905fe 0x14f215fcc67145a 0xb4c69f82f90786 0xbbe4c7837485cf) (w 0x6146858d5307a1 0xc662d580d4862f 0x21621a1c0a901a9 0xdd41bc84450576))) (q (q (w 0xb2453943599256 0x354c33189391bde 0x1e3c4e387ad17ae 0x6640ea81d3039a) (w 0x3541a1886306b2 0x38a418c881100e6 0x360a18cc0730632 0x1cc41888dfb0ba2)) (q (w 0x4c43318939130a 0xc621a1c4cd11ee 0x86206ac0d50b5a 0xafa18ccc7b059e) (w 0x3541a285b3197a 0xdcc65a83a2857f 0x1cc06a834501c6 0x32d431742bf857e))))))) (q (q (q (q (q (q (w 0x2fba1acc3731bda 0xbe44eb8a29092a 0xd641a0803705f6 0x268c581888b0a5e) (w 0x215403980e30b5e 0x35415f807301c6 0x84c1448cb88783 0xdc144c2f9041e)) (q (w 0xafc4d183c11976 0x6414442bf81aa 0xa264d18cbb057a 0x6417f42bd81aa) (w 0x27a442843c185f2 0x1eb43b780f7175a 0x1e1c310811b02d2 0x30f41ee827304d2))) (q (q (w 0x641f38345074a 0x268c15e80730a22 0xafc08a81cd03aa 0x46e06a83c1040a) (w 0x2c0c190834513ad 0xbec07881690b5e 0x1cc288811b12c6 0xafc08a81d5057a)) (q (w 0x46e06a83c1040a 0x112c06c85af0f99 0x3c4251825502d2 0x46c16c8cd105f6) (w 0x7540e683c1040a 0x144415e8073022a 0xb0a08dc0d5057e 0x30ac514885b092a)))) (q (q (q (w 0xdc0b4c2fb0b56 0x46c5d589a30152 0x25dc10c426981aa 0x270465c833f06e6) (w 0x2eac01b8cd504d2 0x3544d180a90782 0xb640b440d58236 0x6f467389ca8237)) (q (w 0x66400487490a6a 0xa601487a282d3 0x6f6088826b0af1 0x9a6667857903cd) (w 0x3740de8d351451 0x6f63a2800f0222 0x31444298cd118a9 0x1eb40cf81810cc6))) (q (q (w 0xc9c414878f10c6 0xb641a5847d022e 0xaf606a81fd069a 0x3c415e85b314e5) (w 0x2fa215ec2d903ee 0x5340a881050212 0xd341a5847d057a 0x6f416c80d503fa)) (q (w 0x263c607899a857b 0x3e215fc1f905ea 0x280c16c801700a2 0x2fa207cca0303ce) (w 0xafc07c814d02a2 0xb6406a81050212 0x3e63a282bd037a 0x14bc03985af0755))))) (q (q (q (q (w 0xd9402081230406 0xc9c07880d50286 0xafc07c811b057a 0xaf63a2811705b2) (w 0x16cc0d2824b00e5 0x1ba435d87cf0eca 0x35408b82bd0f96 0x1d1407881bd0236)) (q (w 0x2c020d2c0f9064e 0x1d22125c685040a 0x343412587a9056e 0x1064471815d100e) (w 0x1504078810d0932 0x16d451485df0906 0x295c126852f00e6 0x8c40f3805100b2))) (q (q (w 0x6f406a81a51406 0x3e408d8745064e 0x9a2028ccd105b2 0x1d14028816d19a2) (w 0xcf207cc65700a3 0x65a08dc38d0bee 0x27e0a8809f020a 0x2e3a0d2c2110781)) (q (w 0xa7c6b741e78a5e 0xaf62f685dc8497 0x17ca15fc5ad05a9 0x4dc3fc42c3871e) (w 0xc8669b8ce685ab 0x27d219ec00b1719 0x5b413443a589fe 0x46e1c9811a84d3)))) (q (q (q (w 0x37721c8c391150d 0x13547084393931a 0x860fb80208757 0x322a163c115058d) (w 0x77c11f43cf82f6 0x67e0cf8458847f 0x3021e8c14d1845 0x14e43b340c195f2)) (q (w 0xfde03e853e87eb 0x654017c02f0561 0x10f404b84190396 0x10e02184168563) (w 0x72200c1551389 0x162c060401d8206 0xa7446481828183 0xa7415b440380f2))) (q (q (w 0x5662748158856f 0x1872202c1551b6d 0x3014432440781e2 0xbe21f2c3e50822) (w 0x612203c2fb080e 0x2624436441181e2 0x21c440980470542 0x24220bc8650e9e)) (q (w 0xa4c2da409183f2 0x24644839104ae 0x36c2f68cd713ee 0x102417c82ff18d2) (w 0x31ec0e689a301aa 0xbfa12bc37306ae 0x32a4640411f823e 0x3204107811f0a5e)))))) (q (q (q (q (q (w 0x319c2d885c30a5e 0xcc434411f9346 0x9bc2b88a791646 0x17b421983c30b6a) (w 0x35420482ff18d2 0xddc616426f9346 0x319c11a8c6906e6 0xf040fe81f706ae)) (q (w 0x8d413785c2846b 0x140c17742358782 0xdd41bc82710b86 0x94e54b825284df) (w 0x94c3dc81a300b9 0x2d6c4548a2310fa 0x1d5c3bc88e513ee 0x12a44d18603115e))) (q (q (w 0x105c3d7405d81aa 0x2d6c43782531446 0x21d43a788e513ee 0x25041dc89a300ba) (w 0x31742548c5b00e6 0x129c0fc80db01de 0xbe4115860917d6 0xde411182ff1806)) (q (w 0x35408a826f0946 0x17608a84a318ea 0x1e5c45782b90f71 0x3174220858d0c06) (w 0xb2406d822b0c12 0xd8c17c82ff06e6 0x6640fc81f704c6 0x128c0e981d5039a)))) (q (q (q (w 0x1ee2115c05d0a42 0x94e3cb88af077e 0xb6c220858d0c06 0xb2462e82f1143e) (w 0x8ac2af8a730c12 0x354204827d17ae 0x74c0ea81cd0332 0x17429084a30952)) (q (w 0x21d41df87ae8457 0x98e12986030f22 0x198c39885b1030d 0x21d43d783351792) (w 0x21f20c3c7910ee2 0x2acc03083c9097e 0x1d5c4cf87790f72 0x61a030c603115e))) (q (q (w 0x3640308be10bce 0xb422582551672 0x98c16482fb05f2 0x7340cc822b00e6) (w 0x128c06a81d303aa 0x1632030c05d0a42 0x61e3a787af00f6 0x36a407b86030ef1)) (q (w 0xb6c2ec8441030e 0xbfc16483e717c2 0x148403080f105f6 0x7540e681990946) (w 0x18606a805d03a6 0x61e3bc80f704a5 0x342c40980fd0c35 0x20743d3807b0946))))) (q (q (q (q (w 0x66406a80610e8e 0x18602e81d5039a 0x18407ec4a317d5 0xdcc19f85c280c3) (w 0xa241ac422b964e 0x6f412a425380c2 0x335401b89d705f6 0xf041298341067e)) (q (w 0x1764d1805d00c2 0x30f412b8deb0cdd 0x2baa030c05d06f2 0x24451685c318ce) (w 0x56431040919222 0x319c1398af314b2 0x7342fc85c31a9e 0x4541a28be10446))) (q (q (w 0x268c03080910782 0x8d202ec05d061a 0x31ec02e8073014a 0x17463d8c3d023e) (w 0x62a048c09100c3 0x16d44fd80c10976 0x2bcc66782731572 0xa2c18c8d4f0b86)) (q (w 0x2441e083450446 0x268c06a840900c2 0x24624d8bee80c3 0x29cc46d85d905ee) (w 0x222c0fe81f713ae 0x174030807301c6 0x108c1f340a597c2 0xd8a060c06114e6)))) (q (q (q (w 0x6f40cc88170872 0xde43ed8ab50f66 0x88c10889d706e6 0x35405280c103f2) (w 0x1cc071888b111e 0x270a052c05d00c2 0x35f417d852f0aee 0x275c3ed82db15ae)) (q (w 0x17403081f90422 0xd8462e80908183 0x30453988db05ee 0x222c5f080a510ee) (w 0x174030807301c6 0xbfc6938b8a8123 0x38c445809105f2 0x16c4048c05d00e6))) (q (q (w 0x287c64082d6814b 0xf0417c809100c2 0x2fd45fc83728183 0xf044d18c89014a) (w 0x32cc04880c105ce 0x29617c82ff01b6 0x1f1c37b84250a39 0x1f6c49f86e90e26)) (q (w 0x32ec4a0819914ea 0x35417385c306aa 0x294109820f00c2 0x306048805d0a5e) (w 0xf9c0f28cdd0cad 0x29410980610182 0x24604885b10122 0xbec17f8a5513b9)))))))) (q (q (q (q (q (q (q (w 0x3542048109014b 0x1ca060c0910012 0x71409c8677154e 0x36e060809100ba) (w 0x16c40f1851d1ba5 0x1cc63a8beb0d36 0x102403080e30d22 0x17454780c101aa)) (q (w 0x2eba060c0db0182 0x101c6728b0b1876 0x21dc30483e3190e 0x22f421b89890aa2) (w 0x2444d185b100e6 0x10244478c9f1116 0x35402e875300f6 0x34040988aac823f))) (q (q (w 0x11ea0acc40910ee 0x277451282f717ee 0x5642338ce5171e 0x223447287ff1616) (w 0x155c173811f0a5e 0x327c3d9860310ce 0x224c3a988171116 0x18402e89a3111e)) (q (w 0x1024048800f0012 0x2cea08fc0c101aa 0xe4c5fb839509e6 0x119c5c78463094a) (w 0x3c02e89a305ce 0x29c20acc52f0122 0x1e5c1a88373052a 0x155c457851d0afe)))) (q (q (q (w 0x1a440608159143e 0x47c07180730812 0x21ca111c0d500c2 0x195c17385c3041e) (w 0x22bc28e879706aa 0x1cc048800f0012 0x17a11ac06101c6 0x8d430188750afe)) (q (w 0x102434880c10446 0x35403d8061023e 0x21bc0ac855680bf 0x30402f88a90c06) (w 0x16c408f80e300e6 0x17e08f80e300e6 0x1b4433588f71b7d 0x1bac47f422387ca))) (q (q (w 0x94e06a897f046b 0x2406a84090149 0x3c46a840a58122 0x17c2d38223014a) (w 0x47c20486910182 0x111a02fc0d500f6 0x102444084d90b4e 0x17c06a811f0182)) (q (w 0x155c2d381588447 0x17c455822317d6 0x47c07180730182 0x180c0ac874e80bf) (w 0x38c03980c10aae 0x1cc2d88757023e 0x1d3a111c11f01c6 0x359c24680f1014a))))) (q (q (q (q (w 0x1d7c111875115fe 0x354204869100be 0x103202fc061023e 0x169c31187bb0a8a) (w 0x1bac377897f134a 0x102458687b10a32 0x1eba052c06101aa 0x155c30185a702b2)) (q (w 0x2943dc80e300e6 0x1a44060805f0f72 0x17e06a8409023e 0x2fb440f83cd1029) (w 0x155c12985a702b2 0x38c03986031026 0x1ec40e8821023e 0x17c3d380d50e8e))) (q (q (w 0x3c43a2405f8182 0x38c5eb89d7042a 0x35420480730c6e 0x2f84102806100ba) (w 0x75a052c05f0782 0x32ec10785c31996 0x45404880a5049a 0x29602f83c100ba)) (q (w 0x83c18e83710455 0x1844b9824d004e 0x2440a681150782 0x275c52b85b4804f) (w 0x2940a680270c6e 0x102402f83c117c2 0x9e048806101aa 0x5543318c5110ed)))) (q (q (q (w 0x3c452b88eb022e 0x275c01b87450b6a 0xc9c4498c970f2a 0xd6407181f903ee) (w 0x35420480731336 0x24400480611346 0x73c02e83c10162 0x17e01381150392)) (q (w 0x17c10782b30455 0x56a02fc0270782 0x230c46384ab190e 0x19c01a80bb077a) (w 0x287c2e185ef051e 0x268c5f0820f05ea 0x17c004806100ba 0x2de41b980910116))) (q (q (w 0x9c1598379039e 0xa4c1228362806b 0xde40e78035131e 0x184159808b06e6) (w 0xd602f80270122 0x73c64b83bf0f29 0xb1c15682c901e2 0x205c05882f905fe)) (q (w 0x7e40fb83de80cf 0x224c033899b14b2 0x17c01a807301c6 0x24030805d004e) (w 0xa2c52c40278122 0x36c68640358012 0xd416382ef06c6 0x4541ba837904e2)))))) (q (q (q (q (q (w 0x18402e80270332 0x66403340278122 0x172a01ac3c1058e 0xe2c1de85a50432) (w 0x2c5a02ec0270152 0x34b414a83731662 0x12ac08484950f66 0x26b4304848700ba)) (q (w 0x16a466a80d504fa 0x4540cc83c1040a 0x2eac01b82fb01e2 0x17e4d180270152) (w 0x17a030c5ad004d 0x17e030807301c6 0x12aa033c5a9004d 0x7dc02e852f1b46))) (q (q (w 0x32742438a7314d6 0xbec01689ad0c12 0x1761b980270152 0x7243d98b2b102d) (w 0x1741648157111a 0xc9c1bc827d01aa 0x17c10280e306e6 0xc1c10c405d80ce)) (q (w 0x9c15d82c104fa 0x108a02ec0e300ba 0x19e01382bb0582 0x222c02d839d16e1) (w 0xd8c433826b04ea 0x7140c48109031a 0x18ec47587b31782 0x16e434e869f0d9a)))) (q (q (q (w 0xdcc1bc83270332 0xbe416482d300ce 0x17c40b82ff01e2 0x224c01a875300fa) (w 0x38c02e80270152 0xd607183a301aa 0x223202ec5ff1115 0x38c01a805f8b52)) (q (w 0xd60138a2b004e 0x170a048c1d515d1 0x24ac1bc8271088a 0x862052c02706ea) (w 0xd2058c027056a 0x19e05880670cde 0x2c661c83171891 0x3064098d4d0621))) (q (q (w 0x30430181871039 0x2c433189391b56 0x184039840917ae 0x66404880a901aa) (w 0xd405281cd03a6 0xdcc1648327004e 0x2eac01b409180ce 0x2c601380a91346)) (q (w 0xd405884a30121 0x9540de83628123 0x9c0548c9d14d6 0xdcc01a80a503a6) (w 0xbec17c802d00ce 0x16b44d640358122 0xbe40168027006a 0x29ca013c09105f6))))) (q (q (q (q (w 0x24401381f700c2 0xb60ff89f6804f 0xd63ab8e0910b5 0x5d2030c2a911e5) (w 0x1b02033c77901ee 0x389c47c40918c06 0x249c3a840a5865e 0x2a63a387490ebe)) (q (w 0x2212058c1311955 0x9dc39940c198c2 0x3564bc8d7714f2 0x36e33189cf1959) (w 0x38e6bb827714f1 0x2a63a986910151 0x218a08acd2b0f65 0x21c42f411f899a))) (q (q (w 0xcec41241578f7a 0x214a0acc9910f12 0x70c37c411f823e 0x130c5e184c482b7) (w 0x6261978a60830f 0x32344b68bd30f95 0x183c15841c58812 0x32fa0e4c50d087a)) (q (w 0x5a40e241cd87c2 0x6dc3c585350332 0x1320b4c82f0e92 0x1094414404d804e) (w 0xf8c57741b79072 0x73e2128820838b 0x1c820e9c2e10c69 0x75628b851b0842)))) (q (q (q (w 0x162968005047d 0x14041ca85990c41 0x8566f4861483af 0x36aa0b9c17313dd) (w 0x180402642198946 0x8ae301804c8447 0x132016c3dd0059 0x2a9211fcb830782)) (q (w 0xdb412f80c505ca 0x1ac40b3816506d6 0x2c60a40c58cbe 0x3140d8873c82cb) (w 0x184c2e787490eaa 0x24cc31e872f0e4e 0xeac0938c4d0dca 0x9c3a4833b09aa))) (q (q (w 0x1dd40dc876a818b 0x6c43ca41678ec2 0x35dc091835e8363 0x102071c5f501c6) (w 0x1f2a0dcc62909d6 0x27dc43442458206 0x3ac45542538bda 0x22bc2d788a90b56)) (q (w 0x95e2d788a884ab 0x2f5212fc89709cd 0x2e7c3144263804e 0x12da137c0270332) (w 0x41405042738262 0x45c09887a90143 0x1e40254275804e 0x102407c4289853a))))))) (q (q (q (q (q (q (w 0xa2e0e58b9e81f3 0x222c40e89bf115d 0x180c147c847112a 0xab60268beb03c6) (w 0x232a030c0610099 0x1682159cb0f118a 0x243c40e42b58b66 0x1d5c4c985b300e6)) (q (w 0xad4301869b03c6 0x71c2d781170b56 0x98c5cf80a10516 0x28625180f9009a) (w 0x180c0d48d41056d 0x2a144c985888517 0x1cc11d828b0eae 0x78c40e88970b66))) (q (q (w 0x28402686031b56 0x128c07c85af04c6 0xbfc52a82fa8143 0xa2e2d5810b13e6) (w 0x167c1a684f10c41 0x2e6466a83e71616 0x33441e08a730216 0x3e62d580f9034a)) (q (w 0x32a42fa886901a9 0xa2c32b82ad0bda 0x16bc29789a301f2 0x1cc2d580a104fa) (w 0x84417f40f98b66 0x131c266883d01aa 0x14bc0d382751492 0x119c406882d0b5e)))) (q (q (q (w 0x20cc204855700a2 0x9c41a80a1105e 0x98c08589f308ae 0x286050826f01f2) (w 0x20bc3a4850b1071 0x98e08589f281f3 0x9be30f8a3306bd 0x28a423780dd0e89)) (q (w 0x6fc190427585b2 0xad62be87e48517 0xade193816d02b1 0xae6193832302b1) (w 0x1f2a15dc4cd1115 0x1ae43528713137e 0x1d4a160c93f0dd2 0x1cfa163c0ab169a))) (q (q (w 0x3232062c751018a 0x72c6a142d7838e 0xb9e2738d7485cb 0x29fa177c4f5198d) (w 0x131426083c9098e 0x1bac58984bc85e3 0x60c4da86610792 0x1882178c2f1022e)) (q (w 0x8c414942f58aea 0x9c0858244860f 0xc36093878a848b 0xc5e26484cb12bd) (w 0x66437c8c8d04c9 0x1dd41b38167188a 0x2e3c00341679b2a 0xc66712800684cb))))) (q (q (q (q (w 0x1a18eca2f1aa5 0x1b9c00343218bca 0xcee0198a78866b 0x1daa0b2c165000d) (w 0x31fc406433f82ce 0xd1668c87408683 0xd140dd81a90ec5 0x4c419783108377)) (q (w 0x6860d0851c868b 0x20744558ba704ad 0x118447088af0de6 0x95e1f0838d112e) (w 0x16ac12b849d1115 0x22bc2768ace84af 0x222c3dc881d0342 0x106c21e814f02aa))) (q (q (w 0xeb445484190e86 0xe341c782570b5e 0xf840468009112e 0x16cc03985ab1156) (w 0x10640048bd08343 0x225c3cb81a111c6 0x68642d808d07c2 0xb7a12bc467000d)) (q (w 0xb4c00342df8b9a 0xd462ef800685a7 0x1a1aac5dd000d 0x240400343578bc2) (w 0xd7e2e6847286b3 0x1a1b0c5ed000d 0x1734238436388ca 0xdc62e6847486cf)))) (q (q (q (w 0x1a1b9c46d000d 0x17bc00342d985b2 0xb6e16d800686eb 0x14c21bbc9df000d) (w 0x28a400343798b9a 0xe7652b80068723 0x1a1d1ca79000d 0xb0c00343b994b6)) (q (w 0xefe55a80068587 0x1a1e1c9b1000d 0x2a8400343dd87f2 0xf96596800687bf) (w 0x1a1fccb63000d 0x17345d041418282 0x48e0918006880f 0x2eb2206c5cd1769))) (q (q (w 0x17344eb44178b9a 0x10de4bc80068847 0x1a072c0e5000d 0x334400343a98752) (w 0x10f650880068873 0x1a21fcccf000d 0x30b400344439602 0x111e2e68c82888b)) (q (w 0x1a225c5cd0bf9 0x339400344338866 0x114e68d8006889b 0x1a22cc5cd13f5) (w 0x17d4003445d9aee 0x119653b800688c7 0xf9a233caa9000d 0x173432b43e78b9a)))))) (q (q (q (q (q (w 0x11be2e68db288db 0x3202238cca9000d 0x173420044738b9a 0x11d63a280068803) (w 0x1a23cca75000d 0x35f4003447b9b8e 0x121e4cc80068907 0x1a244c5cd1b01)) (q (w 0x17341e844979b32 0x12662e68dd487a3 0x1a24ec5cd0b2d 0xcc00344ab9b26) (w 0x4ce09980068067 0x1a092c125000d 0x5b400344bb990e 0xede1db800682db))) (q (q (w 0x1a074c0e9000d 0x173424044bf9406 0x132e4e980068903 0x1a15ec2bd000d) (w 0x66c00344d389ee 0x93e12780068337 0x1a26ac997000d 0x14400342bf857e)) (q (w 0x139e2e6880280a3 0x1a27bcc51000d 0x79c003426984d2 0x6f60de800683cf) (w 0x1a0b7c5cd02dd 0x69c00340298052 0x61e2e68186834f 0x1a11fc5cd047d)))) (q (q (q (w 0x71400340d581aa 0x13ee29b8006838b 0x1a052c0a5000d 0x94c00342b7856e) (w 0x38e071800684a7 0x1a13ac275000d 0x22fc10d40078676 0xcee3be88208437)) (q (w 0x1ea440687c3106d 0x1742554503905a 0x141e07f8203032e 0x180c2ff816510cd) (w 0x141c05180ff1116 0x25c09b83b28147 0xece0cc81950322 0xd92083c107183d))) (q (q (w 0x9c1a8831f06c2 0x7a40b581eb0276 0x53408381f303ea 0x262c244413b8292) (w 0x7a40a885b302f6 0x41c0a4814d0276 0x65c1488a128277 0x4ec0838c1d0202)) (q (w 0x42080c13b1af2 0x25c2083c2af0556 0x25c40f2413b8272 0x16642fd41499836) (w 0x80610086210c3e 0x20dc41483ab0f15 0xabe29781a68523 0x59a1d5c1f91459))))) (q (q (q (q (w 0x2b145a34167837e 0x14462128a4e8a0f 0x144e1ca83ff01a5 0x147e0e3813d0df9) (w 0x11262ac84491651 0x7fc224850105d9 0xc3441641ff8b36 0x24a456287ca85db)) (q (w 0xf1405c430d973a 0x6c60df81b0878b 0xcfc0d88c95105d 0x348c14f89fc8363) (w 0x1f6c0e087ca8893 0x279441e4015802a 0xcbc64981c182b2 0x131c22a45018c16))) (q (q (w 0x14424c83708a43 0x28408643718812 0x238c20c452581ba 0x8ec682452b811a) (w 0x14c62ff881d0b5e 0x14ce46581311461 0x14aa292c4950a49 0x16841b6452b9346)) (q (w 0x7040ac880c8a6f 0x1cc301825482b3 0x9564d18db08383 0x28d426380eb0fe1) (w 0x1c4c3748c250572 0x339c0f981f103ea 0x63412c896d0986 0x1064158818f0136)))) (q (q (q (w 0xbc2d5807304aa 0x1442d7851f0b66 0x10245b5847f06ce 0x424082802701ba) (w 0x29320c6c9a30a4a 0x42406e804d06e2 0x11fc0ae418f8a4a 0x20f20aec9a3031a)) (q (w 0x20dc41c880d0a3a 0x20d20c6c78b105e 0x76c5dc8603055a 0x64c3a181990876) (w 0x105454f89a3029e 0x57406e83710b5e 0x63c2928109004e 0x2420aec5b300e6))) (q (q (w 0x63c292810501ba 0x37404d815c81bb 0x256c248415d8a4a 0xbc20c418f8a36) (w 0x57404d8a9f07c2 0xbe2d580dd0a4a 0x10bc4f086f11a89 0x5761af803281bb)) (q (w 0xe520b9c9a302e5 0x268c27641f19346 0x9564d189ee83eb 0x42009c9a30025) (w 0x268c00640119346 0x9664d18b0a801b 0x13ba158c9a307b9 0x268c21842b99346))))))))) (q (q (q (q (q (q (q (q (w 0xd9e4d1874286bf 0x30d21b8c9a311c1 0x268c62743959346 0x10564d18cb687bb) (w 0x33521d4c9a30751 0x268c22944319346 0x114e4d18d848877 0x268223fc9a31b0d)) (q (w 0x268c59b44ed9346 0x125e4d1849689df 0x139229dc9a31431 0x268c5ad44e59346) (w 0x113e4d1844e8a7b 0x2b2141c9a30505 0x268c01b40ad9346 0x8be4d1822e806f))) (q (q (w 0x75a06ac9a301a9 0x268c0e441d79346 0x14fe4d18d728393 0x94a0e6c9a30399) (w 0x268c17342539346 0x15064d18d7485cf 0x41a0e8c9a303a1 0x268c28941079346)) (q (w 0x147e4d1851e8a27 0xf022abca9106d5 0x7f60fe84318862 0xf5e1f083d707b9) (w 0x20da1eec49317a1 0xfa437a8289004e 0x1f8c42484c3098e 0x8320d5c1ab1132)))) (q (q (q (w 0x874318867d0a8e 0x16fc0ee801b018e 0xa140c28183016a 0x2554335864d134a) (w 0xa8428586f50dde 0xdfc1be82728037 0xdfc1be80ec816b 0x12dc4ba87aa81db)) (q (w 0x8761bf837d016a 0x6b43a5853f1089 0x209c3d580410352 0x8ec1968b848353) (w 0x514020880f0f1a 0x209c08b814f02aa 0x2102139c849004e 0x211c25182898c06))) (q (q (w 0x2104301884687d3 0x1db40df85108927 0x9c413837d06f6 0x142e42583e9108a) (w 0x142c288c5af107d 0x1fdc14f82728ab7 0x1a941f083770b66 0x20fc2ad84fb04c6)) (q (w 0x212c24982570a16 0x16ac131c027104e 0x142e2d687f684e7 0xdec08b89ed010e) (w 0x1eac0d6826306fa 0xfa44228027104e 0x3c4049850a8ab7 0x1eac0d6855b0876))))) (q (q (q (q (w 0x9c413837d06f6 0x20fc13183e9108a 0x29b40a5426384e6 0x98c084843b0936) (w 0x962131c49304ae 0xca139c3611612 0x124c13182730b56 0x209c0d68c428a17)) (q (w 0x3b449986eb004e 0x203a076c2631086 0x212441f86dd08ea 0x1eac08485a90b56) (w 0xe042d687f701da 0x210c266849306fe 0x2114285884f04c6 0x59c52740ed87d2))) (q (q (w 0x128c0d6c845084a 0x9c413837d06f6 0x142e02880ed1096 0x1356193811709a9) (w 0xc2a285c50b0925 0x1d404d87ab0352 0x210c013837f06fa 0x20fc285880f04c6)) (q (w 0x45c48387aa8617 0x1c2437184b7016a 0x8ec352856f0616 0xdf4288884909f6) (w 0x142c407837f0702 0x28424982631086 0x163c3c6430b907e 0x87409d81170dc6)))) (q (q (q (w 0x9c41381091af2 0x98c421850b101e 0x213a10ec493107e 0x148c51c857d088a) (w 0x212c1c0837d1092 0x369c19385b101da 0x1b8437180f112b2 0x6a405a81310a66)) (q (w 0xdfc1be821d0f56 0x210c285880f004e 0x1a9418587f704c6 0x124c41f80a109f6) (w 0x23041f488448353 0xdec05a86e10d9a 0x203c131884306fa 0x3b442581a90a16))) (q (q (w 0xa9c3588b96843b 0x12dc3c6874b0dca 0x65408b81c70396 0xdfc1be8109120e) (w 0x3b44258027104e 0x98c421850b101e 0xa26144821d0f56 0x180c08b89071081)) (q (w 0x23043658985096e 0xdf41bd8289108a 0x6a4131884306fe 0x8743d580ed1096) (w 0xc5ed421d908e 0x180c10d874b0b42 0x1a944208c99141a 0x64464681050212)))))) (q (q (q (q (q (w 0xe1c1c18385038e 0x1b444aa8027104e 0x1e3408b897f0e2a 0x1eac1bf84b7024e) (w 0x104c3658985016a 0x212c0d4821d00ea 0x210c1be837b01da 0x6b4285880f04c6)) (q (w 0xdec076884b0352 0x2d6013882706fa 0x3282076c5ff108d 0x3b405a41a9865a) (w 0x7f40d284ec816b 0x204097818281db 0x2d40798cc4835b 0x347c2a48cac8437))) (q (q (w 0xf3437086cd12b2 0x2914251882e843b 0x358c22b82bd107a 0x1ea4098821d17aa) (w 0x14bc41a84ad0812 0xf3411d887b0ac2 0x15842048de2843b 0x56c49487ca84c7)) (q (w 0x9ce01982728513 0x10241848603009a 0x98c43d8835095a 0x133432381fa84c7) (w 0x128c144882f0e92 0x1024301804d003a 0xb54144430b906a 0x20f418582908513)))) (q (q (q (w 0x1584204830904c6 0x87610e83cd0476 0x33e2006c1a50019 0x3416c8143027e) (w 0x3621f83470696 0x15ea09fc2ab1865 0x16a45d883231766 0x7c2131c25107c6)) (q (w 0x23c0cb429188c2 0xaae0e18736811f 0x1ea2185ca2f0301 0x6ec3b587490346) (w 0x224c09980a68347 0x4c418540a7864e 0x6ee29784708267 0x309a1bdc3f90995))) (q (q (w 0x4dc007800b05aa 0x288c12a413781fe 0x24a449f425584ae 0x6021bec2d502b6) (w 0xdfe05a81850fa2 0x247a1c0c0b51529 0xd661ac82650906 0x134132847b03d1)) (q (w 0xd6630185ff06b2 0xe0e6ef810b08e9 0xe160a981550dd1 0x36606f80d905f5) (w 0x3645f58ddf092d 0xdac11080cc81b3 0xe1e358863d06da 0xfa66c7893b0351))))) (q (q (q (q (w 0x310a0e1c1c31a85 0x377c27d44139246 0x984656449397d6 0x6b410d4261879a) (w 0x2d448244978302 0x142e05a8630896f 0x1a4a288c0b50c65 0x2d44af4523816a)) (q (w 0x157605a86bc8ab7 0x2d622afc0b50c4d 0x2d45a74565816a 0x15be05a8ba28ad7) (w 0x26fa2b8c0b50e41 0x2d46c84573816a 0x15de05a8d4a8aeb 0x112025c0b50095))) (q (q (w 0x2d40ea4045816a 0xc5e05a831683ab 0x110a00dc0b50035 0xd8425a8609044e) (w 0xcc2048050816b 0x2d422e84ad17d6 0x3c456640b59172 0x3a423a839d0f7a)) (q (w 0x14bc5e3838303d6 0x12cc26a8d8281d3 0xe4421e84570bce 0x1bd433580e9099a) (w 0x1bb439886eb1266 0x2d65f580b51886 0x902006c00d097d 0xc02074c6a7022e)))) (q (q (q (w 0x95c4f382d90216 0x1ba422684be844f 0x89e113838501b2 0x223c11380b51101) (w 0x2d601384a31c3e 0x3022113c3090099 0x9c144415d82ba 0x38e01380e28483)) (q (w 0x15020b6c3d102d9 0xc2428041d183a2 0x89e15482268513 0x53c6da802f0989) (w 0x243c45442a987c2 0x16bc63189930eae 0x207441a87970342 0x51408b80270812))) (q (q (w 0x6a0d0c5b300e6 0x1d243d4882f00f2 0x13430181a08037 0x95c20480510343) (w 0x100c6de43098b56 0x1a6c479811d065a 0x1044d98dab009a 0xe0e039811d809a)) (q (w 0xf841bb89b30099 0xe16013840900a2 0x16bc2d982ad00e5 0xe140dc85ab06ee) (w 0x130c27a80270552 0xab6204805107c2 0xe0a1e8c42f0e8d 0x10240288027013a))))))) (q (q (q (q (q (q (w 0x9e4282805a813b 0x31741698dcb121a 0x14401385af05f6 0xf8426285250812) (w 0x27202dc5ab0552 0xab4287805b011a 0x13141b183770716 0x16e15483e10986)) (q (w 0x7843ac81ab1119 0x35bc5c888d301d6 0x168429b89b90d4e 0x130c2638075011a) (w 0x1062046c07307c2 0x5642d7808d075a 0xea41b381cd0b66 0x1024028800900b6))) (q (q (w 0xe140dc85ab06ee 0x9c15483e10986 0x131c2d981c080b7 0x10240288377009a) (w 0xadc01382a90372 0x16c274838509d6 0x68202dc3e10986 0xe2c2048051090e)) (q (w 0x143a046c05b0b56 0x16bc297808d057a 0x514220838b071a 0x14402d8309001e) (w 0x207a046c2a90812 0x2034410882501d6 0x1cbc3098388813b 0x27418886990d4e)))) (q (q (q (w 0xd5419085e70592 0x16cc29785ab00e6 0x131c02081170b5e 0x564154800f0882) (w 0xc241f0808d06e2 0x5142048051004e 0x19ac171405b80b6 0x2d5a046c5190dea)) (q (w 0x14c440e88af053e 0x16c08b85ff1bbe 0x21ec2d980730b56 0x53c020802700b6) (w 0xbc20341a1804e 0x3c00484c50357 0x6840dcc05b07c2 0x5140dc41a18b66))) (q (q (w 0x20ba0d0c1a10b66 0x6e3a4801b085e 0x1cc00d80eb05b9 0x6e29a8d051bbe) (w 0xc9c1918247006d 0x6e013803b0036 0x131c00d83dd0a55 0x6e017800905f6)) (q (w 0x6a01bc4a109c9 0x98c23082a90b56 0x130c379803706f2 0x68424c815507c2) (w 0x96200dc5b300b6 0x16c24c8155128e 0x6860dc80378036 0x7d41d383bd0231))))) (q (q (q (q (w 0x4640d584bc8233 0x16c1f0800f0012 0x68402780370036 0x16cc01b805b0446) (w 0x1e545a48816801f 0x130200dc3691126 0x1b5c4f6403784ae 0x24b42df405b8182)) (q (w 0x51c41e411991d2 0x7dc1f241a1804e 0x21c2d588628357 0x8c434284e300ae) (w 0x3c40fc8365001a 0x10e417d82051336 0xb6419381ab0886 0x6ae0398027107a))) (q (q (w 0xb6421c826905f5 0xc820d5c1ab0373 0x16c429780c10ac6 0x10143318885130a) (w 0x44408b893f0302 0xbec078824f097e 0x1440d582d90872 0xdf415f847c8223)) (q (w 0x1a1454680570ebe 0xc94118824d00e6 0x81449f8327029a 0xefc22184390372) (w 0xb6408887c100a2 0x24fa02bc027107a 0xb641df843912ce 0x15c0d087c10332)))) (q (q (q (w 0x53409c815880af 0x68625182268223 0x6ae110825b167d 0x9c41e81470341) (w 0x51e02b87c1104a 0x1e7c0ac8bbf121d 0x68641e829d104a 0x6840e0c1c703a1)) (q (w 0x14241e688628343 0x131c3cf81590392 0x1d7c6cb81cb06fa 0x1cc5c881470342) (w 0x9c2d488b50b5a 0x51e4428057104a 0x2b020d0c9f9106d 0xb2423341cd994a))) (q (q (w 0x91e21282f083c3 0x23da127c57f15f5 0x80212dc4cd125e 0xc5a100c35b07f6) (w 0x4c44064263885a 0x2e742834269905a 0xaa61ed84ee84f3 0x1e2a156c4e70935)) (q (w 0x6be0da8749035e 0x18a402081730345 0x9c0d84173804e 0xadc0cc8278856f) (w 0x6640b3830c84f3 0x59e13c82b7004e 0x2e405e82290071 0x2f650d81f08073)))))) (q (q (q (q (q (w 0x128c01381670c8d 0xd741ad801082cf 0x9e614980728453 0xe8a0b3c16702e5) (w 0xf1401c41738b26 0xafe2b28b5e856f 0x310a121c24300e5 0x234443b42d3957e)) (q (w 0xb8c5ab889285c7 0xc3606c86e88613 0x7760ef81dd050d 0x20a20efc297070d) (w 0xa1218bc82d135e 0x207a125c2870496 0x9fa1adc81715fa 0x18d40ea435d9246))) (q (q (w 0xaa414843638606 0x2c3a148c1450982 0x131c50e42a986c6 0x3643cd84411aa6) (w 0x5ec04382f1084a 0x6645ba81a281b3 0xd9e267860685e3 0x4621bbcac906d5)) (q (w 0x1b521bec29f010e 0x7a21c1c45f0a22 0x121c2c3210726 0x348c17082a3054a) (w 0x24e435383451622 0x232c18586630cc2 0x16098832f0566 0x2c3c58880c90355)))) (q (q (q (w 0x24e435383450626 0x4c419786630cc2 0x99412a852e8357 0x95649c83110592) (w 0x16a170ca1d0305 0x12a02dc863010e 0x20420eec95503ba 0x24742c241cf839e)) (q (w 0x21c51543898a32 0x2c42e98260871b 0x1de2130c985139e 0x1c3c1308663092e) (w 0x31f426485230aba 0x17fc68288950fbe 0x107421081310b6e 0xf341c689b484c3))) (q (q (w 0x11bc13081311a0a 0x98630585a919ee 0xcbc1a1838d08dd 0x9861308cf705ba) (w 0x1c6416ec52f06f5 0x134479848d098e 0x57a1a1c36104e6 0x1cc435389150abe)) (q (w 0x198c330854d0742 0x290a049c3cf0126 0x27744ed849b004a 0x3bc038845702ee) (w 0x3c40b28259126a 0x45c097812b0126 0x1cc6c481b31bb6 0x207c03b83cd0b5a))))) (q (q (q (q (w 0x109c3a385a9055e 0x20743e288190836 0xcc41284cd1022 0x5ec1a18061093e) (w 0x60c1d082be80ef 0x5ec6c487770096 0x19ac40887c51032 0x25fc3988b531456)) (q (w 0x1bd437586ed0d62 0x133440e80770a32 0x36a025c343104a 0x2e4402d89af0a92) (w 0x218c45a85ad00e6 0x16e1a185a9115e 0xcbc18c86ed1885 0x24e209869e80ef))) (q (q (w 0x3c43db40db8626 0x12c03b805a8257 0xd8c3b9404b84c2 0x1de0258cf280b7) (w 0x592097c2731b7d 0x1f5402d41038206 0x15ac0ea415f90f2 0x234c0c189b70412)) (q (w 0x57c58786a70cc2 0xa6414b83870dea 0x1cc043823b1372 0x21e43ea887d0b5a) (w 0x4bc442832f10a6 0x1dc2d4887f102a 0x8d46ef404b8096 0x359a03bc9af0cc2)))) (q (q (q (w 0x4be21284550256 0x11bc67b80771c55 0x2c40788c8482bf 0x8d433089331196) (w 0x33dc6ef8d0502cb 0x11ba0d9c70708de 0x33dc0d9807300ee 0x33cc236804b02be)) (q (w 0x362414f811880ef 0x57e410881102f6 0x6ce40e81cf1c56 0x22e40b9c17304b1) (w 0x21c33080a5046a 0xc6435440a5935e 0x5cc431832f1622 0x1cc052885f053e))) (q (q (w 0x374a052c0330b62 0xfc5f5420999c6 0x8241b085b100e6 0x1341dd848d098e) (w 0x1dc02581b3014a 0x83c24a82fe807f 0x4d2052c0d5057a 0x133412785190a86)) (q (w 0x13401980a5104a 0x207c0af860300e6 0x20744088821039e 0x59209ac52f034e) (w 0x59645a88b90e0e 0x22c42358e070c2d 0x1334097813102f6 0x69c0528165065e)))))))) (q (q (q (q (q (q (w 0xcc09a81310a5e 0x153400088a8825f 0x1a2c366824b058a 0x1cc4d780870cce) (w 0xd12000c135025e 0x18f458788cb1c02 0xa9415186b10cd6 0x18b44ec81890e72)) (q (w 0x215c431811f065e 0x10ca08fc85d10be 0xc9c03984490aa2 0x1c22e80a50afa) (w 0xcc000885f023e 0x609a852f034e 0x4026837b0411 0x12c01f852f026a))) (q (q (w 0xdf4715400180ee 0x21f41f588531102 0x1bec2b3854e800f 0x1b2438f8715070e) (w 0x154c1cd8a4b0416 0x15dc285855b0cfa 0x1f9415182a506fa 0xf201fc129025a)) (q (w 0x16a01ec0850742 0x60456186610dd6 0x16e19788790faa 0x47e0788c531b4d) (w 0xa8c01e803f00b6 0x136c26b87e5054a 0x221419783890afe 0x1cc40a8033014a)))) (q (q (q (w 0xfac429888106fa 0x21fc43e87d510f2 0x36fc003852f034e 0x602580770002) (w 0x140d585db1c55 0x13401981731126 0x16a444785ff0c06 0x222c40b817b0ac2)) (q (w 0x443b8855110e 0x8ec0d58132800b 0xcbc2d680730bb6 0x205c0bd82731126) (w 0x223443b8855110e 0x2db2003c88b0456 0x24e42058345054a 0xc2c2998663046e))) (q (q (w 0xf619788cb0566 0x21405880cb0705 0x369c47b81ad0dc6 0x134401e80f10356) (w 0x294449832f127a 0xf624588870fb2 0x5ec08a829f1bf9 0x2154019803c807f)) (q (w 0x8ac0d38d0110ee 0x1c447803f00e6 0x14297888d00ba 0x205c445887705c6) (w 0x16441d140018002 0x1e25281f4800b 0xf60bd899f05c1 0xfe26384f50bfe))))) (q (q (q (q (w 0xc9c4c9811b03ad 0x42c10882fc8097 0xa4416f8d110d82 0xc7202dc20103fe) (w 0x1d5c02d8797133e 0x21c0bd804b151a 0x16a4682823b0bfe 0xfc25285ad00e6)) (q (w 0x1cc0438cf7067a 0x1e5a01fc46d0b5a 0x2ea025c03d09be 0x42c20682ff044a) (w 0x113c15c82910d82 0x1d5c14a81f100e2 0xcbc0258a8d1372 0x17fc68288af0476))) (q (q (w 0x129424f85a9067a 0x33dc2d68073010e 0x22ba01fc001007e 0x11b202dc89503aa) (w 0x13d401e403f807e 0x267c51f403d898e 0x129401e817b0522 0x1c1c3608ddf084a)) (q (w 0x129415c40778bfe 0x17a418183768163 0xebc2b88b3d0ef2 0x2c4660811b8522) (w 0xcbc2bf804b0fca 0x1f7c44a8077115e 0x16c46828ddf084a 0xcf42ff87070d82)))) (q (q (q (w 0x267c095808c8097 0x131c27a84551326 0x83c1494077884a 0x130c0bb80590452) (w 0x35c0ec814500ca 0x441c9802108c2 0x377c1d58077020e 0x17fc38386c10b62)) (q (w 0x131c08d401188e6 0x147466087e50f2e 0x44457832f0afe 0x12c03a807b0eae) (w 0x1c1c36085b11a0a 0x419e8cf702f6 0x10942ff87df112a 0xf4a008c03f1bbe))) (q (q (w 0x1b1c22a812d07de 0x1bd40c188fb17da 0x1984469897f008a 0x21c14f823503ba) (w 0x22543ef801100e6 0x33dc25685ff1bbe 0x11bc2368001007e 0x8610182bc8023)) (q (w 0x10ec512810b045d 0x12e12b8103007f 0x2944032c0f11bc1 0x95c0258117011b) (w 0x20740e78603009a 0x23208dc5ad02f6 0x109412380850ad6 0x16b43ef88ab0c0a)))))) (q (q (q (q (q (w 0x143a042c2570916 0x127c2608a250162 0x1e6a046c2570042 0x5141f48a51084a) (w 0x95c4ee835901e2 0x14bc13282c9022e 0x4ac0858de08257 0x95c042808d0b62)) (q (w 0x4008811b0b5a 0x1dc5698a64810b 0x1de2d683610b62 0xb242f381170e55) (w 0x4ae19083550982 0x4a40be8381031d 0x47c52840818102 0x136c09584570102))) (q (q (w 0x15fc66084c709ae 0xcbc2d8852f1152 0x1f7c27c80771ba6 0x2fac3018425112a) (w 0x5ec08d8085009a 0x1de00080110b5a 0xe12040c257007d 0x1bac28b84c714f6)) (q (w 0x20408b81830cc2 0x91c41085a90a5e 0x8ac0bd82570206 0xfa042c087103a) (w 0x2e4201fc25702f6 0xb241888315065e 0xac42d4852f0642 0xf2468f411b84ae)))) (q (q (q (w 0x126c27983970976 0x51428a811f84b2 0x24e4366811b01b2 0x45c0c186630cce) (w 0x95c0818247007e 0x10ca06cc085010e 0xf4092819b0ab2 0x179c576403d8b52)) (q (w 0xcbc2638c2b06aa 0xc440e9805a8237 0x24e437582330442 0x19846af8ac31232) (w 0x27b40c1848f0cc6 0x12f426083c9022e 0x21c3ef88950236 0x124208dc32f0c06))) (q (q (w 0x16c2b5839f01f6 0xa5c1c386db0dea 0x16a4454823b1372 0x180c04387df112a) (w 0xa640e940fb865e 0xdb41b5805b0466 0x1a9c37583110626 0x60c33186611272)) (q (w 0xcbc08d845701f6 0x10945f5803d1ba6 0x180c27c88950fbe 0x3640268085010e) (w 0x4008807700e6 0x8ec2d4885c807b 0x204433189390626 0xf6429d81e680b7))))) (q (w 0x13cc03884bb0176 0x126c05e8c37004a 0x60c078807513ba 0x1d34227805b0302) (w 0xcbc02581170806 0x16b4158807310c6 0xee424f881102f6 0x2584ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,554663031657942712200563261471),(1,3874275668825586860071),(2,1139543212648267890),(3,139103053766871),(6,102815746990194),(7,14698537099),(8,4543769840549461799902350890237983),(9,98967590600851),(10,67706930105748257946779681),(11,1058448728715944075),(12,12550824087),(13,7707939643711617854771332781965404),(14,14430093459),(16,139102315208818),(17,237501021814816),(18,40047435753100273822175952410887061535),(19,193),(20,102813934870642),(22,139103321940141),(23,14161666199),(25,995415378846400626),(26,4178532937426087400101636972339232),(27,990912328974418034),(28,62871522038245865408266374),(30,4543769840549461718827661992919071),(31,8080642262876862431263),(32,105563720744993),(33,968376734893432967),(34,1022662088029581465168818470943),(35,14362001441),(38,14362820694),(40,12550291534),(43,138551015473266),(46,15033327712),(47,132506184400992),(48,9298140915528608497696),(49,259990380497031862123271135242),(50,118211594534935),(51,475416732968582511636789977119),(53,9298167939323516395550),(54,264946674421302465400494309390),(55,50180425894265383641185104880162127906),(57,1425454),(64,8080642265076422819954),(70,8265127751549518561394),(71,716157013214765191),(72,80273610948695),(73,1418702608608747552),(78,41875550224943700084874300167228350496),(79,986391134476689543),(80,1695879),(81,1008902534469935200),(82,76472897009856739620020338),(83,5111721875293160009187239610023997),(84,343044507239979073989135416893476788502544),(85,1080987069696835665),(86,986391134141218973),(88,121510733471901),(90,1080982120619196528),(96,9298212975317508284491),(97,1950141105245118478),(98,539789010548616072404778049552),(102,6368958896100940945220405467365416),(103,8634058098081557733406),(105,66498742218955219549765772),(106,9335070435771178877042),(107,116562393989269),(109,309514329630048393313460158490),(110,309519165923789312967666040849),(113,1139534965303902322),(114,1099002568590942322),(115,990912328102273183),(116,1445740694684819470),(117,309519165923766780676683456544),(118,102815881322631),(124,106394327572154627270377504),(126,16107970672),(128,118210050777247),(129,118211325616242),(131,810745251450986635),(135,9298167922280885215325),(136,9298023791699646570557),(137,102816082477194),(138,8265069173412978876431),(140,34155954793723862473629710),(142,64684615736863367894269999),(143,55499711204101128700753317219401064479),(144,34155954789203220348674062),(145,139103389048946),(149,4584369330238999902557572564484155),(155,927837191421534355),(157,788217356501565579),(159,6457139642003507781767),(160,990912325082046578),(163,9298244504369499177074),(164,64986219916900675764797586),(165,986406526565703814),(171,8855364983772758269967),(172,1135012671697158205),(173,87421711687815),(174,8154442781860782784658),(175,4868288392391437480103747749535775),(179,1761313),(180,8265073695707525283873),(181,842269349062525062),(182,8080520683829737906310),(183,3894507404265225618779837653311510),(185,1139539913106710642),(186,58034269161203918065491990),(188,14508844018487257410486286),(191,38884462676249622268006569637300264992),(195,8080637785666051260531),(196,37782916774043986778521632),(197,995415378242396298),(198,41875550224953371713215537228148113440),(206,10588940040805330313248),(207,19647221500728248306376718),(208,8633941019883402027051),(209,105563720646689),(210,12550742151),(211,124259445153906),(212,11584848044704326213661),(215,864776900026048537),(216,123158188490785),(218,85771571175457),(219,8855365002463449587776),(220,12617998450),(221,9335106466769502806130),(222,12550561906),(224,132506251944093),(225,788217356501598353),(226,8670956121169920614514),(228,623989789920897730672067838097),(230,9002520068059837104160),(232,132506251952285),(234,123323420671525002857275424),(239,71946777714161043026866707992584470560),(240,1032479775902142136430881038362),(241,15705227370),(242,91819019944070),(244,98416089710726),(245,124804368777350),(246,13578424996245335941165),(247,14905419600110310195234),(249,95117554827398),(253,29319845682389375690997777),(254,12550840455),(257,1859759),(262,1324114368224616454),(266,37782916774041237999403034),(268,15100788766),(269,15089589791725851959306),(270,58032387354604975325405231),(273,14362820723),(274,11678310537),(275,9298140915526728638496),(277,14362820711),(278,5111746643766496111482519551737903),(282,1855545175393820704),(287,14362656883),(288,87421711687744),(289,102815948431406),(290,118207634554944),(291,542281209981927381692559122446),(293,747788327911460495553596801038),(295,309519165923820841466545692704),(297,1139532216122572914),(298,1032510002922002713037804888090),(299,120410953375858),(300,1761484),(301,309514329630138465305336471566),(302,1558330689396105298),(303,123709890977894),(305,117269973917192983598030929),(306,1017933926738837618),(307,1139513521673158810),(308,8043645209524696244251),(310,66497856833793073716871316),(311,76473561092630749182853276),(313,9335137988668426928242),(314,1017933376915988594),(316,792727004046802990),(317,12322933991431280402446),(319,1059696320886729280101571313679),(321,1013430876665798801),(324,58034306104244307782770747),(325,48060520500441234064810012),(327,5111721873477040855380016698351648),(340,32156604310669429878189600942421055399524454105113),(341,118208171581585),(342,8043748798918967836787),(343,128657491665010),(344,139102919516274),(346,71633024136651145304473632),(347,7674566190327676371078),(349,1008875042853593179),(350,139103389237362),(352,343044507442738779007729504566237886537760),(353,9335133493865563725938),(355,326708294806515845435940535640251162910752),(358,16376529064),(360,14429888659),(361,37782510941170765541081120),(362,87421711704209),(363,123705729720467),(364,12550824050),(365,12013690994),(366,1139539363216670834),(370,1013406134097363089),(371,132506252435616),(373,86441406191734919298015257),(374,8043645193032022056987),(375,1139531115805499549),(376,8302025738899659407393),(377,1053937981860438159),(378,9335043406478376927403),(387,792729752825872427),(388,343041848662213785122819237991125008777247),(390,1080984316354281584),(395,5801308950768269715189291750260767),(397,9335110971468977643707),(400,124258908258418),(410,139102315233394),(413,8855301948774091194429),(414,120410953334931),(415,123158187483160),(416,5111761502069282085085691826634816),(424,134155586650226),(425,7362824205291480153206371719323709),(427,134154512908402),(428,1017933921571094631),(429,7018293146508572174869041974296602),(430,874005314993922238866702680079),(431,15101206735),(432,16980549746),(433,3925101312742167678799194081404364583195639833),(435,29319808766378283138105373),(436,9298240005718076661856),(440,1139531116342493384),(441,120410684416114),(442,16443416690),(444,1859699),(445,1139534965170159730),(447,1002817873374779577945752330262),(451,8782565638935674197615564604915744),(456,124258908332146),(458,123709286916241),(462,1058448727105167474),(465,139104060407922),(466,1139534414742806685),(469,16980508853),(473,67707483715244299234992161),(475,1139539910891774066),(477,13825138766),(479,10671513714),(480,1532070),(481,124259646742642),(483,15637487750),(488,6862837375895211745338),(491,950373334452945035),(494,14161600646),(495,9003029041347177382002),(498,102816015515762),(499,1135039059506552947),(502,87971601760391),(505,12765583798203610259485),(506,57491484122092335728539755907505143818),(507,4169432591649756012561),(508,15168348274),(509,139103053611165),(512,8080637777418975797363),(513,19647258389713345988214801),(514,986391134678147211),(515,6862972504228286742643),(518,6862972504228286816371),(520,1288112508703596558),(522,102816351092904),(523,121510196109427),(527,1139542662825083061),(529,1135039059573661811),(536,12550766727),(539,139103388975218),(540,12550463602),(541,986406526230118514),(542,134155586723954),(543,103366643761266),(545,12550717554),(546,139104060145778),(547,9039742353069613105267),(548,34156139369243294849949728),(549,138554908246131),(551,132505379938449),(553,15101304989),(554,12987016787981905813536),(556,1062978718233084019),(558,139102986403954),(561,139103388999794),(562,15168086130),(566,1753203),(567,13825368142),(568,9335070437972483842162),(570,12550586482),(571,109412398870107956041179215),(572,15167807602),(573,124259243548786),(575,123709018079389),(576,579422134970316159343226077299),(577,124259511984242),(578,37782879876059936313434141),(580,65894390196772981538078835),(585,16107331696),(590,8670893063630325391475),(597,124255217016946),(599,131953946124400),(603,264949393471234821048244518918),(607,102815746965618),(613,9335070434673949311090),(617,1139543211977187442),(620,8855419042361449373723),(622,11142342363015744405542),(626,123709890977992),(627,119860928594035),(630,98967590625448),(635,1032495794575179479080858001434),(636,29319661219454985995280398),(637,14429610098),(638,11142306355109513519118),(641,6369256037378551627566080588136495),(645,1823976541990764550),(646,9298172442926029996188),(649,544757698065646727009542578330),(655,123709756268701),(656,12987503185538090393632),(661,7822351843439678726283),(662,34458075442046894512341010),(663,1917155),(669,1085466478256726161),(670,123709890822301),(671,15100780689),(683,8296297847301297351307029624668192),(686,1837523629186318408),(687,1751918947952836614),(690,14942272545964605792262),(692,279807093454649707523289243680),(694,8634062628076712738963),(695,255045873156951779398740230154),(697,2535581007247792759326507889188896),(698,14942074387581001416719),(705,1013430875927601309),(707,1589869078779486234),(732,11585037196439035723823),(747,986376289995858059),(780,309520072249192106574746091552),(788,123158188507169),(790,8855491110951476633678),(794,15089887040847405711394),(797,3514655),(798,3547451),(799,309519165923766794971811274812),(803,123158188392481),(805,3481873),(816,3383583),(820,932333094467510411),(821,3547423),(825,3186983),(826,1695790),(831,3350823),(833,13355892871),(834,19647258394225192691089440),(837,3481903),(839,10671579283),(844,3383611),(845,14362574876),(856,3547457),(864,80273610948710),(870,3481935),(871,41875428490876226608705872226968625199),(875,9298140900131283918875),(879,27808651527885493341773846),(881,3514715),(884,1080944184179867760),(892,87971601719431),(897,34156139382775536758947882),(899,14429839495),(902,4543735173391625697801987450568840),(905,1053922586415644778),(909,26296350451642499535708185),(914,264946977058590268120166260767),(915,11585118278274758623261),(918,9298212975316300472413),(920,3416445),(925,3383659),(969,1012672734756945604285812719641),(993,94904624852840169098043423),(995,837749804301860922),(997,864771402066083904),(998,8633918497494601515146),(999,927821796849270862),(1005,1008886590141939808),(1010,34156139261156903793066016),(1021,968361891486384273),(1027,1080969473349263407),(1076,134155452784854),(1085,12885844032),(1125,10551947470165694996502),(1129,3383599),(1131,981886980193509403),(1134,1080943082252017745),(1135,8855148803293056737310),(1139,11806425149669892284448),(1141,10551893420373096783894),(1151,1585329197751590944),(1153,1013406134097330321),(1155,118208171557006),(1156,13423141001),(1161,34154552733070276633559054),(1162,14508844000472858901004302),(1164,19647258394216945615552526),(1167,963850593868234838),(1169,3514721),(1171,309514329630138468605683433504),(1172,87421711687819),(1177,3383643),(1178,3579082731498653696032),(1179,2842939),(1180,3416379),(1188,3579082717203525926944),(1193,10738720915),(1194,3547439),(1205,986391133402873998),(1207,82473171107974),(1209,842269348257251467),(1213,19647258394225192422604814),(1214,120407261962387),(1215,3383631),(1218,3416411),(1225,837755299443515453),(1229,95668787273862),(1231,837756402579324955),(1234,3481969),(1235,1135030266030686301),(1236,94905289007684416478355482),(1237,8634062630277010899082),(1241,12885614656),(1243,11142315338119445266446),(1252,1715904447336824858),(1262,968389382431228038),(1267,118211594215559),(1279,720663361889640587),(1284,123709823721632),(1285,94018915721354),(1287,9039899997201130422428),(1301,1974318),(1307,986391685037965471),(1316,3579082731498653351962),(1318,87421308977238),(1327,932332544376094859),(1348,87971601760395),(1350,23878683284360327426474001),(1353,4612172457219889520669),(1356,124805241299082),(1357,1139543211641364653),(1359,14631461015),(1366,24181431311140196295327761),(1367,981886983818403975),(1371,1228851),(1376,4169432588351288246304),(1389,3579082717203525926941),(1393,14020088509751939129436),(1394,1558361475721682970),(1395,7600923328665922953231),(1400,1058466873409495179),(1403,279807093454708262015361998880),(1410,932333094467453073),(1411,37782916796570231252451357),(1412,1139544862318362829),(1414,9298140884736309698590),(1416,11806479192865622065184),(1418,1139539913106481325),(1422,37782510941170765541015584),(1423,309508888504624925452580159505),(1426,309514329630133965006056054801),(1431,932332544577454225),(1442,1860030631871299598),(1444,14020088505352482938909),(1446,309519165923712737481087778833),(1448,11806479192865420779552),(1450,117269494144196338226946082),(1451,37781330205425513064038426),(1456,1139531114798727325),(1461,119861130453138),(1465,3579028681705518268430),(1469,846779546028318867),(1470,226505905635360),(1471,94905289007702009469853725),(1474,19647258443765338347929626),(1476,842266600015085719),(1477,98416425255046),(1480,9298212957725321977899),(1485,1135039063399309484),(1487,113810192195719),(1491,309519165923789295375412863002),(1499,96718677547955175890878481),(1507,14429937811),(1515,927828394320977935),(1517,13577312602188029493265),(1521,7600896314770914394139),(1522,8855274911783164182555),(1523,1585335794820972573),(1525,16107880560),(1528,7600923336362504347663),(1534,986391134678106271),(1535,788217906391597191),(1539,7084337941660231131200),(1542,8855491084563197567006),(1548,981870487519322139),(1549,968370137823658119),(1550,968361340858089606),(1552,968361340858146959),(1556,102816350814342),(1557,1974499),(1559,1625855543258439686),(1564,86446092146665936258908192),(1567,10604142622),(1583,1080981022584717456),(1594,14362820666),(1595,235851754471456),(1604,1171591),(1606,87971601817747),(1607,264946673867810079443064709137),(1612,788217906391654539),(1613,96217938935946),(1623,67706930173310499835478155),(1624,1008905284121591904),(1625,9799024774),(1632,309519165923789313519502458912),(1633,309519165923789306371401580573),(1643,1013396787711590534),(1652,8265136746105329164432),(1655,80273610948723),(1659,12483190842),(1664,8265123242997524987979),(1666,15704416362),(1671,225322920576877649162462814222),(1672,98967590600806),(1678,279803768724178316658479456278),(1681,11806425149670160719904),(1684,197919140020263),(1687,109412398870107956040917039),(1698,106390084321065885076029457),(1699,8043645193034236928064),(1705,10551803340134145040398),(1719,8855491099955487432747),(1720,12765583798204147130397),(1724,968370137823658123),(1741,1414212750393434138),(1742,309517351501898090115840081937),(1743,1445717609303105568),(1747,1927623107913670682),(1749,14362591262),(1759,14631485530),(1769,16913186940),(1772,940910601039015841510602686524),(1775,16107069552),(1776,118211594535062),(1777,131957100494895),(1784,309519165923708233881460408337),(1788,69291121041790809157195973726378098714),(1789,12765561280206010277919),(1794,1562831538096660506),(1808,15348200029416728420384),(1813,1925166),(1815,118209446469678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546962 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198c0e287311bb1 0x42c26381850f9e 0x2f8c21d803701e2 0x99201bc17b022e) (w 0x348c16480730406 0x198449c86a70622 0x217c01b81830cc6 0xde4088863065e)) (q (w 0x1f3c2b981c510b9 0x10ec046810b00e6 0x204442b811717c6 0x12e15888630206) (w 0xb2426389c90c25 0x394190812b0bce 0x218c12b852f0c5a 0x1940c0405b8562))) (q (q (w 0x16c4039827f0c76 0xcbc01b804b00b6 0x9442f82b110c6 0x20440bd82570206) (w 0x4401e885b0456 0x9602e80118002 0x17a01bc2b10455 0x198c49c83130476)) (q (w 0x40c01f81170306 0x224c197817b022a 0x222c2d68073006e 0x4440b8001004a) (w 0xde008888b0456 0x2e2c17b808b060d 0x37843a983870216 0x1ce414a82a70546)))) (q (q (q (w 0x179c26386110312 0xda407282650256 0x223c44385b10a5e 0xac4449832f04ae) (w 0x3a4691403d902e 0xf40398115007e 0x40c1588893065e 0x8ac447881702f6)) (q (w 0x44012888b006e 0x2e2c19040018002 0x28242284011805e 0x351445740258a4e) (w 0xde15080dc805f 0xfdc150807d09f9 0x15fc26f8b48807b 0x16e10780728097))) (q (q (w 0x1ca02fc21300e5 0x2640394065849a 0x1de04a807280e3 0x2ba042c28d00e5) (w 0x9f44cd408b84fa 0x2661018072812b 0x101a057c27d07c9 0x9f420640bd84fa)) (q (w 0x376603807281b3 0x1ca074cc9b00e5 0x2dec03940fb9206 0x46e13e82f2822b) (w 0x1ca092cd7900e5 0x9f4112412992e6 0x4be13e87cc825b 0x1ca089c11300e5))))) (q (q (q (q (w 0x9f42b64133895e 0x5962028072826b 0x1ca04fc09f00e5 0xb94039417b9932) (w 0x63e60d807282fb 0x1ca0b5c16b00e5 0x41c03941498292 0x28e0518072820f)) (q (w 0x1ca080c10100e5 0x4fc039413b8276 0x29e0538072827f 0x1ca09bc27d026d) (w 0x1c1c039419b8386 0x6b65ff80728357 0x1ca052c0a500e5 0x23403940218042))) (q (q (w 0x11e0b3804680e7 0xca046c07d0231 0x68a0b9c1730562 0xbc20d9c0410a7e) (w 0xd7c23f41c388a6 0x9c31441c5838e 0x70e0e18040839f 0x1020e4c1c90369)) (q (w 0x134c00241d38a7e 0x70e01381c2800b 0x9641c583d506e1 0x248c29083a283af) (w 0x348c2b486af0afa 0x131c2be8af683bb 0x774193845d088a 0x66e09e819a83bb)))) (q (q (q (w 0x1ecc3de81dd0f59 0xff431041e78f52 0x7c627f83a5004a 0x11b20fac2b104e5) (w 0x128c236416782ce 0x23c0ad8aae83ff 0x37c05e4201820a 0x37e084890705f6)) (q (w 0x1e520d0c0270341 0x80e32387db1252 0x2e7c3ed80ff0765 0x77c37a42098332) (w 0x5a412081b083bf 0x82e013887a82d3 0x17fc0eb84690d81 0x75e00780a108da))) (q (q (w 0xa3a107c573115d 0x82c0eb8d050bfe 0x28418685af0cea 0x98c28d41d7801e) (w 0x3cc2ea855f1492 0x1a6449188cb0f86 0x84635386af0cc2 0x15d449c82cb0f85)) (q (w 0xc1403781ef0d0e 0xca4195821111ce 0x1de45c2808300fe 0x222c43e88d71a1e) (w 0xa7c11d87df112a 0x16bc6ef8d050bfe 0x75c1058cf70cea 0xd64360406f987e)))))) (q (q (q (q (q (w 0x1fe050800f0906 0x75e03785af0a5e 0x1a7c295892301f1 0xb2428183dd07ae) (w 0x19d415e843707f2 0x1bc27d87cb0a5e 0x3e601380a10b5e 0xa042ba829b03dd)) (q (w 0x140a108c56f136e 0x32c0648dfb126e 0x84e013882d101a 0x198c06889390a05) (w 0x203410981810dbe 0x346013882d04d2 0x3441088c770d19 0x133410a83330662))) (q (q (w 0xec07c883d0afe 0x180c02684fb0f96 0x6844178269105a 0x20c441c8835106e) (w 0x284013880d0f92 0x16bc03781d70cea 0x73429583d081a3 0xaf41fc83dd07ae)) (q (w 0x1f1c410852f06c2 0x2074301804d09f6 0x152c38140f98142 0x68614f84dd0a8e) (w 0x84e2dd8c770e39 0x24cc1bf80cb0965 0x20c2b285750cc2 0x7bc5be88d30496)))) (q (q (q (w 0xcdc10985470aaa 0x15fc266809d0672 0x205414f80f9104a 0x207c410881d102e) (w 0x19d401387c51032 0x1d6421781cc8107 0x1d468740cb911a 0x106c21784190ea2)) (q (w 0x32c11d8675039a 0xf5c295817f0cea 0xfe416d81e907ba 0x2841b082bd086e) (w 0x1bc0eb80830a5e 0x19d4068829f0b5e 0x10ac49983f48197 0x4c43538619085a))) (q (q (w 0x2c4419789270076 0x22d4389872d10fe 0x116c6fd40f9911a 0x198c2ae89850992) (w 0x3cc5608181085a 0x151c10386350f02 0x68426e82110b02 0x8ec45287ef0076)) (q (w 0x85c04a417f853e 0x3c406482fd0a5a 0x18ec18a88cb0592 0x5fc343868d1272) (w 0x22145c283290656 0xa7c05086d7114a 0x21e2064c6750476 0x15cc19785390c32))))) (q (q (q (q (w 0x28401382c10192 0x32627d8675053e 0xc240648895041d 0x18427d80f90476) (w 0x19d4204829f0196 0x75c06880830142 0x14aa064c5af00de 0xaf41fc83dd07ae)) (q (w 0xcbc06d40cb8142 0x1d6c37480cb1172 0x220426c8c8f0926 0x3244478d6f1162) (w 0x19d40eb80d10106 0x1bc2d7852f0142 0x32c46f81cc8107 0xd8421b82db03d2))) (q (q (w 0x1eec2b9829f0f82 0x1ed43d487bd0f66 0x14bc03780830f4e 0x19d42d780a1004e) (w 0x1e2c263814080df 0x1cec397804b15c6 0xd5c41e85e71a5e 0x120c1b98529066a)) (q (w 0x28400787cb05b6 0xb6c1b983348097 0x7ac0f483508107 0xd84050800f0106) (w 0x32616087da8107 0xf7a068c1ff00dd 0xd84161852f0946 0x34403f40db8106)))) (q (q (q (w 0x18203fc5af0a5e 0x1bc06880db0946 0xdea037c07f0b5e 0x73c037407f8106) (w 0x1be2d5806f0386 0x25c06188dd0045 0xa7c08480df00ea 0x377c236888b106a)) (q (w 0x1bc33a80270bfe 0x32c65740838142 0x42460e8a5f1512 0x1bc013807f08f2) (w 0x2e9c3c5407f8142 0x1d2452f8241022e 0xdc27d8109183a 0x12c301882d009a))) (q (q (w 0x20dc4178835107a 0x19d4013880d1072 0x14bc03f80a100de 0x27201bc0830b5e) (w 0x241c40a8111099a 0x180c04d800f009a 0x207440b88250f8e 0x2840378675004e)) (q (w 0x20c2d7852f00fe 0x1cbc28b801a8097 0x269c18889230d32 0x4e408882c91b4e) (w 0x42448382fb022e 0x324007806f0136 0x20c297807f0096 0x9c33a80a10b5e))))))) (q (q (q (q (q (q (w 0xcbc15d80ea8037 0x78c6e98dbf0c06 0x3c00d804d17d6 0x19d4013804b0192) (w 0x16bc297807f0142 0x20c1df80370106 0x7fc00dc5ab00de 0xfc42708002806f)) (q (w 0x6243428797076a 0x71414f84490fca 0x20d42bf832f0476 0x2fac3018dd3103a) (w 0x36c251804d03c6 0x19d401380370b5e 0xe2d5801b00de 0x824582828b165d))) (q (q (w 0x5846468669002a 0x6645cf81b102d2 0x6640e281c8802b 0xde0b380028037) (w 0x9c00189b3008d 0x7a40088300808f 0x3c4be81eb03ca 0x11c0cc8b9f0036)) (q (w 0x542d7803701b6 0x16ac001802700de 0x9c0008c3e8007 0x5ca007c20b0006) (w 0x95c12340118006 0x20f412d882d002b 0x2fc427c804d0022 0x1ea4414882f036e)))) (q (q (q (w 0x38ac013880d1072 0x2c4200dc00f0006 0x79c3e080379b3e 0x1eb43de87b3053e) (w 0x3c00d80010f4e 0x6e00180271c56 0x20a4134806d1059 0x292023c0270006)) (q (w 0x180c02682b10066 0x9c41a800308c6 0x91402f82fe8097 0x40c03981450f96) (w 0x1b600180270002 0x133412785450e49 0x180c026806d105a 0x14bc025883d031a))) (q (q (w 0x20bc41b81b7106a 0x440688391052 0x3c001801b004e 0x29407280328097) (w 0xd8404c83ab1b56 0x95c297812a80db 0x131c0358dab065e 0x1f04606832f1982)) (q (w 0x1ef43d987bb00da 0x12c3d387a90f5a 0x3c001801b004e 0x11c00a804c8097) (w 0x20dc0db8bf109f2 0x441c8829105e 0x3c001801b004e 0x79c3e040158096))))) (q (q (q (q (w 0x1ef43d987bb0ae6 0x543d387b50f52 0x9c00d800f0096 0x1d45b9400f8006) (w 0x12241e680e1120e 0x5608489dd10fa 0x42419e814b0291 0x17fc00a8d048037)) (q (w 0x241c03b80ab08de 0xbfc00d848901c2 0x6ac0018e2b13ba 0x56111800f0212) (w 0x42417f801b0911 0x88c05180030356 0xd7200ac00f002a 0x4f414288ff1326))) (q (q (w 0x814156811711a6 0xbfc0188907046a 0x2f406c846f103a 0x17fc0848003003a) (w 0x5644a4401b853e 0xc614f8027134e 0x3c00a801b0415 0x201c06140158446)) (q (w 0x6e08480751842 0x5602e80151bbd 0xc081813b01d1 0x38ac0c640478212) (w 0x12e01380150562 0x115c37589331ae1 0x2abc6a389dd08aa 0x11c3c5804b105a)))) (q (q (q (w 0x42408180dd120e 0x6dc414880d001e 0x8ac00a80270006 0x292023c027106a) (w 0x12e71583ab0a5e 0x492036c2571bc1 0x27744b7845704ba 0x45c1ad406f8212)) (q (w 0x24cc037818f1c56 0x205426684550dd6 0x13ec0018811104a 0x1bc22a885280e7) (w 0x269c6d386e31246 0x49409d8111022e 0x424001802712de 0xcc02580730356))) (q (q (w 0x42400184fb00da 0x352039c00f002a 0xeac29781bb10d2 0x1d5a03fce2b06c2) (w 0x2c1c5a6869b0336 0x207442d857f084a 0xc30181e31ba6 0x1cc03f804d008e)) (q (w 0x20e715800f002a 0x216c19784cd1981 0x78c6e98dbf103a 0xc71580830c06) (w 0x1cc03f804d008e 0x161c47f4047802a 0x279c08b82890602 0x95c21d883d13ba)))))) (q (q (q (q (q (w 0x203408484ad0562 0x1ce01380031052 0xbb40ac81e10e4d 0xf43a482410f16) (w 0x1bd437689550c7a 0x4441e84cd08aa 0x1cc416821d106e 0x9c4068829106a)) (q (w 0x540238003001e 0x1ce084806c8023 0x5cc6f1407f8006 0x214c49388628107) (w 0x21f204bc0031022 0x30c08c86f5005e 0x2ac054809700fa 0x1fc04180310556))) (q (q (w 0x9c0848011053e 0xc0238015001e 0x13401389b28023 0xc1dd402f8022) (w 0x374c01b881c8063 0xa7c01881dd0c06 0x54008804d005e 0x2240cb4011808e)) (q (w 0x20a410e880c805f 0x1ba018c0270006 0x1bac07489330012 0xfca01bc4cd0a32) (w 0x241c3cd81171c0a 0xdc05580770556 0x12c1e688b9065e 0x42403680331102)))) (q (q (q (w 0x20e45f5885f0926 0x540078821004e 0x4471588b10006 0x2ac4038926806f) (w 0x208401388390006 0x2b92023c0370022 0x2abc6d389dd0dc6 0x30843cd8907024e)) (q (w 0x220426680470556 0x22e419781090926 0x5401b800f0106 0x4441c88210006) (w 0xc084806d004e 0xba01bc00f002a 0xdc5f5402f829e 0x8ac44540118022))) (q (q (w 0xaac16340378022 0xda46808a930f2a 0x12c4498e2b111a 0x1cc447803310ee) (w 0x9c4178817006e 0x54008800f0006 0x241c08b8d9a8067 0x1a6401e87531842)) (q (w 0xcbc58886a711a6 0x205c041801d1126 0x54007800310aa 0x223c019829f1116) (w 0x4240138011105e 0x3c4458603009a 0x46251800f8022 0x11b200ac53f1871))))) (q (q (q (q (w 0xe3c28940338022 0x4f401285830a4e 0x1b02012c1c709d6 0x5f408280ff029e) (w 0x13a4071403781f6 0x11e251822a807b 0x17c17c404b801e 0x6a46d382c9021a)) (q (w 0x267c34d89931272 0x5429f86630c76 0x9c3dc881d106a 0xe8c19382b4802b) (w 0x1e5c45784eb08ba 0x1ec214819f169a 0x120c00a8757054e 0x128c71580991152))) (q (q (w 0x1ee441a881d10b6 0xcc00180270096 0x5600780fd001e 0x89c036c2c30995) (w 0x20740088e2b0a5e 0xcc00780150096 0xdc6f88756802b 0x374c41a881d10b6)) (q (w 0x1340f1803d0c06 0xc01384a30a3e 0x3c07e80991c56 0x6b201bc0150066) (w 0x37c4062404b820a 0x1b423d815c80df 0x14bc01082c301c6 0x242413c40219c56)))) (q (q (q (w 0x12402a850d016e 0x156038817d0396 0x12c60e822b0d81 0x12e0e382d702f6) (w 0x2072036c0e90029 0x41c02a4071808e 0x216c0378bea80ab 0x1340f18dd30c06)) (q (w 0x14bc0d380550946 0x8403880270682 0x38ac00a804b0006 0x1560078033006e) (w 0x3ec301806f10b5 0x3f402681e31ba6 0x154036810301fe 0x12c010834100e2))) (q (q (w 0xdc00a8003004e 0x5600780331c56 0x8601380471069 0x20743a3842902bd) (w 0xc41087a71022 0x180c0334037802a 0xac422e804d064e 0x12e29f84eb004e)) (q (w 0x5d4353848f1689 0x156301832f1622 0x1546d5804b115d 0x180c42d87570852) (w 0xdc251804d17d6 0x9c29f880717ae 0xc00a80330042 0x1c40074037801e)))))))) (q (q (q (q (q (q (q (w 0xcb40ce8c3880ab 0x128c026869b0c06 0x354c12a866280cf 0xcec3cd8beb17ca) (w 0x3c001802702ae 0x15401b8033002a 0x3c00a802100ce 0x3c10c8055006e)) (q (w 0x203418b87a8806f 0x3a033c003004e 0x21c48c40218042 0x1de4196885b01ee) (w 0x2fac34d8603053e 0xc251853f009a 0x8402a8015001e 0x187c193840280db))) (q (q (w 0x4c41b084ff0eae 0x1346df82270c06 0x1540368011023a 0x5400780270066) (w 0x3c10c8021006e 0xab434184888023 0x860018109003a 0xb2427b8335115d)) (q (w 0x65434c8311153e 0x1a9c3548dbf1832 0x1b0469185d70112 0x180c41a881d1326) (w 0x1342368beb0d36 0x14fc37c89530ff6 0x4400a80270396 0x2b9c0904033801e)))) (q (q (q (w 0x20e441488350e92 0xde01388070006 0x20743a384290119 0x11b202ac0031022) (w 0xf2c03140218042 0x103c5ed80b30732 0x25fc4d2864b04f6 0x1a9c35682330472)) (q (w 0x1f46918a8d12f6 0x7c445740638852 0x1340318327065e 0x71c012887d0946) (w 0x201c02a803702c2 0xcc3ab8015004e 0x3c008804710b6 0x87c61740118006))) (q (q (w 0x2f6c1d8801f1a52 0x1ab44bf89a504f6 0x264c691897b0d4e 0xdc01388070022) (w 0x216c019875700fa 0x54001800f008e 0x3e00780471156 0x9c193845d02b1)) (q (w 0x12a427282828023 0xc441b4015894e 0x3a00fc027105a 0x3a012c0270c52) (w 0x74c012403182ce 0x68a012c00f004e 0x96012800f004e 0xb5412081bf0405))))) (q (q (q (q (w 0x1be419f81b102c2 0xce01386470332 0xf1c25383950171 0x143401c40378c12) (w 0xdc1ba8361072a 0x32cc04489ff0092 0x1be429f801512a6 0x66401280330062)) (q (w 0x4141f64031801e 0xffc06981391966 0xb5c1de84510a7a 0xcc018847f18be) (w 0x3c0018199004a 0x6d40d7876a804b 0x3c0138031004a 0xc0138000801f))) (q (q (w 0x96515800e8003 0x95c0a28245023d 0x26a42d488368063 0x24e436680310f16) (w 0x45c0c186630cce 0x2fc4414880d007e 0x17fc0fa883d0206 0x4013800f106a)) (q (w 0x2df2018c003004a 0x19c4168661099a 0x17fc0fa883d0062 0x441a882f001e) (w 0x8ac0138003004a 0x60138001106a 0x2018c5a91151 0xe623680378946)))) (q (q (q (w 0x12c3ab8bb71ba5 0x1a9c40e80390a7e 0x216c3bc82eb0cc2 0xc0008603106a) (w 0x9c01b804d004a 0x1c6c11d8030807f 0x97c01f869b0022 0x1de440e8039001e)) (q (w 0x13401280010c06 0x1416e4011806e 0xdc01c801100c2 0x3a000c00f0002) (w 0xa6415440058b52 0x2d5c49186a7052e 0xc3c08b869f0d32 0x99411d82c90102))) (q (q (w 0x1e84002852f0f76 0x943b187ad0f6a 0x7d43e0832f0206 0xc3dc87b30bfe) (w 0x43d487a7001e 0xa5c4a44005804e 0xb4c18280cd065e 0x24c2d487bb0476)) (q (w 0xcbc00287b1161a 0x1ecc2ff81f50f82 0x9c3d487b50f4e 0x943b187b90006) (w 0x36ac251800f0002 0x74431440018002 0x9c00081990082 0x42405e4001801e)))))) (q (q (q (q (q (w 0x41118003026e 0x4f40104005804a 0x1408280d9032e 0x40018025026e) (w 0x248c5f388ae800b 0x9642238da71612 0x279c48384b9022e 0x222c05e82ff01b2)) (q (w 0x20d440e89930f2e 0x17fc0108109003a 0x3c001802708da 0x7fc0008025000a) (w 0x77c56d400582ce 0x13340fd401197ce 0x207c4128747079a 0x3674446401d902a))) (q (q (w 0x8642a88930ea6 0x22140608b9106cd 0x1cc11540318f3e 0x140018027106a) (w 0x9400f80378002 0x35200fc00f0b52 0xe623284f508e2 0xfe0ad89290121)) (q (w 0xe46e98b1f0ead 0x216c0398483007e 0x38c27882528073 0x374c26f80108083) (w 0xe434d89930082 0x207444a888b0476 0x1cc02681e30c06 0x16a40018a2b1856)))) (q (q (q (w 0x4019800f000a 0xaac00e4011803e 0x4401985a903ea 0x205c002800f0002) (w 0xe663a80031022 0x132a020cb6b0579 0xd841378c2b0786 0xabc001802703ea)) (q (w 0x12e00780050b52 0x10201cc0390049 0x3c00181f51856 0xa7458e4041800a) (w 0x1b3c01988530e9a 0x4401281370082 0xc00780010b52 0x16e202ac01f0072))) (q (q (w 0x1d643a88093156e 0x1861978109151a 0x8ec43f8b250eb1 0x1b3c02a806180c2) (w 0xe400f80330b52 0x4400181370082 0x3c01280010556 0x3c2d482ab0042)) (q (w 0x10401c801f0066 0x40018025026e 0xfc3ab40218022 0x8ec197885b151a) (w 0x1340f18dd30c06 0xcc00785a90042 0x4dc0208039003e 0x440008003004a))))) (q (q (q (q (w 0x115c08b8a488043 0x80461089dd120e 0xcc4088815003a 0x44025822d134e) (w 0x13ec00185a90042 0x940008109000a 0x24c5bf401d801e 0x1e3c431885310ba)) (q (w 0x2ec09682fe8073 0xbec48380490a76 0x804610844f12de 0x7401c803100c2) (w 0xcc084849f09f6 0x9411682af003e 0x84008804b0006 0x3c00280010b52))) (q (q (w 0x216c242881c803b 0x78c6e9869b0c06 0xc00e804d1b7e 0x84025800f0b52) (w 0x1c4008c0250022 0x11c01a81e2803b 0x1cc0ac801d006e 0x540cc8c2b007a)) (q (w 0x7042d4802705ce 0x3c00080250022 0x1e5a00ac0050006 0x216c43e88a9090a) (w 0xc0a3801d008e 0x12c00280250b52 0x400881c1002a 0xe1678001801e)))) (q (q (q (w 0x2002c3490001 0x924000400f868e 0x5612880008023 0x200ec1550001) (w 0x544000401f82a6 0x960a680008043 0x2018c1430001 0xc8c0004033863e)) (q (w 0xde1a78000806b 0x201cc3250001 0x90c000403d85b2 0x1060328000807f) (w 0x2023c34d0001 0xe44000404b8696 0x1561ce8000809b 0x2030caf10001))) (q (q (w 0xc6c0004063815e 0x19e58a800080cb 0x2036c1230001 0x1054000406f96c2) (w 0x1ce21e800080e3 0x203bc43f0001 0x454000407b8886 0x1fe200800080fb)) (q (w 0x2040c4750001 0x4a40004083978e 0x23624e80008113 0x2048c12f0001) (w 0x44c0004093897e 0x5e00b8000812f 0x204cc0ad0001 0x10c000409b81ce))))))) (q (q (q (q (q (q (w 0x27609980008087 0x2051c1350001 0x594000405180a2 0x2a60d28000814b) (w 0x204fc09f0001 0x6400040ab8782 0x2b608780008033 0x2057ca370001)) (q (w 0xa400040b3837a 0xb601680008053 0x205bca9b0001 0xedc00040b984ea) (w 0x2f65fe80008177 0x2060c16d0001 0x5ac00040c58872 0x32e08080008193))) (q (q (w 0x2066c1fd0001 0x3b400040d19852 0x356218800081a7 0x2006c00d0001) (w 0x25ac00040d99712 0x376177800081b7 0x2053c0a70001 0x15c00040df84ce)) (q (w 0x2d605a800080af 0xbd2000c1b90001 0x37601b80dd09ea 0x11b202dc05b0155) (w 0x120c27680e185a2 0x14bc01f80d30192 0x1b02071c05b1c56 0x7c23685ff1c5e)))) (q (q (q (w 0x3960718039014a 0x37c1938cc3115d 0x7404b40e7806a 0x11bc682879701ce) (w 0x39400c80710bfe 0x16c04c809d1c56 0x4fa04bc0e30cea 0x25c02e40e580be)) (q (w 0x17c0148278812f 0xd94014c1f304e2 0x120c03b8465014a 0x26404b803d00da) (w 0x38ac297805b01c6 0x28ac0138629004e 0x25e1fd817680bf 0x322042c0850155))) (q (q (w 0x1f2064c03f01a6 0x1222009c013008e 0x2ab400c875701ca 0x37c02381170066) (w 0x21f46888425079a 0x17fc2378d050f72 0x4c064809d1c56 0x4e236805b0756)) (q (w 0x11dc49985d30961 0x330422a83530dd6 0x22bc41a83cd099a 0x17fc2378d0510fa) (w 0x17c013809d0026 0x1745158e2b0cea 0x37e4710401382ce 0x3408b8327134e))))) (q (q (q (q (w 0x115c064809300ee 0x10dc05c804d0206 0xf402f8e2b0a5e 0x28ac04e80510812) (w 0x2b431f40478026 0xfc0f980a70126 0x15c0818e2f08ae 0x10dc05c804d1962)) (q (w 0x38ac297888d08ca 0x9c02f804710ee 0x144204803d00b6 0x18a40098a2b013a) (w 0x3740374013804e 0x3c02584ec808f 0x282c06d400f8132 0x342020c041010a))) (q (q (w 0x10405e80190112 0x11b405c4041813e 0x1040658e2b0a5e 0x38405940138026) (w 0x16c01f80c909da 0x1061f380aa807f 0x4c01f81ff0125 0x7c00e86c08097)) (q (w 0x17e0ff8012803f 0x2e2014c02900ed 0xd9401480a50946 0x119421b800d0956) (w 0x14bc013805f00ee 0xfc009804b1c56 0x1c401680408053 0xa4009803d00b6)))) (q (q (q (w 0x7b40f740139456 0x5422c40298e02 0x12dc143402d87c6 0xd413b8b9a807f) (w 0x18400e8015005a 0xde40328258803b 0x16540c58458805b 0x33bc06a801100ce)) (q (w 0xc9c0b740118106 0x3c400c803308de 0x4400480150912 0x4c0418027005a) (w 0xf6404640119bbe 0x7467780d504b2 0x112c166401d8106 0x172016c0a9019a))) (q (q (w 0xe4056846f1a3a 0x33bc0788019002a 0x20c00e802d0912 0x128c6ef80130022) (w 0x4c6f18c3f08da 0x19ac20880c28023 0x766f18012802b 0x2aa002c005083d)) (q (w 0xe41188287040a 0x14c045402d8032 0x2fc26180d5006b 0x8c40ec800701be) (w 0x11841438047089e 0x3784102812d09ce 0x4c04180270156 0xd2016c013005a)))))) (q (q (q (q (q (w 0x1c05f84c31912 0x1184023844f03b2 0x6140788de109ce 0x9c016868d0c76) (w 0x4b42368083010e 0xa5414e87570156 0x4c008820b0bfe 0x13c024870c800f)) (q (w 0x9c08586c10062 0x7c05b80d4805b 0xb46f084e7082e 0x1d5c055812d000e) (w 0x20c2ff8295053a 0x4c008820b08da 0xc9c1188032800f 0x3c400c891902f2))) (q (q (w 0x145c0b181828033 0x11c34687970c76 0x814273828512f6 0x1bd400c80ab1bc2) (w 0x20c4458007002a 0x82c043846d0bfe 0x1e0ff846f0026 0xa5c14c83630aad)) (q (w 0x1e4c1b6401983aa 0x1bac00c401f86de 0x8f414340198d4e 0x3d433f821b041a) (w 0x19cc106803e805b 0x2d42019c29916aa 0x1bd435880330606 0x3d414c802d03aa)))) (q (q (q (w 0x19840c188eb018e 0x6446980870032 0x114353801e8033 0x6400a86f503aa) (w 0x2254457888b0ef2 0x21c68285ff0fbe 0x7fc105846f0b52 0x30fc0088013000e)) (q (w 0x25a008c5af000f 0xadc0ec80370062 0x3cc28580288033 0x245410b82e901ea) (w 0x81404a891312f6 0x1f7c44a80ab0ef2 0x28404186c10076 0x22ac14f80150e3e))) (q (q (w 0x10d40778018802b 0x14251838f00d2 0x20c050802704b2 0x252002c007094a) (w 0x14055842303f2 0x5403a80790eae 0x20c36080110416 0x1c05085ff0026)) (q (w 0x30fc00385ab08da 0x6c011400582ce 0x222c2128083120e 0x17fc237846d1bbe) (w 0x11b2003c0050026 0x1804526896f0086 0x1400380250d1e 0x297c0418c1c800f))))) (q (q (q (q (w 0x1c23680a10212 0x180448f4011800a 0x44012868f183a 0x59c00280070142) (w 0x26a008c5a9000f 0xbc02980c119d2 0x4244838c1d0322 0x36411f40158146)) (q (w 0x61c03f8059032e 0x5605180150902 0x2c4007826d0131 0x76c06b80a901aa) (w 0x2440c884610006 0x41404789ab0902 0x4c05180150012 0x1222001c011000a))) (q (q (w 0xab423640098212 0x3e08281970056 0xc00280830011 0x2c007400988da) (w 0xe00280030012 0xe00185ab000d 0x1a3c01280431839 0x9c23680050006)) (q (w 0x434040400383fe 0x2ec059817301aa 0x3c404040058006 0xc028801311d6) (w 0x20ac47f80b4800f 0x198437586030b52 0x1ea44178835000e 0x26314800300a2)))) (q (q (q (w 0xd9414382310019 0x40fc81f7040a 0x4c001806300f6 0x1c333868b0017) (w 0x4c0018051010e 0x341188684801f 0xc9c3de8365053e 0x16a40fc81f7040a)) (q (w 0x3c031807b0002 0x4c00186290012 0x2cc66b4005800a 0xc0028081018a) (w 0x14297806c800b 0x18a400780098006 0x15a41938000801b 0x1440098c0d016a))) (q (q (w 0x33c49a40018006 0x99422b87b100d6 0x14401e8c2b009a 0xc02b87b30002) (w 0x2400687a91b56 0x128c000c0050c52 0x30ac036800a8013 0x1c333868b003a)) (q (w 0x21c00280010366 0x36ac00180510026 0x282c04040018012 0x16001803d017a) (w 0x5c4507852f00e5 0x16408d809b0326 0x2f4057805504d6 0x40098021000a))))))))) (q (w 0x202002c003007a 0x202003c0030212 0x5c29740098006 0x1c05c80091532) (w 0x14001803d0002 0x420480508003 0x270006 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h76 h91 h92 h95 h97 h108 h111 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z914 82),(R u98 Z1948 98),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z315,Z4129,Z315,Z315⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2148 98),Z3517⟩,⟨Z551,(R (R (R u91 Z1393 91) u95 95) u123 123),Z2374,Z3799⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),Z2756,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),Z2016,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z344,Z4147,Z344,Z344⟩,Z1192,(R u108 Z2254 108),Z3596⟩,⟨Z624,(R (R Z1496 u95 95) u125 125),(R u108 Z2474 108),Z3848⟩,⟨Z781,Z1765,Z2801,Z3961⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4081,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1048,Z2052,Z3351⟩,⟨Z405,Z1226,(R (R Z2325 u111 111) u125 125),Z3652⟩,⟨Z651,Z1528,(R u98 (R u82 Z2587 82) 98),Z3897⟩,⟨Z797,(R u98 Z1838 98),(R u119 Z2886 119),Z3980⟩⟩,⟨⟨⟨Z261,Z4111,Z261,Z261⟩,(R u18 Z1083 18),Z2091,Z3460⟩,⟨(R u65 Z450 65),(R u18 Z1290 18),Z2348,Z3738⟩,⟨Z671,Z1548,Z2700,(R Z3918 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R (R Z2961 u123 123) u125 125),(R Z4006 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4031,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,Z1958,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z328,Z4134,Z328,Z328⟩,Z1156,(R u98 Z2160 98),Z3539⟩,⟨(R u91 Z557 91),Z1447,Z2378,Z3808⟩,⟨Z751,(R u34 (R Z1729 u2 2) 34),Z2768,Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4067,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),Z2021,Z3318⟩,⟨⟨Z349,(R Z4153 u115 115),Z349,Z349⟩,Z1210,(R u124 (R u108 Z2266 108) 124),Z3615⟩,⟨Z630,Z1501,Z2488,Z3861⟩,⟨Z785,Z1790,(R u127 (R u119 Z2834 119) 127),Z3966⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4093,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1058,Z2056,Z3392⟩,⟨(R u1 Z420 1),Z1235,Z2330,Z3680⟩,⟨Z656,Z1533,(R u59 Z2608 59),Z3903⟩,⟨Z811,Z1852,Z2897,Z3987⟩⟩,⟨⟨⟨Z277,Z4116,Z277,Z277⟩,(R u82 Z1103 82),Z2103,Z3465⟩,⟨Z471,(R u18 Z1299 18),Z2358,Z3756⟩,⟨Z700,Z1620,(R (R Z2721 u55 55) u61 61),(R Z3924 u76 76)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1903 u97 97),Z2972,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4053,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z951 91),(R (R Z1983 u47 47) u55 55),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z332,Z4138,Z332,Z332⟩,(R u119 Z1174 119),(R (R Z2192 u44 44) u47 47),Z3553⟩,⟨(R Z587 u44 44),(R (R Z1470 u31 31) u61 61),Z2435,Z3817⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1740 98),Z2781,Z3950⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4071,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1023,Z2039,Z3325⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,Z1215,(R (R Z2297 u47 47) u61 61),Z3619⟩,⟨Z634,Z1507,(R (R Z2538 u97 97) u115 115),Z3874⟩,⟨Z789,(R u34 Z1802 34),(R u127 (R u119 Z2847 119) 127),Z3971⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4103,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1069,Z2060,Z3432⟩,⟨(R u1 Z426 1),(R u91 Z1264 91),Z2335,Z3688⟩,⟨Z660,Z1538,Z2647,Z3908⟩,⟨Z818,Z1875,Z2922,Z3995⟩⟩,⟨⟨⟨Z288,Z4120,Z288,Z288⟩,(R u82 Z1113 82),(R Z2114 u97 97),Z3491⟩,⟨Z512,(R u82 Z1323 82),Z2363,Z3762⟩,⟨Z713,Z1646,(R u119 Z2727 119),(R Z3929 u76 76)⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),(R u124 Z2995 124),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4057,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R Z2006 u111 111),Z3222⟩,⟨⟨Z340,Z4143,Z340,Z340⟩,Z1187,Z2211,Z3589⟩,⟨Z619,Z1479,(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z777,Z1751,Z2793,Z3956⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4075,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1037,Z2043,Z3335⟩,⟨⟨Z401,Z4164,Z401,Z401⟩,Z1222,Z2309,Z3635⟩,⟨Z646,Z1515,(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨Z793,(R u108 (R u98 Z1827 98) 108),(R (R Z2880 u55 55) u64 64),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4107,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1075,Z2065,Z3446⟩,⟨(R u65 Z443 65),(R u91 Z1274 91),Z2342,Z3719⟩,⟨Z666,Z1542,(R u124 Z2690 124),Z3913⟩,⟨(R Z826 u76 76),Z1886,Z2948,Z3999⟩⟩,⟨⟨⟨Z308,Z4125,Z308,Z308⟩,(R u82 Z1121 82),(R u34 Z2134 34),Z3498⟩,⟨Z525,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2368,Z3774⟩,⟨Z723,(R (R (R Z1657 u92 92) u95 95) u128 128),(R u119 Z2739 119),(R (R Z3934 u76 76) u115 115)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u124 Z3004 124),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4028 u115 115),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z317,Z4130,Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2151 98),Z3521⟩,⟨(R u91 Z554 91),Z1406,Z2375,Z3801⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1714 34),Z2757,Z3940⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z997 82),Z2017,(R Z3228 u125 125)⟩,⟨⟨Z346,Z4148,Z346,Z346⟩,Z1197,(R u124 (R u108 Z2255 108) 124),Z3602⟩,⟨Z625,(R (R Z1497 u95 95) u125 125),Z2476,Z3849⟩,⟨Z782,Z1768,Z2802,Z3962⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4083,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1051,Z2053,Z3352⟩,⟨(R u1 Z411 1),Z1227,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨Z652,Z1529,(R u59 Z2596 59),Z3899⟩,⟨Z805,(R u108 (R u98 Z1839 98) 108),(R u119 Z2889 119),Z3982⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4113,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1087 18),Z2093,Z3462⟩,⟨(R u65 Z452 65),(R u18 Z1293 18),Z2351,Z3739⟩,⟨Z681,Z1551,Z2707,(R Z3919 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,(R Z2962 u123 123),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4033,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u27 27),Z1962,Z3177⟩,⟨⟨Z329,(R Z4135 u115 115),Z329,Z329⟩,(R u119 Z1162 119),Z2170,Z3540⟩,⟨(R u91 Z558 91),Z1455,Z2379,Z3809⟩,⟨Z752,(R u98 Z1735 98),Z2776,Z3946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4068,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),Z2025,Z3319⟩,⟨⟨Z350,(R Z4154 u115 115),Z350,Z350⟩,Z1211,(R u108 (R Z2271 u76 76) 108),Z3616⟩,⟨Z631,Z1502,Z2499,Z3866⟩,⟨Z786,(R (R Z1795 u97 97) u115 115),(R u127 (R u119 Z2840 119) 127),Z3967⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4095,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1059,Z2057,Z3395⟩,⟨(R u1 Z421 1),Z1254,Z2331,Z3682⟩,⟨Z657,Z1534,(R u59 Z2609 59),Z3904⟩,⟨Z812,Z1854,(R Z2911 u128 128),Z3988⟩⟩,⟨⟨⟨Z282,Z4117,Z282,Z282⟩,(R u82 Z1107 82),Z2106,Z3467⟩,⟨Z472,(R u18 Z1303 18),Z2359,Z3758⟩,⟨Z701,(R (R Z1629 u31 31) u64 64),(R (R Z2722 u55 55) u61 61),(R Z3925 u76 76)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1904 u97 97),(R Z2989 u60 60),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z960 91),(R (R Z1984 u47 47) u55 55),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z333,Z4140,Z333,Z333⟩,(R Z1176 u95 95),(R u108 Z2198 108),Z3555⟩,⟨(R Z588 u44 44),(R (R Z1471 u31 31) u61 61),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3823⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1742 98),Z2787,Z3951⟩⟩,⟨⟨⟨Z146,Z4072,Z146,Z146⟩,Z1025,Z2040,Z3327⟩,⟨⟨Z377,Z4159,Z377,Z377⟩,Z1216,(R (R Z2299 u47 47) u61 61),Z3620⟩,⟨Z639,Z1509,(R u34 (R u18 Z2551 18) 34),Z3875⟩,⟨Z790,(R u34 Z1803 34),(R u127 (R u119 Z2852 119) 127),Z3972⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4104,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1071,Z2061,Z3434⟩,⟨(R u65 Z434 65),(R u91 Z1265 91),Z2337,Z3703⟩,⟨Z663,Z1539,Z2653,Z3909⟩,⟨Z819,Z1877,(R u59 Z2926 59),Z3996⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,(R u82 Z1115 82),(R Z2115 u97 97),Z3493⟩,⟨Z513,(R u82 Z1331 82),Z2364,Z3763⟩,⟨Z719,(R (R (R Z1654 u92 92) u95 95) u128 128),(R u119 Z2729 119),(R Z3930 u76 76)⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),Z2997,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z972 18),Z2011,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z341,Z4144,Z341,Z341⟩,Z1189,(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨Z620,Z1481,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3830⟩,⟨Z778,Z1752,Z2794,Z3957⟩⟩,⟨⟨⟨Z194,Z4076,Z194,Z194⟩,Z1038,Z2044,Z3337⟩,⟨⟨Z402,Z4166,Z402,Z402⟩,Z1223,Z2311,Z3639⟩,⟨Z647,Z1516,(R u98 (R u82 Z2577 82) 98),Z3881⟩,⟨Z794,(R u98 Z1829 98),(R (R Z2881 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨Z244,(R Z4108 u115 115),Z244,Z244⟩,(R u18 Z1077 18),Z2071,Z3451⟩,⟨(R u65 Z446 65),(R u91 Z1277 91),Z2343,Z3724⟩,⟨Z667,Z1545,(R u124 Z2691 124),Z3914⟩,⟨(R Z829 u76 76),Z1887,Z2958,Z4000⟩⟩,⟨⟨⟨Z309,Z4126,Z309,Z309⟩,Z1126,(R u34 Z2135 34),Z3500⟩,⟨Z530,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2369,Z3784⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),(R Z3935 u76 76)⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),Z3010,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4029,(R u1 Z12 1),(R u1 Z12 1)⟩,Z917,(R u98 Z1950 98),(R (R u59 (R Z3042 u27 27) 59) u60 60)⟩,⟨⟨Z318,Z4132,Z318,Z318⟩,(R (R Z1154 u31 31) u55 55),(R u108 (R u98 Z2154 98) 108),Z3536⟩,⟨(R u91 Z555 91),Z1411,Z2376,Z3803⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1715 34),Z2762,Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),Z2019,(R Z3229 u128 128)⟩,⟨⟨Z347,Z4151,Z347,Z347⟩,Z1200,(R u124 (R u108 Z2257 108) 124),Z3613⟩,⟨Z626,(R (R Z1499 u95 95) u125 125),(R u108 Z2479 108),Z3854⟩,⟨Z783,Z1769,Z2804,Z3963⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4085,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,Z2054,Z3357⟩,⟨(R u1 Z414 1),Z1228,(R (R Z2328 u111 111) u125 125),Z3668⟩,⟨Z653,Z1530,(R u59 Z2602 59),Z3900⟩,⟨Z806,(R u108 (R u98 Z1840 98) 108),(R u119 Z2891 119),Z3985⟩⟩,⟨⟨⟨Z275,Z4114,Z275,Z275⟩,(R u18 Z1089 18),Z2096,Z3463⟩,⟨Z460,(R u18 Z1296 18),Z2356,Z3741⟩,⟨Z694,Z1552,Z2710,(R Z3921 u76 76)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1900 u97 97),(R (R Z2964 u123 123) u125 125),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4050,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z941 u27 27),(R (R Z1979 u47 47) u55 55),Z3197⟩,⟨⟨Z330,Z4136,Z330,Z330⟩,Z1167,(R u59 Z2186 59),Z3542⟩,⟨(R Z560 u76 76),(R Z1468 u31 31),Z2380,Z3810⟩,⟨Z755,(R u98 Z1736 98),Z2778,Z3947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4069,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1012 82),Z2028,Z3321⟩,⟨⟨Z351,(R Z4155 u115 115),Z351,Z351⟩,Z1213,Z2276,Z3617⟩,⟨Z632,Z1503,Z2512,Z3868⟩,⟨Z787,(R (R Z1796 u97 97) u115 115),(R u127 (R u119 Z2841 119) 127),Z3969⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,Z2058,Z3399⟩,⟨(R u1 Z423 1),(R Z1259 u27 27),Z2332,Z3684⟩,⟨Z658,Z1535,(R u59 Z2614 59),Z3906⟩,⟨Z813,Z1866,Z2912,Z3991⟩⟩,⟨⟨⟨Z283,(R Z4118 u115 115),Z283,Z283⟩,(R u82 Z1108 82),Z2109,Z3488⟩,⟨Z475,(R u18 Z1305 18),Z2361,Z3759⟩,⟨Z707,(R (R Z1630 u31 31) u64 64),(R (R Z2724 u55 55) u61 61),(R Z3926 u76 76)⟩,⟨(R u18 Z890 18),Z1905,(R u124 Z2992 124),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4055,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z966 u115 115),(R u119 Z1987 119),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z334,(R Z4141 u115 115),Z334,Z334⟩,Z1182,(R u108 Z2200 108),Z3561⟩,⟨(R Z591 u44 44),(R (R Z1473 u31 31) u61 61),(R (R Z2457 u44 44) u47 47),Z3826⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2788,Z3952⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4073 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1027,Z2041,Z3328⟩,⟨⟨Z378,Z4161,Z378,Z378⟩,Z1217,(R (R Z2300 u47 47) u61 61),Z3632⟩,⟨Z643,Z1510,(R u34 (R u18 Z2557 18) 34),Z3877⟩,⟨Z791,(R u34 Z1811 34),(R u119 (R Z2855 u115 115) 119),Z3973⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4105,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1072,Z2062,Z3439⟩,⟨(R u65 Z437 65),Z1268,Z2339,Z3706⟩,⟨Z664,Z1540,Z2654,Z3910⟩,⟨Z823,Z1880,(R u59 Z2928 59),Z3997⟩⟩,⟨⟨⟨Z300,Z4123,Z300,Z300⟩,(R u82 Z1119 82),(R Z2116 u97 97),Z3495⟩,⟨Z517,(R u82 Z1332 82),Z2365,Z3764⟩,⟨Z721,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2736,(R Z3931 u76 76)⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),Z2998,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4059 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z973 18),Z2013,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z342,Z4145,Z342,Z342⟩,Z1190,(R u108 Z2250 108),Z3594⟩,⟨Z621,(R Z1494 u95 95),(R (R Z2461 u44 44) u64 64),Z3831⟩,⟨Z779,Z1763,Z2795,Z3958⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4078,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,Z2046,Z3339⟩,⟨Z403,Z1224,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z648,Z1525,(R u98 (R u82 Z2583 82) 98),(R Z3895 u76 76)⟩,⟨Z795,(R u108 (R u98 Z1836 98) 108),(R (R Z2883 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨Z247,Z4109,Z247,Z247⟩,(R u18 Z1081 18),Z2077,Z3452⟩,⟨(R u65 Z447 65),Z1280,Z2344,Z3733⟩,⟨Z668,Z1546,(R u124 Z2693 124),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R (R Z2959 u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨Z310,(R Z4127 u115 115),Z310,Z310⟩,Z1129,(R u34 Z2137 34),Z3505⟩,⟨(R Z536 u27 27),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2370,Z3793⟩,⟨Z735,(R u34 (R u1 Z1666 1) 34),Z2753,(R Z3936 u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z1943 98),Z3016,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z924,Z1955,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨Z320,Z4133,Z320,Z320⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3538⟩,⟨Z556,(R (R Z1418 u27 27) u60 60),Z2377,Z3806⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1716 34),Z2767,Z3943⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),Z2020,Z3317⟩,⟨⟨Z348,Z4152,Z348,Z348⟩,Z1202,(R u124 (R u108 Z2261 108) 124),Z3614⟩,⟨Z628,Z1500,(R (R Z2485 u111 111) u128 128),Z3857⟩,⟨Z784,Z1777,Z2805,Z3965⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4091 u115 115),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1057,Z2055,Z3373⟩,⟨(R u1 Z417 1),Z1231,Z2329,Z3670⟩,⟨Z654,Z1532,(R u59 Z2603 59),Z3902⟩,⟨Z807,(R u98 Z1841 98),(R u119 Z2892 119),Z3986⟩⟩,⟨⟨⟨Z276,Z4115,Z276,Z276⟩,(R u18 Z1094 18),Z2102,Z3464⟩,⟨Z463,(R u18 Z1297 18),Z2357,Z3745⟩,⟨Z695,Z1606,Z2719,(R Z3922 u76 76)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1901 u97 97),Z2965,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4051,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z948 91),(R (R Z1982 u47 47) u55 55),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z331,Z4137,Z331,Z331⟩,(R u119 Z1168 119),(R u59 Z2190 59),Z3543⟩,⟨Z579,(R (R Z1469 u31 31) u61 61),Z2381,Z3813⟩,⟨Z761,(R u98 Z1739 98),Z2779,Z3949⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1021 u92 92),Z2031,Z3323⟩,⟨⟨Z352,(R Z4157 u115 115),Z352,Z352⟩,Z1214,Z2285,Z3618⟩,⟨Z633,Z1504,(R (R Z2537 u97 97) u115 115),Z3873⟩,⟨Z788,Z1799,(R u127 (R u119 Z2846 119) 127),Z3970⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4101,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,Z2059,Z3427⟩,⟨(R u1 Z424 1),(R u91 Z1262 91),Z2333,Z3686⟩,⟨Z659,Z1536,(R Z2617 u55 55),Z3907⟩,⟨Z817,Z1874,(R u59 Z2916 59),Z3994⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,(R u82 Z1109 82),(R Z2112 u97 97),Z3489⟩,⟨(R (R Z509 u66 66) u76 76),(R u82 Z1319 82),Z2362,Z3761⟩,⟨Z711,(R (R Z1631 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),(R Z3928 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u124 Z2994 124),Z4015⟩⟩⟩,⟨⟨⟨⟨Z88,Z4056,Z88,Z88⟩,Z970,(R u119 Z2003 119),Z3221⟩,⟨⟨Z335,(R Z4142 u115 115),Z335,Z335⟩,Z1184,(R u108 Z2205 108),Z3582⟩,⟨Z618,Z1478,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3827⟩,⟨(R (R Z776 u95 95) u111 111),Z1746,Z2789,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4074,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1032,Z2042,Z3331⟩,⟨⟨Z400,Z4162,Z400,Z400⟩,Z1218,(R (R Z2302 u47 47) u61 61),Z3633⟩,⟨Z645,Z1513,(R u34 (R u18 Z2560 18) 34),Z3878⟩,⟨Z792,(R Z1824 u44 44),Z2859,Z3974⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4106,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1074,Z2064,Z3445⟩,⟨(R u65 Z441 65),(R u91 Z1273 91),Z2341,Z3716⟩,⟨Z665,Z1541,(R Z2671 u60 60),(R Z3912 u115 115)⟩,⟨(R Z825 u76 76),Z1882,Z2947,Z3998⟩⟩,⟨⟨⟨Z307,Z4124,Z307,Z307⟩,(R u82 Z1120 82),(R u34 Z2125 34),Z3496⟩,⟨Z519,(R u91 Z1381 91),Z2367,Z3767⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),(R u119 Z2738 119),(R Z3933 u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u124 Z3003 124),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4060,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z974 18),Z2014,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z343,Z4146,Z343,Z343⟩,Z1191,(R u124 (R u108 Z2252 108) 124),Z3595⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),(R u108 Z2472 108),Z3832⟩,⟨Z780,Z1764,Z2799,Z3960⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4079,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1046,Z2051,Z3341⟩,⟨Z404,Z1225,(R Z2324 u111 111),Z3644⟩,⟨Z650,Z1527,(R u98 (R u82 Z2586 82) 98),Z3896⟩,⟨Z796,(R u98 Z1837 98),(R (R Z2884 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨Z249,Z4110,Z249,Z249⟩,(R u18 Z1082 18),Z2088,Z3458⟩,⟨(R u65 Z449 65),Z1286,Z2345,Z3735⟩,⟨Z669,Z1547,(R Z2696 u115 115),Z3917⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z2960 u123 123) u125 125),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z314,Z4128,Z314,Z314⟩,Z1132,(R u108 (R u98 Z2145 98) 108),Z3506⟩,⟨(R u91 Z550 91),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2371,Z3794⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1668 1) 34),Z2755,(R Z3937 u76 76)⟩,⟨(R u82 Z912 82),(R u98 Z1944 98),(R u63 (R u59 Z3029 59) 63),Z4025⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
