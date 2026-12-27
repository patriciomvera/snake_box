import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2520091 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12617998490) (lf 123709890863261) (lf 3375481)) (node (lf 47832446984199) (lf 7047094345) (lf 7315742797) (lf 119857371365406)) (node (lf 2214830097) (lf 53331750412305) (lf 3326211) (lf 2214830097)) (node (lf 3288719401) (lf 53332287348761) (lf 3293511) (lf 3288719401))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 12986944728738600517712) (lf 3441023)) (node (lf 32437673631771) (lf 58829979607051) (lf 7852417075) (lf 2064508)) (node (lf 160532187676712) (lf 6107603027) (lf 3490079) (lf 160532187676712)) (node (lf 3691405331) (lf 123709622509721) (lf 3473751) (lf 3691405331))) (node (node (lf 113811198713999) (lf 1441185969646010416) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 119859250954395) (lf 7315529805) (lf 16913465589) (lf 123157785346106)) (node (lf 32438747504683) (lf 14564368595) (lf 3359023) (lf 32438747504683)) (node (lf 11437260579666835947542) (lf 121510733439131) (lf 3514795) (lf 11437260579666835947542))) (node (node (lf 46732801122323) (lf 56630151012359) (lf 13282196222757367775272) (lf 100066027552796)) (node (lf 88521357615247) (lf 12322848423588720590862) (lf 1711436585663037532) (lf 138552827412566)) (node (lf 1433647) (lf 12617996333166656798742) (lf 3522875) (lf 1433647)) (node (lf 94300641405253634983526424) (lf 68725987057749) (lf 3244397) (lf 94300641405253634983526424)))) (node (node (node (lf 2617434119) (lf 1548349) (lf 6510338127) (lf 3473785)) (node (lf 118209782210711) (lf 15638012103) (lf 8389500973) (lf 136350046027806)) (node (lf 53328528744465) (lf 6510223377) (lf 3482023) (lf 53328528744465)) (node (lf 3288719377) (lf 53332287332377) (lf 3342667) (lf 3288719377))) (node (node (lf 17043571204107) (lf 516151) (lf 15101305049) (lf 83572547584016)) (node (lf 50029859659795) (lf 120410416455883) (lf 203417436438578) (lf 102266795671606)) (node (lf 30239724199943) (lf 12470404365078758055954) (lf 3227941) (lf 30239724199943)) (node (lf 4094074931) (lf 123709622493337) (lf 3391835) (lf 4094074931))) (node (node (lf 114908697043081) (lf 1441184869865881632) (lf 1900775) (lf 1245208)) (node (lf 8117288054694580748428) (lf 14832738507) (lf 66528305946681) (lf 138550948364346)) (node (lf 58827026554891) (lf 14832836821) (lf 3162419) (lf 58827026554891)) (node (lf 12349530262) (lf 120960977617050) (lf 3359079) (lf 12349530262))) (node (node (lf 1237015) (lf 118211393167559) (lf 58830516477995) (lf 119857237147676)) (node (lf 87971601793174) (lf 114912858267791) (lf 778303) (lf 136354072559706)) (node (lf 25841409253391) (lf 119311441649815) (lf 3408193) (lf 25841409253391)) (node (lf 16644513944) (lf 68725987057693) (lf 3441009) (lf 16644513944)))) (node (node (node (lf 13422952585) (lf 8389107771) (lf 6376087583) (lf 3375485)) (node (lf 1253401) (lf 14027399305) (lf 7315529777) (lf 1523770)) (node (lf 88521357631633) (lf 123709085573321) (lf 3162383) (lf 88521357631633)) (node (lf 401425) (lf 66526963769369) (lf 3539279) (lf 401425))) (node (node (lf 43432789794827) (lf 4228341791) (lf 15101272225) (lf 95667175669776)) (node (lf 85231410240267290920763402) (lf 119860593524939) (lf 8121131093) (lf 123157516910646)) (node (lf 10847144907794660253702) (lf 14631485651) (lf 3162407) (lf 10847144907794660253702)) (node (lf 7852204085) (lf 52233044189259) (lf 3178845) (lf 7852204085))) (node (node (lf 7674638256168252850312) (lf 1745097) (lf 1908841) (lf 119856968712216)) (node (lf 18144022454287) (lf 15906513101) (lf 1693419988130136120) (lf 126457662455886)) (node (lf 10994736881380184383498) (lf 52232775721043) (lf 3359031) (lf 10994736881380184383498)) (node (lf 3825655861) (lf 1810525) (lf 3539303) (lf 3825655861))) (node (node (lf 47830433718279) (lf 117661570236615) (lf 1630361895557480490) (lf 136349911810076)) (node (lf 1318945) (lf 114363102445710) (lf 2040033) (lf 136354475212896)) (node (lf 11142112669538808283150) (lf 972895731106496662) (lf 3547567) (lf 11142112669538808283150)) (node (lf 33539064422427) (lf 123709890978005) (lf 3539313) (lf 33539064422427)))) (node (node (node (lf 5033287691) (lf 8389107765) (lf 1843297) (lf 3539325)) (node (lf 7969822190145161576584) (lf 58829979623499) (lf 202317387923504) (lf 1835104)) (node (lf 123705863954577) (lf 123709085524113) (lf 3277083) (lf 123705863954577)) (node (lf 32439150206995) (lf 136903762043093) (lf 3293523) (lf 32439150206995))) (node (node (lf 81605370651179753903570950) (lf 4094107697) (lf 194620672491619) (lf 119856431841296)) (node (lf 120407194837147) (lf 5436448843) (lf 68727597867093) (lf 138550679928886)) (node (lf 3825606697) (lf 6241853525) (lf 3162411) (lf 3825606697)) (node (lf 31339772796967) (lf 12765570287955625000986) (lf 3375457) (lf 31339772796967))) (node (node (lf 5570224147) (lf 47834058006599) (lf 66527500755017) (lf 136349643374616)) (node (lf 86441664369572614550798350) (lf 44535523106831) (lf 2072701) (lf 119861129461846)) (node (lf 4094042157) (lf 52232641470487) (lf 3326265) (lf 4094042157)) (node (lf 3825639449) (lf 53332555816989) (lf 3359083) (lf 3825639449))) (node (node (lf 47832446984211) (lf 5436416071) (lf 15839617226) (lf 100066161770526)) (node (lf 53328528793617) (lf 5436465229) (lf 3195139) (lf 138553901154406)) (node (lf 11812593806) (lf 53332287348821) (lf 3293509) (lf 11812593806)) (node (lf 11584834534455804051482) (lf 121510733455517) (lf 3277173) (lf 11584834534455804051482))))) (node (node (node (node (lf 1543626759) (lf 12617998490) (lf 9298154428528259072156) (lf 3408249)) (node (lf 100615985504407) (lf 7047159881) (lf 7315742765) (lf 123155906297886)) (node (lf 53328528777233) (lf 5436465169) (lf 3350935) (lf 53328528777233)) (node (lf 3288719401) (lf 66526426882121) (lf 3342663) (lf 3288719401))) (node (node (lf 13691388045) (lf 16912982202) (lf 12986944728738600517664) (lf 3473791)) (node (lf 50029859676187) (lf 12175256455500821782538) (lf 6644457523) (lf 119858445107246)) (node (lf 30239724216359) (lf 6107619411) (lf 3522847) (lf 30239724216359)) (node (lf 3959840787) (lf 136903762043081) (lf 3490135) (lf 3959840787))) (node (node (lf 113811198828687) (lf 1441185969646010400) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 1286173) (lf 5436448781) (lf 2039929) (lf 126456320278586)) (node (lf 58827026571307) (lf 14832804051) (lf 3408175) (lf 58827026571307)) (node (lf 11437260579666835849238) (lf 121510733373595) (lf 3162467) (lf 11437260579666835849238))) (node (node (lf 29139004497941) (lf 56630687883271) (lf 15638249672) (lf 102265050841116)) (node (lf 88521357582479) (lf 12322848423038629232654) (lf 1711436585663037500) (lf 123159932829786)) (node (lf 26941189349415) (lf 12617996332616565440534) (lf 3277117) (lf 26941189349415)) (node (lf 136901614297241) (lf 53332555767837) (lf 3342701) (lf 136901614297241)))) (node (node (node (lf 4765048839) (lf 4094124085) (lf 6510338079) (lf 3539321)) (node (lf 117658348617879) (lf 13490512009) (lf 13429788191944845393964) (lf 138549069316126)) (node (lf 6509830169) (lf 101553310987325458780586000) (lf 3514795) (lf 6509830169)) (node (lf 401453) (lf 66526426865689) (lf 3359055) (lf 401453))) (node (node (lf 25840603766799) (lf 516143) (lf 15101305041) (lf 85771570872336)) (node (lf 32437673615371) (lf 129206509478091) (lf 203416228479026) (lf 113261912113206)) (node (lf 56628540203047) (lf 120410953392339) (lf 3260709) (lf 56628540203047)) (node (lf 7852171315) (lf 123709622395033) (lf 3440987) (lf 7852171315))) (node (node (lf 7674566190327676371080) (lf 630857) (lf 15571148998) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 15906480331) (lf 66527500640313) (lf 117661569302606)) (node (lf 58827831861259) (lf 14832803989) (lf 3277107) (lf 58827831861259)) (node (lf 12349530262) (lf 120960977551514) (lf 3408231) (lf 12349530262))) (node (node (lf 17044108140563) (lf 127007486189767) (lf 1630362445917470794) (lf 123155772080156)) (node (lf 87971601793166) (lf 114363102478534) (lf 25636356158) (lf 138553095848026)) (node (lf 11142112670088899674150) (lf 118211661586583) (lf 3440961) (lf 11142112670088899674150)) (node (lf 1531963) (lf 105180088500219139439820828) (lf 3457393) (lf 1531963)))) (node (node (node (lf 13423018121) (lf 68723570860077) (lf 6376054863) (lf 3391869)) (node (lf 48932092911641) (lf 1663051) (lf 7047094321) (lf 1687630)) (node (lf 123705863954589) (lf 114912858284177) (lf 3211535) (lf 123705863954589)) (node (lf 1450158) (lf 66526426767385) (lf 3244369) (lf 1450158))) (node (node (lf 25840603750407) (lf 4228309039) (lf 15101206689) (lf 100065222246416)) (node (lf 85232590831888008332066826) (lf 128656686547147) (lf 8121131061) (lf 126456051843126)) (node (lf 10847144912192706764806) (lf 1744981) (lf 3211559) (lf 10847144912192706764806)) (node (lf 7852236853) (lf 51133398278219) (lf 3244381) (lf 7852236853))) (node (node (lf 7674638256168252833928) (lf 1745101) (lf 8121032807) (lf 123155503644696)) (node (lf 18144022421519) (lf 1695823) (lf 1693419987324829752) (lf 128656685744206)) (node (lf 3288703019) (lf 52232775721031) (lf 3408183) (lf 3288703019)) (node (lf 3825655849) (lf 53332555817045) (lf 3211625) (lf 3825655849))) (node (node (lf 47832447000599) (lf 126457663258823) (lf 15839617226) (lf 138548935098396)) (node (lf 2214846493) (lf 113813011087502) (lf 16913465568) (lf 138553498501216)) (node (lf 1441967) (lf 118761685827734) (lf 3178821) (lf 1441967)) (node (lf 32439015923739) (lf 123709890977997) (lf 3359091) (lf 32439015923739)))) (node (node (node (lf 2885902347) (lf 8389107757) (lf 53332555800657) (lf 3359103)) (node (lf 1269787) (lf 58829979639883) (lf 202317119488048) (lf 1884262)) (node (lf 123705863938201) (lf 1728595) (lf 3490077) (lf 123705863938201)) (node (lf 3959857203) (lf 119311441764505) (lf 3342675) (lf 3959857203))) (node (node (lf 81605370723237347941498886) (lf 4094107681) (lf 1892455) (lf 123154966773776)) (node (lf 120409073885339) (lf 6241755211) (lf 68727597867061) (lf 113262180548666)) (node (lf 7046832169) (lf 7852466261) (lf 3244331) (lf 7046832169)) (node (lf 31339772796951) (lf 12765570287955624935450) (lf 3408225) (lf 31339772796951))) (node (node (lf 3422773267) (lf 56630151028807) (lf 66527500754985) (lf 138548666662936)) (node (lf 86441664369572614550765582) (lf 43435743043599) (lf 68727329366109) (lf 126458199326806)) (node (lf 3288702989) (lf 47834326425623) (lf 3359035) (lf 3288702989)) (node (lf 8120639541) (lf 68725718605909) (lf 3391851) (lf 8120639541))) (node (node (lf 30238650327047) (lf 5973286983) (lf 1925322) (lf 102265185058846)) (node (lf 6509830175) (lf 53331750412361) (lf 3227907) (lf 136355146301546)) (node (lf 1433742) (lf 66526426882133) (lf 3342661) (lf 1433742)) (node (lf 11584834534455803985946) (lf 121510733389981) (lf 3309941) (lf 11584834534455803985946))))) (node (node (node (node (lf 2617368583) (lf 12617998490) (lf 6510338139) (lf 3424633)) (node (lf 118208171548823) (lf 14027399367) (lf 68726792478765) (lf 126454441230366)) (node (lf 6509830173) (lf 6510223437) (lf 3416479) (lf 6509830173)) (node (lf 3288719377) (lf 66526426882073) (lf 3195211) (lf 3288719377))) (node (node (lf 13691486349) (lf 16912982172) (lf 12986944728738600452128) (lf 3506559)) (node (lf 50031738724379) (lf 12175328513094859710474) (lf 203417436569682) (lf 136351119769646)) (node (lf 56628003282983) (lf 50033618214931) (lf 3178789) (lf 56628003282983)) (node (lf 11289668611578937106450) (lf 119311441666201) (lf 3211609) (lf 11289668611578937106450))) (node (node (lf 95668115996815) (lf 1441185969645944864) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 7315628109) (lf 66528306077785) (lf 128655343566906)) (node (lf 58827831877675) (lf 16443416787) (lf 3457327) (lf 58827831877675)) (node (lf 11437260579116744491030) (lf 120410684874907) (lf 3309923) (lf 11437260579116744491030))) (node (node (lf 117108525703317) (lf 12027664488512367419398) (lf 16644907208) (lf 113260167282716)) (node (lf 87421577519247) (lf 114912858300615) (lf 1711436585662906428) (lf 126458467762266)) (node (lf 26941189349391) (lf 119311441748167) (lf 3350935) (lf 26941189349391)) (node (lf 12416630936) (lf 68725987057741) (lf 3285391) (lf 12416630936)))) (node (node (node (lf 22541666230281) (lf 4094124077) (lf 6376087639) (lf 3187075)) (node (lf 117659959230615) (lf 14564335817) (lf 16913375436) (lf 1425454)) (node (lf 6509830161) (lf 123709085573325) (lf 3547567) (lf 6509830161)) (node (lf 3288670225) (lf 66526963769417) (lf 3457359) (lf 3288670225))) (node (node (lf 43433863553039) (lf 516127) (lf 15101304993) (lf 86871082516496)) (node (lf 50029859659787) (lf 129207314784459) (lf 2007157) (lf 117659958689846)) (node (lf 56628540137479) (lf 14363033811) (lf 3309861) (lf 56628540137479)) (node (lf 4094107701) (lf 1794139) (lf 3473755) (lf 4094107701))) (node (node (lf 7674638247921714299016) (lf 178126521466952) (lf 15571148998) (lf 102264782405656)) (node (lf 1302559) (lf 13758980237) (lf 1693419988130267224) (lf 119860592590926)) (node (lf 10994520702001000833034) (lf 9003002018649834406036) (lf 3309875) (lf 10994520702001000833034)) (node (lf 1499286) (lf 990912328639266970) (lf 3424615) (lf 1499286))) (node (node (lf 47830433718291) (lf 127008023060679) (lf 1630362445917470762) (lf 126454307012636)) (node (lf 87971601760398) (lf 936862535504150670) (lf 2072825) (lf 126458870415456)) (node (lf 11142112670088899674126) (lf 118761685926086) (lf 3473729) (lf 11142112670088899674126)) (node (lf 33539064487979) (lf 105181121517887267174711324) (lf 3482023) (lf 33539064487979)))) (node (node (node (lf 1812062219) (lf 68723570860061) (lf 6376054815) (lf 3416479)) (node (lf 7969714099905612644488) (lf 50033081294923) (lf 202317388120144) (lf 1753174)) (node (lf 88521357598865) (lf 123709085573265) (lf 3244303) (lf 88521357598865)) (node (lf 32439284441139) (lf 103972048106303450790821912) (lf 3342673) (lf 32439284441139))) (node (node (lf 43432789794823) (lf 4228309023) (lf 1013430876934635680) (lf 102264245534736)) (node (lf 85232590957988797898440714) (lf 128657491853515) (lf 8389566549) (lf 128655075131446)) (node (lf 3288670247) (lf 6241820755) (lf 3309863) (lf 3288670247)) (node (lf 93091568025198314593337364) (lf 51133398212635) (lf 3342685) (lf 93091568025198314593337364))) (node (node (lf 1812127763) (lf 14228750536) (lf 7047274569) (lf 126454038577176)) (node (lf 17044242358287) (lf 52232238784587) (lf 16712016057) (lf 136353267253326)) (node (lf 4094009387) (lf 52232775720983) (lf 3424567) (lf 4094009387)) (node (lf 3825655833) (lf 53332555817037) (lf 3309929) (lf 3825655833))) (node (node (lf 30238650327059) (lf 126458200129735) (lf 1933547) (lf 1294366)) (node (lf 2214846489) (lf 1712209) (lf 3162371) (lf 128658296356966)) (node (lf 11812593806) (lf 118211594469526) (lf 3195205) (lf 11812593806)) (node (lf 94902964506261946789871642) (lf 139103322218715) (lf 3391859) (lf 94902964506261946789871642)))) (node (node (node (lf 5033385995) (lf 8389107741) (lf 53332555800609) (lf 3383707)) (node (lf 17044376608787) (lf 50033081278475) (lf 7852548179) (lf 1917034)) (node (lf 123705863905425) (lf 50033618231379) (lf 3359007) (lf 123705863905425)) (node (lf 32439284424723) (lf 123709622509769) (lf 3408215) (lf 32439284424723))) (node (node (lf 96217938927759) (lf 4094042145) (lf 57731273482279) (lf 126453501706256)) (node (lf 120409073901723) (lf 7315497035) (lf 66528305913909) (lf 117660227125306)) (node (lf 7046897705) (lf 5973385237) (lf 3309867) (lf 7046897705)) (node (lf 31339772698647) (lf 12765570287405265141786) (lf 3440993) (lf 31339772698647))) (node (node (lf 5570256915) (lf 56630687948871) (lf 8121032777) (lf 86871887822876)) (node (lf 86441664369572064459407374) (lf 12322848423588720623686) (lf 68727329366077) (lf 128657222615126)) (node (lf 7315267629) (lf 12617996333166656897094) (lf 3391803) (lf 7315267629)) (node (lf 8120639529) (lf 68725718605901) (lf 3441003) (lf 8120639529))) (node (node (lf 47830836371463) (lf 7047028807) (lf 1941613) (lf 113260301500446)) (node (lf 2214830105) (lf 5436465225) (lf 3260675) (lf 138554169589866)) (node (lf 1450033) (lf 53332287348809) (lf 3162439) (lf 1450033)) (node (lf 11584834533905444192282) (lf 139103053766813) (lf 3342709) (lf 11584834533905444192282))))) (node (node (node (node (lf 4764852231) (lf 1532058) (lf 6510338135) (lf 3449251)) (node (lf 118209782161559) (lf 14564270279) (lf 8389501005) (lf 128653464518686)) (node (lf 2214797329) (lf 6510223433) (lf 3449251) (lf 2214797329)) (node (lf 401455) (lf 66526963769429) (lf 3244363) (lf 401455))) (node (node (lf 1171471) (lf 516155) (lf 12986944728738332016672) (lf 3539327)) (node (lf 32437673615379) (lf 12175328519691929477130) (lf 203417436569650) (lf 138550143057966)) (node (lf 56628540153895) (lf 5839151123) (lf 3195173) (lf 56628540153895)) (node (lf 3825639475) (lf 136903762043033) (lf 3359067) (lf 3825639475))) (node (node (lf 114908697059465) (lf 1441185969377509408) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 85837127663781805736280076) (lf 14027432139) (lf 66528306077753) (lf 136351925076026)) (node (lf 58827831894059) (lf 14295916693) (lf 3522863) (lf 58827831894059)) (node (lf 1507511) (lf 120960977617098) (lf 3342691) (lf 1507511))) (node (node (lf 14228324501) (lf 12027736546106405347334) (lf 1925227) (lf 117658213859356)) (node (lf 720663361889681550) (lf 114912858300559) (lf 1711436585126035516) (lf 128657491050586)) (node (lf 26941189316623) (lf 119311441748119) (lf 3375425) (lf 26941189316623)) (node (lf 16644513974) (lf 53332555702301) (lf 3375473) (lf 16644513974)))) (node (node (node (lf 110511187435657) (lf 4094124061) (lf 6376087631) (lf 3219847)) (node (lf 117659959279767) (lf 15638077641) (lf 7315726385) (lf 1490998)) (node (lf 88521357631641) (lf 114912858316945) (lf 3383707) (lf 88521357631641)) (node (lf 401449) (lf 53332287234073) (lf 3490127) (lf 401449))) (node (node (lf 25840603750411) (lf 4228341815) (lf 15101272273) (lf 1179664)) (node (lf 50031738740763) (lf 129207314800843) (lf 8389599349) (lf 119858981978166)) (node (lf 10846928735012546469894) (lf 14631469267) (lf 3326245) (lf 10846928735012546469894)) (node (lf 3825639445) (lf 52233044189267) (lf 3490139) (lf 3825639445))) (node (node (lf 7674638256168252850316) (lf 1679561) (lf 1892550) (lf 113259898847256)) (node (lf 18144022454295) (lf 14832771277) (lf 1693419988130267192) (lf 123159127523406)) (node (lf 10994736874783114616842) (lf 1761367) (lf 3391797) (lf 10994736874783114616842)) (node (lf 1515577) (lf 120410617757850) (lf 3457383) (lf 1515577))) (node (node (lf 30238650343447) (lf 127008023109831) (lf 1630362445917274154) (lf 128653330300956)) (node (lf 87421510402190) (lf 114363102478478) (lf 2072801) (lf 128657893703776)) (node (lf 11142112670088899641358) (lf 118761685926038) (lf 3522881) (lf 11142112670088899641358)) (node (lf 33539064487963) (lf 105181121531399715324264476) (lf 3506545) (lf 33539064487963)))) (node (node (node (lf 2885804043) (lf 4094074909) (lf 6375989279) (lf 3441021)) (node (lf 7969822190145161576596) (lf 58829174317131) (lf 202317388120112) (lf 1785946)) (node (lf 123705863954585) (lf 123709085556881) (lf 3244315) (lf 123705863954585)) (node (lf 3691421747) (lf 123709622509781) (lf 3162451) (lf 3691421747))) (node (node (lf 43433863667727) (lf 4228243487) (lf 7181492323) (lf 113259361976336)) (node (lf 102815008792731) (lf 1679437) (lf 8389566517) (lf 136351656640566)) (node (lf 3825541159) (lf 7852433491) (lf 3424553) (lf 3825541159)) (node (lf 1499191) (lf 12765570287955625001034) (lf 3318163) (lf 1499191))) (node (node (lf 3422740499) (lf 1630279) (lf 7047274537) (lf 128653061865496)) (node (lf 86441664369572614550798358) (lf 44535523139599) (lf 1121530463204868280) (lf 138552290541646)) (node (lf 7315234859) (lf 48934106488855) (lf 3522871) (lf 7315234859)) (node (lf 8120639543) (lf 68725987057755) (lf 3342697) (lf 8120639543))) (node (node (lf 47830836371475) (lf 1646665) (lf 15839617226) (lf 95668115193886)) (node (lf 2214846481) (lf 53331750412365) (lf 3187075) (lf 136354877866086)) (node (lf 11812593806) (lf 1777753) (lf 3227973) (lf 11812593806)) (node (lf 11584834534455804051498) (lf 123709890977949) (lf 3424627) (lf 11584834534455804051498)))) (node (node (node (lf 5033517067) (lf 95509714816837451367415836) (lf 53332287299617) (lf 3408255)) (node (lf 17044376608779) (lf 58829174300683) (lf 7852548147) (lf 2031736)) (node (lf 368681) (lf 5839167571) (lf 3408159) (lf 368681)) (node (lf 3959873587) (lf 136904298930391) (lf 3424599) (lf 3959873587))) (node (node (lf 113810124972175) (lf 3825606689) (lf 56631493189671) (lf 128652524994576)) (node (lf 102265185861787) (lf 6241787981) (lf 13724936103172250435636) (lf 119859250413626)) (node (lf 89464347826477860678582280) (lf 7852499029) (lf 3326251) (lf 89464347826477860678582280)) (node (lf 11437260579666835947558) (lf 121510733439179) (lf 3490145) (lf 11437260579666835947558))) (node (node (lf 5570453523) (lf 47834057990151) (lf 8121032745) (lf 1277980)) (node (lf 88521357615255) (lf 12322848423588720623630) (lf 68726792364093) (lf 136353804124246)) (node (lf 7315365933) (lf 12617996333166656897046) (lf 3473723) (lf 7315365933)) (node (lf 8120639513) (lf 68725718605853) (lf 3457387) (lf 8120639513))) (node (node (lf 47832447049751) (lf 5973352521) (lf 8389501035) (lf 117658348077086)) (node (lf 53328528777241) (lf 6510223439) (lf 3293443) (lf 138555109113976)) (node (lf 3288719405) (lf 66526963769431) (lf 3211591) (lf 3288719405)) (node (lf 1540283) (lf 123709890928797) (lf 3252619) (lf 1540283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c060c881870c61 0x1c0e17f840905b9 0xbba382c28d04a9 0x5b2383c2f3050a) (w 0x18742e447098056 0x159c30e851c8b93 0x1bb422986f08a3b 0x1c3630e85668e17)) (q (w 0x1c3e11680af01ad 0x1a24363840501f6 0x14342b747118dd2 0x1c4e30386048adf) (w 0x181c2f447158ad6 0x64412347178c0a 0x1c6e05786c08e33 0x15021d2c3a504a9))) (q (q (w 0x181c2de45418c3a 0x109c302c6050e3b 0x3ec20584268e3f 0x1c8e22984cc8e43) (w 0x1c9637280af0d85 0x1c9e287861b09d5 0x186a394c61d0c01 0x13ac2dc872b8c3a)) (q (w 0x1802397c4270e5b 0x114c39184410b92 0x1cce30e855a8e63 0x111c2e7c5090b9d) (w 0x1cae39586008e6b 0x1ca42a8473789d6 0x1ce615783c68e53 0xbc4382c2c70e09)))) (q (q (q (w 0x186c30e85e68e77 0xc3c18982548e7b 0x1d0628685228e7f 0x14a42f0c5ff0bc1) (w 0x17842bb47438916 0x5aa2f0c24d0916 0x15042f347458256 0x1d1e0c382468a83)) (q (w 0x189a3a4c62509d5 0x148e29184eb0a1a 0x3623a5c0690391 0x1cec179474d815e) (w 0x1d3e0a3816c8e77 0x1d4607d80f70c75 0x109c3a9c4cb0935 0x159c2dc85e7048e))) (q (q (w 0x152630685488eab 0x6fa3abc08901dd 0x844120475983ae 0x60c22f84968eb7) (w 0xa1414683728307 0x134c38b8496851b 0x5ba3aec47f08a6 0x1c123afc5090a8a)) (q (w 0x17fc2bb47058682 0xfac12685b30ec3 0x1d96277865a8ec7 0x9123b3c08501d9) (w 0x17042df4769844e 0x16362f6858c8ed7 0x15522c7c5c10b1d 0x18542b445078a0e))))) (q (q (q (q (w 0x103434045558c26 0x1dbe30e85a68edb 0x18542ae47718b72 0x934281857a8abb) (w 0xc4412a47738a5e 0x1dde13782ea8eeb 0x1dd23bcc4ef0d15 0x1884275477587e6)) (q (w 0xe961cd83a48c43 0x1dee20784130db1 0x15b23bec5090a89 0x101c34a475f8ebe) (w 0x1e06042877f8d32 0x1b823c1c30d04a9 0x1b2a3c2c68b082a 0x19fa3c3c67d082a))) (q (q (w 0x1e1e3c384170826 0x15423c4c4130d29 0x1c54268478b8c3a 0x1e2e3c585668f1b) (w 0x181c2cf478f8386 0x15142f686228f23 0x1e4e0b7854589d6 0x7122a3c50d0a8d)) (q (w 0xdfc35b4795833e 0x184a3cbc6b10d5a 0x142c29047998c2a 0x143c2ad81f88a17) (w 0x75c37845218ace 0x8bc3ca455b8d62 0x5de0218176845f 0x14ba3cdc5730499)))) (q (q (q (w 0x15ec281c1210a06 0x12a20d7c24d035e 0x19e2297c5050bea 0x13bc37f479d8452) (w 0x1e8639684248f3f 0x1e8e34c84050d2d 0x1a3a3d2c0bd0d2d 0x1d0c09047a78452)) (q (w 0x1ea60cf81f88e87 0x162e2dc861d0b15 0x16743d5c6150b51 0x11602282f08b3b) (w 0x1b6233fc76d0cfd 0x19fe33f84150822 0x19ca3b6c3230dc9 0x186a3d6c211041e))) (q (q (w 0x186e27582450e1a 0x1c3634484110dd1 0x1b523d7c4530889 0x1b7a3d8c689082e) (w 0x1a1a3d9c689082a 0x10dc37747b5886e 0x1a6420586748f6f 0x18962e086248f73)) (q (w 0x17aa291c52301b5 0xf7c37147bb8a12 0x12323dec66b0de6 0x18742ec42d185a2) (w 0x134a3dfc6010bb3 0x91a38bc4950e2e 0x1d7e27481850ebe 0x1f06149831b079d)))))) (q (q (q (q (q (w 0xad22fbc6070bed 0x18742f947c3858e 0x3a23e2c5670c3b 0x1f2604287c7821e) (w 0xf241e782c90565 0x1f3625784e48f97 0x13942aac5550485 0x1d7a3e8c21d0f9f)) (q (w 0x18742f3475f8256 0x1f5630084d28fa7 0x1c5a3ebc2f505e1 0x180a38bc47f08a6) (w 0x133c27087d98f32 0x148629082428fb7 0x14943eec60d09e9 0x5243efc1210002))) (q (q (w 0x12c426841498286 0x1f8e25786888fc3 0x7023f2c6150be9 0x18042a984d106aa) (w 0x17cc2fa850f0a0a 0x1ca4268435589d2 0x12a41ac83510382 0x172a1aac4e906aa)) (q (w 0x1bea1acc5f50c2a 0x1f8c345450583ae 0x13dc27a80008aa7 0x13de25784a889eb) (w 0x15442e5c19f0381 0x154612185670a1e 0x17ce0ea81d70cb1 0x15822fac12b02e1)))) (q (q (q (w 0x4ac223450d8a1a 0x67c25783548ac3 0x1ca60eb824686ab 0x15b23f1c45309a5) (w 0x83c29045098a12 0x14242f5452189d2 0x17ae0cf85208a13 0x7022fac4e90be9)) (q (w 0x177a3f3c2430f16 0x18542ed45df8bda 0x1a6420486928bb7 0x1fa628681f68bdb) (w 0x165a2a0c54102d9 0x12bc36b45978c1a 0x1dd61f887748fd7 0x1a423f6c0430d19))) (q (q (w 0x13a438c47ef840e 0x1fc623f84e68e33 0x9ca219c43305e1 0x1fce1ba836f050e) (w 0x1fd61ce826906e5 0x17323fbc47f0931 0x9bc17945cd8c0e 0x1fee1f983ca8ff3)) (q (w 0xf1a3fec3f304a9 0xd2412a47ff87e6 0x1c1638283729003 0xe5c401c39d04a9) (w 0x201e1f887fc900b 0xcba404c2e506d9 0x177c237480b8686 0x1e0e1888782901b))))) (q (q (q (q (w 0x139a407c04305e5 0x15ca287c50f0c22 0x15ce12680010fba 0x1f760ca819d0fbd) (w 0x204636a840f0dd1 0x204e34b840f0d25 0x2056357840f0d55 0x205e327840f0ca1)) (q (w 0x1dec366840d0d95 0x1e263c486928ef7 0xcb23b9c7730241 0xc2421348198682) (w 0x17be2e085ee9037 0x147a40ec2af05d5 0x1cac268481f8c2a 0x2086257872b89d6))) (q (q (w 0x187a396c72d0845 0x13ac1db88238f56 0x209e20283d7104b 0x20a614a829d0ae5) (w 0x90a415c2b3078d 0x1e34121482d843a 0x11c40f984aa8f1b 0xedc28785a683e7)) (q (w 0x169e23f846a8a1f 0x16a2417c28b0025 0x1d842c945a9903e 0x15ca2c9c30b049a) (w 0x95218ec325063a 0xeea1d4c3ab0752 0x134a3b0c29b0146 0x1c7e22983910e3e)))) (q (q (q (w 0xac240fc4ed0de1 0x14a418c2550656 0x9bc1ba40138026 0x20ce277822480a7) (w 0x108a41ac61f09d5 0x162241bc3b90ee2 0x415285010aca 0x20ee08a80ec9073)) (q (w 0x12522dfc5ef0b7d 0x3aa2f7c455060e 0x20fe088883d8172 0x167e2cf871d0845) (w 0x168a38ec2fb084d 0x1cb2312c4eb0c4a 0x185430f484187ae 0x1384309c4eb0c26))) (q (q (w 0x15ee2bd824c8c3f 0x3a2421c61109c5 0x17042d1484581e2 0x211e28686268b47) (w 0x155a424c4eb03fa 0x70431385578ae2 0xbd424a457189d6 0x21360f184d69097)) (q (w 0xdb2427c27306d9 0x9d4175485186ee 0x1cde39b872290a7 0x13aa42ac07f01ad) (w 0x114c220473d8e7a 0x16f43c8835e90af 0x15de2bb824c8b7b 0x1ffa42cc4510891))))))) (q (q (q (q (q (q (w 0x2bc1dd47ff855a 0x15e62bc824c90b7 0x133242ec15d0bc1 0x17042d746058c0a) (w 0x211e42384ea8b5f 0xd3242fc07f0381 0xac4239434d80ca 0x211e42381f890c3)) (q (w 0xee2431c7150485 0xb72411c4eb1046 0x974381486584ba 0x219e137836c8e07) (w 0x1c3a434c1d5048d 0x89c3ad470f8822 0x1d6611487588eb7 0x210242ac23510a9))) (q (q (w 0x101441b4841880a 0x13fe27f8000906f 0x2280c5010001 0x13ec00044f989f2) (w 0x627e800089f7 0x48227ec5250241 0x14a409045258a4e 0x14a629581208a4f)) (q (w 0x4fa090c52d0241 0x153c0da413f8a6e 0x9362ba824c836b 0x13aa295c62709d5) (w 0x18540da44eb8c46 0x4fe303813e836b 0x170a28dc5c10a35 0x18342be452d8c1a)))) (q (q (q (w 0x144630685108a6f 0x14e2298c60d0a61 0x183c2c245398c1a 0x13e630784f88a9f) (w 0x932292c60f0a49 0x17fc27d424d8c1e 0x149e2ff852689f7 0x22bac5ff0aed)) (q (w 0x179429440018bca 0x15de2db85808a53 0x13fa2bec5b70b31 0x16dc2bc44ff8b6e) (w 0x14fe2b2853e8af3 0x14022acc5650ab1 0x105442a45018aca 0xe0c1bd85788acb))) (q (q (w 0x161612b82ea8b03 0xef41b180d505c5 0x13ac3d587910b1a 0x21922ccc8350c42) (w 0x8e426745b78536 0x1e64300849709c6 0x13ac41a87270f76 0x170e10782428b83)) (q (w 0x1c8a2f2c27f0ee5 0x1c9c2b345ff8fb2 0x183639e84988c0f 0x214a307c5090931) (w 0xad417546158552 0x189e10d85028c47 0x15ca42ac257089d 0x1262432c25f04b2))))) (q (q (q (q (w 0x181c123486b8f76 0x21be28085c690db 0x134a307c60f0489 0x113238ac2470e2a) (w 0x5143b9487188a2 0x183623f860c90e7 0x35a43ac2c7078d 0x90a43bc7490a16)) (q (w 0x11f443048798ade 0x11fc14d850e90c3 0x21f6303824290f7 0x92630c856f0491) (w 0x1866149847d08e5 0x97c43fc2591051 0x21be43784389103 0x10dc39187bf0b4d))) (q (q (w 0x45c3b347bf895e 0x122424387728ecf 0x221639e84949107 0x99a443c47f0929) (w 0x11ea2c1c5010b06 0xc6c1b74889855e 0x2236108861a9117 0x223e12385090935)) (q (w 0xdba412c29b1049 0x1e642704891810a 0x225623f84e09127 0xdca44bc32f06d9) (w 0xaec16e4899810a 0xc280489b857e 0x227617082dd0032 0xfb244fc1bb0349)))) (q (q (q (w 0xca22bac5750b66 0x17e25384a500be 0xb8416e8019054d 0x126c162885c854f) (w 0xdca2d9c453092a 0xaec235485d84ae 0x140c2eb48a1858a 0x228e25788948baf)) (q (w 0xa2622782890891 0x91a2dec5bd0845 0x7743ad48a58ace 0x9741ae48a7831e) (w 0x22ae26484e49153 0x220c0ee818f0481 0x139c27284bb0972 0xbe42438494915b))) (q (q (w 0x9441368896915f 0x222e034888a9163 0xf2a459c4390949 0xfe412a48b58566) (w 0x14ec0a743f987f6 0x68c25443fb8a4e 0x22de17f84248a77 0x22e6193807706c5)) (q (w 0xe661d1839904a9 0x90a1d1c32d078d 0x8443b448bb8422 0x13f429c814c917b) (w 0x18842fb84a4917f 0x230e2ec85a69183 0x189631283231151 0x221a454c2cf04a9)))))) (q (q (q (q (q (w 0xa4c2c248c585fe 0x23261a083a2918f 0x232e175828710a5 0xe8a39cc3410e71) (w 0x73c26b43a38552 0xfe41e548cd895a 0x1ce61a4873887f3 0x992467c26f089d)) (q (w 0x110c126800b0afe 0x15fe126857e91a3 0x234e0c5818f0a05 0x116e22d81270885) (w 0x36a46ac1b9099d 0xa4c17748d780fe 0x236e12b844091b3 0x69246ec0830391))) (q (q (w 0x52c238454b8a96 0x23861a0832e91bf 0x109a471c38d0b65 0x124c12346058c0a) (w 0x1c4c2b3842709a6 0x1d2431087270ed6 0x206c2df849a91cb 0xc8c1af45bf8612)) (q (w 0xe961d2889891cf 0x1e3244cc32306b9 0x16741b148e9895e 0x7ea2cec323076e) (w 0xfc07641fb8a1a 0x12ec25c888291d7 0x23be2ad84ce91db 0x23c627e853902a1)))) (q (q (q (w 0xf6435c82210cc1 0xcf40d748f387ae 0x31409c815b0586 0xe841b940c5818e) (w 0x83c3038768818f 0x6be0ef86b682b7 0x1ada161c3c505e5 0xbfc355433d89da)) (q (w 0x117422f88828c0f 0x23de28487f691eb 0x23e605380ab0a01 0x23ee0ed82190485) (w 0x86412181b109c9 0x5fc0c084fc91fb 0x2a405684fe82ff 0x10041ff82548303))) (q (q (w 0x82c0ec824291ff 0x2406013873a83b3 0x3aa481c0191071 0xbc2482c0b70226) (w 0x1dc41db49078086 0xb2c15847718846 0x1d22484c47b08ea 0x20bc025490b845a)) (q (w 0x1c5622987148097 0x8c064490d830e 0x32627686888047 0x129a487c17d02e9) (w 0x1f4c24a4911833e 0xd661ac84a48fa7 0xbaa256c4ad09ad 0x149c2c344d78526))))) (q (q (q (q (w 0x161e23e84988a4f 0x113a489c0870395 0x51c2a0491586ca 0x169c37945418fee) (w 0x13a40ea87e6922f 0x2f410347e7841e 0x246e05e82009233 0x22a248ec78f048d)) (q (w 0xa141e783cb0686 0x1f0e3e182f09153 0x1c14178480f901e 0x247e24284e28e0b) (w 0x83c0ea878f0485 0x5543ef478f89d2 0x64447b88bc9243 0x249604481cc9247))) (q (q (w 0x101c493c0890d29 0x10c0bd49298d32 0x24b63dc85ed1257 0x6fa497c1d51239) (w 0x41c38c4931833e 0x24a649487b89267 0x1d7c49ac8cf0d35 0x9c3f6877f0c5e)) (q (w 0x75449bc7b9007e 0x1a3c34c810b1273 0x1922494c5ed1252 0x1e063dc89290f02) (w 0xdcc04c82690021 0x73c0eb869f074e 0x18bc34c810d126e 0x1a3c3dc877f007e)))) (q (q (q (w 0x19240e687810bda 0x24e434749298f02 0x24a43178109039a 0x1ee42f6803f0f02) (w 0x3b43dc47818d32 0x22a417749298f02 0x3fc3c748a985e6 0x20f405e865f0d22)) (q (w 0x1e3e34d812b01d6 0x1e3a41ec68f089e 0x1924034883d04de 0x1a34044868f010a) (w 0x1ee4494877f0bda 0x1e0434c87a3125a 0x1e06444869c8eff 0x157c2e78447086e))) (q (q (w 0x67c274820f03f2 0xb0c1ba44478256 0x9bc223869a8587 0x73434782c304ae) (w 0x2e4346865f0d22 0x37c3d1809b017a 0xb0e3dc892d0efe 0x13f2223c4370949)) (q (w 0x15fc132455f8a72 0x1e3e0c3892e8aff 0x1d5c347483d8256 0x5aa3abc7b90586) (w 0x20f432449298a8e 0x13a403480850d1a 0x1ee43bf80f1125a 0xb0c3dc80ef0eae)))))))) (q (q (q (q (q (q (q (w 0x61c43442c3926a 0x1fe438280528eaf 0xd9439d405384de 0xb0c2f647058682) (w 0x11c43e084aa8587 0x17d42a185db0fca 0x123423a4543886e 0x17d61bb885c891b)) (q (w 0x133a2a1c1470a85 0x67c2a147c1895e 0x81c34d86910f02 0x7343f6868f119e) (w 0x1dfc07180e1004e 0x1e8c3dc82c30bda 0x2e41fe83ca8587 0xb0e16186948a87))) (q (q (w 0x17b61e583430659 0x1262161c4070585 0xc243fb440785ea 0x17b62f683ce8eff) (w 0x1a623c0c2f511b1 0x1f6427142c38586 0x1ee609586ec8f47 0x3b23ecc21d11d1)) (q (w 0x103434b47f9804e 0x217627782c2907b 0x1baa219c4330585 0x67c3f34869895e) (w 0x77c1c287148fcf 0x10dc253471589d2 0x11d4165847a91d3 0x24b612e82e08597)))) (q (q (q (w 0x148a497c3030935 0x1ee43584935806e 0x24de03f835e8f73 0xb7a3fdc2ad0ff5) (w 0xb2c246493985fe 0x1fa63f4852a891b 0x13fc29e493b8422 0x1e7249fc14d127b)) (q (w 0xf04405479d845a 0xf7c12487f08783 0x133a124c21d0202 0x8b433a47a38f46) (w 0x9c614482709017 0x1e9a4a0c22b0d19 0x20c3474943839a 0x8a44058943128b))) (q (q (w 0xf5c1ec86729287 0x252608b80ec928f 0xdcc1398251065d 0xc2438f48e191c2) (w 0xa6c16e471f8212 0x253601e862e9297 0x796492894303c9 0x1baa4a7c61d0951)) (q (w 0x251e4a3866907d2 0x1aaa4a8c4af0c85 0x167c473495384ba 0x255621b86b28b3f) (w 0x1a1a3dec9470f79 0xc6412a494788fe 0xafc2f24319862e 0x12540ac8139035a))))) (q (q (q (q (w 0x179624b84e309c2 0x61c4abc453092d 0x69c02b889e92b3 0x14de29b84fc913f) (w 0xf224adc29b0775 0xd64220495d8176 0x221623f888486b3 0x1a024afc14708d9)) (q (w 0x754436496187ae 0x1cd427549638216 0xe1434f4735886e 0xa6c37e49658c92) (w 0x93c15a870692cf 0xd8412e876c8e0f 0x434341496986be 0x216a3a8c7510c5a))) (q (q (w 0x105449b485b8822 0x239e20688e6926f 0x16da3b0c40f0ec1 0x10443a645b7881e) (w 0x22e620a88b88e9b 0x235a0ecc22703b1 0x102c48548d7882a 0x189620786249217)) (q (w 0x1f9a3abc2290ead 0x93c30a47e781fa 0x2236113888c8c2b 0x258a49dc2271275) (w 0x8ac3c749638452 0x2436115890c8f1f 0x1d322ccc4170b31 0x103444c42318462)))) (q (q (q (w 0x226611a88d68e9b 0x22da46bc4091271 0x103c41248b78812 0x203e021880e904b) (w 0x1672124c1910491 0x145401d459d881a 0xf0c15a451589f6 0x25ae1e883c89273)) (q (w 0x110a4b6c15f0ee5 0x12043b9496f886e 0xac24b9c48312e3 0x1e643f84975858e) (w 0x1c1c13a45bb8b76 0x1192383c80f04eb 0x1bfa232c4490512 0xbc2407c6f908a6))) (q (q (w 0x20c07449778082 0x25ee299812e92f3 0x1b3a2ebc5d708c1 0x1bea4bec63b0606) (w 0x113a4bfc6f508a6 0x1eec2c3427184e2 0x260614d84708b0f 0x20124c1c1e50391)) (q (w 0x55445f49858802 0x158e2948562930f 0x14024c4c453099d 0x22da04ec09f013a) (w 0x234c2bd409f8b76 0xdd414388008b77 0xe14473480186de 0x25ee292897a9317)))))) (q (q (q (q (q (w 0x19f2309c6130f99 0xe0c266498d84ba 0xb8a4c7c88311ea 0xbaa4c8c7490b1e) (w 0x9a4402836d077e 0xb0c1f983f104aa 0x2476274891c9327 0x1aaa4cac42b0585)) (q (w 0x19a24cbc6d10256 0x10dc37249998142 0x1b3c14d86e29337 0x26660578998933b) (w 0x267e35481470d69 0x197c34c83d90d2d 0x197c081862e9343 0x24c611389308207))) (q (q (w 0x29605280af0cb9 0x268e20784110cf9 0x1bda494c9290a55 0x13aa4d2c6b70256) (w 0xdc17149a7844e 0x1fc0e149a984ba 0x5ac00b89209357 0x89c42349ad82de)) (q (w 0x26be0c38244908f 0x53a0cec19d0389 0x89c0fb81f90036 0x4dc0d881209363) (w 0x26d601b86ce9367 0x19d23cac5070f29 0x11c00849b7846e 0xa6c37a40478522)))) (q (q (q (w 0xa4617082df04ba 0x26e632a80f50d09 0x15e2436c1d710d9 0x86431349bb87c2) (w 0x26f623e84748c4f 0x71a4dfc0b70401 0x5c0a849c1839e 0x2716276848c9387)) (q (w 0x271e1f283e10af5 0x270e0b589c302dd 0x26ea38ec38d0e39 0x4f42eb49bb87ca) (w 0x4ca4e5c3071393 0x4ce0b5816d000a 0x5ca4e6c0090261 0x13540e349cf82fa))) (q (q (w 0x131c27144d58892 0x137424b49d1892e 0x14c409949d3899e 0xf4075413389fa) (w 0x13f4298813093ab 0x178616285e093af 0x10924ecc5df08d9 0x73c49849db87ae)) (q (w 0xe1c1c6888293bb 0x278605d820693bf 0x14aa4f1c0ab09e9 0x3ec43e41fb83f6) (w 0x644497440b8816 0x94c1f983a290fb 0x24be18489da8747 0x16ea4edc07b09e9))))) (q (q (q (q (w 0x9c0ba45bb860a 0x12fe19b84be82eb 0x1ea2298c53109f9 0x67c42347a9844e) (w 0x279e0c3888c93cb 0x13f44f1c0a713c5 0x276e03a89da93d3 0x1fa611381470fd1)) (q (w 0x12aa4f5c5670481 0x10e425fc4a7097e 0x13f4281852d0bfa 0x10e425984a68bfb) (w 0x13fa4f6c5c50242 0x5aa4f7c033005e 0xa0423049f18282 0x5640af8499092e))) (q (q (w 0x9342d2839493e7 0x16960a381f6872b 0x12aa4d8c19b1361 0x7743a149f5886e) (w 0x27e614982ec93ef 0x151c11387f90e9d 0x20d42ed84708ff3 0x89c39349fb886e)) (q (w 0x27fe0eb866093fb 0x2d627d85170169 0x59c0bcc1790d19 0x280e0be8a01804e) (w 0x6360e9818d048d 0x6a410fc563043d 0x28161eb84e48ac7 0x2d2503c1d109f9)))) (q (q (q (w 0x18da504c031006a 0x192a505c30905fe 0x186a0d7c5f3035e 0x1cf424d464b830e) (w 0x1e4e09587928e7b 0x283632183d70c71 0x15ea4b0c9610d15 0x21da1f1c3e707c6)) (q (w 0x73c0e543e7815e 0x1b6403f86ae941f 0x284e05485729423 0xeea133c27b04cd) (w 0x20d43d087ab0572 0x189c4e343bb87aa 0x285e42086b8942b 0x5c250cc0af0d51))) (q (q (w 0x61c43641718a8a 0x13ec28b80b08a8b 0x13ee23f86d28163 0x1b5228bc9ff0ce1) (w 0x1a7a4ffc6ab03ae 0x28763478a1b83ae 0x287e0cf83230955 0x288637e83d70dcd)) (q (w 0xf32511c02705d9 0xc7c2b943cd87a2 0x1d861ec8760944b 0x289e05682a10779) (w 0x1d8636287610cc5 0x1bea514c12b12dd 0x1b1a515c6f51312 0x1bea516c6c31312))))))) (q (q (q (q (q (q (w 0x1a2a517c6c7028e 0x257a518c6c90462 0x42c323495f886e 0xe4436a4a3381f6) (w 0xbfc3974a358c9e 0x1ba405786c6946f 0x28ee1c886c69473 0x3fe32480ff0cbd)) (q (w 0x1b5a51dca3b0c99 0x1b8251ec66507d2 0x28d251fc65b0702 0x28d6211842505fe) (w 0x139a520c4fb0dad 0x1baa521c6d709f6 0x2bc3754a319462 0x51c37e4a458d92))) (q (q (w 0x11fc4af4a478d92 0x257e31f86430c6a 0x1f52524c26f06e5 0x292e22987d58e4e) (w 0x187a39ec4530e79 0xe0435e4a4d88fe 0x89c3ea46bd8c9a 0x1a6c34f869108a6)) (q (w 0x24e61648938949f 0x260a528c0430ce9 0x21432449838112 0x2956041864894a7) (w 0x7f20fcc22703f1 0x89c0fa41fd844e 0x7de11381f683eb 0x24b23a7c2270e9d)))) (q (q (q (w 0x103c4a5492d8826 0x289e2088a269297 0x1c724d4c4131351 0x22433a44098812) (w 0x1c76202892e8113 0x15020c6c2290319 0x8cc3c94541844e 0x151611985448f27)) (q (w 0xa42424c2271091 0x8a44364291881a 0x47e08f89f2881b 0x7ea436c4171269) (w 0x10142cf41fb844e 0x56e113815a880b 0x26aa2cfc40f1321 0x89c2e5492f846a))) (q (q (w 0x1d1e11587468b97 0x256a42fc23510bd 0x89c2d24935881e 0x102e116840a8b4b) (w 0x22d211bc23710d9 0x1f2c196834304a6 0x21b623f86ee8f97 0x203a4adc98d0d09)) (q (w 0x1b924c6c7d51042 0xc0c2a0499184ba 0x27ce257880e9357 0x196a2a5c0010a95) (w 0x17942674a57895e 0x1bcc1bf86e094b3 0x179644185e494b7 0x7e24d5c1891355))))) (q (q (q (q (w 0x85610a8a5d8142 0x1ba252fc3df0d99 0x1a62530c6e512ae 0x298e34a869f06fe) (w 0x206a031c0630369 0x95c42b40f981f2 0x19240ef890c9037 0x77c324490d8d36)) (q (w 0x5ae0c3816a94cb 0x1922533c10d1299 0x299c0764a698216 0xd62535c0f10106) (w 0x12bc21b82570636 0x21c0e64a6d88a6 0x20ee01e883a94df 0x61c20f873d0d35))) (q (q (w 0x236e2e488da883f 0x1a6c38f894d02f5 0x16fa38fc64914ca 0x1a6c31784530322) (w 0x19d438f80831076 0xdfc34a45bf845a 0x29ac534471f9306 0x19d438f85bf129b)) (q (w 0x7322dfc941045a 0x21c34a471f80d2 0x29ae041867494cb 0x16f2538c0b70cbd) (w 0xf3c1e5831b07a2 0x7740ed896c879f 0x1d543a38959060a 0x1c9c32585670bce)))) (q (q (q (w 0x12c439b45bd830e 0x1cf418385bd070e 0x16fc34d868d030e 0x107e20f868c8b7b) (w 0x292a4b6ca6b0c91 0x42c4b6869b141e 0x16fc2de841f01f6 0x186c0af8956883f)) (q (w 0xcfc2bd88d30a06 0x292c39b81dd03b6 0xc1418387270bce 0x19222dec72f0e5a) (w 0xe4434a896d94de 0x16fc34d85bd06fe 0x71c04881e88723 0x3ec32e45bd92da))) (q (q (w 0x3ec33e45bf820a 0x283e1fe83c892db 0x107a535c0fb0d09 0x19d220fc391129a) (w 0xe4420f894d81f6 0x29be2c5892c883f 0x25e220fc41f0d3d 0xc8c4fa4979821e)) (q (w 0x1fce47087f293eb 0x197a470c10514e1 0x10dc4c04a73820a 0x28961938a2494eb) (w 0x1b7253bc11301d9 0x1b3253cc687082a 0x268e4d18681082e 0x29ee37f87150cb5)))))) (q (q (q (q (q (w 0xd461a8835306b1 0xd4e34284170da1 0x23a21acc0f50c9d 0x14843394a7d8fd6) (w 0x104434245218d92 0x10443454a7f8dca 0x103c3684a818dd6 0x103c31c4a838dca)) (q (w 0x1fac2078868950b 0x1f163e284f690d3 0x2a1e35088950d39 0x1a4a2d2c7ad0b49) (w 0x1b5a544c675082e 0x1a5a545c68b082e 0x19da546c6750822 0x90233bc6a30822))) (q (q (w 0x15bc2f3860113a6 0x223a2e8c5d10b92 0x1a8e274845303be 0x274e34a84150ce9) (w 0x1b6e36d84150d09 0x1c4c2f3861114b1 0x169c1c585dd0bb2 0x10dc23f84530f7e)) (q (w 0xdac3c182ea8bbb 0x296616183c70656 0x133412b831b10a1 0x18743898857088e) (w 0x10dc30886170b92 0xa4c2ee485188a6 0x12bc0438a590c92 0x214454383d1039a)))) (q (q (q (w 0x296634e86a1095e 0x1a7a404c809078d 0x1a6c5448a5909e2 0x296642e89d30586) (w 0x215a543c7bf14fd 0x10443434a8f886e 0x29645464a918dce 0x2a4e4448a8894b3)) (q (w 0x228a52cca8d14b2 0x105c3694a9590a2 0x12bc54a4a978d0e 0x232c3dd884a952b) (w 0x1efc39182930c12 0x212e229847f06ee 0x111a398c8c70e61 0x1b52223c47f0fa6))) (q (q (w 0x212a3e9c6df0826 0x1a7c34e869b095e 0x20c0f4484b8d42 0x29640f4c1c7039a) (w 0x10dc1a885fe94b3 0x12bc23f84e108a6 0x1a5434f869d0d36 0x13c452c43518d42)) (q (w 0x17d43f145ff8586 0x159c2e48453088a 0x1b5a2fac56b0e26 0x7a252cc6eb081e) (w 0x2a6e1618a9989e2 0x233c2ff4a9d93a6 0x105c33d45ff953a 0x17fc5444a9d8d76))))) (q (q (q (q (w 0x2a7e0c384968bff 0x18e22ffca9b0bfd 0x18da54dc40f0606 0x103c3344637950a) (w 0x21a43c64a858cca 0xcac3c14aa1843a 0x19e420b86aa9547 0x13a42a844178bfe)) (q (w 0x13a42aa84e28aa3 0x180418d894e8aab 0xddc40284d10ffe 0xc6c27b494f8586) (w 0x1a42b3836f0c3a 0x10d407885510486 0x13a40cf8211129e 0x15460eb84af0586))) (q (q (w 0x1d6a43ac8751055 0x1f160eb819f0f8a 0xd524a7c2a91009 0x4ac48e4aa583ae) (w 0x253c161491d83ae 0xf1c1b282ea954f 0x2a9e5448aa706cb 0x1a7c34d8a6d0d39)) (q (w 0x29b61e382eb0d42 0x1a7432484af0bb9 0x2a2446786a10d36 0x2fe05f83c89553) (w 0x18bc555c1910f89 0x2fc18d86a10d1e 0x17fc554811d0236 0x7fa556c1eb0586)))) (q (q (q (w 0x2fe16180bf1066 0x46c05f83c50fdd 0xa4c34f8aa9155a 0x13bc21a84f114da) (w 0xb0c5538a89119e 0x105435640bf9526 0x274a08dc5ff0cf2 0x201416140bf817e)) (q (w 0x10545518808882b 0xb0c54480bf061a 0x10562578784817f 0x1aba05fc0bf13a5) (w 0x20ce2ff86790822 0x12bc4d18731150d 0x1dca398ca7f086e 0x110422d88a104f6))) (q (q (w 0x133c30085c90bb2 0x138c0eb82190436 0x1cc454a88510672 0x11fc53f8453086e) (w 0x20cc4d1867f119e 0x2fc548870d095e 0x110c46a88e88e63 0x17a42e4861d0e26)) (q (w 0x114c21b84950bce 0xbd4467847f14fe 0x268c33f8a910e62 0x2fc38684af1066) (w 0x11ec15588048b93 0x17a64d1867f0586 0x1d1c0be81730ced 0x133c305856f048e))))))))) (q (q (q (q (q (q (q (q (w 0x17a421a80f103ae 0x13a44678a7f08a6 0x20cc4d1867f0586 0x2a042e4870d095e) (w 0x233c33f45c9817e 0x18b22f4c0bf1346 0x126c0c886390822 0x75c26786090f76)) (q (w 0xc542f48a7f08a6 0x1c3425785c905ea 0x2a0441989a30586 0x13bc16184f1017e) (w 0x75c3d840bf8586 0x104620b82c309e2 0x185c3898871099d 0xf4413685c99146))) (q (q (w 0x2a2c2578a97017e 0x17a454a83528bd3 0x2a5c20884f10f62 0x9541fa8a8b07a2) (w 0xb0c05f83f107e6 0xdb41df847a8bd3 0x2fc16183f3100a 0x172c1038a9c8c13)) (q (w 0x182c400855700d2 0x11ec26783bf0786 0x1824136835308a6 0x104427887b1095e) (w 0x105c54582550bd2 0x2fc1f883f307ea 0x9b605f89930586 0x9b4161842b017d)))) (q (q (q (w 0x9b40eb811a84db 0x180c23f88928237 0x114c44484cf14f2 0x1e143c383d10db6) (w 0x2fc16183f5082a 0x172453c435384da 0x46c1a9826b103a 0xfd43c283d1082a)) (q (w 0xfcc12a87870eea 0x9b416180bf07e2 0x2fc27887b2817f 0x2fe546826d0586) (w 0x46e33687d90df1 0x18bc349802d1355 0x1a3435086910d3a 0x2a8452c402d817a))) (q (q (w 0x2a6c52f426d89d2 0x1b221a9c49909ce 0x8243d6821d1236 0x64443543c3817e) (w 0x1fac4a8856d0606 0xfce274878d0486 0x46a1fac1010c51 0x1c4c3f184d310b2)) (q (w 0x3f427482430ad6 0x1efa1e1c3770786 0x119434d871705aa 0xddc35086930d3a) (w 0x13bc34785f30d3e 0xb5616183a10bfe 0x2e432483c30cbd 0x2fc16183a10ff6))))) (q (q (q (q (w 0x13bc1d081af100a 0x17aa1e1c2c30bfe 0x2e4363867101fa 0x19643fd809b017a) (w 0x6bc34783c31006 0xe5c1d080bf0bfe 0xb5640982d50586 0x13ec23f840f0dcd)) (q (w 0x17fc0eb868e8787 0x3c427487d8881f 0x126425989728823 0x117c22e84d10fc2) (w 0x15b444787130f76 0x64449983030ad6 0x104437e86430dae 0x2fc08c80f109d2))) (q (q (w 0x10e402f44118586 0x1554296859708fe 0x121c26284530f36 0x1c4c3e084c50aaa) (w 0x8742b3856b0c3a 0xeb41a784e9105a 0x1144224880e882b 0x1b5c0c88303111e)) (q (w 0xe2c1c984150c86 0x46407884e90822 0x1552208c2c3017e 0x105623f821d095e) (w 0x3c420886570cb6 0x104616180bf022e 0x24cc20bc30311ed 0x18ac322866f0322)))) (q (q (q (w 0xf22215c6730cca 0x104421540df81be 0x10d408981170232 0xb5420780bf0586) (w 0xb0c27782c3100e 0x10d41a587fc8823 0x6bc0428117012e 0x2fc2ff82c3039e)) (q (w 0x20b40c884168697 0x44c08c86710c82 0xb0c274843501e2 0x1bfc1a58807017e) (w 0x104436a86fb10ba 0x2542208c2d50586 0x155426287eb10fa 0x2fc08c80f107e6))) (q (q (w 0xab423c43f38586 0x2fc06f836e882f 0x11f420b825481bf 0x20b42b687bb07e6) (w 0x3c420784e9043a 0xb0c21a80df0656 0x198a1f9c2d50822 0x9542a887fb017a)) (q (w 0x44c2ff868f07e6 0x10d406f832b017e 0xfce16a84110586 0x26c05e85eb0d91) (w 0xfcc33982550ff6 0x3c42ff868f081e 0x37c19580bf0226 0xb5420882c3086a)))))) (q (q (q (q (q (w 0x105a1f9c2c3100e 0xc0c12a856d0b0e 0x1904195882d0322 0x44c08c80df0ce2) (w 0xb0c274843501e2 0x217437f834b017e 0x21741f986d5100e 0xd2e16a82c30822)) (q (w 0x117c441819700c5 0x9b4267838b0726 0x1c4c2b4821d10d2 0x75c274882d0ad6) (w 0xd4c52c85ff102a 0x15a42b687990f76 0x18dc10e882d0322 0x45c08c8a85102e))) (q (q (w 0x13a421a80f10226 0x20540eb80bf0586 0x217452c88110bfe 0x20ea031c34b05aa) (w 0xf04074426d810a 0xe4e04288910717 0x1f3c07880fd102e 0x23fc542821d10d2)) (q (w 0x217452c806307a2 0xd2c40a881103ae 0x17fc16184e905aa 0x64438a4063817e) (w 0xd2e20986d685ab 0x18f2031c0630f11 0x41c31543c18492 0x1a42fa43f381fa)))) (q (q (q (w 0x6bc4164411923a 0xb0c27480f1022e 0x1f6a20bc0bf0bfe 0x19bc336847f08a6) (w 0x13a425787cf043a 0x154649580be88bf 0x1b9437c83c10cd9 0x61c20887468783)) (q (w 0x10462ff868f0256 0x18aa22fc3df08bd 0x182c10e856f0e32 0x11fc25784cf0f46) (w 0x241c46d85668aab 0x190c35384371266 0x114c20885550cb6 0xb0c27780bf0782))) (q (q (w 0x1bf422f86e68783 0xb0c27783c10cde 0x19c412486408783 0x92637486ff0df6) (w 0x4642f988cf0782 0x18c0788113022e 0x17fc05f868f09de 0xe4c05f44118586)) (q (w 0x75c1f983c08727 0xbba22fc5ff0d1e 0x155605f80eb1272 0x17cc01f845f0491) (w 0x23fc1c986490aaa 0x2fc34784ef086a 0x18c46784110bfe 0xfd432242498586))))) (q (q (q (q (w 0xf0622f83c10727 0x13bc26889f309a5 0x1d7432a43f58586 0x18c222fc6570cb6) (w 0x117c499863d12be 0xf041208209137e 0x13bc05f84e90e02 0xda439d43c18586)) (q (w 0xb0c1cb80bf01da 0x15bc2ec83c088bf 0x233c1fa860b0c02 0xf062ff868f0be6) (w 0x1bdc35281070ebd 0xfc1e086590c82 0x15442f9845f004e 0x233c12483770742))) (q (q (w 0x17fc05f868f00c6 0x18aa124c4110586 0x13a44a886430fa2 0x1046277848c8783) (w 0x926124845f8586 0xcac53682a904a9 0x201c21a80df119e 0xb0c277824908be)) (q (w 0x253c1b240df80c6 0xb0c124880701be 0x49c09f40df80c6 0x384177400d801a) (w 0x1a72093c0bf0796 0x2594350869f0f7e 0xa4c15784650d36 0x201c2778117024e)))) (q (q (q (w 0x37c34a883d0586 0x212a09fc0bf00c6 0xe8c12a873908ca 0x13bc403813f086a) (w 0x1a5441e80630586 0xe74458406381be 0x37e16180630ef6 0x133c1a9800d11d9)) (q (w 0x15b43cc87130f76 0x8740c885690ad6 0x2a1440b8637105a 0x3c408981170232) (w 0x205405f82c309d2 0xf0a006c4530bfe 0xac443487db08f6 0x114c006843507a2))) (q (q (w 0x13bc52c80df1506 0x20442078277049e 0xb0c031877b073a 0x9a422f8622801b) (w 0x20f4031824f0d2a 0xf04320400d801a 0x4fe0c886a281bf 0x22d4070817b0059)) (q (w 0x10b405f8119049e 0x3442e848d0586 0x2a5434d402d80c6 0x1a7c34e86a10512) (w 0xb421a848d07a2 0x18c161839d10ba 0x3861a586e0805b 0x1fd2016c02d0f11))))))) (q (q (q (q (q (q (w 0xb0c05f82f101c6 0x926031802d04d2 0xe7412489930869 0xb400680630586) (w 0x199c16a866c8493 0x2fc08980f1043a 0x44c10e862b0586 0xa2616180bf0232)) (q (w 0x190c37c819114f5 0x2fc08c811701e2 0x9ac22742a98586 0x25421a5c02d00c6) (w 0xa243c6811b05aa 0x44c07884e9070a 0x46e16180bf0232 0x46c32b84150c89))) (q (q (w 0x2fc08b811301e2 0x230c2b3411b8586 0x1bdc37d8417086e 0xd2c154811b0ce2) (w 0x10b40938293055e 0xb400684ef0d2a 0x45c0d781130492 0x45e2ff82c3017e)) (q (w 0xf0208dc1070c5d 0x15bc01f83f31266 0xfd4444860b0aaa 0x2fc34a83850696) (w 0xf4408b8249005a 0x49e00682c307ee 0x1cc3f389190d8d 0x49c36f86b70ce2)))) (q (q (q (w 0x92405f85ff035e 0x192400682c307ee 0xd2c40e884a824f 0xb0c0938435050e) (w 0x924016800d00c6 0x22241a84127822e 0xea421a846507a2 0x92408b885d024e)) (q (w 0x18c127800d005a 0x104c355400d8586 0x32016c5ff0d5a 0x2654006c2c309e2) (w 0x45e27487d080c7 0x49e00682f5027d 0xbd40c888f71265 0x49c37a413f801a))) (q (q (w 0x223c407813f0df6 0x3417a84e90322 0x41c2ff8091035e 0x2a541d885dc8123) (w 0x18e432189510c7a 0xc5404886410c7e 0x341618813119e 0x2a541d78446824f)) (q (w 0x194432b8453095e 0xbd432c865b0caa 0x204c093800d119e 0xe941748766824f) (w 0x204c006830d024e 0xb0c27780bf0586 0xb0c278883d0d2a 0xf2c16382b2824f))))) (q (q (q (q (w 0x4fc25786fa8493 0xfcc21580df022e 0xa141d28649035e 0xfc41fb88070632) (w 0x17fc16183d1059e 0x37e093800d017e 0x64409f87c50c99 0x45e2ff868f0c5e)) (q (w 0x31c146846504e5 0x2fc1618117010a 0x2aac36240c7801a 0x31c2ff86b50c7e) (w 0x92400640c7881e 0x4044914117824e 0x1bec32086c70ce2 0x45c05e80b9018e))) (q (q (w 0x21d418d832b0632 0xbd405f82c301be 0x242063c127001a 0x190c1d286490896) (w 0x201c18c828f050a 0x2fc16182cf07e2 0x190a048c127001a 0x19cc29081010632)) (q (w 0x45c195809b0172 0xb0c364819f10ea 0x75c093800d017e 0x1bfc04885ff0d72) (w 0x2f408b40df818e 0x49c05f809101be 0x24616184ef018e 0x31e00687750585)))) (q (q (q (w 0x954402832b1011 0x341618311061a 0x13c40488127018e 0x2a9401640918586) (w 0x1a5420986bb0122 0x49c05f8117017a 0xb604887d300c6 0xb0c01684ef01c1)) (q (w 0xd54362402d8122 0x1fdc2848240818f 0x13a40eb81910422 0x18bc348800d05ea) (w 0x31c161800d062a 0x24434a802d03ae 0x1a8434f85ff0d1e 0xb9421980ea8123))) (q (q (w 0x24405e83cb05ce 0xb40318127017e 0x13c416184ef001a 0xb0c277848d0586) (w 0xb61f98392801b 0x1b9a031c00d0e4d 0x3cc31540918fe2 0x2bc1dc40bf81ee)) (q (w 0x1c3c2d480c7801a 0x3864b686ce81bf 0x22ea08bc0fb0ddd 0x3ec3404127844e) (w 0x45e08b8686827f 0x92634080f30cd1 0x1fc212ac0f50c89 0x1844237893503e2)))))) (q (q (q (q (q (w 0x1d2439385df0b5e 0x3423f8227134e 0x246108809084e7 0x22aa142c10b0d31) (w 0x20d4396840b0f32 0x4ac0b84287801a 0x4fc3714171801a 0x9ce14d8272827f)) (q (w 0x952144c00d10f5 0xbfc366425581e6 0xa3e14d85a6851b 0x16fc33580f30d05) (w 0xace17f867c8553 0x91a161c1870481 0x3f432e42cf835e 0x19ca12ac2550c8e))) (q (q (w 0x8ac4d742d581e6 0xb9e05b87c885cb 0x1b5c36984fb08d9 0xc3643686f285d3) (w 0xd261a18349109d 0x40632e81010c59 0xd2e37880fb0d11 0x4021a8c00d1045)) (q (w 0xd2419740bf817e 0x1fac36a4101909e 0x23fc4c288b086a7 0x35e00680d686ab) (w 0xd7206dc00d01b5 0x34213435d801a 0xe4e006842286cb 0x37206cc00d01b1)))) (q (q (q (w 0x341dc40dd801a 0xe9600683b6873b 0x10821d7c00d0849 0x341b043b1801a) (w 0xd8e006836286c3 0xef21afc00d06bd 0x343aa43b7801a 0xb7e00682de8773)) (q (w 0xb72170c00d05c1 0x3417142dd801a 0xef6006852285c7 0x1cb21e0c00d0a1d) (w 0x3441043c3801a 0xfce006857087e3 0x17021fac00d0e55 0x34295440f801a))) (q (q (w 0x105600686208827 0x1d2220bc00d1069 0x342754421801a 0xa9e00682a68847) (w 0x2122212c00d1139 0x3443b4427801a 0x10b6006889a8857 0x2232219c00d13f9)) (q (w 0x343974447801a 0x117e006893a8897 0x1cd2274c00d1109 0x3446044eb801a) (w 0x1426006860489f7 0x56a287c00d12c5 0x343d0415b801a 0x148e00687368a43))))) (q (q (q (q (w 0x184a295c00d0c3d 0x344234551801a 0x1036006840c8aab 0x1fa22b5c00d134d) (w 0x34306456d801a 0x161e00689e68ae3 0x27ea2cbc00d0c35 0x3449445a9801a)) (q (w 0x170600687928b7f 0x7ea1ddc00d0775 0x3451a41fb801a 0x151600685448b93) (w 0x27922ecc00d0c95 0x344c645dd801a 0x17ae0068a4a8bd3 0x25a22fac00d1499))) (q (q (w 0x3452745ff801a 0x181600687d48c07 0xe4220fc00d083d 0x3451b4391801a) (w 0x182e00688e48c13 0xf9a306c00d0e79 0x341e743e7801a 0x3e600680f8879f)) (q (w 0x1082006c00d0ee1 0x201c08046138b5e 0x185e2d183608203 0xd8a30dc31b06c5) (w 0x1eac1ce461d84ba 0xa4436e451f8a3e 0xfdc1aa42918536 0xe241c7857a86ab)))) (q (q (q (w 0x187e4e082428713 0x179c1d782c50931 0xeba310c3050b72 0x1402315c2f707aa) (w 0x1742b9406b80d6 0x4dc4904631866a 0x5b402a801b0012 0x151c06d80d902de)) (q (w 0x3a231bc1ad0e82 0x122a325c0b70222 0x912245c147117a 0x18de2b782470c6e) (w 0x104a0e4c1e30391 0x199e06e865d8e82 0x18c2b786111159 0x19be11382110826))) (q (q (w 0x27aa339c799082d 0x8ac2ec467780c6 0x19fe2da83ea8bb3 0xb82351c147084d) (w 0x162e17f83650b16 0x1c22352c21d05c9 0x1a9e06689b70312 0x1e9a356c7c305e5)) (q (w 0xc8c1a846db9306 0x1b8619183b68dbf 0xac2384c4370df5 0xc8c1b1470d8592) (w 0x7f60cf81fc8e2b 0xe7238bc0631149 0x170c335439d8646 0x18c2f347198d82)))))))) (q (q (q (q (q (q (q (w 0x64424c47278936 0x1c5c3dd87528e57 0x61c38b472d8846 0xa4614882de8e5f) (w 0x284a297c52f082d 0xf741ed83b7144e 0x209412f82590f56 0xc8c14d8599082e)) (q (w 0x1cc601b80dc84b3 0xedc06e82db06c5 0x1cde43c84128e6b 0x108a39cc6730fe1) (w 0xf5c1c9473d901a 0x1d4e2ef84228e93 0x1d5623f80631085 0xd923aec309075d))) (q (q (w 0x6443bf475f85fe 0x1dd62c784208ee3 0x27239ec29b0e79 0x27606c80db00f6) (w 0xeda3bdc3d70a41 0x1ad4191877f8536 0x139a3c2c6af0d56 0xb2417544e78ce6)) (q (w 0xde41be857a8593 0x16de3ba85b68ce7 0x1e1e17e82f90af5 0x10821f4c3e90a41) (w 0x1e2612e86178c2e 0x14aa273c21109cd 0x3cc2e1478d895e 0x105a2e1c0cd1016)))) (q (q (q (w 0x1040bd47939016 0x1e8e2d184208f43 0x10d2238c75308e1 0x284434047538752) (w 0x1b1a3d5c74d06c2 0x1e840c947b183ae 0x1efe07986708f67 0x109a3e1c55713b9)) (q (w 0x1e2c09347c5833e 0x27a406c478b8b96 0x1ec0e881d3041a 0xef438b85970e82) (w 0x82c27e47cf8826 0x1f4606a89db03f2 0xfcc3e9c9e3140d 0x14343ee87d10856))) (q (q (w 0xc401a87d18826 0x91c3e7820d03a6 0x1f3e0318567048a 0x4e40df81ed0485) (w 0x8d433a47d5826a 0x1f6e07880ec8fb3 0x1f760be818702f1 0x1b2a3f1c2ff0ae1)) (q (w 0x1b3436986d113ea 0x194c07a86828fcf 0x1edc37647e99466 0x19f4462868a8f6f) (w 0x61c3fb47fd8d0e 0x1a2c4a384968fef 0x1c5612e87149003 0x1082012c2cd0049))))) (q (q (q (q (w 0xf6429042cd8456 0x201e4b086829007 0x25f2404c0370d09 0x201c290480d9416) (w 0x8c632e82309023 0x126a1f3c22707cd 0xa044e44813830e 0x3343ec8666902b)) (q (w 0x250449586748ccf 0x33440547d98d26 0xb1c17847d98fb2 0x128450242c785e6) (w 0x1d2c21540c7818e 0xd661ac867c8e97 0x20aa1c9c37f0725 0x205e18c83150656))) (q (q (w 0x5aa3a2c2330e89 0x9441a4416b8456 0xd2611384e684a3 0x272021c0430e0d) (w 0xd3c3d5409d846a 0x122e0ab848a846b 0x107a273c22d0c6d 0x8cc0b846378986)) (q (w 0x72604381c882e3 0x17a2116c22d050d 0xdc34642338986 0x17a612b8362850f) (w 0x1a32383c0b90f8d 0x1d1c0be87ab82ee 0x75c33c47c7848e 0x187603f861c903b)))) (q (q (q (w 0x1b62109c213123d 0x208614882e11322 0x32a411c0630b71 0x77c36340cb8446) (w 0x2bc35d42238c9a 0x1dfa412c67d0d9a 0x1e74408477f815e 0x20464b386ea8f3b)) (q (w 0x20ae378870b11dd 0x1aa240ec81d0d11 0x262434447b18f62 0x208c2e4482d8d0a) (w 0x208e0e888d28b93 0x18b2419c1d7024d 0x1e7434148358322 0x20f60c885968f3b))) (q (q (w 0x1b5a421c9b50d05 0x874364484787ae 0x1b323d6c7ad0cc6 0x9741ae4847908e) (w 0x10d438684729093 0x1acc03f86848e1b 0x214601382e29097 0xd7449b89531095)) (q (w 0x21661ae895b06be 0x7dc00d815307f5 0x9fc062485d83f2 0x21a62578754818b) (w 0x165a435c2c50ec5 0x1ca437d4835906a 0x25c437d47298d6a 0x1264229845708aa)))))) (q (q (q (q (q (w 0x184c49a486d8936 0x21c614d82de8c27 0x198a43ac25d151d 0x266435f80a3014a) (w 0x147e28f80d6814b 0x7ea332c20f0cc9 0xd418e41fb828e 0x2864357431d8062)) (q (w 0x21e643a869a90ef 0x126241ac80b1069 0x21d4372487b830e 0x1b6637486e70db2) (w 0x1bc243ac8d10881 0xf8a43ec6d50c12 0x22161d7872106fa 0x223608284ef0de1))) (q (q (w 0x13f2447c1df0c89 0x7440e9817f13e2 0x67603c819c9127 0xae615c82c108d5) (w 0x226e09e81370885 0x227632281050ca5 0x227408580fd0cd5 0x1b1421b86c2913b)) (q (w 0x22ae4aa86b4914b 0x1d12456c37f0895 0x163c17148b1828e 0xeac1888434916b) (w 0xc8c05783b68623 0x197632e80d88757 0xaf40af85270545 0x61401584e68a4f)))) (q (q (q (w 0x2561a080949177 0x22f637787b7122d 0xfdc21a88190791 0x20b62a9882c9033) (w 0x230631e89f50c7d 0x1a1434089f50d0d 0x1c0638087169187 0x234632c80f50d11)) (q (w 0x1bca45dc8bb0825 0x1a3246ac6c10b0e 0x147438748db8e5e 0xd1c04a451d824e) (w 0x1c3e079865e812b 0x111c29084910691 0x23a60858a5491cb 0xef2476c7a306c5))) (q (q (w 0x1cb422548ef804e 0x1382115c1870456 0x15ec25c83f50672 0x18442b382410c4e) (w 0x179c24b845d00c6 0x132c2f243f580c6 0x27b2265c1db03ba 0x13a434541a7834e)) (q (w 0x179601f805289c3 0x18ba396c1910c7d 0x1a82084ca530212 0x10e427d48f78b0e) (w 0x13fc41485c5096a 0x9c22e2c29d0536 0x202c3ec82d31306 0x2c2483c2290d1e))))) (q (q (q (q (w 0x20dc0368071053a 0x361918405001a 0xeba038c2270d21 0xf5c180810d14de) (w 0xe0400640b18fb2 0x1f6411380b10c52 0x1a541eb880b019a 0x192c4bc89830186)) (q (w 0x3a407880ef004e 0x1a644058071016e 0x1c405b80e90226 0x2144482400d9016) (w 0xf5c2d086990b1a 0xa6c191859d06c6 0x249c484825d0d3a 0x1f64169800d00d2))) (q (q (w 0x1a6c1d6880b00e2 0xa22006c9070f4e 0xc8c3ec821d07be 0xeb449389090d3a) (w 0x197c40587d905a6 0x363d381cd001a 0x2c637786130d9d 0x11fc236849f08bd)) (q (w 0x8443aa856b0bbe 0x33c0e040ef844e 0x7440ca81270aaa 0x89c20985570ade) (w 0x2bc1f541138422 0x67c3d48307042a 0x143446985b50af6 0xafc10882270826)))) (q (q (q (w 0x21ca10ac1130692 0x74c15f80ef0502 0x1eec3ad8571092e 0xcfc209856f0ad6) (w 0xd2411382110eaa 0x233c34a428188fe 0xb741ae86d50513 0x168c2c78469093a)) (q (w 0xb8400183608603 0x174151832909fe 0xc0425585a70766 0x9f414184550dee) (w 0x10842d1858f0af6 0x105c3f2856b0bbe 0x89c1088755067e 0x1b1c0a5847f0692))) (q (q (w 0x175a13ec59b0b12 0x9f412588a1086e 0xd242b585df0926 0x484363847f11a6) (w 0x1b5213ec18f0316 0x8543c3868902ee 0x67c3d4827d09d2 0x61c07788d30d1a)) (q (w 0x104c286828102fa 0x89c1088755067e 0x1b1c37d847f0692 0x1a404d884481df) (w 0x49c0e085550d12 0x3bc0e881950226 0x89c20985570ade 0x1422077c6c70422))))))) (q (q (q (q (q (q (w 0x44e247849113be 0xeda0bbc0b90f91 0x16bc054842b00b2 0xb043a141958842) (w 0x9f617f83e8842b 0x1cd2151c3b305b9 0xb82180c32500ee 0xc9630482ff06ae)) (q (w 0xe22194c1051005 0x6c439b406b80d6 0x6c646986270eaa 0xfca1abc91512b9) (w 0xece215873703de 0x7ca1f5c1870e9d 0xff418d83cb0526 0x123c2df41f3941e))) (q (q (w 0x101621185cf12de 0x12462778a570a45 0xaac3bb86550cb2 0x1f641cf880506ee) (w 0x161442b42ab8c9e 0x1e0c3ec84230b9e 0xe7c32c83970c9e 0x5ce0b9868c893b)) (q (w 0x9e4436817d02c6 0x110c42b846b02ae 0x173c2ef887508e2 0x12cc25882930bce) (w 0x148c24e80630846 0xd3c32a843708a6 0xadc1cf865906ee 0x233c32b87d9100a)))) (q (q (q (w 0x193c3c182ab0c9e 0x2f43fd42ab872e 0x34405864d0ca2 0x196c2578523044e) (w 0x20141bb865909de 0x22ca006c39f0caa 0x23d427e83210a5a 0x15ea1cbc4af02be)) (q (w 0xe5c3c683db0c4e 0x4f420a85f7035a 0x15e40d3439788ba 0x138c1ed848911ea) (w 0x1844257839709ca 0x4f420a85f700c6 0x24543ff41a788ba 0x180426681a70ca2))) (q (q (w 0xddc25783f100c6 0x10ec2338805056e 0x1d941cf8659001a 0x69e36d880a801b) (w 0x16344a5400d801a 0xc0c227842304ae 0x19341088868856f 0x95c428804a872f)) (q (w 0x108c14d858d089e 0xf7c3c644438042 0xadc314449d88fe 0x201424e86450886) (w 0x69c155839f0cb2 0x13bc32d8431085e 0xe5a155c00d0cae 0x69c1cf865906ae))))) (q (q (q (q (w 0x195c277865b0852 0xaae1558651001a 0xaac32f821d10d1 0x19640d384ef0cb6) (w 0x360068657073e 0x19641bb81a70921 0x360068655073e 0x17720d3c7751295)) (q (w 0x3dc223421d841e 0x8fc24d42ab8322 0x10dc14742b7899e 0xf4c1ea879a86af) (w 0xa8e15183b0872f 0xc3c16380210095 0x24c40b181f68097 0x95c4fc4163833e))) (q (q (w 0x126c11f8604861f 0x18c2f3845d05fa 0x77444189d085fb 0x15ec469824103b6) (w 0x10a601b865c8763 0x18f2039c0730c91 0x15943c2442f81ee 0x18b407a86288863)) (q (w 0x41c07b86468887 0x12bc27d44438886 0x8440fc445d8646 0xaf42954491815e) (w 0x14042c482a7085a 0xb741708019006a 0x14aa15ec4210b1e 0xeda1eec3dd090e)))) (q (q (q (w 0xc0214ec0ad053a 0x215c36143018152 0x127e44082de893b 0x4e40cf81d110b9) (w 0x11840ab874489cb 0xa0c2bc85d50242 0x1df443d849b058a 0x912284c1870f76)) (q (w 0x13f410681f502a6 0x15bc0e981d10376 0x267445e41f58a1a 0x75407e87368a5b) (w 0x224529868f0f4e 0x24ac53880cd0fe6 0x1192044c209017a 0x2dc112808909da))) (q (q (w 0x1cda044c20703fe 0x1e5420a458583aa 0x16760d787168b37 0x27622d0c19f07e5) (w 0x1b4c2ebc423086e 0x11b2302c7d90da2 0x108c2ef873d1336 0x1b1427586c28c27)) (q (w 0x18a6229896e8c4f 0x18f624c8815092d 0x1b143618a290d51 0x16ee18385ba8c8b) (w 0x1aea2fcc5f9097d 0x1a8a323c6c10c12 0xd406e464b833e 0xf1e46483c68ca3)))))) (q (q (q (q (q (w 0x12bc3e6886b09c5 0x19663d188e68cab 0x1d4a32ec4f103cd 0x3c47f80210092) (w 0x1260d5854a801f 0x17022a5c88d0ce1 0x156c38c402b8056 0x75c43184ce8d47)) (q (w 0x7044e681be8db7 0x1abc11886788e33 0xdfc2f547358d52 0x1bb4082866c8e7b) (w 0xc7c19f84fa820b 0x19b65338698867f 0x1d0e317810d0d31 0x1b8434e829b0d25))) (q (q (w 0x90a3a9c09b0f4a 0x24ac138424383ae 0x11fc2eb47658d1a 0x1dde0ab81508eeb) (w 0x22423c2c0691089 0xbd421a47958742 0x75c1bf860a8f47 0x1eee2dd85208f4f)) (q (w 0xaa395c3090e55 0xe041e7402b8312 0x1a3c32489270216 0x9c0348171128a) (w 0x233c2f641898fda 0x1a740a381890d36 0x1a6410386911112 0x1a620c4c3bf0fda)))) (q (q (q (w 0x1e442f443bf929a 0x23ba1e7c41505e6 0x236a2f4c2d30fb2 0x73c16987d902f6) (w 0x1a432480f50bd2 0x17a60e380870cea 0x118c426408b8116 0x1cfc1898a63068a)) (q (w 0x18bc178835f062a 0x105445d80270f22 0xc6c16987d9077a 0x1f64477817a8627) (w 0xd04480434585a6 0xd143468313077a 0xb4c3ec808b14ca 0x113c2f4867500d2))) (q (q (w 0xcc41e288188117 0x1a64317831505d6 0x3c407d80f70e1e 0x22e2f486750116) (w 0x47618a811d0869 0x23b2189c36b0661 0xc6c34a82d30fb2 0x1a4045836b04ae)) (q (w 0xd0652d86fe8117 0x8a047c08b011d 0xbca1a2c2530686 0x1f5c24a446391de) (w 0x11f422985e7004e 0x11d434f8063077a 0x17a616987d909da 0x11f414982090781))))) (q (q (q (q (w 0x1a4423a847b040a 0xf5c28f80df0136 0x1a5c34d85e90d42 0x1f6433a88cf0d32) (w 0xdac18d806905a6 0x37e44483bf011e 0x19d434c894d01b5 0x18ba102c069004e)) (q (w 0x19d4347869b0056 0x142c102817b0d1a 0x233c16987d90842 0xbc2015c08f0116) (w 0x1cfc210850b040a 0xdac16987d90056 0x1a2a015c08f0656 0x118a102c9610bea))) (q (q (w 0x19d403482d30fb2 0xdac44b8253056a 0x37c015808f06ce 0x291c353402b877e) (w 0x18bc07b83bc81bf 0x1f64013804114a2 0xbc215ac06905a6 0xad41b3c6ad1546)) (q (w 0xad6015808f06d6 0x199c0a3809b0fdd 0x19d4347869b02e2 0xd9c01388cf0d3a) (w 0x22c03482b50d1a 0x1044015808f06d6 0x2074397402b8056 0x23e495802a8117)))) (q (q (q (w 0x1a6c22985d11451 0x11943468187143a 0x24ac350869d0d3e 0x104401582d30fb2) (w 0x2a6434784ef09e2 0x249c01541718056 0xe04085844a856b 0xac0b88a550d32)) (q (w 0xad616987d9056a 0x444012436785ea 0xbbc417804d00a2 0xc24317803f05e2) (w 0xd9c34c8193056a 0xac0418171011e 0x1361578330804b 0x1a6c346812b0f1d))) (q (q (w 0x233c529892b0d1e 0x234015802500d2 0x214026408d804a 0xcc2026c02b011a) (w 0x23e015808d010a 0x1a443a781850c5d 0x3ac48c8027007e 0x56a15ac92b0d1a)) (q (w 0x1a4408a862f030a 0xf143468919056a 0x24ac34e84130a8e 0xac046808f009a) (w 0xad208ac2d30fb2 0x151c08a865f021e 0x23c1e2869d0826 0xb4c3ec808d009a)))))))))) (q (q (q (q (q (q (w 0x624454804d8056 0x1340b8802b0796 0x39402682f2811b 0x1a52046c08d0056) (w 0x23412b836b11da 0xc6c03482d30fb2 0x1482047c313011b 0x1a6417a80231342)) (q (w 0xbac01f80e501c6 0x94c1a3834305e6 0x134046808f065e 0x5c401582d30fb2) (w 0xcb41a383448047 0xfc07281090206 0x1a6401180f10056 0x166c348404d82e2))) (q (q (w 0x3fa046c2d30fb2 0x3ac19880b7010a 0x1a4026808d1232 0x4ac0b8869901e2) (w 0x1a3401280230d1e 0xf3a012c02b1256 0x1340758331078a 0xc6c03482d30fb2)) (q (w 0x233c34a802301e2 0x8e01580250d36 0x961b4839b0e75 0xd02015c02306d9) (w 0x13626784d3095e 0x217a046c2090401 0x127c170408f8ab6 0x3960de871681c7)))) (q (q (q (w 0x8e43380231491 0x55447840ff8732 0x42608889d48207 0xf22088c20f14b9) (w 0x36208ac2ad1062 0x4a0b8c031015a 0x3dc38b40138326 0xc6c1b841858322)) (q (w 0x62622084ab04ae 0xeba100c3f70869 0x5ec14342ad85ee 0xa1e01386930cea) (w 0x1ac215ac809132d 0x8f43dd42eb942e 0x63c10f83d905e3 0x3d434542f38316))) (q (q (w 0xcb64ff872e8627 0xcc6209803709cd 0x5bc4d2840d0d1d 0xd060c384230efa) (w 0x1a9436389050a2d 0xd1627786ff0b0e 0xbfc45b83390a11 0x74c1a2855b10fa)) (q (w 0xd04013868f0a8a 0x61c0d68331103a 0x10843b584230e5e 0xcb42ec80630ace) (w 0x2a40038582865b 0x10ac476837d002a 0xcc61918659077a 0x1164220827b0999))))) (q (q (q (q (w 0x5c03680488683 0xd8c4fa84a50006 0x1e442fb82e31302 0x16b42d5858d0bbe) (w 0x1d4c191829b086e 0x89c3d286490d3a 0x202c038822905a6 0xb4c48487d904ba)) (q (w 0x202c03880bd1286 0x9c434d40498fb2 0x71c0f287d905a6 0x79434a80491016) (w 0x1c2024c1c71016 0x8a43478049040e 0x5421685728093 0x20a42cf83a5076e))) (q (q (w 0x124191838306f6 0x1c6024842080db 0xd920f2c0490825 0x12422542278702) (w 0x5c44ed83968453 0x112c1e1850b05f6 0x69a1a2c0490842 0x12420d839704f6)) (q (w 0x185c16c844a86cf 0x4b427f43698092 0x1fc42f81c51366 0x12420b436d8092) (w 0x1bc07a878a8703 0x1242c2439983aa 0x97421685208783 0x14d4339813105ee)))) (q (q (q (w 0xd41b484ff0a02 0x8dc21583bd0156 0x4c602484210b1e 0x38a031c04900c5) (w 0x8de02484210b1e 0x1b7a1e1c0490785 0xbd411b43cb8092 0x144007804e879f)) (q (w 0x5ba007c3150f66 0x1240b6404f8092 0x5be024824682db 0x902122c0490489) (w 0x12406b42418092 0x36e02480da81af 0x37206cc04901b1 0x1240e040dd8092))) (q (q (w 0x70e02481c28383 0x6fa123c0490771 0x1240e241bf8092 0xee602483bc838b) (w 0xfc21dec049104d 0x12442043d98092 0xfce02483f287e3 0x103a209c0490b31)) (q (w 0x12420a440f8092 0x105e0248422882b 0x1892210c0490855 0x12447e44238092) (w 0x110602488fa8857 0x13aa225c04909d1 0x12427d44598092 0x127e024852088c7)))))) (q (q (q (q (w 0x270a269c0490a45 0x12429544e98092 0x13ee02489ac89d7 0x15c2284c0490aa1) (w 0x1242cb451f8092 0x148e02485a88a43 0xeea295c0490b7d 0x12411943bb8092)) (q (w 0x14d602485ea8467 0x1822099c0490265 0x12430545518092 0x15ce024860c8ae3) (w 0xd42167c049059d 0x12430f43518092 0x161602487168b07 0x1e322cbc0490fa1))) (q (q (w 0x1243c445998092 0x167e02487ce8b37 0x9622d4c0490fa9 0x1243aa42598092) (w 0x11c602484708b57 0x16da1f4c04907d1 0x12430b45ad8092 0x16fe024874a8b6f)) (q (w 0x14ba2e8c0490f8d 0x12443e452f8092 0x172602485c88bd3 0x1cda2f5c0491079) (w 0x12430745ed8092 0x676024819c8beb 0x1ca2118c0490461 0x12444946098092)))) (w 0xc17 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,1013429227599626264),(7,68009715026031669142495374),(9,62871522101304507199791244),(17,127008090284239),(18,8006855315719552426126),(21,972895730905170071),(22,85772108693537),(33,70730646931632093517963423),(34,7674777888649368551568),(35,14026924169),(36,63),(37,62569475050789542951002254),(38,931007081019835672894481694776),(39,1360113478899384334),(41,1040449725315334286),(47,111838108835818465202454612),(49,413),(53,240187269024894923367306575878),(54,57495885442114227014381814801655545862),(56,428),(57,83568722632727),(68,118210050777247),(69,74960116142552668247949342),(70,12550619197),(71,6288161063098064325695458599387167),(72,114856586921469712085499963),(74,7859263322892843270280),(78,123623216840921568749264910),(79,37782879903088682245521440),(82,8043618172539943247899),(88,579423645831947342402778808346),(90,27202970889757340920266758),(95,86871888756769),(98,47189460052425859396275059923991371802),(99,63145347823020697107979014712485896223),(100,139098825097246),(101,76170444040871572367687828),(107,1288047087694594070),(108,1288047087694594062),(109,1288047087694561294),(110,1288046537603203086),(111,747791954688919371876713881617),(112,1008919576832491553),(113,826971452515142071626267508750),(114,2287643989510386352151),(119,9150639005135713271863),(124,1585320401054195729),(127,1121523315238363340),(128,69521536658088626178605256),(129,32038784983802034270830602),(130,1035951070067343393),(132,788217356501598353),(136,1414162721943052317),(137,2535600817008836460930001193467936),(138,581898317464849825275187888282),(139,1053965468711075873),(141,9663946777),(142,8302025743848468324497),(143,13578425000093626638381),(144,222104838832168),(147,1441220604195176480),(152,16118654214139981993130127107647782930),(153,6125540256393235927987932551790632),(159,1008926173902356513),(164,32340684347767820887670790),(173,32438814507037),(177,777520038636113978410867761199),(181,166029410254886),(182,1360113478899417102),(183,175925618933792),(184,86441553765685858700353547),(185,1441838),(186,11812593679),(187,986406526565720217),(188,11812323374),(191,213308745850927),(192,1824007878944710662),(193,1657391190573965353),(194,34088618811409),(196,7505377983709173423876106913333298),(198,1441182120080048145),(202,3357640721874572009491),(206,11437373171306787553299),(211,3948013103325702045758),(215,136351656902713),(216,123617277223533508779376672),(218,126034796609696959604080660),(223,1396146674501828646),(224,1396146674501828630),(225,1396146674501730326),(226,1396146124410372118),(228,136903627563161),(236,1441184319908610073),(242,432),(244,16644497567),(249,61484137663792735386492117807066996763),(250,8783244018592185925225348939857943),(251,1414163272303001642),(252,1414163272303001626),(253,481918149437284378),(254,1414162722278686746),(256,8302021240248908120221),(258,623987672086694259518555537438),(265,14020088509751536082989),(266,37480722275687667310362664),(270,32439284244506),(271,37478951172067865624117276),(273,1116994972370288697),(275,12986944724889504055321),(276,53332220182560),(277,544988886594871328),(278,37783396411922744837668895),(279,1396148323769171990),(280,409860003831472142),(281,1135033558055452728),(282,103371201177208931308200006),(283,27506272508047993652527118),(288,175925887434800),(289,11806461176817912307744),(290,175925887369248),(291,15200662105623265411104),(292,981871590655082529),(294,216059672625224),(296,1035949424760234190),(298,86871888822305),(300,4612167953621134729247),(307,12027736552154121953286),(310,968370137823649937),(312,15503900878),(313,4612167954171158978619),(314,70730646931632093518160014),(318,4612122911026113151005),(320,4612167936026800980016),(322,15032655897),(323,13825720335),(324,15503843414),(326,981897974974726225),(327,13356005718149586182223),(328,827014676889547573699134742542),(334,12765556771658379026443),(337,7140235153751439452691640003190854),(339,827043686533867342118183862342),(340,123155906789409),(341,68723436412945),(342,12986944727638216384544),(345,927828391167139870),(346,569514684466311547505743290383),(347,113652604392412726218588193),(348,1630361895557537869),(350,20771540456123826219167985284233289746),(353,1441185969646010415),(355,113813212414094),(356,995409880751382726),(357,1925325),(358,3506223),(359,11807033199947459985440),(360,16913375441),(362,1134992876326101023),(366,1504246261309063238),(367,1504246261309063182),(368,1504246261309030414),(369,1504245711217672206),(370,175925887361056),(371,968376734893449369),(372,109417084888092659004588074),(373,623989486360754796561982472224),(376,29319845704900777697771569),(377,2515258978726590224836702413160497),(382,4464508426040528846881),(384,7018560560291902968517783527350291),(390,1135035763991093344),(391,936862531476611143),(392,8302025738900263403673),(393,1134993975837728793),(396,123709286916241),(398,225331384349031170608812253199),(402,826973265903848965673133989902),(404,436899197003218973),(406,74961887246222498183110688),(408,2069045967446364228032447190917142),(414,139100435710006),(415,441403896612167742),(416,113652235457531251960594505),(418,240187873930742777726315520023),(420,68726725247035),(421,1117015863494377505),(422,73752592536779443454320793),(424,50583642456090),(425,1135043459364593742),(426,1040455223813529757),(427,13356005718149921726543),(428,927828394858102817),(430,1540279456911474758),(431,1540279456911474710),(432,1540279456911376406),(433,1540278906820018198),(434,1585320401054597152),(435,117269752542751101043810383),(436,29319698144468330805903375),(438,51509958133631061579194132508788801546),(448,416),(452,1837521980254421017),(453,995411526864330902),(456,1035928527730122784),(457,12987052816778924843040),(458,36271058496239748084465688),(459,1747449987975569480),(460,562982392705572889),(462,1558296054712688666),(465,1013430327044595917),(466,1558296054712647754),(468,123709622419609),(469,12765556774406822780959),(471,1585320401323032608),(472,517290348698313165345944297812979769376820),(473,18740527172059267785285654),(475,1558295504352788506),(476,17594266599438),(477,436899196801646618),(478,563003285842837578),(479,15033679905),(480,32989040082969),(481,53332488683552),(483,990912329109127370),(485,50583642497050),(486,986403780672307293),(487,63169731774145141888139278),(492,68727597629496),(494,563013731203260478),(497,1837521980522823709),(499,409860003831472150),(500,563003285104230429),(501,1360145915297783822),(504,563003285842886688),(505,30790016974870),(506,309521583812227438838878175272),(508,986399382491603098),(509,32038452888361113923944458),(514,32947176651635268488871974),(515,202324166148144),(516,12987052816778052313120),(517,53330340937759),(518,66524144861216),(519,563016481660305512),(520,1925345),(521,27506272499040244306853919),(522,420),(523,424),(527,136354878382177),(528,17594266632214),(529,463920795304517711),(530,123624987840968476690931730),(531,32438948806682),(532,2914864812663677116442),(533,14020966716625668972576),(534,1504253408134668358),(535,1035907085977788447),(536,57494912166266088324436131545224568858),(537,3383355),(544,1441220608355901472),(545,86871620321313),(547,68723436552224),(549,68726658236496),(556,58830784872486),(557,13208413748962376736809),(558,4612231007864477114430),(559,68723436568618),(561,7785431122),(562,2031847),(568,58830449360938),(581,7383589410300383433029353218596896),(582,2064619),(584,11585118278274758623263),(590,108207347195519275251580986),(591,53332488618016),(598,1121523865061097589),(607,112443752373287389384572978),(613,7708226811039945298471771345322041),(617,66528238952536),(618,16711999671),(619,114363102445643),(624,76168156288791270327304222),(626,777458383419313632872713560110),(627,15975096566455256473614),(628,747805852612901954708832616486),(629,68727262249052),(634,213856219643910),(635,1666400589724663858),(636,216055242899462),(637,6125438744705404038538038238920710),(638,213308745809960),(639,222652312666118),(640,224851335921670),(641,224853617901608),(642,1117021357562339383),(643,3449143),(644,68727597662268),(645,3514655),(646,3547451),(647,53330005327897),(648,3186959),(650,23575750664013640577925126),(651,1116992773615460380),(653,3514653),(654,37782289436121743336136726),(655,68726658039856),(656,4026925088),(657,58830784905258),(658,216057524879400),(659,269898132273184108093777444874),(660,220455571390504),(661,26391433527334),(662,7342856269032351483783344361922656),(663,7785300018),(664,162181455118376),(666,66527366414392),(667,179773641162792),(668,3186987),(669,1666395639304904723),(671,3350827),(672,37782879826509344557883406),(673,1139531115805270173),(674,66524144853024),(675,3547439),(676,3186995),(677,1139547055636545569),(679,3219787),(680,53332220174368),(681,1135043456143368222),(682,32989308665882),(683,3547447),(684,3350841),(685,1117015865104793657),(686,3416379),(687,164380478373928),(688,13208332681418425950255),(689,37478951172067315868303388),(690,10551929453568162258970),(693,3473467),(694,481918149437308975),(695,3547457),(696,544988887131815968),(697,66527366348848),(698,37480131907821365445066780),(699,3318087),(700,222656742391880),(701,224306009833544),(702,3318099),(703,25995004526041467670028294),(704,1824024375511933004),(705,175934141857824),(706,3758489632),(707,68723436544032),(709,3579064710502268796942),(710,3481935),(711,3514703),(713,29017319088589939268976656),(715,1196798353319429846262175928238086),(716,68727597793372),(717,463919145969901590),(718,9150404799259163885600),(719,2914851306263915266079),(720,279255616248537110),(721,3514711),(722,94909974701381909530165295),(723,1630371791766306890),(724,792375319070627035314632597536),(725,68727262240828),(726,3948067152569081397327),(727,3514715),(729,7464233779847474707328816963518536),(731,48384350666774),(733,436895348779548721),(734,16644759735),(735,828762938897850394),(736,463901001410535438),(737,1441184320109928477),(738,20771256465248756028669911070975082502),(740,9150512885652569948192),(741,1396148323836420118),(742,3449191),(743,3481959),(744,1441265690882801696),(747,486447590540820522),(748,4026916896),(749,3416427),(750,32989308706842),(751,3481963),(752,37480722275694266527842348),(754,8523364149783822516369),(756,9150593980134220038176),(757,4026794001),(758,4026990624),(759,1657384043413250121),(761,136349642858551),(762,486432744248049696),(763,3449203),(764,120906233110589793607516210),(766,7504798598752546588746912274677800),(767,103371644061157803948630038),(769,1117019163908046904),(770,8634112167667311427626),(771,927841585306673206),(772,96723216208173269390852128),(773,117276946601783268303298598),(777,69521277894704903840317482),(778,8486488679886492393677),(780,15771476043),(781,1540347076876484630),(782,103366957998188231465033759),(784,1855536377958367264),(785,8634058125577939419334),(787,70730646787437730873163814),(788,1612355194233610278),(789,12986944727088460570656),(792,28110587807869520008265734),(795,126456119107681),(798,911160140673584439623822999596),(802,886435798775119776134115835951),(803,67707446794695515482570784),(805,481917599413035034),(808,86441110967249853172858887),(810,7707625170971004329743515822555164),(812,409875950441316374),(814,15101010102),(818,927827290380279867),(819,247715023680618510),(822,1008902534469902369),(823,563016480049397819),(825,1837521980254511180),(827,34088887451696),(831,123313975794438577060413468),(849,6490985159134728991235024645242912),(854,1053962173465280654),(862,7896044216647773003834),(876,886440030163260558108099559503),(877,36574286156376083284811808),(880,1558295504688332826),(896,783705504160874528),(897,12322888965331752706122),(898,977399330801049742),(899,986375740105891990),(900,1117021358502240355),(901,1117019166458323040),(902,584378731236618585865681748128),(903,10469253151),(904,708176663915671796788658708502),(905,3449209),(906,12618036867212570648598),(908,6288274916705013683695291581448232),(909,8264979067335235330075),(910,12987070831177366765585),(911,1499159),(912,1585320401054597151),(913,1693419988130259032),(914,8486484160886587252763),(915,57179973861424),(917,202317388062737),(918,128652524994609),(919,34088618942496),(920,86441110967258649601458198),(921,3383611),(922,539798078894364325772527927310),(924,563008783467921468),(926,4464575989931483578424),(927,116562259992721),(928,3547423),(929,15033565217),(930,11142297321521979711530),(931,175925618925600),(932,12987070831177367224352),(934,1540281106246066246),(935,11142315338119512449038),(936,123155906691105),(939,1441182120482701337),(940,1396182408629731366),(941,1441220604195176496),(942,1585320401322639377),(943,1585320401054588960),(944,7018293135022669957784852675117087),(945,29017651170518961222123548),(946,127007955607598),(947,1013428124329910414),(948,1441184870067208224),(949,3514721),(950,1035947767908458579),(951,3383643),(952,1657393389530521617),(953,3099395317540793450536),(954,563008784206118954),(955,10994750418568285085706),(956,123705662341150),(957,4612122917624391122976),(958,3481903),(959,104576031409769848825667615),(960,113808983597131),(961,123709286916303),(962,87421509443607),(963,224306009874511),(968,3449175),(969,3408030),(970,1013428127752511641),(971,9150593984536427307062),(972,3416445),(973,213310893555784),(974,623989487689330235919275655198),(975,136354542354552),(976,13892968593),(977,1013430876934242385),(978,102815008776282),(979,4464548962834483437600),(980,1414163272303042586),(981,113811265937454),(982,138550948626493),(983,1612355193964904486),(984,1116994974383554617),(986,1053929181136314398),(987,1053968771675086944),(988,8486511180284925698087),(990,1135030266030686301),(991,1116978477548183583),(992,1693422187489067064),(993,1950160347436867622),(994,32439284351002),(997,1053962723690922138),(1001,146094153857944409387804352518),(1005,87421241901089),(1006,1163313),(1007,1918659564040838266886),(1008,1693419986251063352),(1009,4612167956919132602416),(1010,3416435),(1011,916146359718113035518801985586),(1012,123155906756641),(1013,1135020363916157006),(1016,1711436585058926652),(1017,1035947775492735126),(1018,1013428127551529110),(1019,1657393389530382383),(1020,1072104436920664117441204715567),(1022,911200039874679658851469107230),(1024,111230473617488214889988126),(1026,123709622509772),(1027,9298167939323516395550),(1030,123159127916625),(1031,1135043460975263849),(1032,9298212975317508284491),(1033,202317119488047),(1035,579423948580465090505991618705),(1037,1612398076126617698),(1038,1116992773749678110),(1039,139103254282336),(1040,827014676889565655717609332750),(1041,224853953536049),(1042,8043708259925788049435),(1044,27506161805062804009533446),(1045,113648177664786774172270688),(1046,113648325319807454065131550),(1049,11806479223651947700256),(1050,711647909988532254),(1052,32039412254177976394006534),(1053,788217356233130129),(1055,986375740105826446),(1057,8265069173412978876431),(1058,87421510402081),(1059,9298140911124588765262),(1060,12618036865563303231567),(1061,8486322015906839584791),(1063,8486475169637500305608),(1065,8486466158589753508040),(1066,1892423),(1067,1612355193965133894),(1068,846820507706706249576388157522),(1069,12765561280205473407007),(1071,11437373169657520209951),(1072,1058465773025591405),(1074,26297235985448724523532298),(1076,563016481055948860),(1079,3911169165215450349574),(1080,12322906976431257542670),(1082,7261360160768925175141195976376392),(1083,8043618185727237677083),(1084,13208904651217969012815),(1085,202317387923503),(1087,225331384385924658206408327174),(1089,4612176956971091918888),(1090,1010265461108056599134906605597),(1091,1657393389530579024),(1092,15772377295),(1093,118761684885527),(1095,702645112874147868),(1096,972895731106177177),(1098,1711436585663029340),(1099,981903480452710598),(1100,10551929453568162258958),(1101,1612345298024603689),(1102,123155772538913),(1103,1378133375638200343),(1104,1630361895557636173),(1105,1711436585998573660),(1106,1053968769124950074),(1107,1441220608355950633),(1109,1053968768856514614),(1110,4464548962835691454496),(1111,1657393389329047629),(1112,91277847448039477437923375),(1114,1932087675817869326),(1115,1585320401323024416),(1116,1540278906014392339),(1118,109417084888105861599985738),(1119,17531343052985563827470346),(1120,916146359717779701518425276432),(1121,916146359718113004724490223646),(1122,13577366647034503503951),(1123,114363101438023),(1125,8486479672687237652682),(1126,1121523865060548665),(1127,15503909071),(1128,1116979579208007713),(1129,27447951409),(1130,9298167921727169224736),(1131,1504255607157899278),(1132,114363101986891),(1134,101167351980185),(1135,13355924648406880313355),(1136,842260551895359521),(1137,61147003124510512802455687912059732048),(1138,4612122918172938952736),(1139,1540281106246066198),(1140,824246153117442081),(1141,932333094467453073),(1142,391858252256100374),(1145,57128644878783260614418486),(1146,4612231013912730566708),(1147,138542424907808),(1148,1842004685268148230),(1151,123709890822301),(1153,32039412254177976394047494),(1156,15772369102),(1157,28723388447),(1158,8486186887576113504288),(1159,11745214513),(1160,1666395640378646583),(1161,118209849516185),(1164,14698373279),(1170,14429905055),(1173,13892968607),(1174,12322888959833724805134),(1175,11437373169657520111647),(1176,1396148323836420134),(1179,12617969311018801094687),(1182,164378196393990),(1183,17531121683048928624328710),(1187,1053929182612791326),(1188,1013397337601654926),(1190,10603995169),(1192,1134986279055695888),(1195,1657391190574424112),(1196,1657391190574424111),(1197,8486430102296889712670),(1200,9298140884736309698590),(1202,136349643120727),(1205,120410617364573),(1210,119860794867915),(1211,936862535235526801),(1213,16322417233370934451429382),(1215,1117021365884239977),(1216,13355924648408021327914),(1219,18438258805648117498970122),(1220,1693419988130259000),(1221,12618117932005862875158),(1223,7626495532557135603380718192197672),(1227,8486430115490425069607),(1230,8265123242997524987979),(1231,8633913996085943459883),(1232,123159933321309),(1236,100949106358957323512569887),(1240,777516413555760094553382961196),(1244,1035914785915191329),(1245,1824026575072108616),(1246,1925229),(1248,1499193),(1250,2040043),(1251,1837537373954220104),(1252,36271648864101102483046444),(1253,297137347494828834726275874860),(1255,1433649),(1259,30829527068746484547903494),(1261,1751930493697449994),(1264,14698373277),(1265,1751932692720738310),(1268,17833574498879822037737478),(1271,1823983689688825871),(1274,13651072556336153288754),(1275,307045703770685282121968681004),(1276,936862535235256395),(1279,1117005969499996217),(1280,96760311898127),(1281,3288653839),(1284,222853085496267777941774155791),(1286,9298140877039728304144),(1288,8043744286519219970071),(1290,4612122918723365871656),(1293,16643465271),(1295,13651032017342168522807),(1296,9298212975316300472413),(1297,936862535504150543),(1298,3210107309380807507974),(1299,12765628834200420605963),(1300,13208350699117684908079),(1301,113648177682804466787369016),(1302,113648177664765879021682744),(1303,9150639005135377129515),(1304,708177872841491411418101317646),(1308,9150566947541339070491),(1309,9150422813660022513722),(1310,9298086840441269624910),(1311,9298122867041077305433),(1312,1135035762783133774),(1313,114857251076358489888112700),(1314,9298140900131283918875),(1321,118208171532312),(1322,100615985487896),(1328,111230326025554212321706032),(1332,10201341985),(1333,1035914782559707169),(1337,10469777441),(1338,13355924651156800397354),(1339,1013397337870090382),(1342,916151798998420677817390448690),(1359,202317388120111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520091,get4 s2520091 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520091 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cba058c0490161 0x124380460d8092 0x185e02488e48c1f 0x138230fc0490e4d) (w 0x1241fa44e18092 0x171602485c487eb 0x9f20cac0490329 0x124194427d8092)) (q (w 0x189602487e28653 0x10121eec04907b9 0x12421444058092 0x7d602481f48853) (w 0xec20d8c0490361 0x1241d943b18092 0xaf602482bc8767 0x11720d3c049034d))) (q (q (w 0x124192445d8092 0x1a9602488ac864b 0x21a2180c0490601 0x12416146a78092) (w 0xbf602482fc8587 0x1672045c0490115 0x1243d3459d8092 0x1b6e02486da8dbf)) (q (w 0x1cf2121c0490485 0x1243ba47018092 0x81602482048e2f 0x23b2393c0490e69) (w 0x1242d047298092 0x196602486588b43 0x1dea323c0490c8d 0x124398472f8092)))) (q (q (q (w 0x194602486508e63 0x175a39ac0490e71 0x12430945d78092 0x189e02486268c27) (w 0x1c6233bc0490ced 0x12419f47198092 0x39602480e4867f 0x6120b8c04902e1)) (q (w 0x12435141858092 0xbae02482ea8d47 0xbca178c04905e1 0x12419642f38092) (w 0x1260248330865b 0x2532052c0cd0149 0x5f4290433191c2 0x4600880948e6f))) (q (q (w 0x1ad436288330df5 0x1fc21040958dfa 0xdf41bc85748e73 0x163424f8721085a) (w 0x1c8603185b9082e 0x24fa39dc06901b5 0xa6c4c0846b02ae 0x71e0f181c68e7b)) (q (w 0x18c613c82bf0c61 0x75c26884a10381 0x1d2e191872889a3 0x1c5412e88b91411) (w 0x1d561fb83c88ea7 0x6d214fc29f11bd 0x76c25e80610332 0x13e412685250416))))) (q (q (q (q (w 0x7e2030c12f0a66 0x10820ccc1f70036 0xfea0dac5550376 0x3ec33d41bb802e) (w 0xfee07d868a83f3 0x14342e5823b03ed 0x67c20a81e50a0e 0x1dd61e883ca897b)) (q (w 0x362202c4050bad 0x22d4038477b8136 0x73c2c2478984ba 0x1e3614189c88f17) (w 0x9140b7875f035a 0x129a3c7c5670b72 0x146c06247a7887a 0xf0c24f840b0a42))) (q (q (w 0x127a062c0a31216 0x163c17b82df0576 0x57c3c7440b80e2 0xb8a28dc49b0932) (w 0xe5a171c03504c2 0xb7c003827b09ea 0x5c405483b505ba 0xd141c3879a85bb)) (q (w 0x1c4285817113b6 0x1ece27381e4872f 0x9602980250045 0x1a32029c9bb0241) (w 0x29ac37647bb82f6 0x7e60fc86c08f8f 0x1bca3e4c2090d4d 0x123440b43fb87f6)))) (q (q (q (w 0xe842778435062e 0x3dc07a862f0c92 0xefc1fb80f10cea 0x1f363878674862f) (w 0x3f432f4317862e 0x3a404286490eaa 0x1e54324475581e2 0x1d5405c865f01fa)) (q (w 0x197c10e868e8eab 0x26c05c89250d22 0x3f452980e8843b 0x32a07ec0f10cbe) (w 0x5dc1fb806709de 0x1d54195821d01fa 0x294c383406781e2 0x19c34c810b0c92))) (q (q (w 0x29cc34c40cb862e 0x19e18b80670196 0x1eb42ee40cb8182 0x3c406580e881fb) (w 0x1a32065c89d010a 0x1a44336869d0c96 0x3c407480ed0136 0x29a2085c9250d1e)) (q (w 0xac423d4177810a 0x19c0bb810b04a6 0x5dc34c410b8d32 0x1943e18096843b) (w 0x4ac53481e50736 0x24ac34d86910d1a 0x1a64085821d0bca 0x32c492868f01e2)))))) (q (q (q (q (q (w 0x5dc01f87da80cb 0x22441d38464807f 0xfc033832f0fe6 0x1a64032817714d2) (w 0x1e54016403f8e86 0x18d2032c4030686 0x84428440cb820e 0x41c32086430217)) (q (w 0x1e52065c0cb07a2 0xffc0658649065e 0x2014278843500ca 0x32032c0f109de) (w 0x100421a83a10236 0x304074400d81e2 0xb6078802d010a 0x36016800d00c9))) (q (q (w 0x1d9c023865d0131 0x41c3248a530742 0x3407889250c5e 0x79a006c03f00ce) (w 0x22441a38097124a 0xe8407884f10632 0xe2c3ca402d810a 0x2141d0802d086a)) (q (w 0x42c348402d81e2 0x13bc1e886a10d3e 0x11e078843509e2 0xf64032c4ef0d41) (w 0xe7c492869f035e 0xb6016804706ee 0x11dc34e87dd0a3d 0x13bc17a86a105a2)))) (q (q (q (w 0x150423b869c808f 0x1a44350818705a2 0x11c013803d0d1a 0xc544ba82f509de) (w 0x3401f8067005a 0x1a441088064801b 0xfe4e7868c805b 0x5ca023c87b0932)) (q (w 0x1bfa04bc17d030e 0x13c423c809981de 0x25c12081d709de 0x179c016804708fa) (w 0xb617a80630ace 0x1a3a023c4f10b79 0x19c4ba8047005a 0x19d407b862e805b))) (q (q (w 0x177411d85a0808f 0xefa060c069012f 0xefa016c00d005a 0x3402340cb801a) (w 0xb6065802d062a 0xae3fa82690055 0xe84065c43511fe 0x3c42218751017e)) (q (w 0x19d447f870e817f 0xb407884350056 0x104346402b801a 0x3401583be81df) (w 0x41e1d083be8057 0x4a015c00d0056 0x93c010804b0082 0x4c40280ca8027))))) (q (q (q (q (w 0x2fc01587e904aa 0x4e016800d01e2 0x242010c1df07b1 0x28b451583d104e6) (w 0x841bb8093086a 0x1e4c03187990c02 0xd6403380f1095e 0xb427786490626)) (q (w 0x3446880130fd2 0xf4423e85988057 0x841bb84350e1a 0x13bc18988d10056) (w 0x19c07887e90c92 0xae009802d001a 0x12e028817b0325 0x199c34b80af0d21))) (q (q (w 0x11c02580270cea 0x1fcc03480870d1e 0x40412888970516 0x19c07883a1086a) (w 0xac009802d001a 0xefa009c00d077e 0x4e009800d09e2 0x3c421a83550f99)) (q (w 0x4e009802d001a 0x34083800d077e 0x23441bb80208057 0x13c427780130626) (w 0x3401587e90c92 0x7fc3e4869c801b 0x1a8427884110d3e 0xefc009c00d09de)))) (q (q (q (w 0x1a6419880e88043 0x84078889d010a 0x1922015c013001a 0xac173802d850a) (w 0x3600680210026 0xdd2009c1870f65 0xd42010c3730e0a 0xe5a015c4211116)) (q (w 0x18c2dc83e70c56 0x14617f849e8097 0x5ea033c03511f1 0x178424a4085804e) (w 0x18c2f384c5095e 0x21e20d8387071a 0x17c498843d0871 0x171c1f183d5043e))) (q (q (w 0x484281857d0af2 0x70444584a880bf 0x4ec50a805f032e 0x18c3008087099e) (w 0x7942ab83810fca 0x1b741c3838d06ee 0x133a02fc15906fe 0x12cc17840878926)) (q (w 0x17b402f849f010e 0x159c0db83870c12 0x17e26180630c02 0x21e002800708b1) (w 0x24600d801d08e1 0xee2049c8e70dd1 0x8343b440bf86d2 0x1bfc12c86d48197))))))) (q (q (q (q (q (q (w 0x3a637486fb0d12 0x141c3c884d106bd 0x24406c41018e26 0xf0c31882288123) (w 0x10841dc8015000e 0x41e03885a306be 0x8442c1410b8b6e 0x1b3c08383608237)) (q (w 0x41e038859b0b46 0x41c36880bf0dd9 0x4ee0038514820f 0x16da0acca150781) (w 0x1e22083c10712b6 0x289401880d9003a 0x163421682fb1092 0x8a403e87410f22))) (q (q (w 0x79420a84170786 0x1b8a0bbc25d0b36 0x240c06c417b8e36 0x16bc28583bb0dc2) (w 0x8e4272419380e2 0x1e440808092835f 0x40603f822e8127 0x79e344881d0ae1)) (q (w 0x87603f81770d55 0x1a14372884b0091 0x8be2a886d08093 0x8a2083c21d020d) (w 0xaac35f421d860e 0x90634086eb0c72 0x159c22381af024d 0x93e1c0855d00c6)))) (q (q (q (w 0x1dd421a42518b0e 0x1d343948377019e 0xc8c03885a301e2 0x201c108873484a7) (w 0x201c30b425587f6 0xbfc2d642698d16 0x1b5437486f70df6 0x212412e82a284e7)) (q (w 0x1b5437486f705fe 0x78e0f188dc850b 0xa2e45b83930da9 0x13a151c5310e31) (w 0x21406c42ab830e 0xe5a158c0710a16 0x18ac36386a90812 0xb4636080710ed6))) (q (q (w 0xb9e38f89c10a39 0x1b1c3d883d90d91 0xb26164862285f7 0xac621482b10d19) (w 0x63c189c9db09f9 0xf9c106820b002e 0x1554213859f0462 0x2bc35b8317833e)) (q (w 0x12c1c683448633 0xcae2ee868e8097 0x91e0c88309048d 0x1a52197c7a10d19) (w 0x15c41bb837f0046 0x1ec42b886c08047 0xb2c43043318d8e 0xb2e031861109c6))))) (q (q (q (q (w 0x126a025c04b07cd 0x164a1a1c2ff0f1e 0x3a1a2c38306f6 0x3e31a864d0082) (w 0x10617b83e5075d 0xd1e223840d0d71 0xd0a08ac11507f1 0x12c429d43558bce)) (q (w 0x13d42bd842100b2 0x1f9427e850313c6 0xc1c019802f041a 0x1e4c0ed81dd060a) (w 0x183411580130bb2 0x63c1514359819a 0x19ca151c20d0416 0xd42dc88f90082))) (q (q (w 0xee405f80630842 0xc401a8596817f 0x167c1dc818b031e 0x159c065835486bf) (w 0xda638f83b88197 0x1b020cdc19b131d 0x7321bac6bb00a2 0x67c088436b86d6)) (q (w 0x44636386b70ce2 0x90a1c5c8430025 0x6d42e143938546 0x18c2b380a1041e) (w 0x36e03d80da836b 0x19e1dc80670841 0x19c03d80750a01 0xe6e01b8012872f)))) (q (q (q (w 0x161c36b439f8daa 0x18321e0c0370743 0x1a9c35c43c39382 0x1a9c36443f98486) (w 0x2621ffc6c70d8a 0x1d84360440183ae 0x1b8a201c6bf0d76 0x184c30240b18162)) (q (w 0x199402586688837 0x1a8c08887a9036a 0x159c0db80a50806 0x143403885af00c6) (w 0x54c2b1404b83ca 0x90c53a845b07e6 0x1b0c45282d1081a 0x1aec36386c50f62))) (q (q (w 0x18c2b381b70d7e 0x1e4c2ed84150b9a 0x12c0618465019a 0x15e41f182ac8097) (w 0x44610b81210a06 0x26c05081f30cd5 0xe1c25982f283e7 0xcc42068243145a)) (q (w 0xe4410bc6a90f62 0x1afc03185670c02 0x136423286c70d82 0xb4620f86b6855b) (w 0x119416886370d1d 0x1ba418c86d485e7 0x27a40ba80d88633 0x82c1068009026a)))))) (q (q (q (q (q (w 0x90c3ac817d0766 0x1a3418c840d03ae 0xbcc0db819f065a 0x1c428580630ace) (w 0x5d623284150a0e 0xc8c424825d00d9 0x1fcc34a42f380ee 0xf9c01a806905e6)) (q (w 0x1bc437686cf0462 0x168c2c781750dc6 0x5d623280710b5e 0x53a0c9c0770325) (w 0x13d429e81f50e8e 0x1d400b820d09fe 0x107c35b87c50bba 0x1c4405782310006))) (q (q (w 0x159c0f280cd0dd2 0x53e038850b00c6 0x128c250834110e9 0x216c1db842707a6) (w 0x18c3008019002e 0x10542e680710b5e 0x144c2a782a483eb 0xee28a803b032a)) (q (w 0x2564105820d13ed 0x7d401d85d90c1a 0xeec12380030326 0x21dc229823107ce) (w 0x18c2f386b30d5e 0x280406c403b88ca 0x834004813513d2 0x1d640be83b30416)))) (q (q (q (w 0x67c20681d70486 0x159c0a786370076 0x141c038850b00c6 0x261698465082a) (w 0x1ebc501878b0395 0x10542e6802104ae 0xaec4814021804e 0xc1e583ab00ee)) (q (w 0x62c0c781ba8077 0x10343e285450966 0x1a5401086b11056 0x8c41f380690076) (w 0x1b8c0bd86f10dda 0x16bc0ba82d30012 0x119403180710c02 0x26156846709b2))) (q (q (w 0x278c010c03101b1 0x17b410584fd13b6 0x6bc0c5818f00f6 0x107c35b859f06be) (w 0x142c36386d5073e 0x22240f2850d00e2 0x238a01dc4670de2 0x154409ac5e7070e)) (q (w 0x1aec17f806306ea 0x2401d846709b2 0x2444484650d86 0x1ec10589d6829f) (w 0x90c3ac818b031e 0x1acc0cf840d06be 0x141c21985670da2 0xe1c2d94193882a))))) (q (q (q (q (w 0xbfc2a888b70812 0xbc42dd85b28377 0x15c41058387071a 0x1aac4ff840d0486) (w 0xd6431b81930376 0x2401d846709b2 0x10cc2f385b90ace 0x244448465029e)) (q (w 0xee066838a8013 0x107a004c0090d31 0x12c354414f88ca 0x53c0ba800909b2) (w 0x1b1c10b86be8097 0x5d603186010ace 0x52c28a818d0b2d 0x1d432587c5028a))) (q (q (w 0x1adc057823100f6 0x33437486fb0e22 0x1c428580630ace 0x95c01386ac831b) (w 0x1acc455872710ae 0x63420a85cd019a 0xb4c0a784d902ea 0x7d623280090096)) (q (w 0x1f1406c814b0a29 0x1ec03a805f13d2 0x62c0c785710416 0x75c2a282430382) (w 0x91c0fa819f081a 0xb4c0a78175031a 0x18c2b384d90096 0x105428380710a16)))) (q (q (q (w 0x1e6a025c4650012 0x22840ca84f50642 0x267414f877f04b6 0x1c42d786cf0162) (w 0x9c35686ef0dc6 0x8c431482570016 0x1b0437886ed10ae 0x1edc371817b0dde)) (q (w 0x176c20a85cd0096 0x119400480cd0f26 0x62c08885748097 0x1034121845b070e) (w 0x1aa432384091142 0x1b0c45286bb06ea 0x16e42b386c70d8a 0x2c620a85cd00c6))) (q (q (w 0x22841f683970b69 0x22dc19c81b5053e 0x1b542f486b7086e 0x18c2dc86f70df6) (w 0x63c00580608223 0x215c14f88a10316 0x102417f88b70c3e 0x1ad435588ab0c52)) (q (w 0x114c2ed80630b72 0x622030c4150b9a 0x1a41bb805f086e 0x70402fc5710d2a) (w 0x1840cf81d70dbe 0x2c4088819308a6 0x141c26c814f065a 0x176c20a85f70b9a)))))))) (q (q (q (q (q (q (q (w 0x119400480cd0f26 0x992030c04b075a 0x2c0c581b30a6e 0x90c36f8a2d071a) (w 0x1274314845b081a 0x229435487b10662 0x159c36386c50d86 0x10542e680630c02)) (q (w 0x75c2a283928163 0x159c359819f081a 0x44620a850700c6 0xccc1c688a10afd) (w 0x1cfc11486a5093e 0x149a0a5c2d305ea 0x494238820b005e 0x17640098959024b))) (q (q (w 0x52c4bb868d133e 0x18a442b82570016 0x179c35a86331156 0xb4c06687930bb6) (w 0x17340888063048e 0xeca0a5c465082a 0x67c0eb86df00be 0x1a7c08884530296)) (q (w 0x184169814f0162 0x2420a85f70b9a 0x17e02583ad08ca 0xb64346890f0935) (w 0x18c2f386cf0076 0x4942ec403b804e 0x18c2f38959028e 0x9c01d82d30f76)))) (q (q (q (w 0x215c314870b01b2 0x1b0437886ed03e6 0xeb402f87b70dde 0x17342fb85db0096) (w 0x1c420a87930a16 0x2623280cd0012 0x83400b85a90625 0x1ae412181fd0416)) (q (w 0x28c41f38637068e 0x159c06686eb148a 0x141c038850b00c6 0xee0f2850d082a) (w 0x1dbc3cc80c70921 0x8442b385690e66 0xe3426584ce8097 0x179c3008611070e))) (q (q (w 0x114c257806309a6 0x17e36386c90d86 0x6ec36b88890075 0x1bfc03185b90bce) (w 0xee02f84670df2 0x18dc030c25105a1 0x119c232805f0076 0xe3426540b18012)) (q (w 0x179c30883e109a6 0x18c11685ed0222 0x18405884af0422 0x24232805f0076) (w 0x244c34a403b88ce 0x77c4c7865300c3 0x63c19c81cf03b6 0x14242f686b10c02))))) (q (q (q (q (w 0x103c36d8063088e 0x12bc26984530422 0x1b0437886ed0de6 0xee00484650076) (w 0x2c60a2848508d9 0xdc2063c6370dfd 0x134034831b06ee 0x75c1f984ab0ae2)) (q (w 0x95c06386b9033e 0x1bf421b880f10ae 0x18c30086f90dfe 0x13620a85f70b9a) (w 0x11fc063c5ef138d 0x1bec3f881258362 0x18c30885e70dee 0x110408984e2828b))) (q (q (w 0x49c09c8145095e 0x18440268211088e 0x119402f80630ace 0x1dca02fc03b0012) (w 0x84c09c88a1066a 0x17b428484410682 0x180430885cd0bb6 0x84422384630ace)) (q (w 0x12bc21984150f26 0x1b0437886ed0de6 0xec02f87b70dde 0x2623280cd0012) (w 0x57c10a403b8f3e 0x77411c89570936 0x126a02fc45303b6 0x13bc004411392fe)))) (q (q (q (w 0x52e2088008828b 0x4bc21480df0615 0x14cc4f1848104f2 0x13f44ab849b0b2a) (w 0x77411c85030a4a 0x151c03185e703ae 0x82c00586fd03ca 0x125206fc6c9041a)) (q (w 0x15ea097c2b90902 0x2624469833b04f6 0x82c06f85850466 0x18a436480630c02) (w 0x1be437e843710ae 0x25ea06fc4150b9a 0x17640ed81dd0316 0x37c2f685210486))) (q (q (w 0x18a442b800b025e 0x203c0a586fd086e 0x17342ed81450df2 0x10543c985670bce) (w 0x106423280cd00c6 0x182004c03b0012 0x1224090800b8b02 0x1ec411181dd090e)) (q (w 0x133c2078441039e 0x18c22985670c02 0xee25786c309a6 0x123c090800b0999) (w 0x4e4300868f02ba 0x17b40ed81d7039e 0x18442718509058a 0x1a7c257821100c6)))))) (q (q (q (q (q (w 0x17b40ef8649088e 0x119434f803b0422 0x17c30640098012 0x62c2cb400b8bb2) (w 0xee2cf8031031e 0x16fa030c4ef0dd9 0xaa06fc5ed039e 0xae1eb83f106ee)) (q (w 0xfcc1dc805b1411 0x154409a849e80b7 0x1f4036412f80c6 0x108c12e83010e2a) (w 0x16bc2d1858f0a16 0x1f406e406d80e2 0xfbc2d884f5010e 0x289c22e833f0346))) (q (q (w 0x11ec37787b713ea 0x17dc37082930576 0x10541e5850b0b5e 0x11943e380f300e2) (w 0x3ec066834b0d82 0x2400686950646 0x3ec066813f02f6 0x1c5437441358012)) (q (w 0x84432a41398dee 0xdec39287150d7e 0x13bc52281390706 0x33406788250bfe) (w 0x184407d80f30d2a 0x3403885a300c6 0xce406983ce828b 0x1c54180842304a6)))) (q (q (q (w 0x1ba436a825d0796 0x168c28586950dee 0x52e00680710b5e 0x1bd410884af0595) (w 0x1db4030877f0df2 0x3ec34a86c30dca 0x52c00680710b5e 0x11940048135028a)) (q (w 0x5761bd84ca80c3 0x57e26989890706 0x1b427786eb095e 0x18042f3869500c2) (w 0x52c00680630c22 0x11940048135028a 0x103c453819a80c3 0x1b5c27b83db08a6))) (q (q (w 0x13bc19183cb0fd6 0x18435d86cd0da2 0x4d434a81450296 0x17dc03186010ace) (w 0x1194004800d082a 0x13c21f845c80c3 0xc540c38a4504a6 0x18d435f868d09de)) (q (w 0x3434a80f1001e 0x29406880f501ee 0xadc2438344801f 0x84425784e309a6) (w 0x13bc2298a45014b 0x1a543928a39001e 0x179c09a80fb01ee 0x151c03186110c02))))) (q (q (q (q (w 0x24006846503ca 0x214a007c06105a6 0xc541e882930622 0x1ba432083cb0dc2) (w 0x1a5407880cd11a2 0x34600680710b5e 0xc5437088c704a5 0x3434a842f0dca)) (q (w 0xc544658434828b 0x3407880cd0886 0x254422982b682f7 0xc4442982f5062a) (w 0x3407884ef02f6 0x1b841e8829301ee 0x179c00686950796 0x1c42d780630c02))) (q (q (w 0x114c05286ea82f7 0x5140bd86bf09de 0x184169800f01a2 0x179c30086110b5e) (w 0x3434a806300e2 0x2407d80f708ca 0xafc2d9400f826a 0x8fc4ab40618496)) (q (w 0x296391853509b6 0x3434a838305f9 0x1d8c19c80a481a3 0x179c06888af0cde) (w 0x29622980630c02 0x4d600480fb0d31 0x186c1e4406580ca 0x3434a809b019e)))) (q (q (q (w 0x1e1c2d582bc828b 0xc4280831f0942 0x142c06e865106c6 0x37603885a31172) (w 0xbd414983c70401 0x374069892d0f12 0xfdc12e81450aaa 0x1b1c3df86d50422)) (q (w 0xeb434a80f10dee 0x1c42d1858f001e 0x4d42328009001a 0x11d437a40d380ca) (w 0x84427186a708fa 0x119403186110d86 0x3760698065095e 0x28b4068815d09a5))) (q (q (w 0x18c30886010bce 0x3ec052800d0d2a 0x3c00480f3075a 0x34c03284af08ca) (w 0xdec44140a581ba 0x134c20781db0706 0x1aec45384531312 0x1a5425780dd014a)) (q (w 0x3403186010ace 0x19606980650012 0xc5408e86150751 0x3421789b9014b) (w 0x334079865f07ee 0x190c052865a81a7 0x197c1fb800d09de 0x4741d183a8814b))))))) (q (q (q (q (q (q (w 0xfdc00688d10c82 0x18fc10885aa81bb 0xddc391411d8c6a 0x12bc08e83150402) (w 0x3c4052888901ba 0x34c32f80630c02 0x1194066813500ca 0x2407a80f301ee)) (q (w 0x3e2768009801e 0xd7c11880030075 0x1b0436786e30d62 0x16d420583ec80cb) (w 0x8440258582814b 0x12e35d86d7108e 0x1bca069c28d05fe 0x37636086e305ce))) (q (q (w 0x1b3207ac18f02dd 0x84435f404b8096 0x159c52285830e5e 0x34c02580630562) (w 0x67c248404b81ba 0xbfc28686bb0dae 0x34e303828d03ca 0x37635f872f0d91)) (q (w 0x1bac35c8a45062d 0x2be057832a81ef 0x63c0c5807b0fa5 0x17742cf835f0bda) (w 0x3dc10880af0d5e 0x84405740f781ba 0x37407b86cd0dae 0x3c025806501a6)))) (q (q (q (w 0x19617f86ba8097 0x9ec1418887054d 0x3d2057c54f049a 0xd406d40d383a6) (w 0x37627686d681b7 0x16ac09384511199 0x17c207ac2110896 0xdc0c3849b09ce)) (q (w 0xdbc3a0873a81ef 0x162c17083770b22 0x95c1b5808505fe 0xbfc07b4085889e) (w 0x112422880850d1a 0xd540c785fc810b 0x844105820d03de 0x10ec26184670b06))) (q (q (w 0x17dc03185670d22 0x3de00482b1082a 0x1bf414b82c508dd 0xdf410881f10aea) (w 0x15442c188b706f2 0x16e42b383ad09da 0x1a5415880a100c6 0x2143c985db01ee)) (q (w 0x1a440258009019a 0x160c10880dc810b 0x2404280630ace 0x35406f40858d22) (w 0x28637c8211017e 0x271a06ec67302ed 0x7641c7844711a6 0xe2206fc6570dfa))))) (q (q (q (q (w 0x228432d806b00ce 0x72406f843701ea 0x159c17f855106ee 0xc4246805100c6) (w 0x176c0078369006a 0x1a4434d80cd0f26 0xee2028c009010a 0x19e038858f064a)) (q (w 0x1ae03384ed0141 0x16e417f88850e41 0x372050c25d00c6 0xc428080a10082) (w 0x97445c8067006a 0x1c42d180630b72 0x1a44028869500d6 0x21402583ad0012))) (q (q (w 0x108201ac6990d26 0xbdc442405180b6 0xc43a98501144a 0x36c1be88b90e52) (w 0x97403f88990aca 0x1b0c35d86a9020e 0x142c03185b9019a 0x4c202dc0710b46)) (q (w 0x40442f80a7026e 0x142c0cf807f0aca 0x19e20a850700e2 0x1be2035c24f0df9) (w 0x84280408588be 0x19cc45c807d11f2 0x41c12e8041017e 0x33403386b30d72)))) (q (q (q (w 0x168c28580630b72 0x146c290402180e2 0x362050c0630bce 0x142c06d803b11f2) (w 0x8342cb40bf80e2 0x4c2ec80ab0066 0x18c2b380d30c96 0x2fc19c80a4819b)) (q (w 0x16e42a888b70076 0x142c06d81b500c6 0xd4347403b80e2 0x112c1418460814b) (w 0x2bc2e9848d0d8a 0x10406988b707c2 0x130c364864700ca 0x16e42b3843b075a))) (q (q (w 0x1c42c780630bce 0x294004804b001e 0x119c128803a815f 0x3d403540df875a) (w 0x18c2b3839b0076 0x37c2a8837705fe 0x3c05283ad015e 0x3d2057c0090096)) (q (w 0x193c0e883a70b76 0x185c223812707c2 0x1aec36b839904a2 0x2940318567015e) (w 0x19ca052c009001e 0x10405080511046 0x16e4364806504fa 0x42c033807f00c6)))))) (q (q (q (q (q (w 0x1428a405180fe 0xf0405382110bd6 0x14435d86d70202 0x1a3c44c8565002a) (w 0x1c420a850b0a0e 0x130c21d80a50d2a 0xd402583ad0012 0x17bc1ca4051801e)) (q (w 0x11cc210847d00de 0x213c08a83c50136 0xddc1a780630bce 0xce40ac839480cf) (w 0x112c03386c480df 0xce4037827708aa 0x34c45b866307a2 0x191c032827d0082))) (q (q (w 0x159c26186c30d92 0x1a3c1a780630b72 0x159c07a825080cf 0xddc01d80a580c6) (w 0xeb403382ff0aa2 0x6c4063403b8d1e 0x111c069812480cf 0x1b5c12880af8c2e)) (q (w 0x1a3c01d86d10d76 0xee03185e70ace 0x29c10885eb0a29 0x1b5c0028997002a) (w 0x8408088990aca 0xec34a805b0d1e 0x1c420a850b0a0e 0x12c004800f00a2)))) (q (q (q (w 0x1d241464005806a 0x95c11a400f86ca 0x1463a7869c8043 0x1be202dc31b0799) (w 0x127a053c6e50056 0x872030c30500c2 0x98c0a440c7871a 0x115c0d08197080a)) (q (w 0x4ac32281c50c4e 0x141c36286a90d86 0x18206fc4150b9a 0x235a030c0630bce) (w 0x7601880d9003a 0xc01c84f90a25 0x2044378a1e8063 0x3de2a9820481eb))) (q (q (w 0x1a04316871d0d15 0x127c136880c8203 0x201c24f41078b92 0x31c43a410b8566) (w 0x10dc22983d507a6 0x173436886cd0daa 0x29f436a4115882a 0x1cbc357411d8da2)) (q (w 0x24c43d384ce824b 0x622093c19f095e 0x1ed40cf85cb00d2 0x17dc2e681e50aae) (w 0x154c4884131882a 0x4d633d86850f6a 0x11201ec03d0d19 0x10c346404582c2))))) (q (q (q (q (w 0x4de136868c8087 0x1a320a2c83b0d19 0x58430741599256 0x226044868c82bb) (w 0x1a320b0c66d0d19 0x41c34641098212 0x5de0068694820f 0x15e40c581b30241)) (q (w 0x34c267824300c2 0x5dc1c3838d02de 0x1c0429a85670c02 0x186229867b0866) (w 0x4be3808177025d 0x1a24341846700c1 0x6dc004881d0d0a 0x10741ec406189b2))) (q (q (w 0x1a2c10885090bda 0x6dc40e80610cf6 0x18600486830d12 0x1eaa0b7c1750d81) (w 0x155c0be87590256 0x6dc0f2840d0222 0x6dc0b78175833e 0x1c04361416f80c2)) (q (w 0x1b84530417b8d82 0x11d423d847d0526 0x211404d87a9047a 0x179c2d7850d00d2) (w 0x10cc03881e507e6 0x6260cf817703ae 0x75c0b7817702f6 0x5be030888909b2)))) (q (q (q (w 0x6362c2817d02f1 0x11d401c847d0e55 0x182c00180170a22 0x4ac2e08745038a) (w 0xb4c0ac81870e8e 0x10cc2f38567033e 0xe60f285570a8e 0x7140ce80170061)) (q (w 0x61c09585c10e8a 0xe40bb810d02b2 0x67c0f285470aae 0x5bc36386f10dee) (w 0xc6030800905a6 0x1b0c032812f0d75 0x103201cc1d70d82 0x4360db832d007e))) (q (q (w 0x2112097c1450e85 0x4bc09581050172 0x1a4086817700e6 0x155c3ac81d707e6) (w 0x432039c19f03ca 0x119c01c80730312 0xe601884d900c2 0x6340c8803d0c81)) (q (w 0x11542f040738b0a 0x148430f8499041a 0x127c19c8073035e 0x119c0db832d0bd2) (w 0x1bc436a82ff0dee 0x79428684330bce 0x19cc03c842480e7 0x1ba41428139052a))))))))) (q (q (q (q (q (q (q (q (w 0x1c0c12e82930a86 0x168c03981770a96 0xbfc03885b90b1e 0x1bc436a86f70866) (w 0x18401880390d8e 0x4dc31a403189b2 0x1a541238a3b0a8a 0x5ec031853502ee)) (q (w 0x1ec436386c30d82 0x83c32f4039836e 0x1840ba803880e7 0x43610885ec820b) (w 0x1bcc36b81bb0df1 0x18c10885b90bce 0x4140eb80390bda 0x416018806108ce))) (q (q (w 0x75c0bb837f0465 0x4bc3dc8930825f 0x6dc0f2855702b2 0x414018803903ae) (w 0x4bc082413780c2 0x12ec1d8412f8062 0x34445782110972 0x1b3c38586f31056)) (q (w 0x179c3008611025e 0x6dc01c80630ace 0x4dc018810500c2 0xc624684ef0d3e) (w 0x18636484af1459 0x13ea018c4ed0061 0x4ac0e2819d0102 0x1d1400b8102820b)))) (q (q (q (w 0x17f2081c6c30b82 0x40c0cf820d020a 0x1764069860d035a 0x151c0318567030e) (w 0x10542fb81e50aae 0x54402b893c8207 0x70c00b800302aa 0x17043a28931037e)) (q (w 0x48c2fe41058256 0x67c10689310416 0x61c16181050d86 0x61c08282c2825f) (w 0x71400184f4820b 0x13f409585c1033a 0x6640fb81410bfa 0x4bc11d81d303a2))) (q (q (w 0x4de0cf8177030e 0x111429784510959 0xdcc1b782570636 0x7942ab81c500d2) (w 0x1a2a0a0c4150b9a 0xe9c0a041458b0e 0x196c09581418d2a 0x1d5c0e786f90206)) (q (w 0x159c261860d0b0e 0x12320a8c19f00c6 0x66427a40318062 0x182c0e2819d0102) (w 0x12c085868282df 0x111c287865a8097 0x2cc000851882eb 0x15540cc80790102))))) (q (q (q (q (w 0x60f2850d07e6 0x1a24341837f03cd 0x5ee0f386828167 0x1612018c4650061) (w 0xf43dd41898322 0x17b41518584831b 0x64e0cf81e50aae 0x155c28681630eb5)) (q (w 0x7120b1c2110ade 0xd820ccc0810252 0xc20cdc06910aa 0x19ea018c48d09da) (w 0x7e40cec6c1000a 0x15ec13d82a68347 0x114c09841af8b12 0x2cc0bd869506ee))) (q (q (w 0x1a24342867b103a 0x2ce01881b70012 0x1b243b8832f0c69 0x179c36286c109da) (w 0x1a72098c03100c6 0x1a8434c869b015e 0x13b403185e70ace 0x2be05980310262)) (q (w 0x14a098c4ed0165 0xcd433f40538bde 0xd2405f84ab052e 0x1bcc36787b7117a) (w 0x6dc01d81b5061a 0x67c1d683810bb6 0xee01884150bee 0x34c020845500dd)))) (q (q (q (w 0x1a2c3fe86170aa2 0xec34286830cfa 0x179c2dc8567069e 0x4c405984c300c6) (w 0x1b3a01dc0310346 0x1be002807f06be 0x1a2c2a883770149 0x1bc341867d0566)) (q (w 0x4c4035803b0d2a 0x2cc01880af0346 0x169c07787808077 0x296134868280df) (w 0xec05781310095 0xdb405580968077 0x5dc0f2855700fe 0x8fc000404b833e))) (q (q (w 0x12dc02582110502 0x287c1c085db0162 0x10dc2558327094e 0x5dc0cf84150bee) (w 0x207438086828097 0xfec27680090696 0x1a4415480c30096 0xec0bb81170f8e)) (q (w 0xe201dc031036e 0x18d201cc03b09da 0xe43648771031a 0x18c2f386c50d82) (w 0x177201cc03b0062 0x12e04d80b900e6 0x1bec36981bb0de9 0x18c2f385b90dde)))))) (q (q (q (q (q (w 0x12e02583c880e7 0x2ae083828b0d29 0x17dc255831b0095 0x1bda025c19f082a) (w 0x2ac35140af8222 0x10dc02583d107fa 0x159c0db8073015e 0x56426c80630b72)) (q (w 0x13b4018803b0072 0x62c10587de8097 0x16142f6812d00b2 0x7942ab89310b96) (w 0x2ce031856701a6 0x1ba41ca825b034d 0xa7c05984c903aa 0x16e408a875f05fe))) (q (q (w 0x129c255833700c6 0x22840cf84150bee 0x2bc21b83810bb6 0x1b7c13940bf836e) (w 0x18c2dc80ab017e 0x2ce14f80b28157 0x12ac055855b0d9e 0x6dc03980af086e)) (q (w 0xe042ed84150bee 0x56402584ed033e 0xe401d803109b2 0x26c05c80fc8097) (w 0x12ac149805a8157 0x2bc093809880b7 0x18040db8401009a 0x17dc0f2855700c6)))) (q (q (q (w 0x22da026c031082a 0xc6c03185b912d6 0x10542fb84370956 0x12dc0294099833e) (w 0x1b5c058847f0c2e 0x179c21b84a70132 0x17dc0cf83810bb6 0x18c2b380d3082a)) (q (w 0x23140c5878c80a7 0x1b4437c80cb03a2 0x179c0298193045e 0x134261806b00c6) (w 0x12c01d80ab02b2 0xd22026c0390062 0x1bcc3db88bd00b6 0x17dc055804d061a))) (q (q (w 0xc41c085db082a 0x12c01c819f0076 0x14e0ac803a809b 0x17743de809b0211) (w 0x1dc41088617141a 0xec03185e70d42 0xc4025804d00d6 0x14c035852d0072)) (q (w 0x176c01c804b009a 0x30201cc0310702 0x1f2c076804b8136 0x13600680f102c2) (w 0x3c4076804b01d5 0xf440688208097 0x163c3f3804b004e 0x3420a85f700e2))))) (q (q (q (q (w 0x1a440ac804d033e 0xe6018803b0072 0x8644c3403b89de 0x7440c588be809b) (w 0x7c02685ed0a42 0xec36487170b4e 0x1b0c45286c501a6 0xe042ed80630ace)) (q (w 0x13c405740538062 0x242a9405b836e 0x10dc25384f10133 0x16c0cf84150bee) (w 0xc401d806b0072 0x2ca02dc15900a6 0xe042ed811d0802 0x10542fb84370956))) (q (q (w 0x6dc057819f0062 0x16c035803909e2 0x14e02980310076 0xf414883031181) (w 0x1b64461804b004e 0x1734038858f0012 0x10542fb800d02ee 0x18202dc19f0062)) (q (w 0x6dc27886c70f62 0xec01c80630c02 0x13c4004813480c3 0x1e12035c1590062) (w 0x4d4055c5cb0156 0x7942ab80090802 0xec03084150bee 0xe4278803100a6)))) (q (q (q (w 0x1f9c278805a8163 0xe401d806b033e 0x3403084150bee 0xe601880530162) (w 0x52429481a10bf1 0x5ac0aa80870077 0x115c17281d10556 0x1b14306812b08a6)) (q (w 0x6dc36188a50c8a 0x7942a380630ace 0xc420a85f70b9a 0x73c0a040538072) (w 0x4bc32b81030256 0x155c03185670dea 0xe402985f7033e 0xc40f28547082a))) (q (q (w 0x15143ab86fb0986 0xc401c80630ace 0x22c411c893080b7 0x1860cf856d0256) (w 0x16c03084ed015d 0x155c2a381b700a6 0x14e26c803903ca 0x52425581ab08c5)) (q (w 0x20403c816b06b6 0x37c095856108ae 0x1b0c45286450d8a 0x17340f28547036e) (w 0xe401884150bee 0x4dc0eb810480b7 0x151c03185670dea 0x17dc0f2850d0aae))))))) (q (q (q (q (q (q (w 0x136401c8031082a 0x1ae029817700b6 0x12f404d87851095 0x1ac0a3864b00c2) (w 0x6dc029817700b6 0xe40f285570a8e 0x9c17686ba80a7 0x95c14982db05ea)) (q (w 0x15842d387f70556 0x229436286c90256 0x151c03185e70d86 0x176c20a85cd03ca) (w 0x14c01c80310702 0x6dc0a8809480b7 0xe401880630ace 0x212035c05b00a6))) (q (q (w 0x1860cf814700c2 0x844095816f02ed 0x1bf437a806b02c6 0x14c02d819f00c2) (w 0x151c2ab850d0072 0x119401cc03103ca 0xfca02dc4ed00a7 0x1860cf87851436)) (q (w 0x7c03c846901e9 0x16bc3e280970dc2 0x17dc0bb8a1f00e2 0x26c030406b882a) (w 0x271a030c69700d6 0xfc223406b8506 0xfe348805b0d42 0x217c00083ad04a9)))) (q (q (q (w 0x16ac25b8281047e 0x30c0f2855702ee 0x67c1fd82110552 0x1a4402d80310d3a) (w 0x13c40294001807e 0x12a000c00100a7 0x147a025c69102c2 0x8f41bb83d10f46)) (q (w 0x1b1c1ff82fb1146 0x18c30880f1036e 0x1b1401f80010096 0x13c402d86c90062) (w 0x20601f80010096 0x10ec20080ab00c1 0x40f285570072 0x16c0408031007e))) (q (q (w 0xfc000804b09e2 0x74410d89ca8003 0x1d1c2ec87f7153e 0x10ec36286c908fe) (w 0x130c03185e70ace 0x2354018803908ca 0x1bf201fc00100b6 0xfc0a28587019a)) (q (w 0x14c018800100b6 0x1d1c27687b0807f 0x18f2025c0630ace 0x12c364847f0436) (w 0x1d1c2ec854503a2 0x10ec0db86c5030e 0x18c2f385670072 0x1822025c0310002))))) (q (q (q (q (w 0x19cc0cd4053830e 0x9c08780ea80c3 0x1d1c3a782cf0a2e 0x151c0318567030e) (w 0x6dc2ec820f03ca 0x6dc029864b0136 0x13b4029c0630ace 0x12c01f80310002)) (q (w 0x21612886fc8103 0x233c07380610d29 0x18840ba86d7021e 0x235402984c30686) (w 0x168c2f380390876 0x14342d2803f00e2 0x34c281864b0136 0x83410580630ace))) (q (q (w 0x61c3a780270ada 0x2140cf814708be 0x7942a3804b0102 0x100201fc0010062) (w 0x2043a3803f09e2 0xc400080630ace 0x1e409187de807f 0x12f40b5820b041a)) (q (w 0x51c325856d002a 0x6642a3869d00a2 0xc40f28557033e 0xe200ac18702ee) (w 0x61c24b84510892 0x1b1402d86c908fe 0xc400080630bce 0x400a803e8063)))) (q (q (q (w 0xb1c07f40018062 0x179c31e401584de 0x176403181d10436 0xc62a281870c1a) (w 0x1a141a5881d0e01 0x1a2a01cc1770d06 0xa4048403f821a 0x1a0a014c1e50e82)) (q (w 0x107c34c404b883e 0x19ea028c0010d1e 0x18dc3414053814a 0x1a0c4e0802280b7) (w 0x2400086790d12 0x4347402380a2 0x8e0ac802280a3 0x9c07782310481))) (q (q (w 0x222402986910f76 0x14e0ac802309da 0x19a030c4ed0045 0x11fc22386171136) (w 0xbbc0be840680cf 0xa4c31a80ef02f2 0x229423f85a70ee2 0x179c36286c90d82)) (q (w 0x1e61c085db00c6 0x1443dd802706d1 0x1ed4033803e8103 0x1a1434186870d16) (w 0x179c2e680790102 0x1840298063082a 0x1dc431c403f82b2 0x135402840538dce)))))) (q (q (q (q (q (w 0xefa011c023007e 0x1fa2011c02302b2 0x88c0c4403f838e 0xe0c26540618c6a) (w 0x1a2c416872307b6 0xc8c1d284ef0132 0x5dc14982af0d02 0x184430085e70d12)) (q (w 0x16bc00486850866 0x2433a406780e2 0x56401184f100f3 0x20613a86ac8047) (w 0x17a042c4ef1001 0x176430680630bce 0x1a2433d86850b0e 0x161c00540918012))) (q (q (w 0x161c02f85d88017 0x159c348869b0ba2 0x1a7c01180630bce 0x24601184670122) (w 0x2433d806708e5 0x61c4ab805b08fa 0x179c00486890d0a 0x144011809100c6)) (q (w 0x1a5c4c5869e80cf 0x22240e6806914aa 0x14403885a302ee 0x12a033c09100ce) (w 0x2433d814509de 0xc3a025c0510046 0x215c0a3852305ea 0x1edc37781870ae6)))) (q (q (q (w 0x19c36086f10dda 0x24601184150b9a 0x179c362800b0de9 0x56c447400b80c6) (w 0x464030818702ba 0x1860768a771292 0x18404189651219 0x249420f80910d2a)) (q (w 0x1a7c025802300a2 0x2c3a786908097 0x9c0c3816d145e 0x7942a380670096) (w 0x9c1f5400b8046 0x16c22980848097 0x179c3448685030e 0xe14301405b80c6))) (q (q (w 0x7ec11d8a550d3e 0x3b4075809b0d22 0x16c34e817701e2 0x14400580230012) (w 0x12c348400b80ce 0x7942a3869d0016 0x122a005c02300ce 0x131c54f861f0582)) (q (w 0x171c2f18439094e 0x17dc099850303da 0x7742b385e70a8e 0x79420a820b041a) (w 0x61c2ec860d00c6 0x2e232800a8097 0xfc005405b89da 0x23dc348403f80a2))))) (q (q (q (q (w 0xfc011c05b0046 0x23aa01fc00b09e2 0x3c43a1869911d2 0x8c000868f09e2) (w 0x1a0a005c00b007e 0x40048679029e 0x14358402389da 0x1600580010cf2)) (q (w 0x6bc281853f1361 0xce41f2818f0316 0x111c397858d0aba 0x15ac3c98229093e) (w 0x1a0c345821105fe 0x2c0ce80350cfa 0xfe002802308ce 0x19f417f822b0191))) (q (q (w 0x2c01f80350d06 0x1401a8145000a 0xfe005803f0346 0x154427081b100d5) (w 0x17d40c7868b05fe 0x1a2c4a38211013e 0xbfc343819d0046 0xfc01a86830cfa)) (q (w 0x107a002c0050016 0x144492800b04e2 0x49435c4023800a 0x1444928004806b) (w 0x211c41f8a3c807f 0x203436b8617007a 0x1400582ff00ca 0x28fc08d86bc807b)))) (q (q (q (w 0x159c01e822903c6 0x13b401f800500c6 0xf634c80510046 0x2c35d84ed0741) (w 0x15640f0400b807a 0x89c050867308ae 0x188417f85510c3e 0x18c30685d9035a)) (q (w 0xb343b5800b030e 0xfc34a80230986 0x12a005c03d0002 0x20c08787f900be) (w 0x61c35881df0ca6 0x179c30681e50b0e 0x1764107866b0866 0x2c36088d5103e))) (q (q (w 0x160028001007a 0x159c2c182110ef1 0x19e433d80050866 0x142004c0090002) (w 0x13c4004800b83d2 0x2c03c4005800a 0x1a3c0e3802c8013 0x1400484f10002)) (q (w 0x1631b86988003 0x19d2004c1eb0001 0x2e00082070ef6 0x2ec0be82a90a41) (w 0x7fc103820902e6 0x2741f140238002 0x1bfa016c8b705b6 0x1f0201ec6f70e2e)))))))) (q (q (q (q (q (w 0x1bec37e897f0a0a 0xfe03186010d6a 0x215c35c802d0d15 0x10dc38b82e908e2) (w 0x7943a080630b72 0x31c20b85df0b9e 0x1be413e86d0805b 0xc342eb402d805a)) (q (w 0x81c000404b8dda 0x1d7426f872a80a3 0x16e4396863f0a42 0x1bba02dc0630bce) (w 0x2ec000404b8096 0x19605e800080c3 0x2033c0b70001 0x80c000406b83fe))) (q (q (w 0x20e110800080f3 0x532042c0090349 0x1e9400040918012 0x25e4798000812b) (w 0x227a04cc009127d 0x2445f409d8012 0x28600484e8813f 0x2d2052c009043d)) (q (w 0x278400040ab8012 0x2c648c8000815f 0x2059c0090eed 0x23400040898112) (w 0x236004873c8003 0x12aa004c0090099 0x1d402b80591156 0x15e01387ba809b)))) (q (q (q (w 0x1b5202cc22500d5 0xdfc34486f70c3a 0x2d634a88590f2e 0x1cda05bc7090ded) (w 0x1aa05cc1730412 0x1c5c35c40bb8412 0x29d437c40bd8d66 0xe1c162847f0aea)) (q (w 0x154445b80c70c26 0x177c03185b9023a 0xf420a85f7082e 0x1ae406980a4817f) (w 0x2fc0d4847f0906 0x7942b7802d07f2 0xb601f841b007a 0x1abc33080970189))) (q (q (w 0x82404182430cea 0xbba01ec1e50ade 0x181c01a409781de 0x10dc40d86ac806b) (w 0x1d0406c80a7004e 0x1a5420b85cf03ca 0x1ab41bf8020817f 0x3dc06c8027017e)) (q (w 0x1c42d181e50e82 0x1a7c01e806a8043 0xfa05fc48d007b 0x8c05f803d0042) (w 0x8634f80510136 0x4fc01c807f0cb1 0x5dc1bf868f02ee 0x8601180210d3e))))) (q (q (q (q (w 0x108434a80690fe5 0x16bc0f287410862 0x103433c403980e2 0xe60b9817d0072) (w 0x1ec00e804d0119 0x1b5405b86e90842 0x1cc01c86890d6e 0x7943a0809b09b2)) (q (w 0x105c2ef80710b1e 0x8448484150bee 0x91201cc02300a2 0x13404c815302aa) (w 0x108406c807b002e 0xe40858035005a 0x15bc3a085f71212 0x26c01181e5082a))) (q (q (w 0x1b3200bc02100a2 0x2d419189090db2 0x105c2e780710b46 0x8400b800d02ee) (w 0x284200bc6990046 0x1c421085af0dc2 0x9c04040218d2a 0xb60f287411132)) (q (w 0x14041dd867301f1 0x284403b807d0a2a 0x8406b80d90032 0x16e40f287410d2a) (w 0xb7445b401980c6 0x7943a082ff0aa2 0x1c42c780630b72 0xe627680168043)))) (q (q (q (w 0x1ec18483e90155 0x3641dc863900aa 0x7c3dd802701de 0x1bac21b87170b4e) (w 0x1d0435786e50dce 0x123420b85df03ca 0x1cd40aa8098803f 0xc6c1de88390e2e)) (q (w 0xf5c182837706de 0x1ec350872f07e2 0x2a416983b900d2 0xf600f8057015a) (w 0xa4c17a80970c65 0x1ae42d3872f0e3a 0x1a6c01e86b51156 0x105c2ef80630b72))) (q (q (w 0x1a8201ec01f091a 0xf600f803d0056 0x21414c85490f35 0x12941be83790356) (w 0x1ae417589f50b4e 0xb405486b51156 0x1a5400c80490646 0x177c169801f007a)) (w 0x123420a85f7082e 0x33 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1261629),(2,126458871079033),(4,4611960763296310951946),(5,157240766234638),(6,1761313),(7,106393515834313753963986976),(8,64383085321286005657092240),(9,25840670990350),(10,1121523315238363278),(11,9150621011631750234158),(12,343042845704984343146156681030206316871711),(14,100955857912324294663462923),(16,3579078221298600763419),(17,123160000446510),(18,1040449725315358862),(20,3948044602131592912907),(21,64984374927203939310100506),(24,4612172463265928306720),(26,76170370343979360677445664),(28,9335088452368845750318),(29,4125806661722748463916186885165013367534190598),(32,12987070831176561827872),(33,70730646931632093517832238),(34,7674777888648294694959),(35,10604380193),(37,9298212981921289076778),(38,111834272426507666664382483),(39,1360113478899384334),(40,154),(41,111229809462636272136495194),(43,376847),(44,2064540),(45,8633724813569002577952),(47,111225750742069999982583865),(48,14698127515),(49,413),(50,14698143899),(51,10671595675),(53,188),(54,4464575986632948834335),(55,896331155703899166246397681710),(56,428),(60,1540250),(64,8634112174271495790734),(65,16980091037),(67,58830784421895),(68,14429708334),(69,9150404802556692004894),(70,7342497225312352008637223834566662),(71,6288161063098064325695458599387167),(72,1342097980676988938),(73,127248593081333383692738582),(74,10671579226),(78,168229104672791),(79,1918668573440794230794),(80,91284894117780385517895718),(82,4575067278447493840924),(83,5111736738432681950130636503375898),(85,3320540048901900681222),(87,1794205),(88,1794207),(89,1342132619454013450),(92,12683952160),(93,61),(94,9298194941126648447018),(104,66525755678753),(105,175925551767584),(108,1288047087694594062),(109,10551893424771143294983),(110,1010190205475785587921978130463),(112,1008919576832491553),(113,826971452515142071626267508750),(114,247724370401951767),(116,623996741834705890033129160791),(119,113809185431598),(128,871585958027035499216826007582),(133,623989487689438322311473397790),(137,111230326043575207766655024),(139,1053965468711075873),(143,13578425000093626638381),(144,222104838832168),(156,846825948758500339641530048534),(157,23576673127319215200657418),(159,1008926173902356513),(165,5030607102133806601611896508637210),(172,13892837422),(175,940948082461299438797647044695),(181,166029410254886),(182,1360113478899417102),(184,10551947481160811274251),(187,704545),(188,11812323374),(191,213308745850927),(192,1824007878944710662),(193,1657391190573965353),(194,3758350353),(202,409868250168680467),(211,481935193277063238),(223,1396146674501828646),(225,1396146674501730326),(227,16711606425),(242,432),(283,27506272508047993652527118),(292,981871590655082529),(297,68009751608732953795108895),(300,4612167953621134729247),(307,12027736552154121953286),(323,13825720335),(324,15503843414),(327,13356005718149586182223),(334,12765556771658379026443),(340,123155906789409),(341,166029410222094),(346,569514684466311547505743290383),(353,175925887434799),(356,8634071641874446803142),(358,3506223),(362,1134992876326101023),(367,1504246261309063182),(369,12322888955435275247623),(370,175925887361056),(384,856757880895007686586643243027),(398,225331384349031170608812253199),(404,53332421509149),(407,13892722734),(414,139100435710006),(417,8357263916844940415671103060803616),(421,1117015863494377505),(422,73752592536779443454320793),(424,50583642456090),(425,1135043459364593742),(427,13356005718149921726543),(430,1540279456911474758),(433,1540278906820018198),(435,117269752542751101043810383),(462,1558296054712688666),(466,1558296054712647754),(471,1585320401323032608),(475,1558295504352788506),(476,17594266599438),(479,15033679905),(481,12281307168),(494,68727262109773),(505,30790016974870),(506,37783396461453544377417768),(514,481941788131934246),(518,66524144861216),(520,1925345),(521,27506272499040244306853919),(522,420),(523,424),(527,136354878382177),(528,17594266632214),(530,123624987840968476690931730),(532,355810211233259546),(533,14020966716625668972576),(536,57494912166266088324436131545224568858),(545,86871620321313),(556,58830784872486),(562,2031847),(568,58830449360938),(582,2064619),(607,112443752373287389384572978),(618,16711999671),(619,114363102445643),(629,68727262249052),(634,213856219643910),(637,6125438744705404038538038238920710),(639,222652312666118),(643,3449143),(645,3514655),(656,4026925088),(661,26391433527334),(663,7785300018),(668,3186987),(674,66524144853024),(675,3547439),(680,53332220174368),(683,3547447),(685,1117015865104793657),(687,164380478373928),(695,3547457),(697,66527366348848),(699,3318087),(706,3758489632),(711,3514703),(717,463919145969901590),(718,1116992773346951200),(721,3514711),(723,1630371791766306890),(726,3948067152569081397327),(727,3514715),(733,436895348779548721),(736,463901001410535438),(738,2535553767730561038655995003420678),(742,3449191),(743,3481959),(748,4026916896),(751,3481963),(759,1657384043413250121),(761,136349642858551),(763,3449203),(770,8634112167667311427626),(774,3758481440),(780,15771476043),(786,563008783803605040),(788,1612355194233610278),(789,12986944727088460570656),(798,911160140673584439623822999596),(812,50033685356566),(819,247715023680618510),(827,4026990640),(851,68727597785148),(854,1053962173465280654),(876,886440030163260558108099559503),(880,1558295504688332826),(906,12618036867212570648598),(907,68726658228266),(916,47834259308566),(917,202317388062737),(919,563003285842821152),(920,10551893420373029634070),(922,68726658138172),(924,391843406298734618),(928,3547423),(930,11142297321521979711530),(931,175925618925600),(933,50033618108438),(936,123155906691105),(946,127007955607598),(958,3481903),(961,123709286916303),(964,463918595677175822),(973,213310893555784),(974,623989487689330235919275655198),(977,1013430876934242385),(986,1053929181136314398),(987,1053968771675086944),(989,1163310),(995,1035951070201561121),(997,1053962723690922138),(998,10604478497),(1008,1693419986251063352),(1012,123155906756641),(1016,1711436585058926652),(1019,1657393389530382383),(1031,1135043460975263849),(1032,9298212975317508284491),(1033,202317119488047),(1044,27506161805062804009533446),(1050,711647909988532254),(1057,8265069173412978876431),(1059,9298140911124588765262),(1066,1892423),(1067,1612355193965133894),(1074,26297235985448724523532298),(1080,12322906976431257542670),(1082,7261360160768925175141195976376392),(1084,13208904651217969012815),(1087,225331384385924658206408327174),(1092,15772377295),(1098,1711436585663029340),(1100,10551929453568162258958),(1101,1612345298024603689),(1105,1711436585998573660),(1109,1053968768856514614),(1115,1585320401323024416),(1116,1540278906014392339),(1118,109417084888105861599985738),(1127,15503909071),(1132,114363101986891),(1146,4612231013912730566708),(1151,123709890822301),(1156,15772369102),(1175,11437373169657520111647),(1179,12617969311018801094687),(1187,1053929182612791326),(1190,10603995169),(1196,1657391190574424111),(1200,9298140884736309698590),(1227,8486430115490425069607),(1230,8265123242997524987979),(1232,123159933321309),(1236,100949106358957323512569887),(1246,1925229),(1250,2040043),(1261,1751930493697449994),(1271,1823983689688825871),(1276,936862535235256395),(1279,1117005969499996217),(1296,9298212975316300472413),(1297,936862535504150543),(1300,13208350699117684908079),(1312,1135035762783133774),(1313,114857251076358489888112700)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520091 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xbd423580ef11b1 0x1a1c4a381010f6a 0x16e4342868b0f3a 0x123420b85df00c6) (w 0x6601c80230032 0x36c00fc1950119 0x1b5c4088437003a 0x123437586f90dfa)) (q (w 0x1c42c781e50e82 0x242016c4170bbe 0x17bc0a9879b0a72 0x1c5c23f862507c2) (w 0x1b9c02088b7003a 0x7943a086cd0dca 0x163c03185e70b72 0x2904302401d80e2))) (q (q (w 0x21d201fc2ff007b 0x6cc25a809f08ae 0x13ac21b804182aa 0x1b4452086d31486) (w 0x18442468021060a 0x1cbc20b85cf00c6 0xac024c0ad07ae 0xb5c09d4055869e)) (q (w 0x2a405683a506c6 0x10c4191807f1132 0x9fc01f80550d2a 0x7439783d70612) (w 0x168c2d7802d001e 0x1c401a87410b72 0x42c24681e500c6 0x253401180390032)))) (q (q (q (w 0x664e28016801f 0x9c3f883b501b1 0x22f415087bb0012 0x13b437986ef0096) (w 0x1d043718683002e 0x105c2ef80630c22 0x640f2856f01a6 0x5e00786b10046)) (q (w 0x3bc35682570e95 0xbe418e402d82ee 0x166c3c4841304fe 0x1b3c4ce825d0b5a) (w 0x643778751005a 0x1b8c00b817700fe 0x3c35886830dda 0x10dc00f400f8046))) (q (q (w 0x177c37c86fd1022 0x7943a08171082e 0x1bc4002800e802f 0x22da002c00f083e) (w 0x14a007c6d31442 0x16a00cc6eb065e 0x271427686fd065e 0x226c0d680a4803f)) (q (w 0x61429083290906 0x190c0c883090e56 0x105c2e780630bce 0xa641838040805b) (w 0x1c5c39a88950542 0xb41eb85a70e5e 0x177c2e780630c22 0xcbc01ac437082e))))) (q (q (q (q (w 0xe627682d3069e 0x1e201fc0ef0101 0xd44020c2090136 0xb419183d70e6a) (w 0x10dc01c803f006a 0x18c2f3801905a6 0xb600f89c509da 0x12d42dd863d0b09)) (q (w 0x1cd444a842b0436 0x1be41eb872f08fe 0x184400c801f005a 0x794031856f0bce) (w 0x664e284ed0986 0x2584345806f075d 0x177c34287b50202 0x105c00f80190b72))) (q (q (w 0x664e284ed00c6 0x7e006803f0ea1 0x8c00289c50032 0x148444d80088033) (w 0x105c2e78191030a 0x1edc01486f30096 0xcbc31d86ed0dde 0x13b400f80190d06)) (q (w 0x2600289c50046 0x1c5406e83010849 0x1b7417f862b04ba 0x1d0437a86e70da6) (w 0x168c2c785b903ca 0x6603180710b5e 0x12200ec01d0dd5 0x290401e802b0bde)))) (q (q (q (w 0x18c2f3834f0dae 0x69c1308016803f 0x10dc00f82ff051e 0x3c00e84170bbe) (w 0x29a007c0630b72 0x7400786d10042 0x1041ce400f8216 0x5e36588471486)) (q (w 0xd9c0ca800709e9 0x69c0b888b710e2 0x5c17f85510536 0x16e4308858f0b5e) (w 0x3c00c801d0e82 0x42c0f2806300e2 0x2714004802309da 0xb8c0464007800a))) (q (q (w 0x104a007c29b086e 0x19d412e83230536 0x1a743e3813f01c2 0x5c4007401782ee) (w 0x105c285858f0bbe 0x26743678071032a 0x1a0c37686e30dde 0x27140048017000e)) (q (w 0x2c4002c0050046 0x260ac8908800f 0xe72007c0890085 0x19c04d80951342) (w 0x1440038695002f 0x1404480710b5e 0x1ad2003c4ef000b 0x1c2464019817a)))))) (q (q (q (q (q (w 0x7e0778046803b 0x1a4a010c0610f99 0x1a82011c69d10f2 0x1a6c34e869306ae) (w 0xc21040298d2e 0xe038850b01b2 0x14401080b900d5 0x3bc06c88348043)) (q (w 0x14840be8179004e 0x26c05d80710a16 0x7c040402b80a2 0x8400e802b001a) (w 0x7c00e8028803f 0x105c2ef80070042 0x260328008800f 0x1a52007c065001d))) (q (q (w 0x173c007869f0046 0x1440448009082e 0x1600284f1000e 0x1aa003c08f0d61) (w 0x119400240098106 0x19d439c8694801f 0x2a00ec8cf0d1e 0x74038850b050e)) (q (w 0x2e028809b000a 0x19d403f80570ccd 0x1a3c0bb80510136 0x1354007400b8016) (w 0x1d92005c00b000a 0x16002800b0112 0x5ac0b687450569 0x157c050400b830e)))) (q (q (q (w 0x2ca00ec155001f 0x48200fc1570abe 0x108410d86e50302 0x2c07286f91112) (w 0x34c2ec852b0e8a 0xcc30681d10ace 0x1df403181870026 0x288c33e400b882e)) (q (w 0x65c0e881be8027 0x8e27881168043 0x10340bf89db0385 0x105428389ff0042) (w 0x5aa014c02f006e 0x17643a381d3003a 0x17c19e401d830e 0xbd44fc84708057))) (q (q (w 0x215c2b9816904ae 0x9c20b85cf0c52 0x105c3be816c805b 0x34c10c801e806b) (w 0x1be42ec80310016 0x2e031856708ce 0xb940c380d309f5 0xbc005812b0042)) (q (w 0x108400180d900ea 0xb3428580510136 0x105c3be80630ace 0x2e00284150a0e) (w 0x61c069821b001d 0x1a2c095802105ca 0x159c233800b0d0a 0x141c20b877d00c6))))) (q (q (q (q (w 0x2e3478005082a 0x34c0e881bd09f5 0x3e3a382e5030e 0x1df403185670006) (w 0x108403a801f882e 0xbe028809b000a 0x1df428380210039 0x18c20b84150ace)) (q (w 0xbc342812b08ce 0xac2ec402f800a 0x119c03185e70c1a 0x2c00286b309b2) (w 0x7c002400b805e 0x1084026809b0842 0x17dc028801f8136 0x4a015c00b082a))) (q (q (w 0x170414982db05ea 0x95c0c385a70fee 0x1ed4345812b08b2 0x179c01586850d0e) (w 0x2c20b85df00c6 0x17dc00f4013800a 0x4f401d401f882a 0x21c0b2840d0b0a)) (q (w 0x10542e68a290bee 0x4ac01084050286 0x151c15581e50aae 0x1a1c3da812b03ca) (w 0x4c26c801f0d0a 0x4e005800500a2 0x2740d6802d097d 0x159c3a385d9030e)))) (q (q (q (w 0x22ac20a85f700c6 0x10a435586b50d66 0x1344f785fb0a9a 0x36420a85f70842) (w 0x7943a080510136 0x4c33c800b000a 0x6b427d401f89b2 0x17640c381691136)) (q (w 0x18c2b380190e8e 0x10542e681e50a8e 0x13400f86b31156 0x19e4210800301b2) (w 0x10543a085f70026 0x144005809b03ca 0x1d40074003800a 0x18c2b380330842))) (q (q (w 0x482005c1e50a8e 0x1032007c5d5023e 0xdc36a802902ce 0x660b381c28027) (w 0x140f285470555 0x7c0de8746803f 0x7e1dc80630ace 0x13b40454021800a)) (q (w 0xae0108029800a 0x13b400280290026 0x22e413389368027 0x3c2bb89ef064e) (w 0x74c0e885a30bce 0x18342ec807100c6 0x17cc306400f8066 0x1400f8027004a))))))) (q (q (q (q (q (q (w 0x13b400980290006 0x3e2a2800e803f 0xc21d80050056 0x1a5400982d30052) (w 0x155c00c4013803e 0x662f981e50b3a 0xc2009c0130d1d 0x84345801f937a)) (q (w 0xc009843b000a 0x6e402e852e8053 0x1374090801d13de 0x151c24481d303a2) (w 0xc430685d90ade 0xc21d81e50016 0x1401b86d708ce 0x210a00ec0130052))) (q (q (w 0x61c278821b0686 0x1a2c21d84c305ca 0x22c2f380050cfa 0x1403181e50ade) (w 0xa400e80030026 0x1b5c5208030803b 0xc21d8021006e 0x8600e80050026)) (q (w 0xc21d89470061 0x1a2c00e80050053 0xa2200ec0210026 0x62010c3b900fe) (w 0x740028015004a 0x3a00ac0270006 0x5434a800505a6 0x10ec002800b01aa)))) (q (q (q (w 0x2e001801d0042 0x1a2c002843b003d 0xa400580030026 0x14009800b0d16) (w 0xf0c00240038d1e 0x2ec2ec40038006 0x13c4379400b800a 0x2ac42a88b8801f)) (q (w 0xd4027801b0252 0x1fc07088430e62 0x151c03885a30a16 0xeb4278817703ca) (w 0xc0c380f301f6 0x2cc24b4013800a 0x13fc226853d08a2 0x2b4394812904ae))) (q (q (w 0xc8c1808035009e 0x38409f88430e62 0x16bc2d1850b00fe 0x179c0f2854700e2) (w 0x4c278817700c6 0xc34780fb030e 0x8da009c467000a 0xa741bd886505f2)) (q (w 0x196418080370e52 0x1bac37f86d70646 0x1c42d785a30a16 0x60008676802b) (w 0xc07980af0cbd 0xd40aa80a48033 0x61c16181970246 0x156c4218007125e))))) (q (q (q (q (w 0x3ec34784d909de 0x7942ab856f01e6 0x6e279800782ee 0x1ba40c381d70001) (w 0xf443d14001800a 0x97c2e283a505be 0xc8c180872904f6 0xdc398809b0002)) (q (w 0x168c2c7850b01e2 0xddc00280710b5e 0x5dc03f84150126 0x48c47a83f48003) (w 0xf74267837b032e 0x1b3436a83f3125e 0x44ff818706a6 0x24c00380150036))) (q (q (w 0x18c20a85570c02 0x1fc009801903ca 0x10ec00181770d1e 0x1843e54007800a) (w 0x3cc003800d0cbe 0x96409f40138006 0x13b400784f101c2 0xc07d81770046)) (q (w 0x29041ee83f4801f 0x48c00081870d9a 0x540eb84af125e 0x3c00d84ef01d2) (w 0x1c0f285570026 0x5dc347807f000a 0xe92000c43b0006 0x219443f80e3057e)))) (q (q (q (w 0x13c44ff400784be 0xdc4218997125e 0x3ec0f286670aae 0xc0bb868f00fe) (w 0x4028809b000a 0x71c00484f28003 0x427882a90fd2 0xdec3f040098006)) (q (w 0x72c1db8829039e 0x34403480cf00fa 0x1bfc00a83230602 0x16bc2d1850b0dd6) (w 0x5dc031860100e2 0x171419c83a4801f 0x1ca413d825f000e 0x1c42d7858f0cb2))) (q (q (w 0x2423240078646 0x1b40e3834a8013 0x1f1c07087e9027e 0x18644ac401382ee) (w 0x1b9436c86e91352 0x52a006c177001a 0x1c42d18139019e 0x17141db401582ee)) (q (w 0x1c06880cf00fa 0xa74007801500da 0x13c400683230602 0x163c285803709de) (w 0x179c03885af0b46 0x4c20a85cd00c6 0x4004801902ee 0x1b5a003c0050006)))))) (q (q (q (q (w 0x13bc1a986d502be 0x4c00386d109e2 0x18c2f386010c22 0x400181770032) (w 0xefc00140018012 0x2611d83f4800f 0xc8c05183df06a1 0x5dc12482d50cbe)) (q (w 0x3600184ef0032 0x1e0c22180110699 0x23fc0348377062a 0x9ac394835d04a6) (w 0x168c00080f104ae 0xc0bb832300e2 0x462088006801f 0x1a9c15f81830011))) (q (q (w 0x61c3fb847f1146 0x179c37586e90dce 0x3a004c0630c22 0x44004844f0982) (w 0x13c42778019000a 0x260018007001a 0x1b82006c2c90869 0xddc32c80cf09ae)) (q (w 0xc541298257001a 0x5dc03885af01e2 0x204c3fb880e801b 0x95c129400f8226) (w 0x61c00782f5008a 0x13c434b848d001a 0x179c000800709de 0x5dc002800900c6)))) (q (w 0x633a80190006 0x19403885af002d 0x4005805102ee 0x19c02c400389de) (w 0x1800100a2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h56 h57 h59 h61 h67 h69 h73 h95 h96 h97 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u33 := (R u81 Z3991 81)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have good : Claims4 f s2520091 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1496 u89 89) u95 95) u125 125),Z2370,Z3858⟩,⟨Z532,(R u34 Z1811 34),(R u56 Z2756 56),Z3971⟩,⟨(R u32 Z791 32),Z2020,Z3327,(R u32 Z791 32)⟩,⟨(R u32 Z1187 32),Z2230,Z3649,(R u32 Z1187 32)⟩⟩,⟨⟨Z288,Z1536,(R Z2456 u64 64),Z3883⟩,⟨Z621,Z1872,(R u57 Z2922 57),(R u81 Z4016 81)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u57 Z2070 57),Z3465,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u57 Z1251 57),Z2256,Z3721,(R u57 Z1251 57)⟩⟩,⟨⟨Z336,(R (R u32 Z1628 32) u64 64),(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨(R (R Z669 u69 69) u73 73),(R u34 Z1917 34),(R (R (R Z3013 u90 90) u114 114) u121 121),Z4056⟩,⟨Z1025,(R u98 Z2145 98),Z3536,Z1025⟩,⟨(R Z1364 u59 59),Z2309,Z3763,(R Z1364 u59 59)⟩⟩,⟨⟨Z469,Z1765,(R Z2671 u50 50),Z3944⟩,⟨Z752,(R Z1983 u55 55),(R (R Z3198 u61 61) u64 64),Z4123⟩,⟨Z1129,(R Z2195 u59 59),Z3596,Z1129⟩,⟨Z1418,Z2341,Z3813,Z1418⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1500,(R u63 Z2390 63),Z3862⟩,⟨Z557,(R u98 Z1828 98),(R u56 Z2768 56),Z3979⟩,⟨Z795,(R u56 Z2031 56),Z3335,Z795⟩,⟨(R u56 Z1192 56),Z2236,Z3670,(R u56 Z1192 56)⟩⟩,⟨⟨Z302,(R u63 (R u32 Z1560 32) 63),(R u128 Z2473 128),Z3895⟩,⟨Z631,Z1880,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4034⟩,⟨Z934,(R Z2086 u33 33),Z3491,Z934⟩,⟨(R u18 Z1293 18),Z2262,Z3735,(R u18 Z1293 18)⟩⟩,⟨⟨Z392,(R (R u32 Z1632 32) u64 64),(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123),(R u81 Z3921 81)⟩,⟨Z719,(R u98 Z1936 98),Z3087,Z4064⟩,⟨Z1039,(R u98 Z2154 98),Z3553,Z1039⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3784,(R (R (R Z1390 u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z512,Z1777,Z2719,Z3951⟩,⟨(R (R Z773 u95 95) u111 111),Z1991,(R u63 Z3246 63),Z4131⟩,⟨Z1141,Z2205,Z3615,Z1141⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z2345,Z3828,(R (R (R Z1446 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u32 Z1504 32),(R u63 Z2398 63),Z3873⟩,⟨Z565,(R u98 Z1838 98),(R u56 Z2875 56),(R u81 Z3986 81)⟩,⟨Z805,Z2042,Z3382,Z805⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2242,Z3688,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z315,(R u63 Z1569 63),(R u128 Z2480 128),Z3900⟩,⟨Z639,(R (R Z1900 u69 69) u97 97),(R u57 Z2968 57),Z4041⟩,⟨(R Z940 u17 17),(R (R (R Z2116 u73 73) u97 97) u121 121),Z3498,(R Z940 u17 17)⟩,⟨(R u18 Z1303 18),Z2278,Z3742,(R u18 Z1303 18)⟩⟩,⟨⟨Z404,(R u98 Z1736 98),Z2647,Z3930⟩,⟨Z726,(R u98 Z1943 98),(R (R Z3094 u59 59) u64 64),Z4108⟩,⟨(R Z1048 u17 17),Z2171,Z3572,(R Z1048 u17 17)⟩,⟨(R u32 Z1395 32),Z2329,Z3792,(R u32 Z1395 32)⟩⟩,⟨⟨Z521,(R (R Z1794 u67 67) u97 97),(R (R Z2726 u55 55) u61 61),Z3959⟩,⟨Z777,(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),Z4139⟩,⟨(R Z1155 u55 55),(R Z2220 u123 123),Z3620,(R Z1155 u55 55)⟩,⟨Z1455,Z2356,Z3832,Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u32 Z1513 32),Z2435,Z3879⟩,⟨Z616,Z1860,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u81 Z4000 81)⟩,⟨Z812,Z2055,Z3446,Z812⟩,⟨Z1241,Z2252,Z3704,Z1241⟩⟩,⟨⟨Z322,(R u32 Z1617 32),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3908⟩,⟨Z648,(R u34 Z1906 34),Z2977,Z4049⟩,⟨(R u18 Z981 18),(R u34 Z2128 34),Z3517,(R u18 Z981 18)⟩,⟨Z1343,(R Z2299 u61 61),Z3758,Z1343⟩⟩,⟨⟨(R u1 Z421 1),Z1751,Z2655,Z3938⟩,⟨Z748,Z1965,Z3177,Z4114⟩,⟨(R u18 Z1087 18),Z2183,Z3587,(R u18 Z1087 18)⟩,⟨(R u32 Z1406 32),Z2333,Z3801,(R u32 Z1406 32)⟩⟩,⟨⟨Z528,(R u34 Z1800 34),(R (R (R Z2750 u85 85) u119 119) u125 125),Z3964⟩,⟨Z786,(R u56 Z2014 56),Z3319,Z4157⟩,⟨(R (R (R Z1180 u83 83) u95 95) u119 119),Z2224,Z3639,(R (R (R Z1180 u83 83) u95 95) u119 119)⟩,⟨(R Z1470 u61 61),Z2362,Z3847,(R Z1470 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R Z1497 u85 85) u95 95) u125 125),Z2380,Z3859⟩,⟨Z544,(R u34 Z1813 34),(R u56 Z2757 56),Z3972⟩,⟨Z792,(R u56 Z2021 56),Z3328,Z792⟩,⟨(R u56 Z1189 56),Z2231,Z3651,(R u56 Z1189 56)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z2458 u64 64),Z3884⟩,⟨Z622,(R Z1874 u33 33),(R u57 Z2932 57),Z4024⟩,⟨Z922,(R u57 Z2076 57),Z3467,Z922⟩,⟨(R u57 Z1254 57),Z2257,Z3722,(R u57 Z1254 57)⟩⟩,⟨⟨Z346,(R (R u32 Z1629 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨Z671,(R u34 Z1918 34),Z3071,Z4059⟩,⟨Z1027,(R u98 Z2148 98),Z3538,Z1027⟩,⟨(R Z1366 u59 59),Z2311,Z3765,(R Z1366 u59 59)⟩⟩,⟨⟨Z471,Z1766,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3945⟩,⟨Z755,(R Z1984 u55 55),(R (R Z3199 u61 61) u64 64),Z4124⟩,⟨Z1130,(R Z2196 u59 59),Z3602,Z1130⟩,⟨Z1430,Z2342,Z3817,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1501 32),(R u63 Z2392 63),Z3864⟩,⟨(R (R Z560 u67 67) u73 73),(R u98 Z1829 98),(R Z2778 u50 50),Z3980⟩,⟨(R u32 Z796 32),Z2033,Z3337,(R u32 Z796 32)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2239,Z3680,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z308,(R u63 (R u32 Z1562 32) 63),(R u128 Z2475 128),Z3896⟩,⟨Z632,Z1881,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4038⟩,⟨Z935,Z2091,Z3493,Z935⟩,⟨(R u18 Z1297 18),Z2267,Z3737,(R u18 Z1297 18)⟩⟩,⟨⟨Z401,(R u34 Z1719 34),(R (R (R Z2644 u83 83) u113 113) u123 123),Z3923⟩,⟨Z720,(R u98 Z1937 98),Z3091,Z4103⟩,⟨Z1043,(R u98 Z2161 98),Z3559,Z1043⟩,⟨(R (R (R Z1392 u83 83) u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3786,(R (R (R Z1392 u83 83) u95 95) u123 123)⟩⟩,⟨⟨Z513,Z1778,(R (R Z2721 u55 55) u61 61),Z3952⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2005 u111 111) u119 119),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4132⟩,⟨(R Z1151 u55 55),Z2211,Z3616,(R Z1151 u55 55)⟩,⟨Z1447,Z2351,Z3829,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z1509,(R u63 Z2399 63),Z3874⟩,⟨Z584,Z1852,(R u56 Z2878 56),(R u81 Z3994 81)⟩,⟨Z807,Z2044,Z3384,Z807⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z2243,Z3691,(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩⟩,⟨⟨Z317,(R u63 Z1571 63),(R u128 Z2481 128),Z3901⟩,⟨Z640,(R (R Z1901 u69 69) u97 97),(R u57 Z2969 57),Z4044⟩,⟨(R Z941 u17 17),Z2117,Z3500,(R Z941 u17 17)⟩,⟨(R u18 Z1306 18),Z2281,Z3745,(R u18 Z1306 18)⟩⟩,⟨⟨Z405,(R u98 Z1739 98),(R u56 Z2652 56),Z3931⟩,⟨Z729,Z1958,(R (R Z3096 u59 59) u64 64),Z4109⟩,⟨(R u18 Z1077 18),Z2175,Z3574,(R u18 Z1077 18)⟩,⟨(R u32 Z1399 32),Z2330,Z3794,(R u32 Z1399 32)⟩⟩,⟨⟨Z522,(R (R Z1795 u67 67) u97 97),(R (R (R Z2747 u113 113) u119 119) u125 125),Z3960⟩,⟨(R u32 Z780 32),(R (R Z2010 u111 111) u119 119),(R u128 (R (R Z3316 u96 96) u120 120) 128),Z4140⟩,⟨(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3632,(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119)⟩,⟨Z1464,Z2357,Z3833,Z1464⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u32 Z1515 32),Z2446,Z3880⟩,⟨Z618,Z1866,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u81 Z4006 81)⟩,⟨Z816,Z2064,Z3456,Z816⟩,⟨(R u57 Z1242 57),Z2253,Z3706,(R u57 Z1242 57)⟩⟩,⟨⟨Z323,(R u32 Z1618 32),Z2594,Z3909⟩,⟨Z654,(R u34 Z1910 34),Z2978,Z4053⟩,⟨(R u18 Z983 18),(R u34 Z2131 34),Z3521,(R u18 Z983 18)⟩,⟨Z1344,(R Z2300 u61 61),Z3759,Z1344⟩⟩,⟨⟨(R u1 Z423 1),Z1752,Z2656,Z3939⟩,⟨Z749,Z1971,Z3194,Z4118⟩,⟨(R u18 Z1088 18),Z2185,Z3589,(R u18 Z1088 18)⟩,⟨(R u32 Z1407 32),Z2335,Z3803,(R u32 Z1407 32)⟩⟩,⟨⟨Z529,(R u34 Z1801 34),(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),Z3965⟩,⟨(R u32 Z787 32),Z2016,Z3321,Z4160⟩,⟨(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),Z2226,Z3641,(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R Z1471 u61 61),Z2364,Z3848,(R Z1471 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R (R Z1498 u85 85) u89 89) u125 125),(R u63 Z2385 63),Z3860⟩,⟨Z545,(R u98 Z1826 98),Z2762,Z3975⟩,⟨(R u32 Z793 32),(R u56 Z2025 56),Z3331,(R u32 Z793 32)⟩,⟨(R u32 Z1190 32),Z2233,Z3663,(R u32 Z1190 32)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z2459 u64 64),Z3885⟩,⟨Z628,(R Z1875 u33 33),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4032⟩,⟨Z924,Z2077,Z3488,Z924⟩,⟨(R Z1256 u17 17),Z2258,Z3726,(R Z1256 u17 17)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R u32 Z1630 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z694,(R u34 Z1922 34),Z3085,Z4060⟩,⟨Z1032,(R u98 Z2151 98),Z3540,Z1032⟩,⟨(R Z1367 u59 59),Z2320,Z3773,(R Z1367 u59 59)⟩⟩,⟨⟨Z498,(R Z1768 u33 33),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3949⟩,⟨Z761,Z1985,(R (R Z3200 u61 61) u64 64),Z4127⟩,⟨Z1132,Z2198,Z3613,Z1132⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z2343,Z3823,(R (R (R Z1441 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨Z158,(R u32 Z1502 32),(R u63 Z2394 63),Z3866⟩,⟨(R (R Z562 u67 67) u73 73),(R u98 Z1836 98),(R (R (R Z2805 u86 86) u114 114) u120 120),(R u81 Z3982 81)⟩,⟨(R u32 Z797 32),Z2039,Z3339,(R u32 Z797 32)⟩,⟨(R u32 Z1199 32),Z2240,Z3684,(R u32 Z1199 32)⟩⟩,⟨⟨Z310,(R u63 (R u32 Z1563 32) 63),(R u128 Z2477 128),Z3897⟩,⟨Z633,Z1886,Z2965,Z4039⟩,⟨Z937,(R (R (R Z2114 u73 73) u97 97) u121 121),Z3495,Z937⟩,⟨(R u18 Z1299 18),Z2276,Z3738,(R u18 Z1299 18)⟩⟩,⟨⟨Z402,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2645 u83 83) u119 119) u123 123),Z3924⟩,⟨Z724,(R u98 Z1938 98),(R (R Z3092 u59 59) u64 64),Z4104⟩,⟨(R Z1044 u17 17),Z2166,Z3560,(R Z1044 u17 17)⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R Z2327 u125 125),Z3787,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z516,Z1780,(R (R Z2722 u55 55) u61 61),Z3955⟩,⟨(R (R Z775 u95 95) u111 111),(R Z2006 u111 111),(R u128 (R u127 Z3291 127) 128),Z4135⟩,⟨(R Z1153 u55 55),(R (R Z2217 u111 111) u123 123),Z3617,(R Z1153 u55 55)⟩,⟨Z1452,Z2354,Z3830,Z1452⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1510,(R u63 Z2401 63),Z3875⟩,⟨Z613,Z1854,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u81 Z3996 81)⟩,⟨Z808,Z2046,Z3385,Z808⟩,⟨Z1236,Z2247,Z3696,Z1236⟩⟩,⟨⟨Z318,(R u63 Z1572 63),(R Z2483 u111 111),Z3902⟩,⟨Z643,(R (R Z1903 u69 69) u97 97),(R u57 Z2971 57),Z4045⟩,⟨(R u18 Z971 18),(R u34 Z2122 34),Z3505,(R u18 Z971 18)⟩,⟨Z1311,Z2285,Z3749,Z1311⟩⟩,⟨⟨(R u1 Z417 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u56 Z2653 56),Z3934⟩,⟨Z735,Z1960,(R u128 Z3115 128),Z4112⟩,⟨(R u18 Z1081 18),Z2177,Z3575,(R u18 Z1081 18)⟩,⟨(R u32 Z1400 32),Z2331,Z3799,(R u32 Z1400 32)⟩⟩,⟨⟨Z524,(R (R Z1796 u67 67) u97 97),(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),(R u81 Z3962 81)⟩,⟨(R u32 Z783 32),Z2011,Z3317,Z4153⟩,⟨(R (R (R Z1178 u83 83) u85 85) u119 119),(R (R Z2222 u111 111) u123 123),Z3633,(R (R (R Z1178 u83 83) u85 85) u119 119)⟩,⟨Z1468,Z2358,Z3835,Z1468⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u32 Z1516 32),Z2448,Z3881⟩,⟨Z619,Z1867,(R u57 Z2920 57),(R u81 Z4008 81)⟩,⟨Z821,Z2065,Z3460,Z821⟩,⟨Z1247,Z2254,Z3718,Z1247⟩⟩,⟨⟨Z334,(R u32 Z1620 32),Z2598,Z3912⟩,⟨Z660,(R u34 Z1911 34),Z2981,Z4054⟩,⟨(R u18 Z985 18),(R u34 Z2132 34),Z3524,(R u18 Z985 18)⟩,⟨Z1349,(R Z2302 u61 61),Z3760,Z1349⟩⟩,⟨⟨(R u1 Z424 1),Z1763,(R u56 Z2664 56),Z3940⟩,⟨Z750,(R Z1979 u55 55),Z3195,Z4119⟩,⟨(R u18 Z1089 18),(R Z2191 u59 59),Z3591,(R u18 Z1089 18)⟩,⟨(R u32 Z1412 32),Z2337,Z3805,(R u32 Z1412 32)⟩⟩,⟨⟨Z530,(R u34 Z1802 34),Z2753,Z3969⟩,⟨(R u32 Z789 32),(R u56 Z2017 56),Z3323,Z4161⟩,⟨Z1182,Z2228,Z3642,Z1182⟩,⟨(R Z1473 u61 61),Z2365,Z3849,(R Z1473 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R u63 Z2388 63),Z3861⟩,⟨Z548,(R u98 Z1827 98),(R u56 Z2767 56),Z3976⟩,⟨(R u32 Z794 32),(R u56 Z2028 56),Z3333,(R u32 Z794 32)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2235,Z3665,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z300,(R u63 (R u32 Z1557 32) 63),(R Z2460 u64 64),Z3886⟩,⟨Z630,(R Z1877 u33 33),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4033⟩,⟨Z926,(R u57 Z2080 57),Z3489,Z926⟩,⟨(R u18 Z1290 18),Z2259,Z3733,(R u18 Z1290 18)⟩⟩,⟨⟨Z386,(R (R u32 Z1631 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨Z695,(R u98 Z1932 98),Z3086,Z4063⟩,⟨Z1038,(R u98 Z2152 98),Z3543,Z1038⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3774,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u90 90),(R Z1769 u33 33),Z2700,Z3950⟩,⟨(R Z772 u111 111),Z1988,(R (R Z3201 u61 61) u64 64),Z4128⟩,⟨Z1135,Z2200,Z3614,Z1135⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z2344,Z3826,(R (R (R Z1442 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨Z185,(R u32 Z1503 32),(R u63 Z2396 63),Z3868⟩,⟨(R (R Z564 u67 67) u73 73),(R u98 Z1837 98),(R u56 Z2872 56),(R u81 Z3984 81)⟩,⟨Z804,Z2041,Z3341,Z804⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2241,Z3686,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z314,(R u63 Z1566 63),(R u128 Z2478 128),(R u81 Z3899 81)⟩,⟨Z634,Z1892,(R u57 Z2966 57),Z4040⟩,⟨(R Z938 u17 17),(R (R (R Z2115 u73 73) u97 97) u121 121),Z3496,(R Z938 u17 17)⟩,⟨(R u18 Z1302 18),Z2277,Z3739,(R u18 Z1302 18)⟩⟩,⟨⟨Z403,(R u98 Z1735 98),(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123),Z3928⟩,⟨Z725,(R u98 Z1942 98),(R (R Z3093 u59 59) u64 64),Z4105⟩,⟨(R Z1046 u17 17),Z2170,Z3564,(R Z1046 u17 17)⟩,⟨Z1394,(R (R Z2328 u111 111) u125 125),Z3789,Z1394⟩⟩,⟨⟨Z518,Z1789,(R (R Z2724 u55 55) u61 61),Z3956⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3293 127) 128),Z4136⟩,⟨(R Z1154 u55 55),(R (R Z2219 u111 111) u123 123),Z3619,(R Z1154 u55 55)⟩,⟨Z1453,Z2355,Z3831,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u32 Z1512 32),(R u63 Z2402 63),Z3876⟩,⟨Z614,Z1855,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u81 Z3998 81)⟩,⟨Z810,Z2052,Z3445,Z810⟩,⟨(R u57 Z1239 57),Z2250,Z3697,(R u57 Z1239 57)⟩⟩,⟨⟨Z320,(R u63 Z1573 63),(R u57 Z2499 57),Z3906⟩,⟨Z647,Z1905,(R u57 Z2972 57),Z4048⟩,⟨(R u18 Z972 18),(R u34 Z2125 34),Z3510,(R u18 Z972 18)⟩,⟨Z1341,(R Z2297 u61 61),Z3756,Z1341⟩⟩,⟨⟨(R u1 Z420 1),Z1746,(R u56 Z2654 56),Z3935⟩,⟨Z747,Z1962,(R Z3121 u123 123),Z4113⟩,⟨(R u18 Z1083 18),Z2179,Z3579,(R u18 Z1083 18)⟩,⟨(R u32 Z1401 32),Z2332,Z3800,(R u32 Z1401 32)⟩⟩,⟨⟨Z525,Z1799,(R (R (R Z2749 u85 85) u113 113) u119 119),Z3963⟩,⟨(R u32 Z785 32),Z2013,Z3318,Z4156⟩,⟨(R (R (R Z1179 u85 85) u95 95) u119 119),Z2223,Z3635,(R (R (R Z1179 u85 85) u95 95) u119 119)⟩,⟨(R Z1469 u61 61),Z2359,Z3837,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1525,Z2453,Z3882⟩,⟨Z620,Z1868,(R u57 Z2921 57),(R u81 Z4014 81)⟩,⟨(R u18 Z890 18),(R u57 Z2067 57),Z3462,(R u18 Z890 18)⟩,⟨(R u57 Z1248 57),Z2255,Z3719,(R u57 Z1248 57)⟩⟩,⟨⟨Z335,(R u32 Z1623 32),Z2610,Z3913⟩,⟨(R (R Z665 u69 69) u73 73),(R u34 Z1916 34),(R Z2991 u50 50),Z4055⟩,⟨Z995,(R u34 Z2134 34),Z3525,Z995⟩,⟨(R Z1363 u59 59),Z2307,Z3762,(R Z1363 u59 59)⟩⟩,⟨⟨(R u1 Z426 1),Z1764,(R u56 Z2665 56),(R u81 Z3942 81)⟩,⟨Z751,(R Z1982 u55 55),Z3197,Z4122⟩,⟨(R u18 Z1094 18),(R Z2193 u59 59),Z3594,(R u18 Z1094 18)⟩,⟨(R u32 Z1413 32),Z2339,Z3806,(R u32 Z1413 32)⟩⟩,⟨⟨Z531,(R u34 Z1810 34),(R u56 Z2755 56),Z3970⟩,⟨Z790,(R u56 Z2019 56),Z3325,Z4167⟩,⟨(R u32 Z1184 32),Z2229,Z3644,(R u32 Z1184 32)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z2368,Z3854,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
