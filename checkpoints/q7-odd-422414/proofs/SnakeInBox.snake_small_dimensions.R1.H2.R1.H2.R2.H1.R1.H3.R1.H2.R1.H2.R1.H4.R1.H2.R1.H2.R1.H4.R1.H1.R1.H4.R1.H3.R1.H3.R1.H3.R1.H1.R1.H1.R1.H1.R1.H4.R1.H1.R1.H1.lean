import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2067758 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 131953073193006) (lf 286731) (lf 286731)) (lf 6715398561535624495238) (lf 1876173) (lf 62129454063665)) (node (node (lf 112711552966797) (lf 827488) (lf 112711552966797) (lf 112711552966797)) (lf 26941189349391) (lf 44535523106831) (lf 1139544861982818492)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 66526963769429) (lf 3309923)) (node (lf 414364153013288980) (lf 103366643826858) (lf 66528037642343) (lf 10469769244))) (node (node (node (lf 2617368583) (lf 105565599039546) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 5973286983) (lf 7785431122)) (node (node (lf 43433863536647) (lf 16913309820) (lf 43433863536647) (lf 43433863536647)) (lf 96218677297294) (lf 53331750363153) (lf 3162395)) (node (lf 47830836371463) (lf 16443220149) (lf 1810525) (lf 83572547584016)) (node (lf 88521223381137) (lf 35738221912093) (lf 136905372803241) (lf 704542))) (node (node (node (lf 22541129293831) (lf 12885729344) (lf 22541129293831) (lf 22541129293831)) (lf 96218878664843) (lf 8560262142083443769480) (lf 1117027413064843444)) (node (lf 360314359609671688) (lf 97318524526737) (lf 6241820755) (lf 3244331)) (node (lf 119307280507017) (lf 100617260679318) (lf 53332488683600) (lf 128652524994576)) (node (lf 434221) (lf 106115557073053) (lf 129207851638955) (lf 12886237248))) (node (node (node (lf 9597722763) (lf 786510) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 5436448781) (lf 68727329366109)) (node (lf 1204243) (lf 8855301943827497320616) (lf 48934106488855) (lf 3162439)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 1941733) (lf 15369175064)) (node (lf 30239724199943) (lf 4362534960) (lf 110016824881924623227781164) (lf 16107462768)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 47834058006599) (lf 62129386946608)) (node (node (lf 17043571204107) (lf 16107044960) (lf 17043571204107) (lf 17043571204107)) (lf 26391433527334) (lf 43985767284750) (lf 3227907)) (node (lf 954862087519248530) (lf 1482805) (lf 66526963769369) (lf 3309929)) (node (lf 121508719763613) (lf 1548349) (lf 66527500754985) (lf 128653330300956))) (node (node (node (lf 4765048839) (lf 12483035194) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 5436416009) (lf 2007157)) (node (node (lf 96216999387275) (lf 138553901154406) (lf 96216999387275) (lf 96216999387275)) (lf 62125695688745) (lf 132505178546321) (lf 3326235)) (node (lf 84023517546404981246148614) (lf 31339772796967) (lf 53332555702301) (lf 10939924496)) (node (lf 88521156264080) (lf 95509714830349899516968988) (lf 9150666052578913616040) (lf 15435874334))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 102816082649227) (lf 12175202411205714526218) (lf 66527500640313)) (node (lf 88520417992841) (lf 132503030849705) (lf 7852499029) (lf 3178809)) (node (lf 720660063086346376) (lf 35737953558569) (lf 1859683) (lf 85772107743256)) (node (lf 1482915) (lf 139100905906333) (lf 129207784521898) (lf 704547))) (node (node (node (lf 10403045515) (lf 15704342606) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 14832738507) (lf 68727262249052)) (node (lf 3422773267) (lf 8855301943827363070096) (lf 48384350666774) (lf 3260747)) (node (lf 10404224882845061103626) (lf 33539064487963) (lf 57731273252903) (lf 136349643374616)) (node (lf 88858040197222780681601030) (lf 12953551008) (lf 139104127639757) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 12214599734) (lf 1335443) (lf 1335443)) (lf 7046766631) (lf 47834057990151) (lf 132506789224625)) (node (node (lf 25840603766799) (lf 15436914790) (lf 25840603766799) (lf 25840603766799)) (lf 97318524510375) (lf 62127843434573) (lf 3350935)) (node (lf 17044108140551) (lf 3825639445) (lf 136354006204616) (lf 3309933)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 108807751456828358694338600) (lf 286750))) (node (node (node (lf 13355786375) (lf 128655343566906) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 14564270279) (lf 8389566549)) (node (node (lf 95667176464522) (lf 136355548954736) (lf 95667176464522) (lf 95667176464522)) (lf 35737416605713) (lf 131955422724240) (lf 3260709)) (node (lf 100065692762246) (lf 30790016974886) (lf 16980353237) (lf 105562780467216)) (node (lf 319523) (lf 139101174472891) (lf 58830516477995) (lf 16912449566))) (node (node (node (lf 1006739467) (lf 704579) (lf 1006739467) (lf 1006739467)) (lf 6862972516324592599178) (lf 15772246155) (lf 66527433523256)) (node (lf 114909770817677) (lf 106114751766673) (lf 14832836821) (lf 3277117)) (node (lf 972865490711134344) (lf 66524279136297) (lf 128658163130530) (lf 95667712540696)) (node (lf 1482925) (lf 9298023808194401632412) (lf 62129722712109) (lf 1876003))) (node (node (node (lf 13624369291) (lf 786518) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 15906513101) (lf 139104664527069)) (node (lf 12013707411) (lf 32439284424723) (lf 66526426882133) (lf 3227987)) (node (lf 10537361547) (lf 32989308665882) (lf 56631426072614) (lf 10940022812)) (node (lf 96218610196615) (lf 614467) (lf 132507057627309) (lf 11677491246)))) (node (node (node (node (lf 1543577607) (lf 128655075131446) (lf 1543577607) (lf 1543577607)) (lf 7046897705) (lf 15436677319) (lf 132506722107568)) (node (node (lf 43432789794827) (lf 16108003440) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 62127843434513) (lf 3244303)) (node (lf 30238650327059) (lf 12685058227) (lf 1810635) (lf 3342709)) (node (lf 2080587798) (lf 68723570860077) (lf 132506789404841) (lf 12482723870))) (node (node (node (lf 11208417415) (lf 12885450816) (lf 11208417415) (lf 11208417415)) (lf 90067113590792198824411146) (lf 15638077641) (lf 139104933028021)) (node (lf 44533509398543) (lf 62125695639569) (lf 12470386349580669698066) (lf 3211559)) (node (lf 396347555212083208) (lf 100617327796375) (lf 16980353181) (lf 9664462864)) (node (lf 1368227) (lf 139100906021037) (lf 58830449360938) (lf 12215148598))) (node (node (node (lf 5033287691) (lf 16107044931) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 6241755211) (lf 16712106200)) (node (lf 7674638247921714299016) (lf 132504104607913) (lf 16443416725) (lf 3227973)) (node (lf 17044376608779) (lf 35737953443865) (lf 893029) (lf 10201186328)) (node (lf 1368103) (lf 35738222010417) (lf 68727060930605) (lf 15436374118))) (node (node (node (lf 112709673787531) (lf 15704342614) (lf 112709673787531) (lf 112709673787531)) (lf 15906349229) (lf 15906480269) (lf 139104597410012)) (node (lf 12013756563) (lf 102816619602099) (lf 53332287348761) (lf 3211609)) (node (lf 1286173) (lf 103916399648923) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 100617059360903) (lf 1679561) (lf 9298240007367613317292) (lf 11677769774))))) (node (node (node (node (node (lf 286739) (lf 136351119769646) (lf 286739) (lf 286739)) (lf 8486322024707362447522) (lf 1876181) (lf 62129655578704)) (node (node (lf 918828891648401546) (lf 1876064) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 43435743043599) (lf 3162371)) (node (lf 99516339658901) (lf 837769598330101922) (lf 53332287332377) (lf 3342691)) (node (lf 414364153013288972) (lf 103366643826842) (lf 62129454243913) (lf 10469810204))) (node (node (node (lf 4764852231) (lf 12482797626) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 7047028807) (lf 7785431090)) (node (node (lf 43433863667727) (lf 128658296356966) (lf 43433863667727) (lf 43433863667727)) (lf 1450033) (lf 62128917192721) (lf 3244315)) (node (lf 47832447049751) (lf 16443154581) (lf 68725987057749) (lf 85771570872336)) (node (lf 106113677893785) (lf 68723839311917) (lf 136904835670185) (lf 786462))) (node (node (node (lf 9740205152083120300038) (lf 15369502784) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129204361732267) (lf 1663051) (lf 1135041811574325428)) (node (lf 360314359609655304) (lf 132503030849709) (lf 7852433491) (lf 3309867)) (node (lf 119307817394325) (lf 35737953558581) (lf 6510313560) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 139101174472877) (lf 129758144512202) (lf 1335363))) (node (node (node (lf 10403029131) (lf 827470) (lf 10403029131) (lf 10403029131)) (lf 3288702989) (lf 7315628109) (lf 68727329366077)) (node (lf 1812111379) (lf 8855234388183685070992) (lf 47834326425623) (lf 3342663)) (node (lf 32437673615371) (lf 94300641436780481642561560) (lf 2007269) (lf 126454038577176)) (node (lf 56628540203047) (lf 106115557105825) (lf 139104396091627) (lf 16643981347)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 56630151028807) (lf 132507057856721)) (node (node (lf 43431850270731) (lf 16643981408) (lf 43431850270731) (lf 43431850270731)) (lf 26391433527310) (lf 43435675926542) (lf 3260675)) (node (lf 1237015) (lf 3825639475) (lf 103972048106303450790821912) (lf 3342697)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 66528037642313) (lf 131951865233436))) (node (node (node (lf 9597689991) (lf 12483076154) (lf 9597689991) (lf 9597689991)) (lf 32438747504683) (lf 7047159881) (lf 8389599349)) (node (node (lf 96216999387271) (lf 131957099724906) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622097) (lf 131955422757064) (lf 3178789)) (node (lf 100615582834835) (lf 31339772796951) (lf 68725987057693) (lf 95667175669776)) (node (lf 105563922071704) (lf 106115557187765) (lf 1925227) (lf 15704342558))) (node (node (node (lf 110511187435657) (lf 136352327729216) (lf 110511187435657) (lf 110511187435657)) (lf 129205167055019) (lf 12175328511995280900106) (lf 66528238960728)) (node (lf 114908697059465) (lf 106114751783057) (lf 6241820693) (lf 3211577)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 7181492323) (lf 10200793112)) (node (lf 1417385) (lf 7084401006900703232156) (lf 1941613) (lf 1335382))) (node (node (node (lf 11476787339) (lf 16107044942) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 15906480331) (lf 68727262249020)) (node (lf 5570256915) (lf 1466419) (lf 47834259308566) (lf 3342667)) (node (lf 102814874558611) (lf 33539064422427) (lf 57181517660230) (lf 138548666662936)) (node (lf 88859811084653856798556166) (lf 106115489988768) (lf 139104127639725) (lf 100067235512366)))) (node (node (node (node (lf 89070240874630) (lf 12214640694) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 56630687883271) (lf 132506990739664)) (node (node (lf 43432789811215) (lf 15704342629) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510351) (lf 53331750412361) (lf 3211529)) (node (lf 30238650343447) (lf 7852204085) (lf 119311240331416) (lf 3342701)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 108807751488355205353373736) (lf 1335326))) (node (node (node (lf 10134610055) (lf 131953878499386) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 15638012103) (lf 8389566517)) (node (node (lf 95667176464518) (lf 138554572243056) (lf 95667176464518) (lf 95667176464518)) (lf 62126769446957) (lf 1728595) (lf 3309861)) (node (lf 1253401) (lf 30790016974870) (lf 14832803997) (lf 9664225296)) (node (lf 352291) (lf 103916399665309) (lf 59380809351242) (lf 11677319203))) (node (node (node (lf 1812045835) (lf 786499) (lf 1812045835) (lf 1812045835)) (lf 8633859947400709554314) (lf 128656552321162) (lf 136905641238745)) (node (lf 114910844559501) (lf 132504104607917) (lf 16443449557) (lf 3350935)) (node (lf 972865490711117960) (lf 66524279136281) (lf 1876069) (lf 100065759117336)) (node (lf 1876141) (lf 9298010295745849426076) (lf 68726792478797) (lf 1335397))) (node (node (node (lf 13624500363) (lf 827478) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 14027432077) (lf 139104664527037)) (node (lf 10403111059) (lf 3959873587) (lf 48934106603545) (lf 3277139)) (node (lf 12550643867) (lf 32989308600346) (lf 128108608643239) (lf 95667980976156)) (node (lf 127005338443943) (lf 680003) (lf 139104127393965) (lf 11677581358)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 11879653543) (lf 13423403142) (lf 1085497268139327664)) (node (node (lf 43433863536651) (lf 16643981413) (lf 43433863536651) (lf 43433863536651)) (lf 96768768688294) (lf 62128917192781) (lf 3326223)) (node (lf 47830836371475) (lf 12148170901) (lf 1810587) (lf 3252619)) (node (lf 2080587790) (lf 68723570860061) (lf 136904835915977) (lf 12885426206))) (node (node (node (lf 13355901063) (lf 12885540928) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 14027399305) (lf 136905641074869)) (node (lf 216182128902242312) (lf 62126769446929) (lf 14295916691) (lf 3309863)) (node (lf 88520954929301) (lf 12282380454) (lf 139103053717661) (lf 9664503824)) (node (lf 1400995) (lf 139100906021021) (lf 130307900334283) (lf 12482723875))) (node (node (node (lf 2885902347) (lf 16643981379) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 7315497035) (lf 16712007896)) (node (lf 7674638256168252850316) (lf 132503030800529) (lf 9003002018649834406036) (lf 3260741)) (node (lf 32437673631771) (lf 66524816023593) (lf 958565) (lf 10201251864)) (node (lf 30239724216359) (lf 35738154893360) (lf 68726792233005) (lf 15704342563))) (node (node (node (lf 112710479093899) (lf 16107044950) (lf 112710479093899) (lf 112710479093899)) (lf 15906218125) (lf 8707854109071898132620) (lf 139104597409980)) (node (lf 14161436819) (lf 100617462112403) (lf 66526426882121) (lf 3244381)) (node (lf 51129237069837) (lf 103916399583387) (lf 127558852591782) (lf 10469531676)) (node (lf 127005875364007) (lf 1745097) (lf 1974385) (lf 15369355310))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550143057966) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 125358554317000) (lf 62129655578672)) (node (node (lf 918828892453707914) (lf 15435874400) (lf 918828892453707914) (lf 918828892453707914)) (lf 25841409253391) (lf 43985767317574) (lf 3187075)) (node (lf 117108525703317) (lf 819754100241744018) (lf 66526963769417) (lf 3178857)) (node (lf 103914654638235) (lf 103366643761306) (lf 62129454243881) (lf 15369207836))) (node (node (node (lf 2617434119) (lf 12482887738) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 5973352521) (lf 7785300018)) (node (node (lf 81605370651179753903570950) (lf 131956831289446) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 35737416622125) (lf 101553901283135817486237712) (lf 3277083)) (node (lf 47832446984199) (lf 1098981675319574676) (lf 53332555767837) (lf 9663922192)) (node (lf 106113677893777) (lf 68723839311901) (lf 8855486620552901755048) (lf 827422))) (node (node (node (lf 9740205152083657170950) (lf 126456722931776) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102815948431499) (lf 58829174317131) (lf 2039929)) (node (lf 79724190736521) (lf 106114751783081) (lf 6241853525) (lf 3326251)) (node (lf 119307280490633) (lf 31339772813337) (lf 6510313552) (lf 136349106503696)) (node (lf 1384611) (lf 139101174472861) (lf 129758144512170) (lf 639011))) (node (node (node (lf 11476770955) (lf 1876046) (lf 11476770955) (lf 11476770955)) (lf 7315267629) (lf 6241755149) (lf 68727329235005)) (node (lf 1812127763) (lf 8855301943827497320592) (lf 48384350765126) (lf 3162443)) (node (lf 10404098780955983101962) (lf 1531963) (lf 1892455) (lf 128653061865496)) (node (lf 56628003266567) (lf 106115489988768) (lf 132507057873101) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 12214452278) (lf 1204363) (lf 1204363)) (lf 3288670247) (lf 56630687899719) (lf 132507057856689)) (node (node (lf 17043571204103) (lf 16912449632) (lf 17043571204103) (lf 17043571204103)) (lf 26391433494542) (lf 1712209) (lf 3293443)) (node (lf 17044108140563) (lf 4094074931) (lf 136903762026649) (lf 3178861)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 66528037642281) (lf 136349911810076))) (node (node (node (lf 10134560903) (lf 15369453626) (lf 10134560903) (lf 10134560903)) (lf 58827026571307) (lf 5973286921) (lf 8121131093)) (node (node (lf 783705509597364358) (lf 136355146301546) (lf 783705509597364358) (lf 783705509597364358)) (lf 62126769446959) (lf 114912656949392) (lf 3195173)) (node (lf 100615582834823) (lf 31339772698647) (lf 68725718556701) (lf 100065222246416)) (node (lf 105563922071696) (lf 106115557187757) (lf 59930565173291) (lf 16107044894))) (node (node (node (lf 900812294115631238) (lf 138551351017536) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 15772262603) (lf 66528238960696)) (node (lf 114909770817679) (lf 132504104607919) (lf 14564368595) (lf 3277113)) (node (lf 972865490711134356) (lf 66524816023607) (lf 106993846205060452603936802) (lf 10200834072)) (node (lf 1482921) (lf 9298023808194401697964) (lf 68727060930667) (lf 786467))) (node (node (node (lf 13624270987) (lf 16643981390) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 13758980237) (lf 68727262117948)) (node (lf 5570453523) (lf 32439284441139) (lf 1777753) (lf 3211601)) (node (lf 10537361555) (lf 32439015923739) (lf 57181517660198) (lf 10469228572)) (node (lf 88859811120682653817520134) (lf 12953452704) (lf 139104396091597) (lf 102266258800686)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 98530627489893313900199942) (lf 132506990739632)) (node (node (lf 43433863553039) (lf 15705350250) (lf 43433863553039) (lf 43433863553039)) (lf 97318524477583) (lf 62128917192783) (lf 3293449)) (node (lf 47830836387863) (lf 4094074901) (lf 136354006204568) (lf 3285391)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 136905372803303) (lf 11677319198))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 13490512009) (lf 112434676557187076642734132)) (node (node (lf 95667109314694) (lf 138555109113976) (lf 95667109314694) (lf 95667109314694)) (lf 35737416572945) (lf 5839167571) (lf 3326245)) (node (lf 396330512580509704) (lf 30790016876566) (lf 16980353229) (lf 9664315408)) (node (lf 417827) (lf 139100906021045) (lf 59380809351210) (lf 11678277678))) (node (node (node (lf 1812062219) (lf 1876035) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 1679437) (lf 136905574121688)) (node (lf 6493974569610265067656) (lf 132503030833297) (lf 14564368533) (lf 3178821)) (node (lf 1269787) (lf 35737953542169) (lf 827491) (lf 102264782405656)) (node (lf 1876149) (lf 9298023808193998979228) (lf 68726792478765) (lf 1876131))) (node (node (node (lf 7453250302387237781643) (lf 1876054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 15906611405) (lf 139104664395965)) (node (lf 12013723795) (lf 3691405331) (lf 53332287348809) (lf 3293523)) (node (lf 12550627475) (lf 32438948806682) (lf 127558852821190) (lf 100066027552796)) (node (lf 100616656707719) (lf 811075) (lf 8855504637150434525356) (lf 11677646894)))) (node (node (node (node (lf 4764803079) (lf 136351656640566) (lf 4764803079) (lf 4764803079)) (lf 11342766217) (lf 1646665) (lf 7852548147)) (node (node (lf 25840603750407) (lf 16644874360) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688270) (lf 53331750395921) (lf 3277077)) (node (lf 47832446984211) (lf 16443154611) (lf 1663131) (lf 3187075)) (node (lf 2080555022) (lf 35738221977629) (lf 136904835915945) (lf 548894))) (node (node (node (lf 13356032135) (lf 12885606464) (lf 13356032135) (lf 13356032135)) (lf 90068884532266470469812234) (lf 15638143177) (lf 139104664330421)) (node (lf 360297316978098184) (lf 91882494582086001678942224) (lf 14228807826) (lf 3326247)) (node (lf 119307280507029) (lf 12282380438) (lf 139103053652125) (lf 15369109520)) (node (lf 1466531) (lf 106115557138589) (lf 130307900334251) (lf 12483584058))) (node (node (node (lf 5033385995) (lf 16912449603) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 6241787981) (lf 136905574121688)) (node (lf 7674638256168252850312) (lf 132504104607889) (lf 48934106587207) (lf 3293509)) (node (lf 32437539397651) (lf 66524816023577) (lf 1876195) (lf 10201333784)) (node (lf 56628003282983) (lf 4362567736) (lf 110016382146554406048989228) (lf 15704809578))) (node (node (node (lf 95118293082253) (lf 16643981398) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 44535523139655) (lf 139104597278908)) (node (lf 7748434236364146507923) (lf 102816485367955) (lf 48934106505241) (lf 3318163)) (node (lf 51131384569883) (lf 102816351084699) (lf 127008761233574) (lf 10469621788)) (node (lf 127005338427527) (lf 1876169) (lf 62129722695729) (lf 126455514972206))))) (node (node (node (node (node (lf 1138823) (lf 102266795671606) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 1630279) (lf 62129655382064)) (node (node (lf 1171471) (lf 15704342624) (lf 1171471) (lf 1171471)) (lf 216198623455920142) (lf 43985767317518) (lf 3195139)) (node (lf 954862087250813074) (lf 837768498751226002) (lf 53332287234073) (lf 3211625)) (node (lf 121506840682651) (lf 102816283967642) (lf 66527500755017) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 12482953274) (lf 4764917767) (lf 4764917767)) (lf 1044931881915957384) (lf 7047094345) (lf 6577340466)) (node (node (lf 81605370723237347941498886) (lf 136354877866086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 35737416622121) (lf 132505178579089) (lf 3293467)) (node (lf 84023517438318590189256710) (lf 1499191) (lf 68725987057741) (lf 9663963152)) (node (lf 106113677861009) (lf 95509714816837451367415836) (lf 9150634525732254580904) (lf 1875998))) (node (node (node (lf 84122371432583) (lf 128655746220096) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 58829174300683) (lf 66528305946681)) (node (lf 114908697059469) (lf 97318524493969) (lf 5973385237) (lf 3211569)) (node (lf 119307817394313) (lf 66524279136309) (lf 6510280784) (lf 138548129792016)) (node (lf 1417379) (lf 139100905971869) (lf 129758144315562) (lf 1335374))) (node (node (node (lf 13624254603) (lf 15435874382) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 14027432139) (lf 68726792364093)) (node (lf 5570224147) (lf 8855301943827497287824) (lf 48384350765078) (lf 3244363)) (node (lf 10404224881745549475850) (lf 33539064487979) (lf 57731273482279) (lf 131951596797976)) (node (lf 56628540137479) (lf 12953551024) (lf 132507057873069) (lf 16912449571)))) (node (node (node (node (lf 1335435) (lf 12214517814) (lf 1335435) (lf 1335435)) (lf 3825541159) (lf 56630687948871) (lf 132507057660081)) (node (node (lf 43431850270727) (lf 15435874405) (lf 43431850270727) (lf 43431850270727)) (lf 25841342136334) (lf 53331750412365) (lf 3326211)) (node (lf 30238247673875) (lf 4094107701) (lf 136903761928345) (lf 3244397)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 108807456308923179341512744) (lf 138548935098396))) (node (node (node (lf 11208302727) (lf 126456320278586) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 14027399367) (lf 8121131061)) (node (node (lf 79174434898054) (lf 138554169589866) (lf 79174434898054) (lf 79174434898054)) (lf 62125695688721) (lf 131955422757008) (lf 3227941)) (node (lf 83573018345606) (lf 30239992635415) (lf 12839492372788570325020) (lf 102264245534736)) (node (lf 1335331) (lf 106115557187741) (lf 59930564976683) (lf 16643981342))) (node (node (node (lf 1138699) (lf 639043) (lf 1138699) (lf 1138699)) (lf 129205167022219) (lf 13758980235) (lf 66528238829624)) (node (lf 97317584773261) (lf 132503030849681) (lf 16443416787) (lf 3326265)) (node (lf 972861642219094152) (lf 31339772715033) (lf 126459139874978) (lf 10939990040)) (node (lf 1876137) (lf 9298023808194401697948) (lf 62129722712141) (lf 1335392))) (node (node (node (lf 11476885643) (lf 16912449614) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 14832771277) (lf 68726725247036)) (node (lf 10134659219) (lf 3959857203) (lf 53332287348821) (lf 3162451)) (node (lf 102814874558603) (lf 32989308665898) (lf 57181517430822) (lf 10469269532)) (node (lf 100617059377319) (lf 581699) (lf 139104396091565) (lf 105564793733166)))) (node (node (node (node (lf 1006706695) (lf 126456051843126) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 98531217785703672605851654) (lf 132506990543024)) (node (node (lf 25840603750411) (lf 16107044965) (lf 25840603750411) (lf 25840603750411)) (lf 96218744414351) (lf 53331750412305) (lf 3326217)) (node (lf 47832447000599) (lf 7852236853) (lf 136354006106264) (lf 3309941)) (node (lf 17044242358287) (lf 33539064438813) (lf 132506789404873) (lf 12214255646))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 14564335817) (lf 139104933028053)) (node (lf 1187857) (lf 62126769446953) (lf 5839151123) (lf 3162407)) (node (lf 396347555212083220) (lf 30239925518358) (lf 14832738461) (lf 9664380944)) (node (lf 811043) (lf 103916399599773) (lf 59380809154602) (lf 12214255651))) (node (node (node (lf 2885804043) (lf 15435874371) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 5436448843) (lf 16712106216)) (node (lf 7674566190327676371080) (lf 106114751733905) (lf 16443482325) (lf 3195205)) (node (lf 17044376608787) (lf 66524816023605) (lf 860261) (lf 105563317338136)) (node (lf 1026919682631073954) (lf 1581121) (lf 68727060930637) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 15435874390) (lf 86321394720907) (lf 86321394720907)) (lf 12684992653) (lf 14832738445) (lf 139104127525053)) (node (lf 14161207443) (lf 3959840787) (lf 66526963769431) (lf 3342675)) (node (lf 12550627467) (lf 103916399648939) (lf 127558852821158) (lf 102265050841116)) (node (lf 127005875314855) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 11677728814)))) (node (node (node (node (lf 1543626759) (lf 138550679928886) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 5436416071) (lf 7852417075)) (node (node (lf 43432789794823) (lf 16912449637) (lf 43432789794823) (lf 43432789794823)) (lf 96768768655502) (lf 62128917192777) (lf 3293463)) (node (lf 30238650327047) (lf 12685058197) (lf 120960373571738) (lf 3219847)) (node (lf 17044175241230) (lf 68723839311925) (lf 136905372803273) (lf 639006))) (node (node (node (lf 7305658333200028598407) (lf 12885688384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082665643) (lf 15638012041) (lf 1135043461982748852)) (node (lf 360314359609671692) (lf 106114751783085) (lf 1744981) (lf 3162411)) (node (lf 119307817394327) (lf 12282282134) (lf 53332555800657) (lf 126453501706256)) (node (lf 1859747) (lf 139101174472885) (lf 130307900137643) (lf 12885426211))) (node (node (node (lf 5033517067) (lf 704590) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 7315529805) (lf 2072701)) (node (lf 7674638256168252833928) (lf 7084346957107568115856) (lf 48934106587159) (lf 3342661)) (node (lf 32437539397643) (lf 66524279021593) (lf 1908965) (lf 10201374744)) (node (lf 56628540153895) (lf 4362567728) (lf 110016824868412175078228012) (lf 16107044899))) (node (node (node (lf 112710479126669) (lf 16912449622) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349415) (lf 44535523139599) (lf 139104060407996)) (node (lf 10182981059645553156114) (lf 102816619585683) (lf 66526426882073) (lf 3162467)) (node (lf 51131384569869) (lf 846779546229620890) (lf 1908841) (lf 10469687324)) (node (lf 127005875298439) (lf 1745101) (lf 62129722499121) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de39c82af0fed 0x1fba45cc5590bbd 0x1cc245dc2af0576 0x22ee45d872b055a) (w 0x101245ec4950909 0x1ac05648bf886e 0x230e0aa83829183 0x1cfa462c5810c95)) (q (w 0x1c92463c8a50946 0x22fa464c7ad0946 0x1c6c38748cb88ce 0x233e2ef86af119b) (w 0xfdc2ef88cd0db1 0x233612582a08bbf 0x23460aa82290709 0x234e09681f9067d))) (q (q (w 0xf8246ac1550709 0xe3c3c548d7855a 0x236e095833c91b3 0xd0246ec10b0679) (w 0xa2a46fc57103b2 0x1e543cc88e18466 0x2396324860891c7 0xcc2473c3e10a8e)) (q (w 0xe441ed48e9869a 0xa7403685c691d7 0x230e1c488c291db 0x184a477c1130339) (w 0x7ec2bb48f18bc6 0x23d63e5801291e7 0x4a47bc7e90025 0x1f3c00947c18f82)))) (q (q (q (w 0x1ef63de80128f9f 0x1ad41fb86910dbd 0x1f563ea801291f3 0x23ee2b085630cf1) (w 0x4a47ec0f30261 0xafc1f547b98f72 0x203c1a6887c91ff 0x7ec1a04901907a)) (q (w 0x241629a84049207 0x241e3d184f70f5d 0x2072484c2f3066d 0x242e408880f09ee) (w 0x222a486c2230cad 0x243e408883f069a 0x70c365871f0d59 0xeac16281d68d97))) (q (q (w 0x209c43a87cb0fea 0xafc0eb491184e2 0x21d43e581d69227 0x245636a83f68f97) (w 0x245e2b085630cf5 0x1fa645087e903ad 0x1a460e186910d69 0xc461fb83110dbe)) (q (w 0xe1235ac0690541 0xb14489491982ee 0xf9c13483809227 0xec41c1491b875a) (w 0xe0c0378380923b 0x24861d88384923f 0x248e3fb82490f9d 0x171a492c24b0535))))) (q (q (q (q (w 0xb341f349278496 0x233e46781c29253 0x22ca495c2f306e1 0x21da496c8a90b2a) (w 0x185a497c87b0b2a 0x6f419d49318bda 0xc6419d49338372 0x24de0ce87a6926b)) (q (w 0x24cc0fd89351225 0x24ce0fd857a9227 0x1e3a49cc1fb0541 0xf7a49dc391071e) (w 0x924150493d874a 0x25062c0856e927f 0x250e44d86cb06c1 0x1ad612486b50709))) (q (q (w 0x4a3dac7b50025 0x152c3d547c78f8e 0x251e2a58886928b 0x6324a4c31b0211) (w 0x92414e494b8a6e 0x8160dc8204929b 0x169a4a7c21f0c31 0x254630b86150872)) (q (w 0xa7a4a9c31d060d 0xe024aac1ef058a 0x195a4abc3ab05f2 0xcf24acc55f0ac6) (w 0x2576095895b85fe 0x257e21b843d0c31 0x25863fa84f71005 0x258e13582790b8d)))) (q (q (q (w 0x6a24b2c2ab07c1 0x1ac06a496782e6 0x172c30a496980ca 0x25b6315866c92d7) (w 0x1a0a4b7c5610bed 0x1435589718e3a 0x8b411a89738386 0x8d6284864e845b)) (q (w 0xa3a4bac62b0f5d 0xe2433549778466 0x25d64ba87b092f3 0x1a0e34286830009) (w 0x952342c62b0c49 0xbcc199497b84d2 0x80e0dc820292fb 0x25fe41a82331005))) (q (q (w 0x15c211ac3530469 0x15742a7498183c6 0x14ac334454f837e 0x1bc03885c89307) (w 0x26162e585c480e3 0x12b24c3c66b0452 0x262630a86170872 0x262e035806d0b91)) (q (w 0x17124c6c34d07c1 0x18a4311498f8bc6 0x264e11482a09323 0x265631483890cf9) (w 0x19e24cbc4a30c11 0xd343cd49998bc6 0x241629889049337 0x1aaa4cec4d30c81)))))) (q (q (q (q (q (w 0x267e0e186ef0e3a 0x26863d180910e71 0x14844d1c6290cf9 0x19fc1908678934b) (w 0x9ac138829c934f 0x26ae18e86409353 0xa7a4d6c4cf0979 0x172c33f49af858e)) (q (w 0x26ce2cb86129363 0x19fa4dac1d90af1 0x1c7437749b789ae 0x1b9638e86e48ddf) (w 0x19424dcc62b10dd 0x19f24ddc6190afe 0x18dc33e49bd8762 0x27061518606937f))) (q (q (w 0x270e40082ab0e85 0x270a4e2c27d055a 0x173433749c39176 0x27262e68606938f) (w 0xba24e5c39b0ef1 0x88c2d349cd83a2 0x193a4e7c6130c2e 0x274e31589d189fe)) (q (w 0xb9617381cb05c9 0x196a173c57f0cb5 0x93415049d58446 0x1d3e3a7801293af) (w 0xfdc00289710da9 0xbb417889728dab 0x7160e2801292e3 0xe124ecc4390809)))) (q (q (q (w 0x23e40e149db875a 0x27761c4867e91f3 0xf524efc4d30cf1 0x106a4f0c6750642) (w 0x128c2a349e38862 0x1fac048872c93cb 0x27a608a819893cf 0x193a4f5c2fb0679)) (q (w 0x10bc2bd49ed8c56 0x56c4f449ef8872 0x27ce13c867893e3 0x17da4fac3a507b9) (w 0xb6430a45f788ea 0x27e62e685b293ef 0xfa24fdc5950c31 0x15fc30c49fd8346))) (q (q (w 0xf8432882a313ff 0x9d42fb4a0186ba 0x10122fbc6190c26 0x280e4af86150be2) (w 0x281618e83210701 0x662503c0930335 0x28c0cd4a0982b6 0x28362f485c29417)) (q (w 0x283e2c1849f0c05 0x1fb2508c3890709 0x12543014a13870e 0x285e0918198942b) (w 0x28660fb85990aed 0xfb250dc4930a8d 0x14ac2a14a1d85ae 0x28860fa833e943f))))) (q (q (q (q (w 0xfda511c3af13f9 0x289624786df8dbe 0x15aa513c3c513f9 0x12342a24a298b02) (w 0x28b608b84e89457 0xf9a517c12309d1 0x13b432d4a3185b2 0x28d624a86069467)) (q (w 0xcec19e80390409 0x28e616e83ec946f 0x15da51dc59d0cb5 0xfda51ec59d03ee) (w 0xf420d46d98db2 0x169251fc5750aee 0x1b741fb4a41843e 0x177e13285de8dbb))) (q (q (w 0x164a521c4a70c2d 0x29162b585710422 0xcca523c3df0fdd 0xebc1c14a498246) (w 0x29362bf86149497 0x184a527c40f1179 0xd2c1f04a518b2a 0xcf401c833a94a7)) (q (w 0x2526078894894ab 0x802183c1bd060d 0x6e410442018372 0x19062b186408413) (w 0x1542321c5630c85 0x6f41824551837e 0x9460dd8250860b 0x94a12ac1bb04a9)))) (q (q (q (w 0x6e410342538376 0x18fe2b1863e840f 0xc02181c1bd0605 0x15842fa4301837a) (w 0x16962af85a48beb 0x17e22d4c55f0b51 0x157c2d345f98ac2 0x254e0de89528b4f)) (q (w 0x26724e1c3d71385 0x6ec4bd499d8ac6 0x26ae2b189aa92f7 0x163a11dc1b30475) (w 0xfc4225458f8aae 0x11261f884488897 0x164211ec1b30479 0x155c2c945918aae))) (q (q (w 0x18d62ad86348b27 0x17820f4c1b103d1 0x15642ee45e18ab2 0x12e61f984b88bbb) (w 0x7b211cc1b30471 0x6c40f541ed8362 0x105e1f7841683d7 0x153220ac3ef0829)) (q (w 0x4b4510454d836e 0x250e3f189429443 0x28b2116c1b30459 0x1a340024a2d89f2) (w 0x1a3e34780048d1b 0x12343c6870009 0x1a2c00246898d12 0x1a2e35581c2800b))))))) (q (q (q (q (q (q (w 0x70a355c6ad0385 0x1ac40e146ad8d5e 0x70e35981c28d5f 0xfda358c6d707ed) (w 0x1c7437f43f78db6 0x1b5e38e86e08d67 0x1ada350c71d0d41 0x1c7435f46b78e3a)) (q (w 0x1a1e38f86868d7f 0x1ac2355c71f0d55 0x1c6c37846b18e3e 0x1a2638d86888db7) (w 0x1b62356c71b0d59 0x1c5437446d98e36 0x1638a80048dc3 0xfda357c7150d5d))) (q (q (w 0x1bf434a43f78e2a 0x1a7e37e869e8d2b 0x1bd2353c6fd0d4d 0x1bf434646e98dfa) (w 0x1b7637e86dc8d1b 0x1a6a34bc6d30d2d 0x1b4c354469b8da6 0x1af636986bc8d53)) (q (w 0x1b3a362c6d30d89 0x1b4c34746cf8da6 0x6e60dc80128d1f 0x4a0e4c1c90025) (w 0x6bc00941bf837e 0x6ee0dd8012835f 0x4a0dec1bd0025 0x1f0c00941c7838e)))) (q (q (q (w 0x1bc63e980128da7 0x4a37ac7930025 0x1f8400946fd8fb2 0x1c563b880128dff) (w 0x4a38dc7e50025 0x1ca4009471d8fba 0x2e00581d68027 0x75a007c00f03ad)) (q (w 0xfd42a640118022 0x15742a841d78aaa 0x154626789aa8a9b 0x13c627d84f10db9) (w 0x1c7e007800b0379 0x185a394c38f07b9 0x162447c477188ea 0x1bc12947938b0e))) (q (q (w 0xe0c13582528f87 0x13c40e147d3870e 0x186413a896e8fb3 0x27e440047dd8c26) (w 0x9e42fa47e18ffe 0x46c34747e58cfa 0x1a424d5c19d0242 0xa8c1f04a578746)) (q (w 0x1ed252dc61714b3 0x297600780110016 0xf7a2fbc5950bed 0x298630c8a5f8546) (w 0x672531c3b10cfd 0x34c1f54a658246 0x2702069c3af0322 0x172c2e149c18b96))))) (q (q (q (q (w 0x29a601a81b894cf 0x1c2a535c6dd0e11 0x175c47c4a6d8d1e 0x9c41714a6f8bb2) (w 0xfaa538c3ed07d2 0x180a539c2d3075a 0x18dc32c4a758b9a 0x18dc3f2867894ef)) (q (w 0x29e631b86788fcb 0x185253dc155142d 0x18a432c4a7d8bce 0xf7a540c66d14ff) (w 0xc8433f4a838722 0x19fc1908640950b 0x21c2434a878cf2 0x29763fd8a5c9513))) (q (q (w 0x1502545c09f0da9 0x8642c74a8d892a 0x2a463278a8f8c96 0x14ee29d853d0809) (w 0x1a443894a938cfe 0x277e26889de952b 0x2a5e16d82d514b9 0x193254cc9df150d)) (q (w 0x2a6e2c686090426 0xe0a54ec5cd0cd1 0x15243114a9f863a 0x2a8e16e83ea9543) (w 0x184a552c1d70c45 0x1852553c433085e 0x1862554c6170872 0x7c2454aab85ba)))) (q (q (q (w 0x122a556c41109d2 0x1b7c34784470132 0x4842a38493091e 0x1fe42f187ff0f2a) (w 0x1e52557c7b30fe2 0x1fbc4fe8751022a 0xc3c36e81c30746 0x19ac10c85870712)) (q (w 0x1dcc31589ed0c96 0x2abc402852b0a4e 0x1ecc3f887f90b96 0x139427480e70982) (w 0x11642424773881e 0x2a5c2564aaf88ba 0xfec1ff86130c2a 0xc84325857f150e))) (q (q (w 0x200c33f86790c52 0x164047868e952f 0x12a424484850e56 0x1ecc3f88613091a) (w 0x1fec24689ce9563 0x7c34749cf8aca 0x2ace244848500b2 0x39c5598ab1139d)) (q (w 0x103c4b084e909ca 0x1b7c3f887b30fea 0x18ac325857f0b0e 0x1dcc5578a97100a) (w 0x1fe420784e50982 0x1fd429088030fe2 0xd6c0e1458792c2 0xf8418483a10ee7)))))) (q (q (q (q (q (w 0xb6c3f78a5d07be 0x1ecc3fc82a305ba 0xdbc30e85b4939f 0xf7c1ad82bd04b2) (w 0xed41df87ed0fde 0x2974314867d0712 0x15fc2cc864b0ca2 0x1bec29789cf0c32)) (q (w 0x1ac436c86dd0d8e 0x17ec29087f10ff2 0x15d24e7c65f0e56 0x10142728597080e) (w 0x15344e784bf0982 0x17bc2f185ed0ffe 0x12342e587fd0ff6 0x18ac54789ec939f))) (q (q (w 0x201429186b10e0e 0x124c2478497139e 0x1fd440187f10ff2 0x151c2c385fb12c2) (w 0x11ac22949cf92c2 0x1ac43838a90951f 0x149c3158a1b0e0f 0x1fc43fc8a97100a)) (q (w 0x17ec4b085211006 0x20122c3c9cf0b0e 0x273c2c38523152e 0x151a2c3c9610a42) (w 0x273e4008803892a 0x14ba2c3c9610b0e 0x12e2297c6d90df6 0x3b6311862101da)))) (q (q (q (w 0x1bee2f2844d0b85 0x122424280590895 0x182423185de952f 0x2ac62c085df8c06) (w 0x2ad623184590b65 0x1c2a2c3c5870a85 0x25842c34ab78d22 0x5dc228851e8b0f)) (q (w 0x2aee22184869573 0x10ce2be84330aed 0xc1255ec0990da9 0xe1c1c28abf8632) (w 0x10dc21e88f09583 0x2b160b783849587 0x15d43fe4ac7849e 0x1524203840f0afe))) (q (q (w 0x124455a8aaf0c06 0x191e323866c9593 0xe12565c40f09d1 0x2b3e1d68acd848e) (w 0x124624885d70c05 0x1fda568c6290c9d 0x3bc08445878b0e 0xf72569c15102a6)) (q (w 0x15124cac64f132a 0x85c2c84ad58a56 0xa8c4b54ad78c0e 0x14dc299840492d7) (w 0x2b6e314865695b3 0x2b7635686c10475 0x2aa44fb82a3148d 0x9ac2028a5d0b3e))))) (q (q (q (q (w 0x18dc31c8389089a 0x266433f85c30b8a 0x2452523c7fb0bc6 0x164256fca970dca) (w 0x148c2938a6b94d6 0x15142a382170856 0x16ca570c6030c0e 0xf41004ae38cc2)) (q (w 0x200201ec5770aea 0x1fec24684950bee 0x2b9627686588bef 0x167c32d4ae78a86) (w 0x1254276880115d3 0x161c29085450a86 0x7fc17a87ea95d7 0x38425b87b50c4e))) (q (q (w 0x2454359868303ae 0x12dc08d84ea95db 0x2bc62cf840495df 0x12d4249848f1579) (w 0x2bbc27284850916 0x1d42556c40f155a 0x196a3a8c15513d2 0x12fc5764abd8b2a)) (q (w 0x15fc2cd8491080a 0x1fe43fd85750afa 0x2bb62b287b30fe2 0x189c17582f71425) (w 0x2b5c2484a13896e 0x13bc2a04ad78bae 0x2b5c48a4af38a46 0x284c34686830e12)))) (q (q (q (w 0x102457685490b82 0x22f404c809f080e 0x14742268451090e 0x1ecc3f887f90886) (w 0x1fd42b285ab0c8a 0x172c57045c1892a 0x19143f887f90b86 0x198426f86209427)) (q (w 0x180c2a385450332 0x29fc31044df85ce 0x55428f84b30cc3 0x1704509854909be) (w 0x2af4400849515e6 0x159440287950fee 0x28fa26fc7f50b0e 0x151a2e0c5750862))) (q (q (w 0x2b5e3098a13891a 0x16ee27687f70b76 0x2bb6287850d0809 0x133428687510a3d) (w 0x2bd618e86428ea3 0x48c3f58657067a 0x5540cc4af78216 0x139a57dc51f15f3)) (q (w 0x2bdc57d8afd8966 0x165427687f50ea2 0x161c2ca85c10b76 0x1fdc26f84ed139e) (w 0x26454544df8f2a 0x2bbc556848b09de 0x16ee2478493081e 0x1744d586eb0895)))))))) (q (q (q (q (q (q (q (w 0x123c2dd847f0336 0x16ac3d987f10ff2 0x149c2a247518fea 0x27c34486e7152e) (w 0x1fc43a884890132 0x103c57785ab0f66 0x137c3a8c7fd0fea 0x137e40287950fee)) (q (w 0x196c4e7c4ed0a85 0x161c2ca85211517 0x134423788be955b 0x2bde2cd865a917f) (w 0x151257dc6430cb1 0x2ab44008aff892a 0x201426f87510a42 0x19fa26fc7950fee))) (q (q (w 0x177a3a8c5eb12c6 0x151c26284f505ce 0x197c3f887f90a8a 0x200424a85ab0fea) (w 0x200a2efc587157a 0x165456b4aad89da 0x200256bc4ed0bc6 0x177c56b8b01955a)) (q (w 0xb9c30145df8b0e 0x110c2e185cb15af 0x200424a87f5149e 0x20045568587148e) (w 0x177c3fe854f148e 0x177e26f87f70b0e 0x177c523caeb1209 0x137e3fb87fb09be)))) (q (q (q (w 0x177e2ca8ae9147d 0x2b5a535c21714d5 0x200424a8aad8b9a 0x2b5e2c388050bbe) (w 0x161c575c5950b81 0x2b5e3ff854d15ae 0x200424a85cd15c1 0x1fc43fc856515ae)) (q (w 0x20143ff85870c8a 0x15ac20787f495af 0x152c2c3865b0afe 0x1fdc56b8ae18ffa) (w 0xbbc3114b038ffe 0x1b1434882390c66 0x19a2582c7b30ff2 0x2c1436f85230c62))) (q (q (w 0x180c30382590b0a 0x111c2228a0f0b6a 0x20043f084950b9a 0x1ffc2a587f10ff2) (w 0x11f457180ec8fc3 0x1c243778a45081e 0x123c29186dd122a 0x152c2a385430926)) (q (w 0x1f842fd8b0309da 0x1fe44028ad70ffa 0x1fdc2c386450fe2 0x1212076c4df0ffe) (w 0x15aa23ec40f0b76 0x1bbe20785bb85ce 0x2b5e2c38abd15c1 0x2b8e270811b1565))))) (q (q (q (q (w 0x29741dc87ed1412 0x19fc29786df0c72 0x1fe42e585cf0cf2 0x131432f87b30fe2) (w 0x181c5648a6a9607 0x13d451d8b030c06 0x19143f887f90fea 0x151426285870aca)) (q (w 0x2b5c40084950a8e 0x137c3ff879501da 0x137c3ff8ae10fee 0x29ae276854681db) (w 0x2c02564c6390cad 0x1aea56bc58715d6 0x84401281e90d1a 0x2bbc51784e9088e))) (q (q (w 0x103c23e856b0ae2 0x152c3d987f10ff2 0x2c0626086de95c3 0x2b5c3fe8ae10fe9) (w 0x1e543fb80ed09da 0x3b626f87ff0a9a 0x17dc2ef8aad1001 0x20143ff854d0b0e)) (q (w 0x1b743848a448bbf 0x2b8422284f509de 0x1fc43fc840f08fa 0x11f63fa854b0f66) (w 0x177c3fe87e10bf6 0x20143ff85870c8a 0x161c2fb85408bbf 0x11f22fbc4ed0a42)))) (q (q (q (w 0x13b42fb87fd151a 0x1ffc2c386450bbe 0x137c0768a470a42 0x3b63ca87f70ff6) (w 0x19fa23ec44d1419 0x19f226fc5eb0772 0xc122c3c639076a 0xe042efc38501f2)) (q (w 0x1ece33988d48bef 0x1baa3f0c5ff0cdd 0x2a5c04c809f0d1e 0x1fe62078aef0912) (w 0x1afe34586bf0471 0xd023fec44314cd 0xbe41c147ff85fe 0xc8432148d58766))) (q (q (w 0x291e2d0865a941b 0x299e2d281cd0c85 0x66254bc03b13c5 0x125453a4aad8226) (w 0x2b862f7867a95af 0x1012581c3ad07cd 0x9bc1284b058bca 0x2c2631d8658960f)) (q (w 0xaf615e86ab0d8d 0x1b1e2d085950409 0x185a585c6370809 0x1012586c5e705aa) (w 0x29e420247e58fca 0x5644d54a79920a 0xc841c14b0f8336 0x1442589c31d1623)))))) (q (q (q (q (q (w 0x2c562f18ac313be 0x1a4258bc10b0339 0xcca58cc2b3056e 0xa8c3024b1b8c3e) (w 0xfa258ec3e70afe 0x277c2024b1f834a 0x14424efc5e31586 0x27da590c3f907fe)) (q (w 0x13dc2a34b238b32 0xffc2f68a86964b 0x2c9e1ab8690950f 0xf82594c3ff0be9) (w 0x18062a386510c02 0x1fca595c2eb0675 0x18e432c40ed81da 0x2cbe31c867c965b))) (q (q (w 0x19e4598c8bf0ca9 0x2cd607d84bc9667 0x17b433c86530c25 0x2ce615183e6966f) (w 0x195c59dc4d30c85 0x2cfe2218a4e967b 0x20a5a0c2290b69 0x15fc304446d88da)) (q (w 0x2d1612483849687 0x98c23084c70621 0x98e0c181810426 0xe1a188c2290515) (w 0x1bc0dd4b478496 0x2d2e114829c9693 0x162e2c5858d14dd 0x3a2c6c62b1039)))) (q (q (q (w 0x58c3474b4d8766 0xe7c1ee4b4f82c2 0xc4c3364b5186ae 0x2d561cf83dd16a7) (w 0x2d5e15282a70d15 0xf725acc45f0bc1 0x24c21aac38b06aa 0xa9c0e14931894e)) (q (w 0xc641c34b5b854a 0xe3c1ef4b5d870a 0x4400787b896bf 0xd6c3484b61902a) (w 0x2d960b9838496c7 0x2d825b3c2cd0535 0x2ac14f4b618016 0x2dae167829c96d3))) (q (q (w 0xa725b6c24b0709 0xc6433e4b6f8586 0xa7c4bd82a096e3 0x2dce167829e92f7) (w 0x145a5bac5210a85 0x2d8228ac51507f6 0xef41f44517902a 0xeec0b5818e96c3)) (q (w 0xf041de851696ef 0x2dee10f820696f3 0x145a5bec1f30535 0xe025bfc3ad0756) (w 0x185a5c0c38501f2 0x3d41824b8384e2 0x2e1e0ec828c970b 0x19625c4c2f30c45))))) (q (q (q (q (w 0xc12533c65b14ce 0xb0c4a84b8b863a 0x119c2564b8d8396 0x2e4618c83d4971f) (w 0x25ca5c9c0f50379 0x9245604b9584b6 0x2e660fd833e972f 0x2e6e0dd81b90541)) (q (w 0x8025cec26f0c29 0x2e7e2ba857d043e 0xa225d0c2f30661 0x2c1c2e14ba38466) (w 0x128c39b4b078b92 0xe3c29c877e974b 0x2ea6183833c974f 0x2eae0f281dd12e5))) (q (q (w 0x22725d6c2af0e5d 0xab45294baf92b2 0xfd42aa89729763 0x2ece1698b028aab) (w 0x28325dac0d90e69 0x9e42fc4bb78cea 0xd401b857c9773 0x2ef62bf86049777)) (q (w 0x2efe2da861d0cd5 0xdbc595c1d91655 0x12344ff4bc18512 0xdba5e1c64b13ff) (w 0x25ca1cac2ed072a 0x17cc33f4bc58686 0x2c164af8b04978f 0x184a5e4c54b0c45)))) (q (q (q (w 0x11ac2e44bcb8b3e 0x28c3924bcd8b8a 0x24439a4bcf812a 0x12225e7cbcf0f3e) (w 0x12643044bd1881e 0x2f56051819c97a7 0x2f5e0c683ed07a9 0x1e025ecc12309cd)) (q (w 0x56c3be4bdb874a 0x1e2a5eec8250f3e 0x2f7e41987ad02b6 0x1e8a5f0c5e70b89) (w 0x1eb43d4879f149e 0x12542434be38f42 0x1254156883a97cb 0xe12301c6030c0a))) (q (q (w 0x2ee65e685c51772 0x1e6a5f3c39106dd 0x1b0a5f4c83b0146 0x298a5f5c2390d1a) (w 0x2a5f6c5cb0a42 0x1c7a5f7c2c5057e 0x1ef25f8c2c5057e 0x2fce416800f0016)) (q (w 0x2c0dd81b90535 0x1e9c0074bf5801e 0x2fe63d3800a97ef 0x2fde5fc8bf70de9) (w 0xa7414d806914d1 0xe140ba823f14d3 0x445f94bf9847e 0x2fee182837e97e7))))))) (q (q (q (q (q (q (w 0x29a25fec2490375 0x445fa4bff9702 0x2ffe5ff838497eb 0x30063d38bf917e9) (w 0x2fda601c1730ed9 0x19025fbc7a70022 0x301633f867b09ae 0x2c00780110f81)) (q (w 0xb0c5344c079086 0x1864238896e9813 0x9ac1c14c0b8c2a 0x10cc20d4c0d870e) (w 0x2114207883c981f 0x304e1dc85f69823 0x25ea4dbc9b70c81 0x2e3260ac2a10486))) (q (q (w 0x17ac2e24c178bde 0xe1260dc2431833 0x18fa60ec23f1352 0x128c435463f936e) (w 0x3ec18349b7892e 0x30862f18614983f 0x2032611c4970a8d 0x152c40b4c25881e)) (q (w 0x30a61d583e8984f 0x1722615c4750be9 0x157c51f4c2d8496 0x150a617c55d07fa) (w 0x17343d54c318a12 0x19ec615867c9867 0x30d60ba83829857 0x30de5dd81fd053d)))) (q (q (q (w 0x30e605580a90de9 0x11c421c860b0955 0xcc01c829e9877 0xcec61fcb93187b) (w 0xb0c5fb4c41867e 0x241433f4c438592 0x311e1218be0988b 0x195c32c843d1481)) (q (w 0xfec520865a9893 0x312e624864309a6 0x3136216801b0089 0x97462686950385) (w 0x12b212ec0bf0182 0x12c2626c3fb07fe 0xe0a257c4af07f2 0xc741908a0500de))) (q (q (w 0x9bc13a829a8963 0xa7c0358254989f 0x314e2c0860498a3 0x315616a82db17ed) (w 0xf9a62bc3bb16c9 0x86c5fb4c598762 0x316e30986190bde 0x1224216801d0089)) (q (w 0x7624b80c10a8e 0x3062f18a851331 0x1e8a216c5950c29 0x19fc2908a858a8a) (w 0x2aa262ec48d0bde 0x31762f78c5d04e2 0x1eaa62fc5390351 0x11bc14582330ea2))))) (q (q (q (q (w 0xee43cc84ad171e 0x1e6c39282ab179e 0x17bc62e8c450786 0x2b4c3a54c618f4e) (w 0x1e8401a84f9009a 0x151c27689a90536 0x1e8c25681ad07fe 0x72c0e88c610f2a)) (q (w 0xf24138826b091a 0x17bc62e8c450786 0x13dc3d04c618f4e 0x29e43d78c638a8e) (w 0x317463084a70f46 0x31762f787a7091a 0x318631c83b50cf5 0x1e9c30c859f1209))) (q (q (w 0x182c5984c658b0e 0x18345644b318f4e 0x161c6308b3118ca 0x19c43094b318c72) (w 0x1e9c52388bf0cae 0x168432b4c658b42 0xc5422e88f898cf 0x151c2a182610996)) (q (w 0x45c1ee83e1026e 0x1e843a5841d0696 0x1e9c2f68aed080a 0x13b43d2879d0f22) (w 0xa8c30a441d8f2e 0x107433f838907be 0xa8c509861a883b 0x132e33f838907be)))) (q (q (q (w 0x31a63d3895f0809 0x1ea417589450c45 0x31a410d85770676 0x16842f185ed0a9a) (w 0x107431484ed0996 0x16846328c670c6e 0xb6462c441d8416 0x196c3d1841d0f36)) (q (w 0x10765988bf70b42 0x2fda265c5e30cf5 0x23e2598ca47165a 0x15ac1178359081a) (w 0x150c22e85b507ba 0xefc4a2879b0a8e 0x1d2c25f867d0712 0x17b457684050f42))) (q (q (w 0x1e443d386790b96 0x15fc27687a50f3a 0x1eac2cf87a30612 0x16543d486531332) (w 0x16842cf8bf7120a 0x2cc420e87990f4e 0x319e11985b498cb 0x310c3d48795128a)) (q (w 0x186462d85770b96 0x23c43d5854d0c26 0x151c3d14c438f32 0x310c24684ed18b7) (w 0x2b246328b31083a 0x25143d4441d98ca 0x310e28d83829663 0x15da632c4a90809)))))) (q (q (q (q (q (w 0x148433f4c698b3a 0x317662e861698d7 0x13dc636c65b0f5d 0x7441e84c6f89da) (w 0xf2434043cf879e 0x152c2b843d18a76 0x25864b087f698e3 0x31ce44184f7175d)) (q (w 0x31d627b84ff0eb9 0x31d43b484f91115 0x21c4284875a98ef 0x31ee16283ec98f3) (w 0x21f260fc31d183d 0x217a63bcc7718f2 0xcea63ec75909f2 0x10fc06c4c7f863a))) (q (q (w 0x221c27c87649903 0xafc1e183e69907 0x321e035829a990b 0xcfc19d80f5060d) (w 0xf041de8bf69913 0xd1c17683329917 0x23b612688ec85db 0x20a643cc87053d)) (q (w 0x19fc0318c8d88f2 0x2fda031c18f032a 0x2c12647c2d905a6 0x196c605865709a6) (w 0x88c10f829e960b 0x324e2d08c0a9923 0x31da64ac2bb0c0d 0x195264bc4ed0cb6)))) (q (q (q (w 0x158c201855f0a26 0x9245c9440387fa 0xa2a64cc383070a 0x2454372844b00be) (w 0x155c2eb83f115e6 0x122420486090c0e 0xc022ebc495090e 0xc060788949075e)) (q (w 0x175e24a89c90bad 0x1b9629089b10c0d 0x145a64dc495151a 0x101264ec2d905a6) (w 0xb5c28b4c9f8c76 0x42c0a84ca185a2 0x329608181529947 0x3292653c63d0809))) (q (q (w 0x135c5db4ca995da 0x19e033846c976f 0x2d82236c55f1481 0x69c50e4a418346) (w 0x31d663a8c789957 0x305a38fc0110e3d 0x90c5b74c1783a6 0xc0618d830098f3)) (q (w 0x2faa2aac1b70aa9 0x25646244beb8366 0xf460e983d09893 0x32a2649c1cb1925) (w 0x74c5014ca983aa 0x29be2ac8a6e9407 0x2eaa2c5c5570b15 0x155c3c94bab8362))))) (q (q (q (q (w 0x2c400380b28f27 0x2ce0e98b8c8163 0x34a5c6c00d172d 0x9bc2fa40d3834a) (w 0x125c04a8488972f 0x1a640534cad881e 0x20b45f940a78d12 0x1e6450587ec8d33)) (q (w 0x23e613388f88fdb 0x7a25f9c54b0ad9 0xefc1f340298052 0x21bc24b874683d3) (w 0x1c8c24b877c995f 0x321c13782549963 0x125c3cf4cb38536 0xfe44b74cb58e4a))) (q (q (w 0x32de207856e92df 0x32e604381d9053d 0x81265dc3190679 0x185265ec3070012) (w 0x153265fc55f0ac2 0x103c4544cc18486 0x7bc4a84cc390de 0x25bc2d34cc583f6)) (q (w 0x331e0fd8c4892df 0xcfa664c1cd1911 0x10cc2d44cc7998e 0x12543d14ccb8aee) (w 0x333e0ec8bf2999b 0x33462e1807304a1 0x2adc2c84cd38b8a 0x335610d8c88956f)))) (q (q (q (w 0x335e39c849910c1 0x336632b831d0679 0x336e2e28bcd0bf1 0x3c66ec0111735) (w 0x2fbe15f82c517de 0x2c00780110e35 0x15f2670c89d19bf 0x15346654c0f981e)) (q (w 0x3396315887e99c7 0x19f2673c24b17fd 0x17bc62e4ce98a72 0x33ae24b880c98bb) (w 0x212676c9050cf9 0x12cc07e4cef88f2 0xeb41d58bf481fb 0x33ce59e865a99e3))) (q (q (w 0xe0a67ac0f30705 0x7444ab87c38f86 0x16f430a4cf78756 0x33ee2f7867e99f3) (w 0x2b8267ec52b0f45 0xe0267fc5ef0c7e 0x5dc1c34d0184de 0x227431588a09a07)) (q (w 0x1c6c31588f69a0b 0x3414005800f0022 0x34265c0871a9a0f 0x2c0078011037d) (w 0xbe438f41bf8aba 0x343600881b89a17 0x190a687c2bf1605 0x18ac45944cf899e))))))))) (q (q (q (q (q (q (q (q (w 0x344e14883e69a23 0x6cc02f825b0d7d 0x1afe35786d080bf 0x2d963d5824b16c9) (w 0x28a268ac2c507cd 0x135c5334d178a96 0x34662c0864c94cf 0x1a3a68dc1fd0a9d)) (q (w 0x151268ec15902ae 0x342c67b4d1f8946 0x348e207879e9a43 0x34964ae88d30de9) (w 0xe1c68583b70709 0xecc17c837e9a4f 0x34a60f78d2686ff 0x342a695c0ab0541))) (q (q (w 0xe1a696c2d105ae 0x34c619e8d2f81e6 0x7d4699cd0b0679 0x2ca43204d358072) (w 0x188a594cc2b180a 0x4b40a74b319662 0xd4019833e9a6f 0x10e421b865a9a73)) (q (w 0x10e601d841a886f 0x190a69dc2230535 0x1a44d44d3d85f2 0x7e41504d3f870e) (w 0xdfe0b7837e9a83 0x321a69fcd3f0701 0xbfc6984d4384e2 0x351617f83809a63)))) (q (q (q (w 0x30126a3c98b1199 0x17126a4cb2904ea 0x1c926a5ccdb04ea 0x88c6654d4d855e) (w 0x354628d867c9a9f 0xcea4b7c96f1815 0x7dc6854d5383f6 0x303a6aac33d067e)) (q (w 0x4fc0974d5783ee 0x86c32d833f1ab3 0xf9c1f48d0b0446 0x14ac4b64d5b8706) (w 0x357e2d08cf29abb 0x29a26b0c2c516f9 0x25b43d74a6982ea 0x150c2768a809ac7))) (q (q (w 0x14ac1c48d631acb 0x1db41d887b10f46 0x2cec32d4d63875e 0x35a62ce8cf29acf) (w 0x192a6b0c24b1ac1 0x35ae537858b09f6 0x35b61a981170669 0x1d3a6b7c3b50705)) (q (w 0x2c3b0800f0022 0x5541ba474f8ec2 0x27cc33e4d718a3e 0x35c4259862493e7) (w 0x1c722d8c4430b62 0x2254008800f0016 0x35c60f7833e8e3b 0x6ea6b9c23f1701))))) (q (q (q (q (w 0x1f1a6bac0110016 0x2194008800f0016 0xb640f8829a9aef 0x18642f684ac83e3) (w 0x78c4064d798c2a 0x17b46224d7b90ce 0xcea6bec637080a 0x4b40d44d7f85f6)) (q (w 0x183432b4d81867e 0x32726c1c3e70cf6 0x165401e4c9d8676 0x36145e486fc9b0b) (w 0x6fc64e832705e6 0xe043de82d30372 0x2c0dd898f0e3a 0x6fc38f8011001e))) (q (q (w 0x360c31485630c72 0xf9c1698a311252 0x3276119836e8f7b 0x2d9c52e4d8385e6) (w 0xe244c7871d1b06 0x6fc0dd83b10d32 0x44007800b0372 0xefc1e18645175e)) (q (w 0xcec28b4b678f7a 0x4400581b916ce 0x19145d7800f0e3e 0x2d9e3de83bf0786) (w 0x168432b867313ed 0x19723decb670f7a 0x129c20249f795da 0x361e1d8838096cf)))) (q (q (q (w 0x19ea6c4c1e31741 0x44c3ad4d8b8762 0x2c3e74d8d8246 0x209a6c7c00f0022) (w 0x36463aa8799022a 0x36343a98115101d 0x364e00780129b1b 0x1bf26c7c8831b1d)) (q (w 0x224400780110016 0x365e1df83e89b2b 0x229a6ccc2eb146d 0xf7a6cdc81d03c6) (w 0x20fc39c8d9d8556 0x3686051848a9b3f 0x48c19a4da3881e 0xa2402b8b949b4b))) (q (q (w 0x56c5564da7851a 0x30661238c189b53 0xcfa6d5c2ad07bd 0xbc419b4dad9a6a) (w 0x16c11d4daf81ca 0x17e26d8c36f06e2 0xc4c0e14db388f2 0x6e26dac55b041e)) (q (w 0xe419084b119ea 0x36de18e833b067a 0xa326dcc0a310c1 0x1e8c4308dbb8146) (w 0x36fe5ea87a29b7b 0xcf40858dc190c2 0x25f26e1c7f7063a 0x48c4384dc5921e)))))) (q (q (q (q (q (w 0x1d726e4c1991b8f 0x6743c089fd0226 0x218441480a302b6 0xc746e481550706) (w 0xc846e188110fee 0x10ac2c74dc98f46 0x222c487864f0c9a 0x10b42ca8b049b97)) (q (w 0x22143858dcb0c72 0xab40f186911112 0xa3c151820d054a 0x1f3444088830516) (w 0x1fdc314830903a2 0x370c4088dc9107e 0x373648488109b97 0x1a3438182f11549))) (q (q (w 0x8cc11581c30d22 0x1f3444088530462 0x7840ed86290612 0x37364088dcd03c6) (w 0x18e444682f317cd 0x20443fb8dcd1b8a 0x37166e4883f1b86 0x372c19a828307c1)) (q (w 0x370c40887f7121e 0x28141148dc9107e 0x1e8a6e6cdc51052 0xe8c0e1868d012e) (w 0x76c0f0828307b6 0x214c199833505ea 0x18126e7c7cd1102 0x22242bf86910bb2)))) (q (q (q (w 0x75c6c285770e06 0xca444286230a92 0x220414481d903c6 0x1fdc18481cd0f9a) (w 0x118c2ee4dd19022 0x19b433587130bbb 0xa9415683d90d22 0x372c6e783491ba2)) (q (w 0x16ac6e68639111a 0x12c4502822904a6 0x1f344408dc51052 0x1fdc314830903a2) (w 0x372441f8dc31022 0x371e6e387a29b8b 0x370e6e188111b8a 0x159e32685671741))) (q (q (w 0x33a643f8ce90efd 0x21c46e2c52b1ac9 0x372e0ad83709b93 0x32e21d80cb0099) (w 0x19562b1855f0ca9 0x22ee4e288bb1091 0x238440c81e31145 0x173463349c5851a)) (q (w 0x373e16583ea9b9b 0x6626e8c2d107d5 0xbcc4074dd39b1a 0x375e04887a09bab) (w 0x19aa6ecc5230db9 0xe7c52b4ddb8c56 0x181424d88f894af 0x34e447a48f98c12))))) (q (q (q (q (w 0x126c55885449bbb 0x2ac628085050dbe 0x15126efc27917fd 0xb1c3e547e18fc2) (w 0x148c36f4de18582 0x11442e44de38a4e 0x379e2828a1a9bcb 0xcfa6ecc5271bb1)) (q (w 0x192a6f4c1ff025a 0x7ec6a74deb884e 0x41425e4d4f91e6 0xa2c01081ec9bdb) (w 0xbf41c14def8512 0x126c12f88b89be3 0x192a6f9c6090c0a 0x23e647c85010c5a))) (q (q (w 0x235c1c6838b16c5 0x332a5b1c2ad07be 0x1a426fac5771922 0x1f2a6fbc351068e) (w 0x92469f4df983de 0x5ae0b588f49a7f 0x37ba6fdc6630c45 0x23126fec68b0d6e)) (q (w 0x1adc2a18def0992 0xe3436f868b0a02 0xd5c1ef823316c6 0x217a6f7c8d706b6) (w 0x4b40a64dff892a 0x181c33385449c03 0x28a4014856c9c07 0x1adc0f540298b02)))) (q (q (q (w 0x2a44a64a298d16 0x38165dd8c0e929b 0x1ff650a87fd17c9 0x1dfa4cfc99f0971) (w 0xebc4e38e078a56 0x191c2a14e098712 0xf746f386911bc6 0x58c341464796a2)) (q (w 0x38362ca86569c17 0x1dfa634c1f318d1 0x9bc6054e0f82b6 0x17342da4e11885a) (w 0xb2416187ca9c27 0x1e4e3c9856c9c2b 0xf7270bc44d0b8d 0x386e41e8e198722))) (q (q (w 0x96435686c11b61 0x1f244398be71506 0x386c1a483430722 0x9f440782f3107a) (w 0x18c437984b88d5b 0x58431186270d5e 0xe445f38371045e 0xcdc010819c8de7)) (q (w 0x8bc0b08555023e 0x2f9c1b886f3046e 0xbcc1c887c910e6 0x1ab470d83490686) (w 0x1e84413883d101e 0xdc41958198846f 0x1ab615d8bd28657 0x14ac5e9c4970a89))))))) (q (q (q (q (q (q (w 0xcda70ec77f1c37 0x21c5a54e1f83b2 0xfb25a5c19b06e6 0xafc3e54e218346) (w 0x388e7108a41058a 0x176436f86c50475 0xdbc26285270856 0x15144e486090c0e)) (q (w 0xdc425181630a8e 0x1cdc439885110e2 0xa8c16682cb10f6 0x203c3d082f304fa) (w 0x76414c45d9904e 0x36344778337010e 0xdbc71182290eb6 0xbcc1b8815b0efe))) (q (q (w 0x209c3d085d9101e 0x21c42518e028bb3 0xb34165887b0e6e 0x17641c483e70546) (w 0x31dc2a34237846e 0x2b52701c8710bb3 0x1b7a712c8710946 0x47c3414e27969e)) (q (w 0x38ae1cd8dca9c53 0x1f2a716c3191251 0x3082717c3c70792 0x2aa429d4e318b32) (w 0x1862719c5ef0cfe 0x241221dc43f0876 0x17ac3e54e359552 0x2dee01a8b7a9c6f)))) (q (q (q (w 0xa6a1b4c3690665 0x20f271cc22903b2 0x38f61518e3b87be 0x1a2a71fc4c30c69) (w 0x128c64a4e418d6e 0xb24163887b0e6e 0x19fc2e582750f96 0x263443e8ce90c72)) (q (w 0x5e4407887f10e2 0x38f441e83890546 0x391631c87ca9c87 0x25f4012820d1451) (w 0xe2c1c682f311d2 0x79c08f83369453 0x2df434588770d06 0x58c1b7822904b2))) (q (q (w 0xf741b8834302c2 0x1f24439885107be 0x19f2723c20b05e6 0x387a724ce471c5e) (w 0x1f2c2aa8c4f023e 0x188c31c867f04b2 0x5840b18e2f06de 0x391c48083490686)) (q (w 0x20f41ef83dd06e2 0x18a440782f30f42 0x20f472187a11c92 0x209c407823710fe) (w 0x26342b38a289c3f 0x1f24439887d1202 0x203c1798623107a 0x12542d88a888acf))))) (q (q (q (q (w 0x9bc43d8879053a 0x16c631185ef0bd6 0x1684514caed0cb5 0x151a723c5ed1513) (w 0x285424a857f1466 0x16c43e58e4710f6 0x217c43885cb10ea 0x19fc13e85670c72)) (q (w 0x203c179867d0c52 0x209c11b887f0712 0x159e11b8e431c3e 0x1e822d8c26f0cfd) (w 0xe3c40782f31b96 0x209c2b3877f107a 0x203c17988268acf 0x36341a583329467))) (q (q (w 0x20f440785670eb6 0x1a0a2b3ca330f42 0x66c08c811f00a2 0x1dfa028c15b1412) (w 0x2e9c3d085391b96 0x209c5198567107a 0x63a2b3c23710fe 0x128c3034a338202)) (q (w 0x388c63b89e49c3f 0xb2c39b82cd10f6 0xf141f34e4390e2 0x39262b3823710fe) (w 0x217a725ca2b0c2d 0x1dfc0ad8e4d940e 0xb2c39b87a11c86 0x69c72687369c87)))) (q (q (q (w 0x209c727c15b07da 0x39243bf815b1ba6 0x1e8441385671c86 0x1f2c1df8b2e9ba7) (w 0x1dfa597c2c5057e 0x390e41383c51c9e 0x203c7218da90eb5 0xf143bf8dd3165e)) (q (w 0x209c2b3823710fe 0x374c59783e70f42 0x2cbe2b3823710fe 0x14841658d1f0e6d) (w 0x36a643887bd10f6 0x14423084251229 0x60c2a18545098e 0xf143bf815b0302))) (q (q (w 0x1f2443988510712 0x1e844388521101e 0x8dc43f8567165e 0x374c6d483e7104e) (w 0x8dc43f8b2f0ace 0x27408f819c80a3 0x2d5c0b081630d06 0x6061ee83df0656)) (q (w 0x6060c0834307b9 0x2c1432d84d31405 0x21ec497842d1c1a 0x2a0a0c1c87710ea) (w 0x21440c04237855a 0x1fd440787c910e6 0x1e8443f883d0722 0xcae051885e8303)))))) (q (q (q (q (q (w 0x6060288181104d 0x15b42b884230b25 0xbc46d7837088c3 0x131e194828885e3) (w 0x2e222b3cbe711d6 0x188a501c5490c52 0x1c0c0e181d70c66 0x76c072868f0d1a)) (q (w 0xbcc5d0897d03c2 0x2e261798e2a965f 0x1cda6d4c32d0339 0x76c1984daf85ba) (w 0x65c19b435186a2 0x5847054dd3851e 0x390e2e686049c17 0x76c724ce0b0d15))) (q (q (w 0xe546e9839903c2 0x38821cac37506de 0x56c3bf828d0546 0x2a92710c7a11256) (w 0x2d3c34687031b6a 0x38840f181e1165e 0x58419588ef0eb6 0x8cc11582311256)) (q (w 0x1f243d082f3072a 0x1cda552c85110e6 0x1dfc0cd8091163e 0x2a941c4839b06d6) (w 0x21cc42882f3072a 0x1443fa880f0f92 0x1e840c0882710fe 0x46608c8e288303)))) (q (q (q (w 0x15fc552cc2110f5 0xa342b782a3055a 0x70c346801f004e 0xcdc43c82310456) (w 0xd0c1798c9d06de 0x21441788d890692 0x203c0f187c910e6 0x60402887f5104e)) (q (w 0x2e844134b1f907a 0x9fc1ed4b2f901e 0x2cbc179836f1c43 0x1443fa880f104e) (w 0x189a597c83d1202 0x75c714c6231c7e 0x1a443598e3f8e32 0xd241a18e4f8d16))) (q (q (w 0x394471083309ca3 0xbcc64e836f0456 0x203c41387c910e6 0x60432f80510fea) (w 0x20f458f8b2f0c8a 0x18b407384b8963f 0x2cbe37486230c4e 0x380c5d88b590b6d)) (q (w 0x49c346813300ba 0x8cc1ba8e0b01ca 0x1acc3898b2f03ae 0x70c34586910d3e) (w 0xccc5d0835103c2 0x21cc4288d8905e6 0x1443fa880f0f92 0xe2c1c681810cbe))))) (q (q (q (q (w 0x21f441e8827163e 0x18a46744b599202 0x1a340738bb18c4a 0xa241468231003e) (w 0xcdc1a483d90386 0x21440f182f31742 0xe2432f87c910e6 0x33a61c7838b071a)) (q (w 0xcc41ec8ba31ca1 0x26c25d1c2f3071a 0x380e02e85b70a72 0x380c34680eb1761) (w 0x38a40eb823306ea 0x1a2c34886b30e32 0x2e8c0f081db0386 0x21cc4288ce905e6))) (q (q (w 0xe341c4865f0f92 0x19141c7877f0716 0x209c41e8b1f16b2 0x60402887f5101e) (w 0x1dfc0ad87a0963f 0x2e8e1f383c516b3 0xa8c2bf85811549 0x7c013828d0ade)) (q (w 0x2ec60cb87a0954b 0xa245d1c2a31745 0x25ca674c23306e6 0x8c41158347154a) (w 0xdbc1a88331066e 0x78c3e4887310a2 0xbc4674887905e6 0x2e8c1464aa583c6)))) (q (q (q (w 0x2e8e17983371762 0x70c0eb862f0c45 0x5843d047018e02 0x2e8c0f087010d1a) (w 0xdbc1a882310456 0x2a94179892b193a 0x209c3e4887310a2 0x60402887f5101e)) (q (w 0x372552c87d163e 0x2f9442f4ba3834e 0x8a42e48ce98886 0xdbc19b8bb110f2) (w 0x153c179892b193a 0x21ec407856503c6 0x130c4cf4e218f7a 0x152431186270626))) (q (q (w 0xa341548ce90b92 0x2e8417883371762 0x21e41b887c910e6 0xdbc1158229193a) (w 0x15fc32b42a985e6 0x3ac34687111be6 0x152431186270c52 0x21ec32f87c910a2)) (q (w 0x172c5de47118f7a 0x9fc38885c50aee 0x8c415481d903c2 0xdc443c836f0452) (w 0x388443b82f3193a 0x1443fa880f104e 0x60455287bd10f6 0x1a32154c871163e)))))))) (q (q (q (q (q (q (q (w 0xa22388c09d012e 0xa3a4cfc2610456 0x1e82552c3751762 0x1a2c55282310232) (w 0x2e8419b8351068e 0x21cc428887d133e 0x10521a8c2f30f92 0x125424f870d0dae)) (q (w 0x10562b786091be6 0x369c366810f06c5 0x7c20a85850d5e 0x2ce418781e3051a) (w 0x2e8419b8aa50466 0x19143de887b133e 0x21440f182f306a2 0x203c41387c910e6))) (q (q (w 0x60432f80510fea 0xe2458f83d710e2 0xd44154410f8552 0x209c40780510fea) (w 0x57c701877e86a3 0x1b440ae83a8882b 0x1a2c35786830daf 0x1a4418b823499d3)) (q (w 0x75c0b18703024e 0x1c0434f8b2f0d1a 0x2ec4072828b04c2 0xdd43e4887310a2) (w 0x27f43bf412785e6 0x12e211ac389072e 0x188c313815d0c5a 0x1c0c36881d70752)))) (q (q (q (w 0x1c046fb86af0dd2 0xbb41a9875b046a 0x21cc2d5812706d2 0xdd41eb865f0f92) (w 0x140425c412785e6 0x1a2c18b864f0c4a 0x1a3c34182610dee 0x25f45d880e511c2)) (q (w 0xbcc3e4887310a2 0x1d6c11a8ce885db 0x10541768353068e 0x21441ba812710f2) (w 0xf5c32f87c910e6 0x1a42093c2f30712 0x75c31287030c5e 0x8d63808b2f01ce))) (q (q (w 0x1a3411a819f0f41 0x8ac1b582850e02 0xbcc09382330462 0x21f41a881e103b6) (w 0x209c3e4887310a2 0x60402887f5101e 0x43c1548b1f10e2 0x8d63818e3e824f)) (q (w 0x1c3400f81190149 0x18246f984950946 0x1a441098219051a 0x8cc11882350d36) (w 0xcc419b830f154a 0x1f244398851133e 0x36340d383e4814b 0xa8c15787370f42))))) (q (q (q (q (w 0x1e82142cbb10516 0xbb63e48851169e 0x181c30284270b21 0x15521a8c26104ce) (w 0x10541a886af0dae 0x1c2c38c82351c52 0xa141b4830f05da 0x203c3e4887306ea)) (q (w 0x19141c483d70cbe 0xa166ea87bd10f6 0x1a3c18780e712f9 0x188c31281d70e06) (w 0x8c41158e4f062e 0x7840ed82850466 0x21cc4288dd5014a 0x197c40788270f92))) (q (q (w 0x1fd408786450552 0x49c3de887b00a2 0x1464388b1f0302 0x1e82052c5e30c2d) (w 0x15244c8410f9b1a 0x21e42f1898f0cf6 0x49e1ba82290466 0x6640ce809f169d)) (q (w 0x209c70c887e850b 0x2a0c15286468553 0x37ac2a342ed8722 0x9943488de30a0a) (w 0xe444b68a830cd6 0x21c43e4887310a2 0xd5c672887d104e 0x21fc43e82a906b6)))) (q (q (q (w 0xd4616786168553 0x142a1b4c5a10f95 0x171a1cbc6b10df2 0x2bc21d4c26904ea) (w 0xf9630b86190be2 0xf9420ac4a718c9 0xb6c16a87ca8a17 0xa2c04a87370c5f)) (q (w 0xe4452f469b8546 0x1b5e413887f0da3 0x112c20584930909 0x36c2225c6eb0dbe) (w 0xcf41b082eb0382 0xa145a7810b0222 0x148c22586c50d9e 0x2d2c0b18d650a4e))) (q (q (w 0x2a0c109818310be 0x21442d586d707ba 0x21c419387c910e6 0x1914413887f0722) (w 0x17ec02887f50552 0x108c6ec87088223 0x152c638856d08c2 0x321c6bf8ddc8383)) (q (w 0x7040ec829f1912 0x2a0c10981831aca 0x44443c86d707ba 0xe44438887310a2) (w 0xaa4322882710fe 0x1e842fd80510fea 0x209c541887e8223 0x2c641778db08383)))))) (q (q (q (q (q (w 0x148c42f844b0d8a 0x2d2c3f081630a4e 0x21c43e4887310a2 0xa8c2d587f50722) (w 0x30f447a42858566 0x2e646448c871afe 0xa8c142887703f6 0x1fd4413887f0382)) (q (w 0x1e84088887b00a2 0xcec6438c3e850b 0x1bca211c1fb1732 0x2d2c1b6866b0c66) (w 0x108c43b854b1c26 0x209c1c887c910e6 0x21e42e680510fea 0xadc151887f050a))) (q (q (w 0x1e84088887b0382 0x70636b883c8223 0x1a441b78633130d 0x58c19e844b05d6) (w 0x28c0ce819b0216 0x1f24439885110be 0x148c41385ab00a2 0x84c1528d650a4e)) (q (w 0x15942a783dd1506 0xe4443881c10306 0x444154882710fe 0x21fa0e0c7a1107a) (w 0x4440e08827046e 0x366464e41c1907a 0x324c0c18565050b 0xe4443d8a830546)))) (q (q (q (w 0x9f402882a910fe 0x8dc088882710f2 0x44443f88270382 0xc746254111907a) (w 0x23b462041839892 0x331414d41c1998a 0x2802154c2c30486 0x21f43ad8c771426)) (q (w 0x1dcc1f0444b90e2 0x1284280838d0dba 0x15142a183df093a 0x1cdc18480c10a42) (w 0xa8c16482cf0f96 0x21442f181c10552 0x209c3e4887510e6 0x70643e805110e2))) (q (q (w 0x19fa154cc871881 0x23409446cf8a72 0x189c0cc819b01ce 0x152c2da836706d6) (w 0x172c30688f310ee 0x1cdc4138051064e 0x70c34f86cf059e 0x1dfc1c4838d06b6)) (q (w 0x2d7c1ef83e10612 0x1f2443982a31c2a 0x9c7054129904e 0x21c345819d0336) (w 0x31c42b6829d0b12 0x16d40ec8229045e 0xc244a885cb1966 0x32221b3c54b039a))))) (q (q (q (q (w 0x21dc60b83671bf2 0x112c09981290846 0x21440e088790a9a 0x209c3e4887510e6) (w 0x21ec3d0887d00a2 0x7065548c448253 0x4a608881291079 0x19641b3c521139d)) (q (w 0x385431c80c10b13 0x1b3e37d8a788d3f 0x1a7c2118aa90a9e 0x1a7e02888750bc6) (w 0xf7c29083890d01 0x183432c84ed0a86 0xa8c70a8ac90c72 0x764659468190f6))) (q (q (w 0x150c29086790ada 0x15fc32c84ed0a96 0x108c43b8ac90c72 0x293236bc87900a2) (w 0x7bc3e5856d0bde 0x1b5c644854b03b2 0x21e4028842310ee 0x4a443d869f0d02)) (q (w 0x4a6088883d10e2 0xacc1c586911561 0x151a340c651056e 0x4ac47a469f9bfe) (w 0x1ba60fd8ce28daf 0xacc1c58e410051 0xf841ee854b056e 0xc9c3e4887310ee)))) (q (q (q (w 0x1bce413887d00a2 0x314c24d835b119d 0x239c1c6838b07c2 0x1f2443986f787be) (w 0xf7237cc5ab104e 0x1a7a340c5810d02 0x1a041ab8b191562 0x16ac3e4887310a2)) (q (w 0x21dc37c887710fa 0x239a340c87d104e 0x108c15188711bfe 0x1443fa88710d02) (w 0x23e2340c65f10fa 0x1a7e1ef88e7093e 0x1aac35c854b0051 0xc9c3e488730566))) (q (q (w 0x1a7c1ab835b00a2 0x1bcc2c0835b06ae 0x1f24439885110ee 0x353a014c87d10e2) (w 0x1442fd84230a9a 0x20f434088790052 0xa63fa81290222 0xe246ff86e50a89)) (q (w 0x3912340c2a307be 0xa740f78c490486 0x38dc2e2469f853e 0x7bc62482970c72) (w 0x153c34f898b1882 0x1a0602885fb0d02 0x18e418c859b19d9 0x7ec6a98c891592))))))) (q (q (q (q (q (q (w 0x14443888750d02 0x19fc29085448d03 0x1aae2a68e048d3f 0x18e42d2843d0cb1) (w 0x126c58046f39592 0x13b434885470a86 0x188c310865b05de 0x15fc2c1858504ae)) (q (w 0x31242b687cb0c52 0x214464481d903de 0x1442fd87c910e6 0x1bca2c1c82710ee) (w 0x152c2c18585839a 0x160e2fd887110ee 0x10e621984390af9 0x160c0fd8b990a9a))) (q (q (w 0x4a4014868110f2 0x44441e80510fea 0x1f2c1388cfe8053 0x160e1c483dc8253) (w 0x7442a78cd1131d 0xa408885e304fa 0x9441358cfe8d03 0x153c4c785c300e6)) (q (w 0x178c014827d0d02 0x21d448246818222 0x1bcc25489b28de7 0x29237cc5e305be) (w 0x30429086f91456 0x9f443881cd03a2 0x142060c1110052 0x3222094c12919aa)))) (q (q (q (w 0x3114135898f0ae6 0x30847188aa90f96 0x178c34080c10252 0x306088805110ea) (w 0x197c2d582ad0ded 0x21dc41388730f92 0xa4060887b10fa 0x4a641e88710222)) (q (w 0x150a340c1d90add 0x18b428086210982 0x127c38186df03ae 0x15944738b630936) (w 0x30443d82ad0252 0x1f2443988510b56 0xa441e8871104e 0x2a542f040c190fa))) (q (q (w 0xe341c5835b0253 0x1b62316c3df07c2 0x15ac42f84bf0816 0x15fc25384050e1e) (w 0x185c55487370bc2 0xa8c15582a50c2a 0x16e42e5845b0c5a 0x21442fd854b18ce)) (q (w 0x197c3e4887510e6 0x209c43b823310fa 0x126c24f8dee8c5b 0x1bde43d82ad11ce) (w 0x1f2443988510c5a 0x21f44388051064e 0x1782316c879104e 0x1be663385b908b6))))) (q (q (q (q (w 0xe2c1f0835b1bf9 0x1f2443983df071a 0x8cc43e8051064e 0x319a380c565104e) (w 0x18542bb85cb0a92 0x1862381c59903ee 0x209a387c5970952 0x40c0c7477396b2)) (q (w 0x1dcc717853b0342 0x1c0c1b987cb02aa 0x209c119805110ea 0x18f419247038e1e) (w 0x1fc093840505d6 0x40c0c7819502aa 0x68443a853b104e 0x38bc3b98372824f))) (q (q (w 0x64231ec8270712 0x1dcc03e853b0342 0x21d41b9870302aa 0x1c0e38788270466) (w 0xf440ca84d90c81 0x49c3e585ef00fa 0xe3c3bf853b0342 0x112c50c863d0e06)) (q (w 0xaac39b870f0a9a 0x14443a87010546 0x18b441388790466 0x21f406088790dee) (w 0x209c3e4887310a2 0x21c441e8051064e 0x38ca060c0290222 0xe3c128877f04d2)))) (q (q (q (w 0x170c1ef80730712 0x209c43a854f131e 0x129c53c41278bc6 0xaac0528aa90e6e) (w 0x21d42f181270546 0x774094412784fa 0x319c2dc828908b6 0xf7c1c6838b0a96)) (q (w 0x17ec32f87c910e6 0x1782094c8270466 0x16e4348845b0e26 0x152c64e82ef18ce) (w 0x17ec32f87c910e6 0xa9415388270466 0x152c37c41dd8252 0x7741c586910e26))) (q (q (w 0x8cc09482a7054a 0x21cc43b812710f2 0x17ec32f88270f92 0x196c46585c6824f) (w 0x21d442f869b0452 0x23c46108b330c6e 0x165456488750bc6 0x2a9c51f4129824e)) (q (w 0x28f42ba87cb0bde 0x165456481290a9a 0xf7a093c051024e 0x77615681298712) (w 0x20f4060812710f6 0x181a1e8c1110052 0x153c66985cb1bfe 0x320432d444b90e2)))))) (q (q (q (q (q (w 0x13b41458737010e 0x9a4136848d0946 0x17142a285430452 0x19fc2a785210de6) (w 0x9f4438844b0bd6 0x112e093887b055a 0x28ec218c4310af5 0x1bcc3e5859b03ee)) (q (w 0x14433d867f0c72 0x7dc21885128bc3 0x196c3e5863715da 0x10c643a8ac90cae) (w 0x166c202853b137d 0x1dfc2f085e90862 0x209c43a83df071e 0x2e9c6d5443180a2))) (q (q (w 0x112c21885eb0cfe 0x21ec156882707a2 0x20f408880c1024e 0x1c6471443d18052) (w 0x1645d5869105ee 0x16e44708289041e 0x21cc428854b07c2 0xe341c582330f92)) (q (w 0x191432f887707be 0x16643c887b055a 0xa22218c6391855 0x21ec156857703b2) (w 0x166c549444b824e 0x15da225c8750896 0x172c14481d9177a 0xe3c3bf854d0896)))) (q (q (q (w 0x8cc0ee80591b56 0x21ec15683d110f2 0x209c01480c1024e 0x196a014c111107a) (w 0x382a02cc59b0a1e 0xa3c0cd819d004a 0x7bc64440c18146 0x49e17386088223)) (q (w 0x125464d82e789da 0x185c2e58dda87a3 0x17860ec8c888897 0x18b60ec810b067d) (w 0xf3231ec96d10f9 0x2c1430a469b8206 0x16541668a368de7 0x1be61a683dc8def))) (q (q (w 0x1dd2380c84d103e 0x308c4064703869a 0x1f860498a648ee7 0x23a2465c5830705) (w 0x7641a688cb05d6 0x308c41d48cf853e 0x233e3b988cf11db 0x5cc4678c2310d9)) (q (w 0x22c415d83de919f 0xecc66f8c911816 0xa74125823f0712 0x764175833691f3) (w 0x264657c8382930f 0x1ebc09188f9130e 0x13dc639890b1096 0x233e0d6829f119e))))) (q (q (w 0x23e64068a650f3d 0x267e0438547092e 0x1eba4dfc49710d9 0x2a4e40e8a1994ca) (w 0x70a54acc8d0325 0xf7c1a183490562 0x28644854aa587ba 0x233c043899f09ee)) (q (w 0x2866155898c933f 0x2f3c50c8a650f35 0x2445494aa78ee6 0x2992553caa70f5e) (w 0x242c3d78ab18122 0x267c0768aa709ee 0x1dcc4c688ec933f 0x7738546))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,653661660108608198324290461710),(20,12886425686),(30,8560329705972183711912),(40,12483739734),(44,136904701452441),(47,247610677466957843638193053736),(49,626464157735231702525732356240),(51,111611974123661),(56,129207784136843),(82,1139543212648169648),(83,1582191371073917348503010435743750),(88,11678122127),(89,9150670557827942441133),(96,963141229284199198746736869407),(101,941344690694856838),(105,66498631687124958158471313),(118,1425454),(126,6567734527056520831059),(135,100065759379479),(136,837770148085883049),(140,117570471175457090184601610),(147,1121515062055010352),(148,12684107824),(181,6899789433930282745942),(192,138550948839510),(193,76171514195260715071594663),(215,80273610948643),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124806650757288),(224,9335137998564903846064),(225,14905419600110310195234),(226,92918531571846),(227,95117554827398),(228,99515601338502),(235,194620672491619),(238,103911432658991),(244,139101174407344),(245,10847144907794660253702),(246,10847144912192706764806),(248,8892199934474763706503),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(260,1035927981531652230),(278,2170465435547780508135207559380998),(282,123315008933712692035092530),(283,563012080190840879),(284,10994520702001000833034),(285,10994736874783114616842),(286,10994736881380184383498),(296,837765199746654346),(297,1053937981860438154),(298,1053944578930204810),(302,1115158413742489773173568690765328274136637454),(305,1115162498626862568999740453831568170053509146),(322,569507732847745896954561257519),(340,100617126535334),(350,2271877479334687806636249575604240),(370,1080969475564880016),(371,1121458435595567152),(374,170161290062386623195773580338796792447010),(376,270248416926547987),(384,7822288785896996495509),(385,102266796671155),(386,100067639189650),(387,102266662445202),(392,94011465785358),(405,47282154364943),(424,1085497266528444561),(426,35738087759897),(435,14832836705),(436,9187564044322738634838),(447,6899906541816393212043),(458,20771215838525594552040946039781605407),(459,2434136767347830231678982132613144),(468,129206173704365),(487,1135012671898730652),(488,76473745415912861519700016),(498,75264524628591471362441389),(507,14794739153262386675778),(513,16711983256),(522,1085492868750647441),(523,12027736546106405347334),(526,1139547611097038878),(529,127005875372207),(534,1121528814205984944),(536,76473745650166568704188588),(537,127008761258150),(539,16711819465),(540,127008760971415),(541,132504641470601),(548,1486230763086635018),(549,8892267489015909785660),(560,108807751488354105707266086),(566,1080992019110232231),(574,139103993348301),(584,563012082808250445),(599,16107839632),(600,134702725243019),(604,1522263958689046546),(611,2103176550423162380330),(613,1139544862318485692),(615,138554908500148),(623,1139539913106481325),(632,122408203798455938494070850),(645,75264524628591469214933137),(650,16644776088),(651,819754099772031030),(663,307039356319737415769300418588),(669,1139536064882999453),(678,1917155),(679,1884387),(680,136355885244595),(682,29922832695026112912244742),(691,37781330205429361757511722),(705,12684107832),(706,1139547611030405301),(707,1139547609687875765),(708,136905574031457),(709,2535600816102142132265419658395682),(710,1116992771535577142),(711,13282160193960348811304),(712,13282196222757367775272),(713,13282196226605859799080),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621220008),(728,1139531664621674667),(733,1121515061384069190),(736,127558852821209),(747,309519165554809388900131659790),(748,136349643186256),(750,13429734148749317087276),(751,6936818044912748880042),(752,102266863779879),(762,1080994218401956012),(763,846779546498138282),(764,1135039063399170220),(768,4464621025927824416824),(769,7084058690442968703023),(790,12281241623),(791,1085466478122246230),(794,13724936103172250435636),(798,1116961433239339068),(799,1117027413601517748),(800,136355885252788),(801,138554908508340),(803,170161290062386623195773580339346346934306),(810,16711983320),(816,136903693975634),(832,91816201084998),(833,14351864145614343323654),(834,68727597580338),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(842,3318025),(843,3350793),(844,837768498281513018),(845,623979815212880184710983262357),(847,1139540460714074192),(848,3186971),(851,3318043),(852,3350811),(853,128658363957391),(854,508963937799643153),(855,14794739135668052885538),(856,14499591248083033849922),(857,3187043),(858,846779546028261515),(859,3186983),(862,3350823),(863,11695686131284848214050),(866,3350827),(867,9187564044322335940742),(869,11548112178695171801122),(871,626472924403067052013064569032),(872,97315168198715),(873,80273610948675),(874,2028448957264014187361744988487686),(875,6752197464743073595478),(876,14647165200672710262850),(877,3252563),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285323),(882,9334899240155627520048),(884,74962256307231708096618664),(887,9187451382858294943823),(888,80273610948709),(889,76171514199765414210568364),(890,80273610948638),(891,616566985941803192001534238888),(892,66524816048183),(893,132506923581645),(894,1035908187906162790),(895,1080944184179867760),(896,9298023804341949767740),(897,6715317470896962609180),(899,20106926473090276269509791982956380226),(903,1085494517279621265),(904,122406174417886809864421391),(906,702641815480746012),(909,1116972981198831736),(910,1053941280395296874),(911,1026919683100868776),(916,35738087784477),(935,810742502202212376),(936,1139539913106604205),(952,1085489020191482032),(953,58035154753548691671023633),(969,20106662767097666646072554816033570850),(985,9335156013510417530907),(986,783706608773414958),(988,819735405792378934),(990,139104932995265),(992,864771402066083904),(993,70729097265498520043225259),(995,80273610948686),(997,98967590600790),(999,80273610948704),(1001,8633918497494601515146),(1002,125903880405126),(1004,20106601897586841678289148997976522786),(1006,9298244509318241714380),(1008,391856601981771793),(1010,626472924366164552817562976456),(1012,1135006073687965820),(1014,837765193504604186),(1020,2150190459932258264771172367613983),(1022,71032730339644719739035662),(1023,842273746773524627),(1025,62128917250127),(1115,783705507583754289),(1116,13429788191944845393964),(1117,8855301942176215605295),(1118,508960089509019718),(1119,125359158403281),(1120,783720353071489158),(1121,102816283074587),(1122,544999334170386520),(1123,8855473062466563088465),(1124,1080943081916342302),(1125,842270997188452408),(1126,1058448728514674830),(1127,23021416341734270950494154547625670297382990569489),(1128,103366642720795),(1129,100617059246215),(1130,842273747780214938),(1131,62126769504303),(1132,8855139778499468304443),(1133,100617260572819),(1134,12282380311),(1135,6752310054181652938822),(1136,481917598943272974),(1137,6862972480582209224718),(1138,4464621021529240969264),(1139,4464621025927287545904),(1140,544971292731129894),(1141,562985691509096496),(1142,864744460675186705),(1143,30238650343438),(1144,1139543212648366288),(1145,1044962122311065775),(1146,80273610948694),(1147,1134987379708313724),(1148,100061397237774),(1149,16980418780),(1150,100065961238662),(1151,869298093920985248),(1152,1116998272918667321),(1153,1040432131183337622),(1154,139103523545288),(1155,136345415245854),(1156,32439284318230),(1157,136351656386614),(1158,136905573671081),(1159,1116998272918749241),(1160,7121294490094010843182),(1161,69823878667341090608521391),(1162,14315123807345938333762),(1163,16980418748),(1164,103366643761291),(1165,106115422896301),(1166,1139516821147631770),(1167,103366643826827),(1168,1139516821147566234),(1169,6899852479376994861102),(1170,1058448728581857446),(1171,1062978718233223343),(1172,132504104698031),(1173,32989308706842),(1174,9298280537558256320614),(1175,1121524407836917846),(1176,1139543210634641553),(1177,1044962120432017583),(1178,103916131229862),(1179,15368110094),(1180,1040432130981970062),(1181,1134992872366907451),(1182,68723839205405),(1183,842269348726947979),(1184,544997684231585830),(1185,614054529363309102598229131288),(1186,128649773473822),(1187,128649773473888),(1188,116560246309013),(1189,7563885732483294199948),(1190,842269899086766219),(1191,1085481871218122919),(1192,74962293209726508034556072),(1193,134702658117778),(1194,869295345141883022),(1195,869297544702107818),(1196,2040037),(1197,102816619348115),(1198,102816619372691),(1199,132505715417264),(1200,136351119515694),(1201,129206173802669),(1202,35737886384145),(1203,842261651407437968),(1204,6494024117452704669832),(1205,132506721296433),(1206,68727597662268),(1207,5111781311226231937892171847663784),(1208,16616688732438838669006218255830958086),(1209,2028404384168011861222355525255174),(1210,138555109056542),(1211,481917598876090382),(1212,103912238383212),(1213,8633913992245169733770),(1214,32439351566358),(1215,9150422825756194070571),(1216,463924642386993199),(1217,563013732344274973),(1218,129207784259693),(1219,98417498316822),(1220,1085497266260017296),(1221,129207784038539),(1222,66524816007216),(1223,1139543212648317098),(1224,846779546228482070),(1225,96218408665131),(1226,9335043359741414219832),(1227,508963939007463441),(1228,1139544862318485724),(1229,864757652734271518),(1230,136355885293748),(1231,343045835818860992051573847469060132626449),(1232,79171280035855),(1233,139102986403957),(1234,139100838338653),(1235,139104060407989),(1236,103915594293390),(1237,123615875086320927760302090),(1238,16443400338),(1239,788222854663643278),(1240,139102986403949),(1241,1085497268072218825),(1242,1044962122311188519),(1243,131947905556497),(1244,138546586230862),(1245,8892267489015641079864),(1246,1139544860908855483),(1247,1116958684795772945),(1248,130304007086160),(1249,1080959577744744497),(1250,70730646769417284110114830),(1251,563012083009683516),(1252,563012083009585200),(1253,7084252354570109820987),(1254,8855301946026721869968),(1255,14563418204),(1256,544999332425170969),(1257,563016479713722393),(1258,136903694622889),(1259,1058442130840731787),(1260,1049464071731683532),(1261,869297544030929050),(1262,139104060407869),(1263,9335137998015148269772),(1264,9039899997201130422428),(1265,14564253830),(1266,62128917250065),(1267,6715398548333900587023),(1268,47830836396057),(1269,100617461874835),(1270,68727597629496),(1271,127007620407462),(1272,391845605254864921),(1273,139104597278893),(1274,68723839270941),(1275,9187577554575086420121),(1276,563012083009732682),(1277,1121528813870252208),(1278,106115489833113),(1279,132502963167313),(1280,8892267458776856535065),(1281,134705408598071),(1282,134702725243050),(1283,43432789884945),(1284,32437673631766),(1285,43433863667738),(1286,138554908508349),(1287,508966138433773641),(1288,102815746965565),(1289,14026547288),(1290,508966138500882511),(1291,47832447049754),(1292,544971292731105297),(1293,53332220174409),(1294,106114214789265),(1295,68725987016733),(1296,100616656593031),(1297,106115422724249),(1298,1010189298781407367250928271426),(1299,139101174210713),(1300,1121523865866567833),(1301,14026547292),(1302,436896997308817433),(1303,396364600662482975),(1304,132504104698025),(1305,66497856775238581778325651),(1306,508966138030972976),(1307,1035928531555958952),(1308,132504104468625),(1309,136904701575337),(1310,1121523315976364201),(1311,127558852821192),(1312,106115020071065),(1313,1085497266327126161),(1314,891353100192596835057327996998),(1315,136905372663977),(1316,391843957598208031),(1317,869297544366366874),(1318,132506990280809),(1319,4169428084752130891850),(1320,1121528814205984976),(1321,35737819283481),(1322,12282380423),(1323,123617277192009961460531234),(1324,11878801464),(1325,1085497266527543352),(1326,810743601982406702),(1327,11878801468),(1328,1085495067504287804),(1329,1139540462862344379),(1330,47832447049742),(1331,623997044472088255702203302088),(1332,842269899086971035),(1333,14563418192),(1334,13318846477486608433158),(1335,2535581007851665260734022372622370),(1336,8855306445777454497936),(1337,1085473625619144864),(1338,563012083009781840),(1339,139104932790485),(1340,9335174027361922941128),(1341,85217990074399),(1342,1085496718383251629),(1343,16711876725),(1344,1121515062860415036),(1345,68723839295536),(1346,6174670878),(1347,1139547061341618381),(1348,9187564041575570153625),(1349,136904767709276),(1350,508960090381549647),(1351,130307833028746),(1352,108807788399861599707005000),(1353,1116992771199787022),(1354,4807475826508591366795195292188810),(1355,14564253847),(1356,1139547061006074073),(1357,544999334170198057),(1358,563013732679901276),(1359,1103485275349622938),(1360,15234662450),(1361,1085473625686147217),(1362,122105197422659253374828561),(1364,132506990485680),(1365,1085495067505336465),(1366,30238650351641),(1367,51132592922694),(1368,391843407305367569),(1369,1012659133566734209357168435218),(1370,58830449516621),(1371,2434149150677748454006948261855266),(1372,1058466872805515403),(1373,111605799575566),(1374,136905372786904),(1375,103916064104594),(1376,842273197286178962),(1377,1139543212648243401),(1378,846779545692643467),(1379,1058449279075721355),(1380,139104932921525),(1381,463919145969901590),(1382,1058449279075852442),(1383,1058452027854921882),(1384,134698295296056),(1385,65289816489413132611166344),(1386,68725986951197),(1387,4612194984016132972623),(1388,125359158263965),(1389,16712007797),(1390,2150183021712667094620374800023562),(1391,2150183031385328187778551494787138),(1392,1139544862318100653),(1393,8295725907517614412573992626151447),(1394,16712106073),(1395,136905573015644),(1396,136905372664009),(1397,1121528813870399705),(1398,1121521666105114777),(1399,47833453682707),(1401,563003285574426704),(1402,138554908508339),(1403,136904701575369),(1404,10402127894),(1405,1135044009792274612),(1406,116004383023126),(1407,62128917282895),(1409,106115422879917),(1411,8670987639222433071242),(1412,136903694917813),(1413,9335174032309725266120),(1414,1085496716772614289),(1415,123615875086320927760424974),(1416,1103484725191131290),(1417,134702725243034),(1418,1139547061341741273),(1419,10133692430),(1420,123616834470152191827386402),(1421,526966789893447702),(1422,1049444828666798188),(1424,16644776141),(1425,1085497268072095913),(1426,66526963753040),(1427,1012671525831125987456742391842),(1428,76473708756678421285077164),(1429,12281339943),(1430,139104932790453),(1432,1053968764426928158),(1434,14228807859),(1435,76473745654662473696542925),(1436,12953550897),(1437,138554908549300),(1438,1135044010866057396),(1439,7489887057315329925199),(1440,94015492808802),(1441,128100688592944),(1442,846779546028163211),(1443,1058448728716075162),(1444,94018647244934),(1446,68915745429561424762609803),(1447,123615100291544634567647238),(1448,68727597441077),(1449,563000534983188533),(1450,68725651284021),(1451,117269494144196338226946082),(1453,122105197422654854925770786),(1454,102816485294234),(1455,35738087718941),(1456,106115020095645),(1458,6936818041062914080798),(1459,8892357580805304287377),(1460,792729752825897095),(1461,1085463728873414798),(1462,1058449279075868826),(1463,1085463729074946190),(1464,1139544860908757171),(1465,1085463728604979342),(1466,14831853656),(1467,76472675500278829288685715),(1468,7121294492848293650486),(1469,1049465169229701263),(1470,1040428282691272873),(1471,7121294495598012334134),(1472,103366643761299),(1473,1085497266528559277),(1474,100067639189655),(1475,91812442529806),(1476,562982392705572893),(1477,134702389682322),(1478,842273197621723275),(1479,114912589840528),(1480,9298023808193931870364),(1481,98416425255046),(1482,16616688737389691836617105506075492358),(1483,1080994218401956011),(1484,127005875363990),(1485,788210208669253766),(1486,1085495065357689003),(1487,8523413684433464967302),(1488,32439351566374),(1489,62871263855890825760325768),(1490,648580475258585169),(1492,837770148085678226),(1493,2089335797133173826439968242941962),(1494,6862837375892594237487),(1495,1876088),(1497,132504104689837),(1498,62870636513462784874889232),(1499,16443482301),(1500,76171182131347188388020378),(1501,127008760782983),(1502,128100688822320),(1503,4612172466015042953258),(1504,6751778579394152751146),(1505,8892123343590659915857),(1506,136123914217838376967491923631180024463366),(1507,1139531665762648237),(1508,63778855903282),(1509,1121528814205796553),(1510,129207784546474),(1511,9664061455),(1512,463918595744325646),(1513,53332488609809),(1514,43433863667734),(1515,41875144465333396369748214071780606092),(1516,396364601467789343),(1517,702630267789516861),(1518,102265051004955),(1519,1080966175620202523),(1520,1085496717980573866),(1521,131956830978078),(1522,508960089509019662),(1523,562985691509047338),(1524,105557411618831),(1525,163425616307353245215308726278),(1526,1139516821147066461),(1527,8412584591307564245134),(1528,68915892971992665942253714),(1529,58830852251686),(1530,8412526042313250930856),(1531,98967590600734),(1532,846779546095444141),(1533,56826413423925238221193362),(1534,842269349062525062),(1535,846779546095444138),(1536,56826413414915840278855710),(1537,102814739316764),(1538,1139547061005811892),(1539,864790096045736000),(1540,8892118868581959295122),(1541,9298244509318241452204),(1542,102816283992218),(1543,127008760971398),(1544,1035933472713662528),(1545,9334894774494990540970),(1546,6862977020473640075402),(1547,9335169526511208620205),(1548,1139539913509134509),(1549,1139539913509036205),(1550,842269349196808334),(1551,134704335896755),(1552,1139543212648366256),(1553,53332220174353),(1554,819711762869313590),(1555,1035927977034801206),(1556,106115422920864),(1557,9335151511563211866284),(1558,1058470170803527855),(1559,1892581),(1560,66526963793945),(1561,1053911039865626654),(1562,103366643826835),(1563,1040455770549117063),(1564,788210208870621214),(1565,15906709713),(1566,96768768532615),(1569,121508652867762),(1570,1139540463399272636),(1571,1085496717980590253),(1572,1121530463741853863),(1573,76171514195260715071602855),(1574,14295900304),(1575,130303873360038),(1576,70729023428980979902275750),(1577,544997684567400496),(1578,1085466478122246174),(1579,139100771664029),(1580,139101174456496),(1581,5906235422),(1582,1139543208688459806),(1583,1139532212565377168),(1584,1139547610761617589),(1585,66526963695646),(1588,1121523315976298665),(1589,139104060145757),(1590,127557845319710),(1591,1044888445837303838),(1592,58830784872486),(1593,15368659031),(1594,10201538649),(1595,16644243545),(1596,1085496714558021774),(1597,106114617516192),(1598,83569393999950),(1599,134702456807590),(1600,70427603743407104456769676),(1601,1053925882802675799),(1602,139101174358189),(1603,96768768655499),(1604,102266863780006),(1605,869298643206905886),(1607,1085473625149415454),(1608,128104850071694),(1609,9298280541963685331113),(1610,508966136890007569),(1611,15570501721),(1612,6936818041062713122950),(1613,76471494575357100204613680),(1614,481918149437308975),(1615,9187582055974079889589),(1616,7121262966551994310710),(1617,972865490711019543),(1618,7969808679346547925128),(1619,9335156008563756302517),(1620,75263159357832243644145800),(1621,106114214731921),(1622,3800466176182080364561),(1623,1134986279256858705),(1624,702640713217220636),(1625,8744810635517526139046),(1626,79171347423262),(1627,468430991934480422),(1628,96768767614991),(1629,103916131229846),(1630,69520097627382948394500263),(1631,16175112368),(1632,124806315221163),(1633,1135033558256771143),(1634,614091105974070521880817033383),(1635,9187577558970112794774),(1636,102266863689894),(1637,9150666051479267508390),(1638,62127843434526),(1639,91816402419815),(1641,8707921672960638042284),(1642,837770148085899433),(1643,79172421288017),(1644,1121523862846480534),(1645,9298240006267967209642),(1646,564555066033151200969620537478),(1648,1116991675178483832),(1650,138546586230870),(1651,1058449279075877039),(1653,819708463931637777),(1654,1139544861445783740),(1655,1067447680156934282),(1656,68915893012529460567990440),(1657,138555177107636),(1658,846779546229465235),(1659,70729281732942006387622062),(1660,8892389116999019921579),(1661,1139543211641372845),(1662,68725718106141),(1663,9335169526508390088877),(1664,1067456478330634413),(1665,102816283967627),(1666,138555109974133),(1667,9298276004824792498293),(1668,74960337634145321691955320),(1669,8412557571359201657000),(1670,68915413320611904489603206),(1671,106115422871725),(1672,1135039055613829232),(1673,869298093920968871),(1674,106115489980585),(1675,544997684500291654),(1676,544999334170386488),(1677,124806315171975),(1678,123615100178952994481725446),(1679,62128917282833),(1680,4746648406249975715556685142917288),(1681,56630687883294),(1682,6899906538516717322270),(1683,68915671624569631903293594),(1684,564557181948496943650100715674),(1685,788223404419457159),(1686,68915893003520062491336849),(1687,842270998262898835),(1688,102816619511955),(1689,8412557571358731862166),(1690,8412557571358731853959),(1691,7969817682696907849863),(1692,12282093703),(1693,1049434931854647462),(1694,9298262511619103187123),(1695,842270998598623371),(1696,824254950485901447),(1697,851276548451647627),(1698,846779546565165203),(1699,8670987630975357599883),(1700,76473708756678421285077169),(1701,9298240006267967250602),(1702,648580472037040158),(1704,139104597016731),(1705,127005875388591),(1706,8523422685585472848022),(1707,1040455771018829958),(1708,977369639960068230),(1709,41376846236096820702572865274309132422),(1710,563016480384843805),(1711,1135044011469734057),(1712,8671010152272834715817),(1713,106115557187614),(1714,1121465033202303036),(1715,1135044011738595508),(1716,1135044010798645417),(1717,170161290386944800003175935223805742743586),(1718,544983387358937113),(1719,1139513522210095258),(1720,100617059377302),(1721,846779546028318867),(1722,8412526040113959207050),(1723,98967590600782),(1724,9335137996364001443984),(1725,1035927975088218151),(1726,76473745672688417816248508),(1727,100617462005907),(1728,6752256017036995592327),(1729,481918149437349935),(1730,75264524642109965081100456),(1731,1139516821147631786),(1732,463903200970727471),(1733,1139544861982597307),(1734,100065758928919),(1735,98967590600800),(1736,102264782405655),(1737,564555065922452710034360025104),(1738,1035926881885814886),(1739,139101174407328),(1740,1035928531287474227),(1741,9150620988537844391975),(1742,35738154819601),(1743,864770299735277615),(1744,355825057190502431),(1745,3800421135787424604191),(1746,391843957598109727),(1748,256735417947381774),(1749,62126769537071),(1750,8412557571358731714695),(1751,1085473624947343376),(1753,1135039063398908045),(1754,14905496164052754554914),(1755,134702725259445),(1756,52779712503823),(1757,355810761995763743),(1758,52779779743782),(1759,52781860118550),(1760,6442835990),(1761,134702322532448),(1762,1121465033202040861),(1763,6442901527),(1764,1121465032463843357),(1765,270248416590946333),(1766,4612194984015730008111),(1767,869298093920878737),(1768,869298093786661009),(1769,16624574905800796888358939),(1771,47282154250255),(1772,122408351372412926619615298),(1775,8744598960837414461610),(1776,810745251450986582),(1777,123315045737123898500644930),(1778,129207784259723),(1779,66526963687497),(1780,127005875183751),(1782,950345843306832018),(1784,846779546430816403),(1786,74962256293718159898493070),(1789,563009883382194226),(1792,7969817686545534189703),(1794,127008760971407),(1795,702630267856855126),(1796,477901983808778872989948846166),(1797,117570471193471488694116358),(1798,136905574195431),(1799,702608824829468699),(1800,623997044324487282614945054891),(1802,1085466478122491990),(1803,129758144340138),(1805,563003285037096977),(1806,5755947154282887372817),(1807,508966138030718993),(1809,869290945887281238),(1810,563012081599881233),(1811,16617053857906804222980013733877866502),(1812,13724936103170975105074),(1813,562982392370028573),(1814,1085473625216540847),(1816,9335137998015349260457),(1818,9335137998564904116400),(1820,96768767647783),(1821,105558888120368),(1822,105564995239996),(1825,563012083009781808),(1827,76473745654671820283256985),(1828,16616688732437931716369072554770653190),(1829,1085497264380321884),(1830,47281080582161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2067758,get4 s2067758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2067758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c0ce809310dd 0x2bc6049886c954f 0x1dce3b987af1526 0x242c3d78af114c9) (w 0x267e4cf877309ee 0x1f54693823f1a15 0xcf419f8d7103f2 0x66c0ce81550216)) (q (w 0x76414347d592ba 0xe1419f82878452 0x6741c481550216 0x1a22580c3df0336) (w 0x349c35187d110aa 0x13c1248d7102ce 0x1f5408581210236 0x5e41b2819b033a))) (q (q (w 0xaac58047d582e6 0x1f563ea80ed160b 0x1f5458fcc230f3d 0x1f1c0498d248fab) (w 0xa7c14e81f90492 0x1f540438bcf01da 0xaa23eac8ed12ba 0x34a46434b2f83f2)) (q (w 0x2c12599c24902de 0x2d660768b4b8122 0x35da562c2491589 0xb0c164824906fe) (w 0x151c24b886b0f8e 0xdfe469895d13ca 0x2c025b1c1291589 0x349a5d3c0ed0546)))) (q (q (q (w 0xcfa5d8c2df04d2 0x2445d34c3f962e 0xdfc58f8ba781da 0x349a1bfc8ed0faa) (w 0x1c6c0f7824902de 0x31cc5ac8b2f0552 0x1c6a3eac4f70f5e 0xa8c4ae88d316c6)) (q (w 0x1f563ea884b174e 0xdfc27b884b0f5e 0x23b60d6899f12ba 0x267e5328cb91b49) (w 0x554465c2eb1195 0x1c940918a170666 0x2c7e398872d069a 0x1cf45978b330025))) (q (q (w 0x4c5a683829667 0x349c1378d351a16 0x185c30c8c3f043e 0x151c24684950e86) (w 0x5cc39a8bcf0e7a 0x2cce3928b330e56 0x25744698b630025 0x86c61f4b4d8546)) (q (w 0x1cac0b98bb1179e 0x1c940d68b33169a 0x2d364ae87310e7a 0x23b43a284f7163e) (w 0x2c7e58f874491db 0x2c00781b90681 0x349a1a0cd0b0022 0x9b40c94b5982e6))))) (q (q (q (q (w 0x26fa5b1c3b71a4e 0x26fe2a1854509ee 0xd345d3ca1f0ee9 0x27d43ba4bb189ee) (w 0xbac0948382987f 0x267c09182a30666 0x1db43ba8a7b187e 0x267e27b8bb1143e)) (q (w 0xe0c1c3826b07a9 0xe0c1c487009763 0xccc175819902aa 0x207c3d8834d0246) (w 0x287c45a4701933e 0x30fe043819c933f 0xb1c5d88987053e 0x3c40a74987839a))) (q (q (w 0x2a4064871b1726 0x2ec46708c1d0156 0x28942a24c418342 0x285c436809f1a3a) (w 0x1f8c44d885b14ca 0x22d440e8a258a56 0x1ebc4cf84ef09ea 0x23b40d087010f1a)) (q (w 0x319e27b8a1e98cb 0x3236426884b0ef2 0x59a5d3c4f7174d 0x3a4351c6890d46) (w 0x1dec3b781e1012e 0x3694199819d0332 0x2e9c1a68123143e 0x287c3b64ba789ee)))) (q (q (q (w 0x21ba668c4f7174e 0x1ec466fc12317aa 0x338e1b28cd1103e 0x1ebc53280a310d9) (w 0x3b46718ce9903a 0x23b40d08c8d18ca 0xb046858d0298cb 0x2a4150829d03de)) (q (w 0x1e1438a8d258492 0xcf41be829c9a53 0x6640cd810b010e 0x287c6944d4f82aa) (w 0x23da694c8d312ba 0x13dc69488a11a4a 0xa72692c8d312ba 0xe9412480a914be))) (q (q (w 0x349445a878d0e36 0x362692c95d11a6 0xe14032806b1426 0x12451083d50e2a) (w 0xcf2694c1cd0396 0xd6c3234da7962e 0xf645804db187ba 0x342c12b8db113da)) (q (w 0x34a43be80a31b4e 0x1e0c3bd80ed12ba 0x1df2694c7850ede 0x2c026eac1551416) (w 0xa8c3be8ddb8146 0x3b43b68dd51a52 0x13dc50f84f71a4a 0x375613783849a53)))))) (q (q (q (q (q (w 0x11444b14ddd84f2 0x37ae127838507aa 0x379c6f7cb0f0dbd 0x1494294886f0146) (w 0x13dc69280ed0a86 0x1e3c3f3889f10ba 0x1e32694cd290f62 0x250a6f9c8b5143e)) (q (w 0xf7415382a516aa 0x3b41938133127a 0x1e341d2852b1a4a 0x34960d08d29116a) (w 0x37de2078c711159 0x31946fccd251919 0x23b647681a118cb 0x5cc4658a490f45))) (q (q (w 0x232e41f8811121e 0x76415580910519 0x28844ae833b1246 0xe0c1d983b71b1e) (w 0x10a40224dfd870e 0x1a3402980bb017e 0x66c0ce81210236 0x234c49140538d2a)) (q (w 0x14c04880ed0177 0xe8c1ec83850386 0x4cc4b684298712 0xbfc42987cd1102) (w 0x25b61ad83571bfa 0xa8c4448cc50551 0xf7c2e585fd01da 0x20fc441866b1b3e)))) (q (q (q (w 0x1f3444081330852 0x37f431582ff10a6 0xd6c1ab87390f46 0x193c325888b107e) (w 0x1f62214c88b0c56 0x19ac1ef846304ca 0x11406145fd96a2 0x14c22e8465011a)) (q (w 0xf640e1869509e2 0xd6c4b685fd0746 0x214c3e688810266 0x14e3158b5109f6) (w 0xe2407680bb0709 0xbfc02983dd12ca 0x1ce444584291bfa 0x5cc029c83f0f46))) (q (q (w 0x6b4476888d1196 0x1e0448789f48177 0x369a061c88d107e 0xcf409689231b72) (w 0x192a214c95d070e 0x35ac2fe8889149a 0xd6c151852d0b96 0x2d441ef866d0cd6)) (q (w 0x1f34440862b13ea 0x20fc3c083a510a6 0x5dc3e744f1911a 0x68427844fb825a) (w 0x2ee476888b0176 0x14b628b85a11035 0x14b22fecceb0e59 0x59a34ac72d0576))))) (q (q (q (q (w 0x70c35480010006 0x148c2938dd90dbe 0xfbc1f984ea8003 0x1cd42408a2e8007) (w 0x151c2fe8a650172 0xfcc31040b987be 0xd0c50b800107ea 0x84c34a855904ca)) (q (w 0x196c31483df0cd6 0x2e427684f50cb2 0x3b2000c3dd1aca 0x21c0ec8283053e) (w 0xedc00040b98546 0xd941c183890766 0x168430c428382f2 0x1a5625e851e8ab3))) (q (q (w 0x64c0a1810515f5 0x41db838504da 0x60d0817906ca 0x1964033850d0d29) (w 0x40c18e82fd0326 0x40e883b300cf 0x605d81a10506 0x2f3c0768c9119e5)) (q (w 0x1c7c0d08a65010e 0x2ec03380bb12b2 0xc12033c3890342 0x9b40c987d98202) (w 0x684141806703a2 0x41c483850176 0x3b41258c9280cf 0xa8c15d89651036)))) (q (q (q (w 0x1abc366836107c2 0x204c32281330416 0x17f42a343618f6e 0xaac14546af89da) (w 0x1c7c11f80ed13ce 0xd843578659063a 0xe1411480670e5a 0x41c483a3073e)) (q (w 0x2ec4ac81a10506 0xd2415a83e08003 0x60b9800080cf 0x378c6ec8a571549) (w 0x125c2a3854509ea 0x1e743c880670f3e 0x684141c7250f4a 0xe9a000c0010f2e))) (q (q (w 0x29ec40f43618d7e 0xe9e5538746873f 0x440f87b10342 0x60c1618d0a8003) (w 0xcfc6a78b9903de 0x664048810b01da 0x1abe0aa89590336 0xcfc10f8b631a15)) (q (w 0x196432b813f0286 0x2d8c005414392b2 0x1940c946bf9442 0x270c1ef48ed870a) (w 0x87c11185a10536 0xe241db83771a16 0x196c35f81bd11da 0x50c69e8b3b020a))))))) (q (q (q (q (q (q (w 0x25744ac81a105f2 0x87c00781ba91db 0xedc09f812d0cb6 0xe0c19e833b0766) (w 0x25640b988ed070e 0x600080bb12ba 0x66429581230ee9 0x25b61a18b5a91db)) (q (w 0xab440d852d0de5 0x103c4c049e78546 0xe9450b87749303 0x1bca476c8ed1aca) (w 0x29ee16d8a4d8b42 0x405d815511d9 0x3b415688b291db 0x23b41cf4aa58a16))) (q (q (w 0xe9467e8d64873f 0xe7c3d888ed8eda 0x1c521cfc0010176 0xd0c3454aa78492) (w 0x33ae05c8336998b 0x359267ec31d15cd 0x30740764d4f874a 0x367e04380a31ad7)) (q (w 0x92c6ffcbd501d9 0x1a8a701c389070a 0x674709c099013e 0xd945d8830501c2) (w 0x38663b7877b0246 0x33f41c1832115cd 0x285c3be8e1915cf 0x15f43c34e199a9e)))) (q (q (q (w 0x101c207854903b2 0xbd45778627066e 0x6640ce8e1301d6 0x1dbc3bd812306ca) (w 0x92c6954e218efa 0x38642958e209a57 0x388605d8001073e 0x38be1ef8b5516b5)) (q (w 0x1dd4719c3a51b89 0x405d8e211c6f 0x353e6a7876c9c43 0x196a71fcaed0cb1) (w 0x353c05d4e418b46 0x1db2722ce210002 0x38847228e4f8a56 0x15542dc4e218002))) (q (q (w 0x11fc04f8349115e 0xccc701815902ae 0xe840cc819d0a8a 0xbac1c28229073a) (w 0x48c43783890706 0x9e4138842c9c07 0x67467583de9c8b 0x2b9c5d882eb19d7)) (q (w 0x1ec43c781231c06 0x380e0be819895cf 0x1b7c20484f5145d 0x5640ab809f0d1e) (w 0x21bc0918199033a 0x2b9c29285290f62 0x1e3c3f3889f10ba 0x39460518a6495cf))))) (q (q (q (q (w 0x1024729c4f509d1 0x2b9e573881e9cab 0x405d839f1c42 0x7ec5b58182873f) (w 0x282c0764e2192b2 0x25743be871511a6 0x23b40aa81771c66 0x25744698aa69caf)) (q (w 0x6f40238d36954f 0x257432c8d3d09b2 0xc8409f86589a6f 0x39665d88383067a) (w 0x28c0ce862d051d 0x8a455380ed0eda 0xe241d283850efa 0x30746b88d0a8c5b))) (q (q (w 0x396e7278d64954f 0x2a41248e210541 0x257446987151c43 0x76402d828e9cbb) (w 0x46c19f86a31cbf 0x6740cd810b0242 0x1df472e80ed0146 0x14ac727877b0ede)) (q (w 0xd9431681ad1aca 0x142a316ce571cb2 0x195c0ff846d05aa 0x143c2868b3b067e) (w 0x34dc0968a210016 0x256417c817711ee 0x5dc47b41ff92ba 0x18b44ae833d025a)))) (q (q (q (w 0x7fe31681ad03fe 0x2c3c2d08d9f1a15 0x13bc36f88b30cb6 0x124c247849509da) (w 0x256443785450a86 0x1e3c3f3889f10ba 0x28c55388049b3f 0x380c0cd810b010e)) (q (w 0x2a94685480582fa 0x34dc51088d30a1a 0xa8c4ae895911ee 0x2a9e27a8a1a954b) (w 0x3b405189ab0dbe 0xf7c552804f1c42 0x1494294886f100a 0x25640d687b11b3e))) (q (q (w 0x1e3c3f3889f10ba 0xe7c31681ff1cb2 0x672000c0bb0002 0x48c41d81ff8126) (w 0x6843cd87311012 0x3b45f4819c873f 0x13bc36a48058f36 0x55c04f8aa5891e)) (q (w 0x6742a2854302b2 0x210441d8e550332 0x1de429588390f7e 0x380e3cd8123109a) (w 0x380a72bc5a11091 0xe7e0008809073e 0x5bc2588b63180d 0x196c32c87c1043e)))))) (q (q (q (q (q (w 0xcec09f813b025a 0x2d8e4ae8843067a 0x211c6938a751cad 0x15fc3e08ab900e6) (w 0x41432d851f0d7e 0x34f459d89ad092e 0x210c0b981431076 0x2d8c17c895d109a)) (q (w 0x1cc41cf80bb035a 0x273c69b46bf8002 0x46c2498aa494eb 0x20142a285430242) (w 0x20ec53a804f1c42 0x1e6c41c87bf1082 0x21340d087790a56 0x39640858af894eb))) (q (q (w 0x6843cd8a75067a 0x41cf86bf14eb 0x7fc43040018176 0x1e8c35fc123073f) (w 0x2d8e39c8aa59022 0x2f544304e578002 0x33aa730c1231cbb 0x22343c083a50246)) (q (w 0x221c2ea8bbe99d7 0xd0c114824b0386 0x27d414e868d0692 0x21c04f809902ae) (w 0xf7c0ce81990546 0x39840768ceb10c2 0xe9442987cd1102 0x2efe091888d0f02)))) (q (q (q (w 0x204472b81a10f46 0x1f3a675c001107e 0x37f419e816f025a 0x27541544dfd92ba) (w 0x349c0a181ef1676 0x234c3e7892302de 0x37f417c8b4b01da 0x4441883f0f46)) (q (w 0x6b467580bb12ba 0x188a0a1c0010e72 0x8f4189866b0b5a 0xa3c34686c316b6) (w 0x27d40cd81d902b2 0x48408d82a5067e 0x28c5ea83df0216 0x1f34440836510c2))) (q (q (w 0x8f617583a510a6 0x3b44698e210f9d 0x8f64ae888d047a 0x8f419e84fb1cb1) (w 0x6843c087a312ba 0x40a184fb907e 0x2b52000cceb0176 0x67409187750bfa)) (q (w 0x2ec66f881e8177 0x345205dc0ed179e 0xc74336871f0712 0x150c27686590c52) (w 0x3ac273414392b2 0x1b2427686830b5b 0xc2418e83630cb2 0x83c010829f17de))))) (q (q (q (q (w 0x21c02a81d90362 0x285c19b83330006 0xbac1eb812314ca 0x50a364c9590c8a) (w 0x1b243ba881f0a56 0x68c09980bb1a1e 0xddc14d4143834e 0x1c945e9879e8d93)) (q (w 0x50c66fc7b11c9e 0x150a0a1c1a70346 0x13dc3a24ceb89ee 0x2c924dfc9bf0a86) (w 0x2c926fec78d1962 0x37f429588b5195e 0x69c0d18dfd937e 0x324454541438286))) (q (q (w 0x5541c183e319e2 0x2ebc5328a17010e 0x17f42a24a8b8c8a 0x1df2545c1a71516) (w 0x38863ba87230fc2 0x388429583a7103d 0x69c0d180bb1516 0xb6452640bb8286)) (q (w 0xe9e15186f28287 0x337a545c43f0099 0x2ee0d381a30176 0x37f2710c90b0a85) (w 0x2ee0d381a30176 0x26dc39a84950e85 0x219c24b873e936f 0x13b432d89b70b2a)))) (q (q (q (w 0x342a72bc5450a86 0x196c730cbb30b42 0x2c0c13489da9cc7 0x6e4258800e9ccb) (w 0x4b432d8659043e 0xcf419d891b027e 0x26dc2768e628963 0x25640d385450a86)) (q (w 0x378c571819c9cc7 0x1dbc3c1877b09ea 0x1df404985470a56 0x398c29587231962) (w 0x1222571c1a70346 0x398e2a3819d09c2 0x21bc6578e678126 0x12c40d38ae30e8e))) (q (q (w 0x405d895912ba 0x25545f78bf48963 0x2440768d0f12ab 0x12c46fe4ae3810e) (w 0x12c600081a70346 0xbe46478d1f0f59 0xe040968b4897df 0xf9c5f7833d0706)) (q (w 0x1ec46b18e4f0e4a 0x25740d381a30962 0x1b22258c0010176 0x342c0f78d15058a) (w 0x1ce2364cd0f12b2 0x2d8a35fc8110d7e 0x2d2600081a70962 0xabc68581431111)))))))) (q (q (q (q (q (q (q (w 0x764357828d1cca 0x21845ea810b067e 0x1fdc17c888315c6 0x55450346af8d92) (w 0x261444346c99cca 0xe241bb8c710cd6 0x22142a783e7081e 0x1b246858d550436)) (q (w 0x674085833f03b2 0x1abc445862b10c2 0x223417c888315c6 0x2b8c6d346af8f46) (w 0x1f3c48f83ab1106 0x1abc4ae833d025a 0x12c439c87a31692 0x15ea000c001034e))) (q (q (w 0x135c57a44b18b3a 0x429089cf0cb2 0x1fde05c8a648d93 0x233c3b984f710d9) (w 0x42908bd3010e 0x29241a68a928ee7 0x2ac407647738ee6 0x14845e9883b0ee6)) (q (w 0xbac2908e210002 0xcca3b9c6c90002 0x207c45a8123069a 0x1dcc58f48cf909a) (w 0x386470147738d92 0x38dc40449858342 0x146c29081a1130a 0x21324c2c0010ee6)))) (q (q (q (w 0x68428d898515ce 0x30f24c2c0010ee6 0x1c6c023814f14be 0x310418d82fd171a) (w 0x261c1d2899f09da 0x323428d87010f1a 0x261446787730342 0x261e091800105d6)) (q (w 0x3b46688bd510d9 0x32341b28123130e 0x261446787730342 0x1c04076498785d6) (w 0x2a4e6468365174e 0x233c54989871039 0xbac3b981a1130a 0x233e67587ae8ee7))) (q (q (w 0x429087730d92 0x6240c383828d93 0xe0c4f085888ee7 0x1dcc28d8bb103a2) (w 0x28924c2c0010d92 0x48c72a899f09de 0x2a4c3c6881d10da 0x1c0467180ec930f)) (q (w 0x26146468987116a 0x1c0600086c90ee6 0x1e6c6a789750cd9 0xe0c1c487010f62) (w 0x148436487730a36 0x135c69e46c98002 0x436485890e03 0x13dc3ea87448b13))))) (q (q (q (q (w 0x1b241bf8b4c8fab 0x1f54425437f8342 0x1b240d0837f09ee 0xdfe36482ff0b12) (w 0x6b4364862d14e9 0x1b2428d85211b3e 0x6b23eac00106fe 0xdfe3ea837f18ca)) (q (w 0x6b428d8e591bf1 0x1b24000837f0ee6 0x14842c488ce86ff 0x34922c4c00106fe) (w 0x16243b981ad0c5a 0x1b241bf87b10f36 0x3554236437f8002 0x4fc2878e61067e))) (q (q (w 0x37f432c865712b2 0x146c73281a70e02 0xdfc05d80010346 0x37f45db865888db) (w 0x11b419e8383027e 0x68c0d380bb0a36 0x1ce205dc00106fe 0x48c0d0837f873e)) (q (w 0x20fa236c0bb0f46 0x11b405d87a3177e 0x3b40fc892288db 0x61c5a5833f070a) (w 0x6b439c813f0312 0xbfc38084fb0cb2 0x20fc3d1846d1022 0x30a236c0010176)))) (q (q (q (w 0x14a061c0bb1196 0x30c27881a1030e 0x2ec446846d1116 0x2efc40840538002) (w 0x14c3b9851b0852 0x405d87a3107e 0x1ce43578b628003 0x14c6d38aa480a7)) (q (w 0x69c39c88610126 0x605d87a30002 0x1d5a05dc0f10609 0x10f428940c389f2) (w 0x10a632c865709a2 0x11b62d082db0c31 0x8fc268c2c10539 0x162621b8c8089f7))) (q (q (w 0x18b66c681170e95 0x1a8a357c24717c1 0xa9c0f646c981d6 0x16c6d1828b051e) (w 0x1b7c35186bd00ba 0x148c29384930336 0x48408d85430a8e 0x34f235ecbd50146)) (q (w 0x1654706865b09a6 0x1f5608a8bd48ee7 0x232e16381ef053d 0x20a467c00f1ae9) (w 0x40412981930bd2 0x19fc182826f001a 0x252407a814e8107 0x12432c8637060a)))))) (q (q (q (q (q (w 0x13042974923965a 0x2cb4491871e930b 0x1240a749878caa 0x27866d587ac933f) (w 0x1862512c2ad1035 0x247c0dd4a759426 0x185a549ca550702 0x17a45764aa58bde)) (q (w 0xee41da8d8e9563 0x2b9e0f1828c95c7 0x70a57ac5e318d5 0xf7c1ad83570742) (w 0x1c7a58fc2ad11ae 0x22b25a4c2d505b6 0x12925a6c8b10bc6 0x1b743588b1f0dda))) (q (q (w 0x19f4314864b084e 0x151c29085250a52 0x2e40ce44a58a86 0x1fdc1f046b1931a) (w 0x1fde1dc8d008ddb 0x2c7e1da8db70cf5 0xe0a5b1cad10cf5 0xeec0b985870106)) (q (w 0x20e0d68c570a72 0x2e9e0e8826f0bbd 0xc1400682531701 0x2efe5d38c2b0c72) (w 0xc1423580fb0a3d 0xed41bc86770bea 0x31c25dfcbbf0772 0x31060f18bef881e)))) (q (q (q (w 0x17bc632caed130d 0x40d08bbf0bda 0x17a46324c6b8ac2 0x6842b08c6b0bd6) (w 0x28ac06c4c658002 0x2414134826d0096 0xee433f83850a42 0x89a640c1d318d7)) (q (w 0x2e7c1c4820914be 0x242a682531702 0x147c329844d001a 0x1c7c57689050cf2) (w 0x143c0a389e312b2 0x3ec05a8c81130e 0xc14004800d02ea 0x20c0d08c6518c2))) (q (q (w 0x1f0c1c041478002 0x21ac728881a8413 0x1f0c2f68e3e8f87 0x8241c486731b56) (w 0x278e3fb856101da 0xcc61d822301b1 0x1244cf865b11fa 0x233c31b810915da)) (q (w 0x5d467785870cfa 0xe041c1891f0a36 0x23f62f487f70ac2 0x23f41c48dab0f85) (w 0x20c0d089e30bc6 0x23f60a3800101da 0x18524cfcc430cfd 0x145a5cfc5a105b6))))) (q (q (q (q (w 0x1f0c5cf8d771ca2 0x2e7c4354c3b9b56 0x233c2e24c439aee 0xee461d4c65837e) (w 0x23f4630899f0712 0x40768083028e 0x23f61dc8acc828f 0x2b3641d8e511011)) (q (w 0x2f520a3c0ed028e 0x51c43088111b8e 0xee45d3414781da 0x2bb42f48bbe9903) (w 0x6846408987083a 0x1e9c6354bbf8f4e 0x320640187ac98d7 0x261c20e8c8d89da))) (q (q (w 0x340ba80b518d6 0x2efc63083050012 0x28d25dfc79f0342 0x10743d68a35855a) (w 0x31ba635c5cb0fee 0x10744f04cd18afe 0x267c1c483b919c7 0x1e6c3cf8bbf18d6)) (q (w 0x404181470f46 0xee46ea408381da 0xaac04a828a828f 0xe1413481c0977f) (w 0x33ea680c3b9028e 0x391c5cf4d258772 0x35d628d8d249a9f 0x143c4824d9f9a02)))) (q (q (q (w 0x30126eac587165a 0x380e1dc8df9828e 0x16fc1294e1983a2 0x15440a3851f00e6) (w 0x5cc33e83830cfe 0x388662b85390776 0x1ac61a686b10669 0x1e7c406886d0246)) (q (w 0xd3424a881a9c7f 0x33a427b864f0a8e 0x1be46d5881a9cb3 0x18a433e8e618712) (w 0x1eb272cc51b1cb2 0xd3446b8e699492 0xab424a88e69cd7 0xe0c1758e6b1036))) (q (q (w 0x33a472cce591cc2 0x207472887ae9cc3 0x26942a14e6b81da 0x281418249a58c9e) (w 0x146c0ba837d0cfa 0x19f42a8851e9cdb 0x94c0398b750aa3 0x82427b8e6d070a)) (q (w 0x39be0aa819a9cdb 0x150c24785251bdd 0x39c66f38def8a8e 0x202c3cb87750146) (w 0xe2437c88130f6e 0x178c73584f71cda 0x3b471f8e610bde 0x14844ee4e619c42))))))) (q (q (q (q (q (q (w 0x22c41568aff07be 0x1be24eece3f1cb2 0x13dc1a68b630712 0x2dd65ba867e96c7) (w 0x145c16d8a130c2d 0x2d8c5ba83b9076a 0x39844ee8ce909ee 0x2b343cd49dd81da)) (q (w 0x20424eec0ed13ba 0x2d8e4308acd9ca2 0x6b44ee8b758f46 0x3b400080831c42) (w 0x1cc2df8a8e8107 0x19f433f89ad0a3e 0x315c29c83bb02e6 0x2a3e5de865a93bb))) (q (q (w 0x5dc28f4bbd8b96 0xbe438f81f50372 0x241425e85f308d6 0x1434576833d067e) (w 0xab45de813f0a1e 0x8220fac95d12b2 0x353c6cf85e31a16 0x25640fa886b097b)) (q (w 0xab41e841f581da 0x55450583d18f5a 0x28c7374bbd828e 0x39664d6851e98af) (w 0x1cc2fa8c2b0a6a 0x288451a86ff049e 0xe141c182f90e3e 0x172c4ae895918ae)))) (q (q (q (w 0x1c7a5decbbd07a2 0x2ef2730c2f91a9e 0x3b44ac81f5097a 0xcfc10f834083eb) (w 0x19cc32c8657027e 0x25640fa83b9076a 0x4b41228b9283eb 0x12c2d1814f1a16)) (q (w 0x256457684050cb6 0x14d426b83850212 0x19fc33d899f0a36 0x31844ae89dd0213) (w 0x39ae22885c6897b 0x310e6308dab1885 0x152c587870b1489 0x398c4528493081e))) (q (q (w 0x1914455854d147a 0x39b642c88970fbe 0x1c7c51086ff1cd6 0x1e2c0518da706ee) (w 0x39ce4ae89590f5a 0x3c73ac1b90675 0x2e7c6858e778016 0xee46218dab1ce6)) (q (w 0x7d463084bd0712 0x3b44ae89dd12b2 0x310e24a8e6283eb 0x39ee2f78e799092) (w 0x36b64ac812d1b59 0xbe438f8d4f1cf1 0x39ec6d687c1123e 0x212273dc95d12b2))))) (q (q (q (q (w 0x195c6a7857f142a 0xee41da8673180e 0x39ee4ac85cb1cf6 0xee46038b9f1cf1) (w 0x2fa473d8c61097a 0x3b40fa879b1076 0x196c69c858883eb 0x5dc57687e50f9e)) (q (w 0x9ec2f982750a36 0x25640a385eb0bde 0xab458047e592ba 0x1c7c6a788891603) (w 0x36b43e7891f05f2 0x42273dc95d12b2 0x257473d81d10fca 0x353c6d588888213))) (q (q (w 0x28c084838915c6 0x7d43d1883f10c2 0x25744ee81ad12b2 0x7d600080ed0106) (w 0x1c7a3f2ce470c29 0x37e648b83831bf2 0x6f40238d3901b1 0x9d432083fb0956)) (q (w 0x34943fb827b0be6 0x19fc33e895d03a2 0x1c7c69a81c48be7 0x391e19e833f05f2) (w 0x42c09681990de9 0x146c0bb85f31c8e 0x391e48b895d02aa 0x218c3be84f70949)))) (q (q (q (w 0x1296436884f0f8a 0x2ca41278a350dfd 0x36273dcc050b96 0x1ac73ec9050952) (w 0x1cc2a882db00ca 0x129473d85e304a6 0x37e40a380491442 0xe141c182f9180a)) (q (w 0x388407689171c8e 0x1f1a0a3c95d016e 0x295408586f517aa 0x12960bb8379067a) (w 0x1e4a723c0a31b4d 0xa941ab845d0a4a 0xf7c1ee85470a86 0x1f1442788690a96))) (q (q (w 0x153c4338de50f27 0x219419f8d5503b2 0x219c05c87929cff 0x15346ab83df033a) (w 0x19dc57e8ab88f27 0x39fc08587931cd6 0x35dc27b8a210f8e 0x25743cf886d0efa)) (q (w 0x2bf61da83b90712 0x21543c28c731ce1 0x338405185530fa2 0x2d321a0cbf70682) (w 0x1e2a639c8a717de 0x1f7c44b88591bde 0x13dc6f38a751cff 0x172c0518a3518e6)))))) (q (q (q (q (q (w 0x1ea45f787aa98e7 0x229a639cc7317df 0x2c0473f4df79bee 0x18546fb84f71bce) (w 0x2c065f780a318e6 0x2c042e484510379 0x86c0fb821f0a9e 0xcfc0ec83411442)) (q (w 0xddc1da83b912ba 0x342c05189368683 0x13dc565493797ee 0x2f543d787a91603) (w 0x2782639c54d1aae 0x2f5437a8e6b0bc6 0x42c096893718e6 0xe241bb8afd0682))) (q (q (w 0x257400083b50772 0x13dc1278792926f 0x21b43be8d770f8e 0x7dc5f747938f3e) (w 0x391c37a8bf7049e 0xe1c08581d90f26 0x24dc19e833b14aa 0xe241dc83b5094a)) (q (w 0x471080ed028e 0x13dc73844a592ba 0x20ec5f4884b0ef2 0x21043df88390f36) (w 0x38840d680ed094a 0x1296041800103ea 0x37e428d81770be5 0x39f22f9c1d10396)))) (q (q (q (w 0x1ac594855105b6 0xe14127807300ca 0x28843e7891f02ee 0x24de4418d8f0092) (w 0x370c19e813b0649 0x25742f9893705f2 0x31c46f288868277 0x764442854f081e)) (q (w 0x17ce441833f1aaa 0x17cc49bc10b17a9 0x1f3c5f7c37713c3 0xee45718a211c8e) (w 0x12943d188610276 0x6b404180ed12ba 0x20e00081f51c42 0x2ca209dc4f71349))) (q (q (w 0x25220fac385049e 0x26dc2a244a589b2 0x31ce4fa877e95c7 0x370e3c583a51165) (w 0xe1a54fc3b3153d 0xa326fcc71f119e 0x259615589651b52 0x203c3d08da98e6e)) (q (w 0x3b45e78083107a 0x39f638f8bb09ce3 0x1dfc43f83a51b91 0x39c40d08dc9907a) (w 0x1b745ad4e7f8106 0x1cdc5e789649d03 0x3a0e41e880f0f42 0x31ca742c48f0da9))))) (q (q (q (q (w 0x31ce41e887f1202 0x20c73f8e830342 0x367c3e54e7f81da 0x3a0e43a8dd51a9e) (w 0x2bfc743c17d0335 0x3a2615680a307be 0x1e843bf8e8310f6 0x684745c83d10be)) (q (w 0x38d46924e8d90e2 0x177a747c5ef05aa 0x1a2c08c804f04a6 0x177e10482eb0666) (w 0x178c2ef839d07b9 0x1f244078e8910f6 0xf84152887310a2 0x7043e5820b01da))) (q (q (w 0x3a2443d8e8f0c5e 0xe122efc0ed10ea 0x46428d804f04a6 0xbac18e83330cfa) (w 0x70434585e30412 0x177c15182a70612 0x21ec74783e1054a 0x21d443988511d12)) (q (w 0x177e076880f0f92 0x3a2629485250dbd 0x1e843bf85830bbd 0x21c441e885f1202) (w 0x3a461ce86908bbf 0x3a4e3cb86f90f5d 0x39c40d08e8d0bbd 0x39c604180ed1cfe)))) (q (q (q (w 0x1e8273fc08310bd 0x20f439b8095160a 0x39fc0768e710106 0x3a36719887e9cff) (w 0x3a560d0877f107a 0x3a5e1c485cb0d3d 0x21ec24a8dab146a 0x217c74a8e831d33)) (q (w 0x20c0768871107a 0x2e1c19f4e839cfe 0x21fc1d28d5c9d2b 0x123c36e4e9b90fa) (w 0x151428085051d3b 0x21441ce8b5b0a86 0x3a7e07687c910e6 0x141424783571d01))) (q (q (w 0x150c2a283dd0a02 0x3b43e4887310a2 0x87c49b833e9d03 0x3a7c7404ea18c32) (w 0x1e840d0877f1bb6 0x28c7434e8181da 0x24dc0a74e8787be 0x1f2c2528049133a)) (q (w 0x19f42f18db70412 0x1d24cec0ed0cfe 0x123406880cd1576 0x5dc6d383771d42) (w 0x1f2c510895d11ea 0x21ec747899d076a 0x148474382a3055a 0x1e840518e9b1d02))))))))) (q (q (q (q (q (q (q (q (w 0x21f473f81a10efe 0x21d4438883d10be 0x3a0c04180ed1ce2 0x8a40ec828e8107) (w 0x267658f8c0481a3 0x253e16d894f067d 0x21bc58fc3911b39 0x201a6d3c8250e6a)) (q (w 0x2c7c40f4e7194ca 0x369c7388e510e5a 0x299258fc029179e 0x17f47314da7979e) (w 0x2f3c6d3880d1ce3 0x39fc6d388109cff 0xa32740c0291cff 0xe2c033828b04ba))) (q (q (w 0x125c15583df0a8e 0x1e443d2879f0e4a 0x1e640998bcf0f2e 0x1e8c04180ed1d02) (w 0x97604180ed1d02 0x3a0641b8e330eed 0x24ec4378dc50ef9 0x3a1e72d87b09d07)) (q (w 0x3a7e49d8e831ca2 0x3a0474f8e37103d 0x209472887989d03 0x2f740cc4e9f900e) (w 0x3a960918bd51d47 0xab43d68c5d0839 0xe3c1ef8ea78546 0x66a754cea50eda)))) (q (q (q (w 0x3ab60518eab82b6 0x20343cb8eaf8eea 0x3b47408e9f1d52 0x9740768b750342) (w 0x20925bac0830052 0x38fa758c12317aa 0x3a2271fc12317aa 0x3abc4034eb38d22)) (q (w 0x38fe0148e3f101a 0x1e5c3cc838f0df1 0x68471f876d0f5e 0x20c0768b7504ba) (w 0x254731879a84bb 0x1cc4076883b092e 0x20c12e883f0052 0x1e6c0ad8a168df3))) (q (q (w 0x208437c81a10ef2 0x20c014825d1012 0x6740858e9484bb 0x125c73180288df3) (w 0x3b43978825012a 0x2dd604187990106 0x26ac6f784ef0dbd 0x398c0ac8493091e)) (q (w 0x20ac41187bb0fda 0x56607687990146 0xa8c156850b1065 0x76410f86991b76) (w 0x196459686371912 0x256407684ed0cb6 0x150c2498e888fdb 0x1dda6f7cb0f0a8e))))) (q (q (q (q (w 0x2dd441281a102b2 0x1be25bac0830052 0xf2438f4e3f8556 0x16842ca8a371afa) (w 0x196c32c8b2d0b3e 0x32bc7314d7d92b2 0x2f3c1ef839110de 0x124c713819a9d5f)) (q (w 0x398c29185270242 0x389e1c88d65033a 0x1cec39a8eb58e8e 0x3abc15587330e4e) (w 0x389c3c74eaf979e 0x56c3bd87830ede 0x3a0e74180a30336 0x3abe0768eaf0342))) (q (q (w 0x1c7a75bcbcf0df1 0x194c33e89f3078e 0x143c19e8d790b42 0xa8c4e18d7d027e) (w 0x25640d685391d6e 0x9745ba8eaf01da 0x1df2329c0830052 0x28c37c4d7996be)) (q (w 0xdca6bccd791afb 0xa043be8bdd071e 0x2f740cd4eb98146 0x3af65ef819a9d77) (w 0x56c0ec89770f11 0x12340cd833f014a 0x3af40ce8e630216 0xab475c80ed1d76)))) (q (q (q (w 0x68475ccd790546 0xa40768eaf0ca6 0x194e5ba825d0106 0x128c1ef8e971929) (w 0x3a5e5af876c992b 0x1c92757ca830f61 0x3a1a75dceaf0556 0x3aee75d81a11276)) (q (w 0x1eb420e83c919f5 0x1c947538539192a 0x2dd43298ebb035a 0xb5462e4c9581da) (w 0x36ac3d68cfb883a 0x32540d0876d071e 0x3b45ba86531d76 0x2dd671f87388ca7))) (q (q (w 0x68464aceab0f01 0x2dd643080a316ea 0x194c414825d01da 0x194e32987a30106) (w 0x1cba75dc22305bd 0x28c6f74ebd9846 0x37bc3bb4ebf89ee 0x13dc0518ebd0342)) (q (w 0x1eec411882b104a 0x398a75ec029106a 0xf644d24ec1892e 0x382c5ab4ec38712) (w 0xf7409083570336 0x3b0e7618ec597aa 0x1cd427b82ed0e8e 0x1ccc393873b0e8a)))))) (q (q (q (q (q (w 0x2f3c75b82ab054e 0x9743298ebd0052 0xa2a763c08301da 0x28c1b5c19b06d6) (w 0x21ba764c38f0efa 0x3b241ef4ecb9506 0xf6409d878c9d93 0x3b361c4893b071e)) (q (w 0x28c1408bdd06e5 0x3b46755878c9d9f 0x1dec3c1876f1d89 0x3b4e0cd815b17ba) (w 0x3b5643580a510d1 0x156e2ad85570c95 0x3b347678ed31da1 0x3af476381a11d92))) (q (q (w 0x194c041802901da 0x3af45ba88289d7b 0x97612e808301da 0x1ebc39284f71845) (w 0xa4329825d0f3e 0x68474b4b758106 0x20c12e879916ea 0x3a2459383dc96eb)) (q (w 0x2c9e2a385430926 0x1e743d2838f09ee 0x6843b687af0f22 0xa9415582a70e4a) (w 0x3b43cf879916ea 0x97432980830052 0x196a12ec25d0f46 0xcec52a813f0d8e)))) (q (q (q (w 0x3b043984653867a 0x3aac3bc4b75907e 0x20ec5f48b750342 0x974410802901da) (w 0x20e12e879b0106 0x9761ab838b07b9 0x55419f80d10709 0x150a068c19b0216)) (q (w 0x242c40d881915ea 0x2dd6188838495eb 0x217c5e78a651019 0x2c1439a4ebd81da) (w 0x3af60768ebd179e 0x3b1e1c087f7119d 0x245c7638ba70e3d 0xa241c488d0974f))) (q (q (w 0x2f62468c3df0332 0xa046e946c98d92 0x66446886a301d2 0x374e04b809d06ca) (w 0x49e276853f024d 0x6625d3cba70cfd 0x2a7c32c46c98d92 0x3b362de854c9d8f)) (q (w 0x62c32c847715d9 0x40c1d98a9f031e 0x23444b68da488ef 0xe8434548d18246) (w 0x1bb40ed83df0686 0x1c4434188d10172 0x25c04e819902ae 0x2bbc34641578246))))) (q (q (q (q (w 0xe8c37181c3082e 0x359c70643a394ae 0xe8c1ef44178b2a 0x374c27a80b903c6) (w 0x27409183650d92 0x213c1a48343012e 0x21bc0bc88630f8a 0x48c3768dd28747)) (q (w 0x5e43e2884f0746 0xe8e42f8123033a 0xeec29c8a3313b9 0x21ba1d1c1730746) (w 0x55a364c77d1c66 0x1df443187c5109e 0x20c076880d0746 0x353c6bb415790be))) (q (q (w 0xe8e4328dd51d1e 0x217c09181570339 0x9141c24157901a 0x5aa376c3b90dc7) (w 0x1f40c8416b82de 0x52426a894891a3 0x4b452a896d82a2 0x342c6b74a33808e)) (q (w 0x9a406a4a9f801e 0x36b46b3cd2700fa 0x36b60238a211a72 0x219469382451aed) (w 0x123406f4dd391aa 0x13b41118e338a8e 0x54a767c6590cae 0x3b3c59d864309b2)))) (q (q (q (w 0x1f1c03b8dd30092 0x5cc46a88651b5a 0x359c005464392ba 0x23540238a211a72) (w 0x37c1c48a5e9acf 0x151c290848d0322 0x1dc6e980490a86 0x21b427b8d670f8e)) (q (w 0x219442f895d0c86 0xbfc4ee464382e6 0x5cc32183bb0706 0x5dc0ba87c68c87) (w 0x50417080d49b5b 0x19646998a371c1a 0xe1c032806b039a 0x1960e882f91b6e))) (q (q (w 0x12ac32b844f1cb1 0x35421b8223120a 0x21c37c414181ae 0x2bb453b8ad285c3) (w 0x124170814100f2 0x1bb44358d77055a 0x219403286c90746 0x28cc4ae87c71b5a)) (q (w 0x3b475e81570c86 0x23743c940658106 0xe241da8afd06ee 0x21b469481470dda) (w 0x36b44ae87c700ca 0x55c42f86431466 0x19604180ed1d7a 0x2b64571843707c9))))))) (q (q (q (q (q (q (w 0x9a40c885210a66 0x2c1db838504da 0x1e64ac817308ee 0x3b40518e511ce1) (w 0x1cdc4b2880e8283 0x9b40c541578146 0x1b8a136c3b7070a 0x5040ab42e1876e)) (q (w 0x1cb20a0c06501da 0x286443e415794ca 0x2b6421b80de8747 0x1f41c2819104d2) (w 0x5cc023800b076e 0x39443dc444f92b2 0x37e413682e10202 0x190e4ac8173089e))) (q (q (w 0x279a364c95908ed 0x1e4e5ba86e392b2 0x1e4c1c486e307bd 0x1b2432181cb14ca) (w 0x71a321c1730146 0x113c13682e10202 0x25640b984770f96 0xab4526887a889f)) (q (w 0x1b260e589590546 0x113c364812916e9 0x5cc07680a30c86 0x27740808b76889f) (w 0xe0a227c44f0a72 0x5cc1db826d0fb2 0x1b264e78ca48c87 0x11c28881310299)))) (q (q (q (w 0x148429986c90096 0x40c1c1818f05fa 0x1af2364c1730766 0x1edc405881f1216) (w 0x3b41b28e511026 0x1b8e2278e2102f2 0x544082895f0a21 0xccc43d810b0292)) (q (w 0xf8417582a3055a 0x1f2c02485830706 0x190c371880f1202 0x113c0b980ed0d92) (w 0x113e03280830282 0xb84288ce3f0025 0x5cc07680791a16 0x1e64ae8645175e))) (q (q (w 0x270c0098ac71925 0x28846ed82a30556 0x391c4ae80a300f2 0x16841d3407981da) (w 0x36ac685874307be 0x1e41c483b71b3a 0x3b47238645175e 0xe9e582873680f3)) (q (w 0x1e64ae89dd00f1 0x34dc05a814501a9 0x1f413682e104d2 0x2ebc6b38d271a16) (w 0x168459e41458c8a 0xab44b486ff1a6e 0x25741c28ddb0546 0x147a136c0491c8e))))) (q (q (q (q (w 0x10dc56c8bd71bda 0x1dc06a80df00da 0xe241ef82a3038a 0x359c4ae89dd11aa) (w 0x72c3228baf02e6 0x359c0a2826d0092 0x257472389dd00f2 0x23540768645175e)) (q (w 0x13dc4f6407982e6 0x1d1427b8b3284db 0x257437c82a30556 0x378a2c1c0ed0146) (w 0x160c1d346c994ae 0x113c03c80ed0146 0x71a1d3c0650106 0x22746708d6705c2))) (q (q (w 0x1af22c1c95d11aa 0x359c36981af0de2 0x5e41b281d305c2 0x2262371c95d064e) (w 0xab43718d0b197e 0x13dc7238d7d0546 0xb8447b45838b06 0x235445087e91ace)) (q (w 0x398a2c1c58312ba 0x1e4e06f86e3891a 0x38840b9858301d9 0x1bc427b86bc8b07) (w 0x25a438d86d3035e 0xc9c1b28d7d0546 0x237615186f88fb3 0xe143ec88f712d2)))) (q (q (q (w 0x1e4a3ecc1790146 0x259638d879380ee 0x1b4c0d786f11b61 0xa8c05189650f26) (w 0x4145eb41af854a 0x129c2548ad9080a 0x23dc459807701be 0xf7c15182ad035e)) (q (w 0x28844ae87d90712 0x160c0e581cf0092 0x38840b988d501da 0x25a45088646835f) (w 0x12437c82a3054a 0x23d4170800f0416 0x2354051895d1ace 0x1f2443a887310a2))) (q (q (w 0xe9c0d7887d10fe 0x5cc22780791c42 0x1e603280ed0106 0x364a0d7c587174d) (w 0x3b21d3c00b0022 0x160e032844f98ae 0x1f0a369ce511c6d 0x310c1c1871f0a16)) (q (w 0xe14051851704d2 0x207c0d785311baa 0x37ba0d7c9591ca2 0x1dd440f892309da) (w 0x299440987b71016 0x6be0d783830146 0x1bc61da83b91bf1 0x5223c9ca65103d)))))) (q (q (q (q (q (w 0x261c2868949170a 0xb6c61089e28f87 0x36ac40d852d173e 0x1bc40248a650f86) (w 0xe243c983b50772 0x25642c186d3035e 0x19407680a30106 0x37220d7c14100f2)) (q (w 0x3b40a081af1d16 0xc7438f414180f2 0x14b672880ec835f 0x202c3ba890b1bdd) (w 0x28c29688130f6e 0x50403c806501da 0x31cc2ef8da88a5b 0x28c0a0852d101e))) (q (q (w 0x50603c80ed00ca 0x295419f802f12d9 0xe946ce452d825a 0x177e38a80130b07) (w 0x376c1518c931385 0x25641228deb1cfa 0x39bc1c28e4705f2 0x23da369c0ed0146)) (q (w 0x2e3c30b45df8bbe 0x270c03a87939552 0xf7c13c827104ee 0x1b4c1c483d506ee) (w 0x391c17c80b10bbe 0x177e07680a31cde 0x1f92288c6ed0a21 0x376c15189c30b42)))) (q (q (q (w 0x1442369c95901da 0x1b4c685451192ba 0x3b472380a30a22 0x28c73785df12b2) (w 0x14b44ae806501da 0x144604180790282 0x25a42efc22319e5 0x2564122800f0092)) (q (w 0x1b8e37186168da7 0x1f666e287c38f16 0x9c43ec86e31165 0xe241ea8dab04f2) (w 0x25740de86d3070a 0x14b47378e4705f2 0x377473046e38146 0x391c4ac84bd177a))) (q (q (w 0x2ac473644bd81da 0x1e2c73986730cb2 0xee43788dab1a9e 0xbe437184bd0712) (w 0x25642888e6f1c8e 0x19407680a30106 0x38ba25ec14100f2 0x13d42778e631d3a)) (q (w 0x22d46f9852b074a 0x216c44d87e30f1a 0x3b40518dfd1a52 0x19403c8141097a) (w 0x154429089be8a23 0x39ec2f1825300e6 0x14b44ae8385180a 0x3b472382f91c06))))) (q (q (q (q (w 0xd0649b83408aa3 0x15460768e470aa2 0x391c2a88341028d 0x12f4227851101da) (w 0x50403c80650106 0xd060518b04828f 0xd0439b8d4f1d31 0xbe474686ed0f96)) (q (w 0x14b447a81771c8e 0xd063bf887512ba 0xce459384ed02a1 0x21cc428860b044e) (w 0x54a25ec20b0f92 0x12f433c8a99094a 0x25a448283850712 0x1f2c75080490952))) (q (q (w 0x391c47a82f90dda 0x39bc43a895d0a5a 0x21ec15282a30146 0x376c1558737055a) (w 0x3a6c3bf834110fa 0x5040a3877f0682 0x3b4041806500f2 0x12c64f865880cb)) (q (w 0x2f1203ccca915da 0xa9c04e809702c2 0x6740cc83dd054a 0x21bc0918a830722) (w 0x213c3e28863101a 0x19401480ed104a 0x1e429e867c8283 0x4c20a3c639078e)))) (q (q (q (w 0xd060a880d70066 0x168c0a8800b0261 0x196431b84050096 0x2342252caed0cb6) (w 0x1fc25244bd8792 0xe240c781910202 0x353c43582ad07be 0x48c57c84bd1aee)) (q (w 0x203429c8e7f028e 0x3b4041814110ca 0x2bb20a0c0650052 0xcc13a815108f6) (w 0x144602380d701be 0x10122a8c44f0281 0x2052305caed15d2 0x299451246e39ca2))) (q (q (w 0x1f660c8838907be 0x10dc1a047e580fa 0x14dc56c8aed0096 0x9c4082850a8683) (w 0xd040c8818d0fca 0x162432d434180fa 0x634576827115b2 0x40405a894b0316)) (q (w 0x1f41a08009001a 0x1f7c42c8e26816b 0xd064598833112e 0x3b437180a30169) (w 0x64434d818c816b 0x125415686088b13 0x15fc082860b0682 0x2bb41e6865b031e)))))))) (q (q (q (q (q (q (w 0x28c2c4807f00f2 0x182c57f83408d37 0x1a6c29085370a66 0x1b8c2a880b50146) (w 0x5040768083163e 0x30ea05ac0650052 0x1fc3ec45518712 0x23ec0a380a3094a)) (q (w 0x54a34dc539097a 0x634024807f15da 0x642371c1010022 0x1a6c03f85ed0aa2) (w 0x23ec0a386e3094a 0x39fc2278539097a 0x3b40418141016a 0x54a05ac0650052))) (q (q (w 0x182c1fd8105009a 0x291c0a0c95915da 0x236a227c95915da 0x41470044a581f2) (w 0x2564576860b0282 0x184a0a0c44f1442 0x28da227c6171d76 0x256402c85a30e3e)) (q (w 0x41426b818e8aa3 0x196c32c8551080a 0x256403c8aed079a 0x3b46ce87348d37) (w 0x1f6643788250722 0x5443f2c48d14d5 0x1f1c09680470a22 0x5c40b6851b0a3a)))) (q (q (q (w 0x21aa288c07d12b2 0x234641280ed046e 0x14ce29981050319 0x248e4ac860b11a1) (w 0x644138850b11a1 0x144429989230a6e 0x712288c95900fa 0x35dc0b8816d1442)) (q (w 0x23464ac80790d36 0x2c491c1030291 0x1f1c0968a21008e 0x1fc2c4817102da) (w 0x1f6428888d10a6e 0x2564032808310de 0xce40a84511816a 0x101402c843f146e))) (q (q (w 0x2bb432d86590c6e 0x14f45e3443f92b2 0x10fc64447d98792 0x23460e881cb0fb2) (w 0x196c32c85511615 0x15464ac8aed165a 0x196c49bc21f1911 0x40c1e380629297)) (q (w 0x3c00581b880c7 0x25964ac894b1912 0x2ea24b6c71f1ced 0x71403d818d027a) (w 0x25644b2896d1442 0x8740a4413d8a7a 0x4040958011067e 0x1b8c09e421d827a))))) (q (q (q (q (w 0x40c1e3818e827b 0x1cd41558eb68dc7 0x5c40b687c692cb 0x51c6bb8a21027a) (w 0x14e4468855112ca 0x19407680830a22 0x1be209ec0b512b2 0x3b405181411176)) (q (w 0x1c9c39d8eb48283 0xe246ce872f0e66 0x642288c0ed0146 0x50462b85370102) (w 0x542288c51101da 0x2bb4202804b162e 0x259607680a312b2 0x9c46d5850b0681))) (q (q (w 0x259429b81910712 0x28c4ac8e6f0a66 0xd06288807d01da 0xcfc005802f1245) (w 0x39d2288c12d1442 0x5c40b68923837a 0x4040e2896c92cb 0xf7c1c4818f0206)) (q (w 0x11e4239844f1176 0x50429b858900f6 0xd04288896501da 0x14dc2c4407b92b2) (w 0x259403d869b00fe 0x1ee4ac83410a22 0x18a0a0c9590439 0x14444b28141028e)))) (q (q (q (w 0x14e44ac88d10aa2 0x2d409e807b00c7 0x1ee03280290106 0x2d60148e8101d9) (w 0x4f64128ea91019 0x3aa40a0ceab0ee9 0x2d409e80a31d3e 0x1ec032802901da)) (q (w 0x1cbc2c18776816b 0x3aac391413d906e 0x2f3c09e893b1b3a 0x1b1c644413d81da) (w 0x744285850d0cb6 0x33f451b414792b2 0x1bcc2d085950d32 0xf7c41982a3028e))) (q (q (w 0x1ddc1d2852b1b56 0x3a0c0768959106e 0x151209ec0ed027a 0x125c6ce8a0702fa) (w 0x876412872f0eee 0x17bc21682051911 0xf2a1a0c1d10396 0x17b433f86790642)) (q (w 0x270c1a085510a6a 0x3b410e8d790546 0x28c3f68dee843b 0x208c41588250eee) (w 0x3ae4076821d0f76 0x1ec05a852d027a 0x19401480ed0106 0x2d6758880680f7)))))) (q (q (q (w 0x2a0c7658e51103d 0x21bc4b88be6827b 0xa0442787c510c6 0xa9404e80a3012e) (w 0x4f4091819d054e 0x207c176880c843b 0x204c3db880b103a 0x2d409e82a7043a)) (q (w 0x21b209ec02901da 0x8760918bd50d62 0xe2424a88e115e9 0x28c48583df0a8e) (w 0xbb40518ec285db 0x202c485881d101a 0x2d410e88130f6e 0x2d609e802901da))) (w 0x1814144897f1699 0x250c2e58219041e 0xe341c583e10cfe 0x4f607683df0712)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,653661660108608198324290461710),(20,12886425686),(30,8560329705972183711912),(40,12483739734),(41,76169447921205636166844503),(44,136904701452441),(47,247610677466957843638193053736),(49,626472922373686479585094639769),(50,58035339207496222070284319),(51,35737819226129),(56,129207784136843),(60,616563055862924232340240801937),(61,75262716604445424905363487),(65,105564794527897),(82,1139543212648169648),(83,1582191371073917348503010435743750),(88,11678122127),(89,9150670557827942441133),(90,614076294787898664766507851807),(92,3288653839),(93,100067639189653),(96,963141229284199198746736869407),(97,7084234324780115484736),(101,941344690694856838),(104,56826413428355710996111374),(105,66498631687124958158471313),(118,1425454),(126,6567734527056520831059),(132,23112771338995533797691325554513315898399400386574),(135,100065759379479),(136,837770148085883049),(140,117570471175457090184601610),(147,9186987508797805371440),(148,12684107824),(157,9334899244553942523960),(158,344406965854449736507677440050950266290200),(160,6715317436811363737614),(161,76171514199763212838469801),(162,2810232847326728296208115344422813783704150161),(163,41377109890088996061149632984951955590),(171,6715263409007454453774),(172,56221470515914905460621341),(181,842259452384034902),(192,138550948839510),(193,76171514195260715071594663),(215,1103507265045233832),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124806650757288),(224,9335137998564903846064),(225,14905419600110310195234),(226,92918531571846),(227,95117554827398),(228,99515601338502),(235,194620672491619),(238,103911432658991),(244,139101174407344),(245,10847144907794660253702),(246,10847144912192706764806),(248,8892199934474763706503),(250,5132063720525844160796567723524235),(255,43432789852177),(256,819750800968704134),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(260,8633923006042299809964),(278,2170465435547780508135207559380998),(282,123315008933712692035092530),(283,563012080190840879),(284,10994520702001000833034),(285,10994736874783114616842),(286,2810232847326728296201767635031340724865196061),(296,837765199746654346),(297,1053937981860438154),(298,1053944578930204810),(302,66524816039989),(305,1115162498626862568999740453831568170053509146),(310,563016480385065016),(321,43525941629042074650599454),(322,569507732847745896954561257519),(323,770207348722884622),(340,100617126535334),(350,2271877479334687806636249575604240),(368,842268248611438731),(370,1080969475564880016),(371,1121458435595567152),(376,270248416926547987),(384,7822288785896996495509),(385,102266796671155),(386,100067639189650),(387,102266662445202),(392,94011465785358),(405,47282154364943),(424,1085497266528444561),(426,35738087759897),(432,2515266397298923014271456770277404),(435,14832836705),(436,9187564044322738634838),(437,2250768515762013593614),(447,79171279904790),(458,20771215838525594552040946039781605407),(459,2434136767347830231678982132613144),(463,52778638688273),(465,9149972405865710739473),(467,8412526040113757683728),(468,129206173704365),(487,1135012671898730652),(488,5132066196405922326177618539700254),(498,75264524628591471362441389),(507,14794739153262386675778),(513,16711983256),(522,1085492868750647441),(523,1135044011470151860),(526,1139547611097038878),(529,127005875372207),(532,136905574031512),(534,1121528814205984944),(536,76473745650166568704188588),(537,127008761258150),(539,16711819465),(540,127008760971415),(541,132504641470601),(543,5132066185525405829031325292822681),(548,1486230763086635018),(549,8892267489015909785660),(560,108807751488354105707266086),(566,1121528812326428817),(571,616563055235734933834116055193),(574,139103993348301),(584,563012082808250445),(594,100615717068947),(599,16107839632),(600,1121523314097201318),(604,1522263958689046546),(606,76472675437228434505547921),(611,2103176550423162380330),(613,1139544862318485692),(615,138554908500148),(616,788225053955334286),(623,1139539913106481325),(632,9298023790048097075287),(637,842269349196734606),(645,75264524628591469214933137),(650,16644776088),(651,819754099772031030),(662,824246703209259143),(663,307039356319737415769300418588),(665,7859033637662647066764),(669,1139536064882999453),(678,1917155),(679,1884387),(680,76473745488008943632744601),(682,29922832695026112912244742),(684,1121528812326486185),(685,8121000024),(691,37781330205429361757511722),(706,1139547611030405301),(707,1139547609687875765),(709,2535600816102142132265419658395682),(710,1116992771535577142),(711,13282160193960348811304),(712,13282196222757367775272),(713,13282196226605859799080),(722,1080992019110232232),(723,1117020816129196200),(724,1117024664621220008),(726,396364597776531475),(728,1139531664621674667),(733,1121515061384069190),(736,127558852821209),(747,309519165554809388900131659790),(748,136349643186256),(750,13429734148749317087276),(751,1135044007376068777),(752,102266863779879),(761,3793263733927323630489231436734543),(762,1080994218401956012),(763,846779546498138282),(764,1135039063399170220),(766,819734303528853558),(768,4464621025927824416824),(769,7084058690442968703023),(773,9187564041576107311257),(790,819738700904062999),(791,1085466478122246230),(794,13724936103172250435636),(798,1116961433239339068),(799,1117027413601517748),(800,136355885252788),(801,56523997492569795615498393),(803,170161290062386623195773580339346346934306),(809,75264524425910794151272601),(810,16711983320),(816,136903693975634),(832,91816201084998),(833,14351864145614343323654),(834,68727597580338),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(842,990908479811305618),(843,3350793),(844,837768498281513018),(847,1139540460714074192),(848,3186971),(849,163425615864559321056148537350),(851,3318043),(852,3350811),(853,128658363957391),(854,508963937799643153),(855,1085496717980688557),(857,3187043),(858,846779546028261515),(859,3186983),(862,93545240256117040887122922975049004208974442944258076),(863,819734303461793823),(866,3350827),(868,20771215915288153484462613428554760226),(869,11548112178695171801122),(871,626472924403067052013064569032),(872,97315168198715),(873,5111783770783708731265563923456139),(874,2028448957264014187361744988487686),(875,6752197464743073595478),(876,14647165200672710262850),(877,3252563),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285323),(881,76472675473257231524511897),(882,9334899240155627520048),(884,74962256307231708096618664),(886,1139513521673027723),(887,9187451382858294943823),(888,9335079425928473149594),(889,76171514199765414210568364),(890,80273610948638),(891,616566985941803192001534238888),(892,824185123242237966),(893,132506923581645),(894,1035908187906162790),(895,1080944184179867760),(896,9298262516566905512115),(897,6715317470896962609180),(899,20106926473090276269509791982956380226),(903,1085494517279621265),(904,122406174417886809864421391),(906,702641815480746012),(909,1116972981198831736),(910,1053941280395296874),(911,1026919683100868776),(916,35738087784477),(935,810742502202212376),(936,1139539913106604205),(952,1085489020191482032),(953,76171514199764861703348403),(969,1085497266192908432),(985,9335156013510417530907),(986,783706608773414958),(988,819735405792378934),(990,139104932995265),(992,864771402066083904),(993,39215795966016406703704985279939182606),(995,80273610948686),(997,98967590600790),(999,80273610948704),(1001,8633918497494601515146),(1002,391856601444900889),(1004,139101979648157),(1006,9298244509318241714380),(1008,391856601981771793),(1010,14564335713),(1012,1135006073687965820),(1019,1139541010403442861),(1020,2150190459932258264771172367613983),(1022,71032730339644719739035662),(1023,842273746773524627),(1025,62128917250127),(1026,105564793733142),(1115,783705507583754289),(1116,13429788191944845393964),(1118,508960089509019718),(1119,125359158403281),(1120,783720353071489158),(1121,102816283074587),(1122,544999334170386520),(1123,8855473062466563088465),(1124,1080943081916342302),(1125,824254950418817166),(1126,1058448728514674830),(1127,1026919682631098536),(1129,100617059246215),(1130,842273747780214938),(1131,62126769504303),(1132,8855139778499468304443),(1133,100617260572819),(1134,824256041742229518),(1135,6752310054181652938822),(1136,481917598943272974),(1137,6862972480582209224718),(1138,4464621021529240969264),(1139,4464621025927287545904),(1140,544971292731129894),(1141,562985691509096496),(1142,9187181178975213330462),(1143,30238650343438),(1144,1139543212648366288),(1145,1044962122311065775),(1146,80273610948694),(1147,1134987379708313724),(1148,100061397237774),(1149,16980418780),(1150,1139539910891774106),(1151,869298093920985248),(1152,1116998272918667321),(1153,1040432131183337622),(1154,139103523545288),(1155,136345415245854),(1156,32439284318230),(1157,136351656386614),(1158,136905573671081),(1159,1116998272918749241),(1160,7121294490094010843182),(1161,69823878667341090608521391),(1162,14315123807345938333762),(1163,16980418748),(1164,103366643761291),(1165,106115422896301),(1166,1139516821147631770),(1167,103366643826827),(1168,1139516821147566234),(1169,100615112966278),(1170,1058448728581857446),(1171,1062978718233223343),(1172,132504104698031),(1173,32989308706842),(1174,9298280537558256320614),(1175,1121524407836917846),(1176,1139543210634641553),(1177,1044962120432017583),(1178,103916131229862),(1179,1049440980041105577),(1180,1040432130981970062),(1181,1134992872366907451),(1182,68723839205405),(1183,842269348726947979),(1184,544997684231585830),(1185,614054529363309102598229131288),(1186,128649773473822),(1187,128649773473888),(1188,116560246309013),(1189,9187451428493732511913),(1190,842269899086766219),(1191,8892267492867153510545),(1192,74962293209726508034556072),(1193,134702658117778),(1194,68915892985504014445936782),(1195,869297544702107818),(1196,2040037),(1197,102816619348115),(1198,102816619372691),(1199,132505715417264),(1200,136351119515694),(1201,129206173802669),(1203,842261651407437968),(1204,6494024117452704669832),(1205,132506721296433),(1206,8412539555310954938514),(1207,5111781311226231937892171847663784),(1208,16616688732438838669006218255830958086),(1209,2028404384168011861222355525255174),(1210,138555109056542),(1211,481917598876090382),(1212,103912238383212),(1213,8633913992245169733770),(1214,32439351566358),(1215,9150422825756194070571),(1216,3800470679781707800623),(1217,563013732344274973),(1218,307039356319732912169673048092),(1220,1085497266260017296),(1221,129207784038539),(1222,66524816007216),(1223,1139543212648317098),(1224,846779546228482070),(1225,96218408665131),(1226,9335043359741414219832),(1227,508963939007463441),(1228,1139544862318485724),(1229,864757652734271518),(1230,9335169523759611076791),(1231,1139540460714811570),(1232,79171280035855),(1233,139102986403957),(1234,9334899244553942532152),(1235,139104060407989),(1236,103915594293390),(1237,123615875086320927760302090),(1238,16443400338),(1239,788222854663643278),(1240,139102986403949),(1241,1085497268072218825),(1242,1044962122311188519),(1243,131951059804241),(1244,138546586230862),(1245,8892267489015641079864),(1246,1139544860908855483),(1248,130304007086160),(1250,70730646769417284110114830),(1251,563012083009683516),(1252,563012083009585200),(1253,7084252354570109820987),(1254,8855301946026721869968),(1255,14563418204),(1256,544999332425170969),(1257,563016479713722393),(1258,136903694622889),(1259,1058442130840731787),(1260,1049464071731683532),(1261,869297544030929050),(1262,139100771557522),(1263,9335137998015148269772),(1264,31074416508332634774945754575802851359),(1266,62128917250065),(1268,47830836396057),(1269,100617461874835),(1270,68727597629496),(1271,127007620407462),(1272,391845605254864921),(1273,139104597278893),(1274,68723839270941),(1275,9187577554575086420121),(1276,563012083009732682),(1277,1121528813870252208),(1278,106115489833113),(1279,132502963167313),(1280,8892267458776856535065),(1281,134705408598071),(1282,134702725243050),(1283,43432789884945),(1284,32437673631766),(1285,43433863667738),(1286,138554908508349),(1287,508966138433773641),(1289,14026547288),(1290,508966138500882511),(1291,47832447049754),(1293,53332220174409),(1294,106114214789265),(1295,68725987016733),(1296,100616656593031),(1297,106115422724249),(1299,139101174210713),(1300,1121523865866567833),(1301,14026547292),(1302,436896997308817433),(1303,396364600662482975),(1304,132504104698025),(1305,6752228992690250981511),(1306,4169450602749730758703),(1307,1035928531555958952),(1308,132504104468625),(1309,136904701575337),(1310,1121523315976364201),(1311,127558852821192),(1312,106115020071065),(1313,1085497266327126161),(1314,891353100192596835057327996998),(1315,136905372663977),(1316,391843957598208031),(1317,869297544366366874),(1319,4169428084752130891850),(1320,1121528814205984976),(1321,35737819283481),(1322,12282380423),(1323,123617277192009961460531234),(1324,11878801464),(1325,1085497266527543352),(1326,810743601982406702),(1327,11878801468),(1328,1085495067504287804),(1329,1139540462862344379),(1330,47832447049742),(1331,623997044472088255702203302088),(1332,842269899086971035),(1333,14563418192),(1334,13318846477486608433158),(1335,2535581007851665260734022372622370),(1336,8855306445777454497936),(1337,1085473625619144864),(1338,1085495065357066328),(1339,139104932790485),(1340,9335174027361922941128),(1341,76171514199763211429159057),(1342,1085496718383251629),(1343,16711876725),(1344,1121515062860415036),(1345,68723839295536),(1346,6174670878),(1347,1139547061341618381),(1348,9187564041575570153625),(1349,1049431081818857606),(1350,508960090381549647),(1351,1121515062055239728),(1352,108807788399861599707005000),(1353,846779546565230738),(1354,4807475826508591366795195292188810),(1355,14564253847),(1357,544999334170198057),(1358,563013732679901276),(1359,626466575550026989830371754123),(1360,15234662450),(1361,1085473625686147217),(1362,1139543210835968173),(1363,53332153065545),(1364,132506990485680),(1365,1085495067505336465),(1366,30238650351641),(1367,51132592922694),(1369,1012659133566734209357168435218),(1370,58830449516621),(1371,2434149150677748454006948261855266),(1372,1058466872805515403),(1373,111605799575566),(1374,136905372786904),(1375,103916064104594),(1376,842273197286178962),(1377,1139543212648243401),(1378,846779546028187787),(1379,1058449279075721355),(1380,139104932921525),(1381,463919145969901590),(1382,6715047236228562149407),(1383,1058452027854921882),(1384,134698295296056),(1386,68725986951197),(1387,4612194984016132972623),(1388,125359158263965),(1389,16712007797),(1390,2150183021712667094620374800023562),(1391,2150183031385328187778551494787138),(1392,1139544862318100653),(1393,131951059804252),(1394,16712106073),(1395,463901001410535438),(1396,136905372664009),(1397,1121528813870399705),(1398,1121521666105114777),(1399,47833453682707),(1400,1116958680366063631),(1401,563003285574426704),(1403,136904701575369),(1404,10402127894),(1405,1135044009792274612),(1407,62128917282895),(1408,4464575989931483717654),(1409,106115422879917),(1411,8670987639222433071242),(1412,136903694917813),(1414,1085496716772614289),(1415,123615875086320927760424974),(1416,1103484725191131290),(1417,134702725243034),(1418,1139547061341741273),(1419,10133692430),(1420,123616834470152191827386402),(1421,526966789893447702),(1422,1049444828666798188),(1424,16644776141),(1425,1085497268072095913),(1426,66526963753040),(1427,1349331213576545571999998492754861109677408285),(1428,76473708756678421285077164),(1429,12281339943),(1430,139104932790453),(1431,100617126535303),(1432,1053968764426928158),(1434,14228807859),(1435,76473745654662473696542925),(1436,12953550897),(1437,138554908549300),(1439,7489887057315329925199),(1440,94015492808802),(1441,128100688592944),(1442,846779546028163211),(1443,1058448728716075162),(1444,8892357563211104788625),(1445,6899906478036463378449),(1446,9335169524304802873450),(1447,123615100291544634567647238),(1448,68727597441077),(1449,563000534983188533),(1450,68725651284021),(1451,117269494144196338226946082),(1452,8412557571358597644445),(1453,122105197422654854925770786),(1454,102816485294234),(1455,35738087718941),(1456,106115020095645),(1457,819707914578419743),(1458,6936818041062914080798),(1459,8892357580805304287377),(1460,792729752825897095),(1461,1085463728873414798),(1462,1058449279075868826),(1463,1085463729074946190),(1464,1139544860908757171),(1465,1085463728604979342),(1466,6936818029510726639630),(1468,7121294492848293650486),(1469,1049465169229701263),(1470,1040428282691272873),(1471,7121294495598012334134),(1472,103366643761299),(1473,1085497266528559277),(1475,91812442529806),(1476,562982392705572893),(1477,134702389682322),(1478,842273197621723275),(1480,9298023808193931870364),(1481,98416425255046),(1482,16616688737389691836617105506075492358),(1483,1080994218401956011),(1484,127005875363990),(1485,788210208669253766),(1486,1085495065357689003),(1487,1121528814205477009),(1488,32439351566374),(1489,62871263855890825760325768),(1490,648580475258585169),(1493,2089335797133173826439968242941962),(1494,6862837375892594237487),(1495,1876088),(1496,76169411027718040785748122),(1497,132504104689837),(1498,62870636513462784874889232),(1499,16443482301),(1500,76171182131347188388020378),(1501,127008760782983),(1503,355820107844632593),(1504,6751778579394152751146),(1505,8892123343590659915857),(1508,63778855903282),(1509,1121528814205796553),(1510,129207784546474),(1511,9664061455),(1512,463918595744325646),(1513,53332488609809),(1514,43433863667734),(1516,396364601467789343),(1517,702630267789516861),(1518,102265051004955),(1519,1080966175620202523),(1520,1085496717980573866),(1521,131956830978078),(1522,508960089509019662),(1524,105557411618831),(1525,163425616307353245215308726278),(1526,1139516821147066461),(1527,257284543808755142778099054104155745804319),(1528,68915892971992665942253714),(1529,58830852251686),(1530,8412526042313250930856),(1531,98967590600734),(1532,846779546095444141),(1533,56826413423925238221193362),(1534,842269349062525062),(1535,846779546095444138),(1536,56826413414915840278855710),(1537,102814739316764),(1538,1139547061005811892),(1539,864790096045736000),(1540,8892118868581959295122),(1541,9298244509318241452204),(1542,102816283992218),(1543,127008760971398),(1544,1035933472713662528),(1545,9334894774494990540970),(1546,6862977020473640075402),(1547,9335169526511208620205),(1548,1139539913509134509),(1549,1139539913509036205),(1550,842269349196808334),(1551,134704335896755),(1552,1139543212648366256),(1553,53332220174353),(1554,819711762869313590),(1555,1035927977034801206),(1556,106115422920864),(1557,9335151511563211866284),(1558,1058470170803527855),(1559,1892581),(1560,66526963793945),(1561,1053911039865626654),(1562,103366643826835),(1563,1040455770549117063),(1564,788210208870621214),(1566,96768768532615),(1567,9596821526),(1568,3948067150369521066031),(1570,1139540463399272636),(1571,1085496717980590253),(1572,1121530463741853863),(1573,76171514195260715071602855),(1574,14295900304),(1575,130303873360038),(1576,70729023428980979902275750),(1577,544997684567400496),(1578,1085466478122246174),(1580,139101174456496),(1581,5906235422),(1582,1139543208688459806),(1583,1139532212565377168),(1584,1139547610761617589),(1585,66526963695646),(1586,8707921674059747000488),(1587,563016480385064989),(1588,1121523315976298665),(1589,42041886273529376217333478202565582878),(1590,127557845319710),(1591,1044888445837303838),(1592,58830784872486),(1594,10201538649),(1595,16644243545),(1596,1085496714558021774),(1597,106114617516192),(1598,83569393999950),(1599,134702456807590),(1600,1080917242789093406),(1601,1053925882802675799),(1602,139101174358189),(1603,96768768655499),(1604,102266863780006),(1605,869298643206905886),(1606,1080983214090739742),(1607,1085473625149415454),(1608,128104850071694),(1609,9298280541963685331113),(1610,702614322387607566),(1611,15570501721),(1612,6936818041062713122950),(1613,76471494575357100204613680),(1614,481918149437308975),(1616,7121262966551994310710),(1617,972865490711019543),(1618,7969808679346547925128),(1619,9335156008563756302517),(1621,106114214731921),(1622,3800466176182080364561),(1623,1134986279256858705),(1624,702640713217220636),(1625,8744810635517526139046),(1626,79171347423262),(1627,468430991934480422),(1628,96768767614991),(1629,103916131229846),(1630,69520097627382948394500263),(1631,16175112368),(1632,124806315221163),(1633,1135033558256771143),(1634,960671696029278924051612762146),(1635,9187577558970112794774),(1636,102266863689894),(1637,9150666051479267508390),(1638,62127843434526),(1639,91816402419815),(1640,472931293161250846),(1641,8707921672960638042284),(1642,837770148085899433),(1643,79172421288017),(1644,1121523862846480534),(1645,9298240006267967209642),(1646,564555066033151200969620537478),(1647,1134992877668802590),(1648,1116991675178483832),(1649,76473745343828876719415326),(1650,138546586230870),(1651,1058449279075877039),(1652,1116992771199787055),(1653,66526963794007),(1654,1139544861445783740),(1655,1067447680156934282),(1656,68915893012529460567990440),(1657,138555177107636),(1658,846779546229465235),(1659,70729281732942006387622062),(1660,8892389116999019921579),(1661,1139547611096817694),(1663,9335169526508390088877),(1664,9335137994164105748634),(1665,102816283967627),(1666,138555109974133),(1667,9298276004824792498293),(1668,74960337634145321691955320),(1669,8412557571359201657000),(1670,68915413320611904489603206),(1671,106115422871725),(1672,1135039055613829232),(1673,869298093920968871),(1674,106115489980585),(1675,544997684500291654),(1676,544999334170386488),(1677,124806315171975),(1678,123615100178952994481725446),(1679,62128917282833),(1680,4746648406249975715556685142917288),(1681,56630687883294),(1682,1139543211641364653),(1683,68915671624569631903293594),(1685,8670811983992216232071),(1686,68915893003520062491336849),(1687,842270998262898835),(1688,102816619511955),(1689,8412557571358731862166),(1690,8412557571358731853959),(1691,5111783779548679231942298262708362),(1692,12282093703),(1693,1049434931854647462),(1694,9298262511619103187123),(1695,842270998598623371),(1696,824254950485901447),(1697,851276548451647627),(1698,846779546565165203),(1699,8670987630975357599883),(1700,76473708756678421285077169),(1701,9298240006267967250602),(1702,648580472037040158),(1704,139104597016731),(1705,127005875388591),(1706,8523422685585472848022),(1707,1040455771018829958),(1708,977369639960068230),(1709,41376846236096820702572865274309132422),(1710,563016480384843805),(1711,1135044011469734057),(1712,8671010152272834715817),(1713,106115557187614),(1714,1121465033202303036),(1715,4624852434521533501505471526346887),(1716,1135044010798645417),(1717,842268248410013742),(1718,544983387358937113),(1719,1139513522210095258),(1720,100617059377302),(1721,846779546028318867),(1722,1139543209426657435),(1723,98967590600782),(1725,1035927975088218151),(1726,824202165739708447),(1727,100617462005907),(1728,6752256017036995592327),(1729,481918149437349935),(1730,75264524642109965081100456),(1731,1139516821147631786),(1732,463903200970727471),(1733,1139544861982597307),(1734,100065758928919),(1735,98967590600800),(1736,102264782405655),(1738,1035926881885814886),(1739,139101174407328),(1740,1035928531287474227),(1741,9150620988537844391975),(1742,35738154819601),(1743,1139543212178235565),(1744,355825057190502431),(1745,3800421135787424604191),(1746,391843957598109727),(1747,648566178788532255),(1749,62126769537071),(1750,102814740168782),(1751,1085473624947343376),(1753,1135039063398908045),(1754,14905496164052754554914),(1755,134702725259445),(1756,52779712503823),(1757,355810761995763743),(1758,52779779743782),(1759,52781860118550),(1760,6442835990),(1761,9298239962829606625341),(1763,6442901527),(1765,270248416590946333),(1766,4612194984015730008111),(1767,869298093920878737),(1768,869298093786661009),(1770,9335174022961124778137),(1771,47282154250255),(1772,122408351372412926619615298),(1774,130304678666394),(1775,8744598960837414461610),(1776,810745251450986582),(1777,123315045737123898500644930),(1778,129207784259723),(1779,66526963687497),(1780,127005875183751),(1784,846779546430816403),(1786,74962256293718159898493070),(1787,74962034928227395733938214),(1789,563009883382194226),(1790,9298275991628773335127),(1791,95662813470742),(1794,127008760971407),(1795,702630267856855126),(1796,477901983808778872989948846166),(1797,117570471193471488694116358),(1798,136905574195431),(1799,702608824829468699),(1800,623997044324487282614945054891),(1801,1602473784304346536324238242103311),(1802,1085466478122491990),(1803,129758144340138),(1804,1139547057717354650),(1805,563003285037096977),(1806,5755947154282887372817),(1807,508966138030718993),(1808,1139547057717362845),(1809,869290945887281238),(1810,563012081599881233),(1812,13724936103170975105074),(1813,562982392370028573),(1814,1085473625216540847),(1816,9335137998015349260457),(1817,53198639674246191653855320),(1818,9335137998564904116400),(1820,96768767647783),(1821,105558888120368),(1822,105564995239996),(1824,136903694819497),(1825,563012083009781808),(1826,1121528813870096557),(1827,824256593645658143),(1828,16616688732437931716369072554770653190),(1829,1085497264380321884),(1830,47281080582161),(1831,702630267856855070),(1832,391856601981902879),(1833,436896997510266902),(1834,436896997912944662),(1835,1121475478898352220),(1837,9187181178975213289502),(1838,52779712503830),(1839,752126978106179595),(1841,3579060207453001211918),(1842,106115422855322),(1843,3579060207453001211921),(1844,8854941606371364626482),(1845,129758144053387),(1852,594269250875384241054204289038),(1858,136129065361747254362354914641224637956102),(1859,9298280495225246285854),(1860,123314123386407213708361757),(1863,9335137994164105748625),(1864,1012665177679282903948303024157),(1865,1116992767508578334),(1866,824241198402494478),(1867,702597279957516318),(1873,837755297832624150),(1874,6862891404794270179359),(1875,9335173933341664993310),(1877,32437673631758),(1878,355816809309659165),(1879,1134942844185083934),(1881,16617317571321613030366934695485390877),(1883,824237899867611167),(1887,20106601917393882417535695089169588253),(1888,3579060206900024057870),(1890,11053721288006271003817388845011389373812259938318),(1891,9187451429043353919642),(1892,5755676917411973816351),(1894,15906660523),(1898,9334989346784066486350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2067758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x378a10ec97f1159 0x287c35e42ed969e 0x193a1a0c4f7064e 0x3afc1ec8361062e) (w 0x13dc41588230f76 0x1a3218bc2a7054a 0x48408d833f1cbe 0x113e0cd819d0216)) (q (w 0xf74051835716b6 0x20d41a08d7d062e 0x1eec411882b104a 0x22d429c813c862f) (w 0x3b2419381331506 0x25fc060413d81da 0x2d5c45a81c1169a 0x216c1c4838b0722))) (q (q (w 0xa8c3f1889b113a 0x30607682ad1162 0x250c0cd82ed16a9 0x398c1ee81210926) (w 0x1f8c44d885b17aa 0x17bc38f42ed8146 0x253c30b833d0612 0xf74085848d1286)) (q (w 0xbb445a8bd51cc6 0x227419381330182 0xa9c15282a30146 0xaac3a282ad1162) (w 0xc5c436813d01da 0x46c0cc40c181da 0x213c04e87111c16 0x1a2c0e186f90f8a)))) (q (q (q (w 0xe341c583e106b6 0x3b41ef88630f8a 0x28c1b583de827b 0x21ba09ec0ed027a) (w 0xe241c883d9134a 0x151c246844a85db 0x1c421a0c2a309ee 0x3274227837301d2)) (q (w 0xd5c76a8b5b0466 0x13dc2a383dd091a 0x1f1442782ad0546 0xbb41a0886f10c6) (w 0xbb615684f710d6 0x193c24784c90a5d 0x379c27b8e630a86 0xf644d2885d113e))) (q (q (w 0x13dc1c4838f0722 0xfc424543418146 0xdbc0d98ec507de 0x42c19e855b05d6) (w 0xd0405184f717aa 0xc5c060813d05da 0x194014807b016a 0x166430c406581da)) (q (w 0x28c068819c80f7 0x21c45b180ec816b 0x1b4c4f040c180ca 0x5146b381cb0f9e) (w 0x5cc4ee84771c8e 0x21844ae88711106 0x1bb45f740d181da 0x5dc723823d0212))))) (q (q (q (q (w 0x3443c08a330f9e 0x25744388b4b0e72 0x30407688610146 0x306032888b0106) (w 0x368c5ab86b703d9 0x16c02e8b51051e 0x5e471086a3111a 0xd9442987cd1102)) (q (w 0xa9c43080a30c8a 0x17cc3e740d181da 0x391c05a852d06ee 0x3442788e8f12ba) (w 0x2d2c15687391112 0x46c408819b1afa 0x2f540858dc70242 0x3b404188610146))) (q (q (w 0x19443880c11106 0x306189866a816b 0x2d543358c9d0bb9 0x1c3434583130616) (w 0x4841ee819b1c16 0xe4411b82a5054e 0x22044468d7d17aa 0x34605188530f9a)) (q (w 0x66c705825d0d15 0x2f5415282a70242 0x1f34440888b1afa 0x3252084c0a310a6) (w 0x28c068810900c6 0x2d44148861159a 0x20c076806510e2 0x16540a386f280cb)))) (q (q (q (w 0x2cac14740b59bd2 0x8b2068c233193a 0x4261a48343023a 0x2af209ec4951391) (w 0x1ea40a2c5950b82 0x153409e8c410f5a 0x7b63d0879f0f56 0x3d400880490291)) (q (w 0xe1418282470202 0x8de0b984770706 0x7b411b893d0ed9 0x9b20f6c7970f4e) (w 0x8f63d887af069a 0x1e5c3d881ed0505 0x1943ca87a10f32 0x26343d741ed8106))) (q (q (w 0x1940f6879704bb 0xcc4092810883db 0x8a41c082eb066e 0xc1463541098512) (w 0x9b628d81750cfe 0x15341828009181d 0x245c6ea826d0706 0x78c3d481d90f3e)) (q (w 0x1e743d0810904ba 0x522084c7ab0f4a 0x12418280f101ea 0xe0c08488fd17ee) (w 0x2f3c12e8dd504da 0x4263cf89170f2a 0x422141c4950c11 0x2dd2084c0650106)))))) (q (q (q (q (q (w 0x245c12e8dd504da 0x1e5c08487970f3e 0x7b43cc80650f2a 0x1b4c5e7410980ca) (w 0x76419f812d0dea 0xe1411482890516 0xbe449e876d02e6 0x7b64ae87b11526)) (q (w 0x359c4a28c0f0f51 0x18ac0ec8bcf0c46 0x8a42a682890516 0x5cc1c1838505d6) (w 0x13dc50f876d0f4e 0x1ec43d081ed0f5e 0x6ec5108d0a84bb 0xe0c1c282ff048e))) (q (q (w 0x1db412e8ac702e6 0x1ec43d784f7143e 0x7b60f687a10f4e 0x1e7c1e88d9f0839) (w 0xe84759425d922e 0x150c6f3835706b6 0x38843b689a507be 0x9743d784f70f3e)) (q (w 0x1e943ce87910f42 0x20c032879503da 0x42603281090f32 0x1ea20f6cad10cf9) (w 0x1e7c2a68c411b0a 0xab43d682a31926 0x150212ec7970f56 0x12340e886431c9e)))) (q (q (q (w 0x19442bf86191816 0x9743d7834d09ee 0xab43d682a30f62 0x4ea12ec7970f42) (w 0x97475387af069a 0x23b209dc7970f42 0x8de3d887a7046e 0x8da136c5e51485)) (q (w 0x1ec211bc0650106 0xbb63d784f713da 0x1e5c3d082370479 0x1e5415587250276) (w 0x311211bc08300ca 0x8dc05285e30952 0x1e9c3d687250276 0xaac15682a30f32))) (q (q (w 0x20c03287950212 0x8de0f18cb68277 0xc5e1a684f70ca1 0x1bba1a0c40f0ae1) (w 0x142c3d4850d128a 0x25745498d0b0ee6 0xd5e3d387a11926 0x27b41b5c3d90c8d)) (q (w 0xd5c3d784f70743 0xa9c15282a30f3e 0x1e943ce87910f42 0xaac39282ad0f5a) (w 0x2ae469b43578f62 0x19645498701135a 0xbb21e8caed12ba 0x1e7c1e887af06d6))))) (q (q (q (q (w 0x1c943d8835704da 0x1e743d287a70f5a 0xa8c3d087990f22 0xa9c15582a5055a) (w 0x196426c814c85db 0x4221abcaed0c16 0x4ec032879505da 0x1bd44b4891885db)) (q (w 0xbfc6858a210092 0x26721b5c7a70412 0x3a9c62e836b0bc6 0xa8c3cc87ad0e4a) (w 0x4ec17682ab055a 0x20c03287950212 0x4ee0ee87ac8213 0x2f3c0eec49717a1))) (q (q (w 0x15c34642ed8e4a 0xedc1d98bf680af 0x2bb45238e8706d7 0x1c9413687a70712) (w 0xab43d6825d0556 0xa8c03280830f2a 0x1e643cb823d0252 0x97608480650f42)) (q (w 0x1f2a1e8c8bf0319 0x1c0c3c6444b8766 0x20341a6886c889f 0x145c1a68ce088e7) (w 0x1014082815288ef 0x2c00887148953 0x3a9c74944d9801e 0xe2403287950252)))) (q (q (q (w 0x12541738a8c89e3 0x974278810885cf 0xe241db8e5a84bb 0x4ec08444f18f62) (w 0xcea09dc0650f2a 0x195c286821b1a7a 0x25642d08a470de6 0x424278836b0276)) (q (w 0x2b9209dc06504ba 0x1db41ea8a1f1b6e 0x97427887b10276 0x1e7a09dc0650212) (w 0x97615282a70742 0x1ec43d784f70252 0x1e843c8879d0f4a 0x42403287950276))) (q (q (w 0xa94593879e8277 0x338c3d784f707be 0x1e945fb876d0416 0xe243d087910f3a) (w 0x4ec1dc83bb076a 0x1e6408480650f2a 0x3344274410980ca 0x1a0c09280230ade)) (q (w 0x8c41a483430d16 0x1e44573828911d6 0x78c17887a50f3a 0x3ac0b241258722) (w 0x75c179892b0c4e 0xd0c34586b30d42 0x49411882330692 0x1e943c8856711d6))))))) (q (q (q (q (q (q (w 0x652092c3910f2e 0x142c03e8521020a 0xaac3d687251aca 0x95c09282a3055a) (w 0xe443d383650052 0x49209dc1790f62 0x4963cb85670456 0x1ea40b2c2370f3d)) (q (w 0x1eb4379857f0b2a 0x1e9c09282a3055a 0x6563d881790f2e 0x8f41b280290276) (w 0x4ee3cb83650052 0x4ec7278d651d25 0x1e7a09dc7b10722 0x15fc30587ad0506))) (q (q (w 0x2bb432c865b0c6e 0x3a9c3ec81d78f4e 0x172c51a879e8463 0x3a9c0eb853d0cfe) (w 0x3a5c118841d0f5a 0x14e40f641d79d4e 0xa43cb84f7069a 0x1db20f6c7af06ca)) (q (w 0x1ebc1a681ed0e52 0x1e543cb813b03ae 0x4ee084808300ca 0x1bfa0ebc95914f5) (w 0x7b6007800b0022 0x8c620b859519b1 0x17943358aed14fd 0x42211bc9590b96)))) (q (q (q (w 0xa12141c0651d5e 0x2fda142c7ab1926 0xd5c03c812d028e 0xa1411b826d173e) (w 0xaac3d68725016a 0x3a1c14182a3055a 0x4ec4ac87b10722 0x1943ca810906ca)) (q (w 0x97475742378106 0x1e943d887af09ee 0x26ea12ec7910f3a 0x8dc12e4283891a) (w 0xd9401480650f2a 0x18c74b42378212 0x151a031c3651d4e 0x8cc47185b708fe))) (q (q (w 0x19fc2e585e30f56 0x1e7c64d85390f5a 0x18c3d784f706ca 0x2f0a178cb5f0eda) (w 0x148433e85470c52 0xa8c15687ad0a86 0x18c3d784f705e2 0xa404180650f2a)) (q (w 0x8dc09d810906ca 0x1ea42bf81648277 0xab43d68e450c2a 0x6541388279024a) (w 0xd9401483cf02f2 0x302a092c7970f62 0x8f20b2c61504f2 0xd940148797024a))))) (q (q (q (q (w 0x4b40a383cc824b 0xa14136835700f2 0xaac3d68725016a 0x9741ef82a3055a) (w 0x1943ca87a7024a 0xf3c1c480290106 0x1e609d810906ca 0x2d611984c71939)) (q (w 0x172c33c8a0319a5 0x1e7c1738a350a42 0x10743d680b50f56 0x2d7c3b683db0792) (w 0x1e5c753838906ca 0x1e5403c81090276 0x42403c806300ca 0x18e03280830f2a))) (q (q (w 0x1eb46108d830f55 0xc5c15182ad0afe 0x1ebc3cb834d07b6 0x35403b86f4816b) (w 0x34419e80870256 0xf1c5fb8a210092 0x4961c48c9d05d6 0x178c58a8aa90951)) (q (w 0x4945fb87ab0092 0x1e7c593876d078e 0x1eb43928c5d1262 0xab415282ab054e) (w 0x1e743c881290546 0x1ebc27b87a70f4a 0x1e540318389016a 0xd94014808300ca)))) (q (q (q (w 0x18e03c813b0212 0x1e62e2826b19a5 0x1e8a05ac2790b89 0x2122031c06500c6) (w 0x17244c7844317ca 0x426365836280cb 0x1e6c41e81231009 0x147a092c0631012)) (q (w 0x150409dc4430a42 0x170432d4147890e 0x8de259851e832b 0x7941088a6d0b25) (w 0x31c42b584470926 0x103c6d18bd115de 0x17ec41e82118a96 0x191441f88390f7e))) (q (q (w 0x1fbc41d8be90f36 0x2f4441e423d80c6 0x2fa411e8849092a 0x18c41d87ef107e) (w 0x8f60318847108a 0x79412ec4b50da9 0x139422384450926 0x368c5e88aef18e2)) (q (w 0x20f40f2c40f09ee 0x1efc420879b17d2 0x212c41d87ef1072 0x211c422883f047a) (w 0x2fa43f7423d80c6 0x182c5848c06850b 0x17942f181d715da 0x12542e188490bce)))))) (q (q (q (q (q (w 0x32b424484430e62 0x20fc20788431b46 0x18c3f7883b0f36 0x8f44228285107a) (w 0x2c1a142c54f00c6 0x253c3478d33009e 0x170c42486df0bce 0x124c0858121096a)) (q (w 0x1cc42468495091e 0x2bbc27484e50886 0x210c6d18cad0912 0x1fbc41c87bf1082) (w 0x13dc5f4879b081e 0x153c41d88450fde 0x20fc142883d1096 0x8f6031823d024a))) (q (q (w 0x196147822900c9 0x1e4142c5190cfd 0x16bc5f242f18b86 0x15fc0ec8603051e) (w 0x5140ca8c0f1092 0x211c41d87ef0a9a 0x37a43f7883f17d2 0xd5e0318125047a)) (q (w 0x11f451e843f181d 0xc6433f43a19bd2 0x1d442a88c070bd2 0xcec2ce8b9308a2) (w 0x24146f4857b067e 0x301a1e6c84300b2 0x15cc2268ac90ea2 0xe841e681f7087e)))) (q (q (q (w 0x164421841b120a 0x15fc3fe43a19bd2 0x20ec0a281951092 0x67c1b6828e832b) (w 0x42c0ec86231042 0x8c42bd86291b6e 0x1fbc2ca8e0d082e 0x39e46f480590836)) (q (w 0x20ec41e81950a92 0xe843f78be90f36 0x20c0318357107e 0xe1202cc125047a) (w 0x25743e081770de2 0xa3c11482331042 0x355c60781d917d2 0x1fbc42388430a9a))) (q (q (w 0x49411e8de900c6 0x20fc24a8b24832b 0x10d465184e88463 0x170451f8575080e) (w 0x1534315864b0afe 0x13dc11e8083107a 0x164425883d107e 0x6560318195109a)) (q (w 0x21221abc10b1009 0x15cc1518c210462 0xcfc0ec8065051a 0x20f441d819506ae) (w 0x1fbc5f4883f1096 0x1640318125047a 0x16c742814680cb 0x12d4208840902aa))))) (q (q (q (q (w 0x67c14784b3096e 0x42c0ec84e709d2 0x5420a3c33d0676 0x28fc2e08339086a) (w 0x188c2a48c0f0aea 0x192c2bf814705d6 0x20c032884d0c56 0x20ec41c87bf1082)) (q (w 0x164425883d09ee 0x1fbc5f4879b107e 0x49411e8de900c6 0x18e13488ce80b3) (w 0x1966cd8df710d9 0x1a646bb80a31389 0xfb41df82a317ee 0x26dc535408387d2))) (q (q (w 0x88c16b865b024b 0x1ea20a3c7bd07da 0x2f720cac79f17a2 0x26dc0ca819b1cc6) (w 0x8c60d181a7179e 0xfa40a383c30105 0x1643de80510462 0x161c2fb414781da)) (q (w 0xa2c2a282290a42 0xa8c0d38bcf136e 0x1ef41d88c5907d2 0xd5e0f18bf2847b) (w 0x3b402c823d028d 0x208c41581e4828f 0x6c44128831105e 0xa344e2819500ca)))) (q (q (q (w 0xb5c5e789b700a2 0xf0c151808305b2 0x32d2041c3e907da 0x13dc2a385fd14ca) (w 0x69c0288bcf00ca 0xc746a840658106 0x8a44908d870bee 0xa8c0d38bcf0516)) (q (w 0x1941d88c5907d2 0x1960768059028e 0x20444428c4110e1 0x194041c861110e) (w 0x2f3c146406581da 0x20646c488a2828f 0x48c02841959062 0x2e8419a87990743))) (q (q (w 0x79402843cd83c6 0x202c406881d0146 0xf343cb88130f6e 0x205c1d0897c83cb) (w 0x6540f2882f0f52 0x22146c48828832b 0x33fa0cac1951022 0x48c0c041e58786)) (q (w 0x20c43d582f3066e 0x188c17988248743 0x195c0c086291302 0xe842a5856d0afe) (w 0x8440c043cd83c6 0x152c6e687970146 0x202c4068819103e 0x19141e688070f6e)))))))) (q (q (q (q (q (q (q (w 0xe6c4fe87868423 0x22a41798c9d0712 0xe6e41788171146 0xcdc311819712e9) (w 0x8cc179828f06ea 0x20946208180879b 0x78c1d0854b079a 0x2eac051828e8743)) (q (w 0x111c18582f70f2e 0x16d42dc86230baa 0x207c119854b0c56 0x202c4068819103a) (w 0x6541d088071026 0x1eaa0cac39b0422 0x21a443c82119ca2 0x74418e82088617))) (q (q (w 0x195c2868b3b141a 0x2fcc185439b8cb6 0x103c40743a183c6 0x203440c854b0ad6) (w 0x39443d443a18742 0xe8440b886710ee 0x3b41cd857f0743 0xc2e1858818879b)) (q (w 0x260c43d896b15cd 0x339443f85810146 0x15fc43e87a10efe 0x319c3be43cf9882) (w 0xf3c42f886d10de 0x246c10443cf9446 0x188c33682eb0712 0x207c3ba862b0a56)))) (q (q (q (w 0xf342a583cf103a 0x654511830b0742 0xc2e076805900ca 0xe241f4800110ed) (w 0x1e1c315852b0cda 0xf3418588a71152 0x3b403281951446 0xeb4467406580b2)) (q (w 0x20a0cac383070e 0x142032c0ed00ca 0x20e40c88690422 0x69c1518bcf11c1) (w 0x32741c483e907ce 0x564028430b85e6 0x20c513830b0eee 0x5021d0c0ed00b2))) (q (q (w 0x201c3cb80a3144e 0x50607680590742 0x504412830b1019 0x20e02c80ed0106) (w 0x206443482110301 0x84618580ec8283 0xfb413882d70d31 0xc2e0d18a4113fa)) (q (w 0x1e640518a650301 0x84607680590422 0x21bc11982f30729 0x213c3e288630f3e) (w 0x20c0a08211104a 0x2e8c2fe421181da 0x101c0188489091a 0x7642be8c0f1c0a))))) (q (q (q (q (w 0x28c145828f0546 0x201c40687970466 0x3b402c81410422 0xc604180650a9a) (w 0x318a041c3b107d1 0x50639287af092e 0x24841148b390515 0x5043cf42118762)) (q (w 0x8440aa819b0283 0x20c0d38bcf047a 0x20e01880ed00b2 0x303c2af82230015) (w 0xa8c14681d90aee 0x28c1d683ab07da 0x16407683e91ac6 0x1cdc70e887e8423))) (q (q (w 0x8440d38001047b 0x35da108c0591446 0xeac1d6886d1ad2 0x42a183e909ee) (w 0x21bc3be885f0a56 0x20c02c8a230422 0xc6032854d0062 0x21844088dc71b7d)) (q (w 0x1e22018c0ed0062 0x20c443487ab1d5a 0x17f4532814080cb 0x14467484f70a8e) (w 0xefc0df4083979e 0xfb416c82118786 0xefc615439587d2 0x1c7c10443a183a2)))) (q (q (q (w 0x1eb21e6c2d905a6 0x48c40643cf9a9a 0x2094470886887ab 0x20cc11988aa886b) (w 0x15a42bd88a2887f 0x181c30485af0afe 0x121c2448407087e 0xa3421a828b03b2)) (q (w 0x157c25687dc886b 0x217a21fc3fd0802 0x56c3c2423d847a 0xcf40958bf712da) (w 0x8cc1b9836f05d6 0x365c513871d0d32 0x11fe1f483c30712 0x1e24254c15b140d))) (q (q (w 0x20c443487ab0e82 0x365c66a847e898f 0x444b6447f87da 0x1ddc0ac882689e3) (w 0x34607680d1104a 0x11fc0d38bcf098e 0xf9c1c48a2701da 0x238a0acc03100b2)) (q (w 0xa8c286c0ed0df2 0x2f3c51384c702b2 0x3b4018847f034e 0x744171415980b2) (w 0x69c51c447f839a 0x1941c480d0898f 0xfb45e783e70346 0x3b402c8031098e)))))) (q (q (q (q (q (w 0x2f3c286806481a3 0x10fc2788a4101da 0x34415182d305b2 0x56402c8031098e) (w 0x14361198bc081a3 0x2874520830b0e3a 0xa8c1f482710712 0x1eaa185c1a707da)) (q (w 0x1e62288c8691b76 0xa3428688250146 0xf4c49a81d90a22 0xe2413882a30616) (w 0x3b40d383e907da 0xc2e0ac80590062 0x14363d889c90f59 0xfb41518bcf0869))) (q (q (w 0x10d64db80ed0346 0x7644bb8bad1065 0x2f3c1e78b17067e 0x144437c850c8a23) (w 0x10d40328bcf136e 0x34418580590062 0x822032c0ed02b2 0x245c16983cd05f2)) (q (w 0x8f2068c3b118b2 0xc2e1f681598002 0x13c21e6c4c71446 0xb4c16c8d0b19ee) (w 0x131c068843f079a 0xf3603280590062 0x2e4c0bb86ed1ab5 0xec45498917025a)))) (q (q (q (w 0x31641d88d4912ba 0x11fc5e78e95086b 0x31641f482a3034e 0x16401880ed0762) (w 0x271a21fc3cd00ca 0x1c743c288990a56 0xe241d684f10fd2 0x69c50e8c2907d2)) (q (w 0x14ac57f450d9446 0x21fc3bf885f0a23 0x1434185452d90f6 0x37f4296430b9446) (w 0xeb417182230736 0x10fc1858a230a1a 0x1640188065079a 0xfa4000852c8617))) (q (q (w 0x288c1e6843f0616 0x1e8a032c05900ca 0xc2e0d187810952 0xc2c1f682a311c1) (w 0xe6e2638739012a 0xf361f6800110e1 0xb4c16c8d211b1d 0xe6c41480d1079a)) (q (w 0x221c441805901da 0xc2e185873881a3 0x21841f6839b834e 0xfa41c48bc0887f) (w 0x10fc1518233034e 0x2382119c8871052 0xa8c1198739012a 0x221c02c8829087e))))) (q (q (q (q (w 0x194076803110c2 0x16462c83cc8467 0xb446148d8e879b 0xcea21fc1a7143a) (w 0x29c41d8821b00a6 0x14e02c843f07d2 0x399413a851b14c5 0x10d419f821b1b1e)) (q (w 0x11fc43880530002 0x34411983cd087e 0x164018806510c2 0x14e2b080788063) (w 0x1962f1839505e1 0x44007803d0df9 0x15843068ae70016 0x29045bc81bf00f2))) (q (q (w 0xb64151827101da 0x1c947278bd281a3 0x3b040ab42338f62 0x3440c0823302af) (w 0xfb407684c7179e 0x1641f4803100ca 0x1e7c5c4877c8467 0xe56412880d10de)) (q (w 0xfb41f480d10466 0x19407684c7179e 0x1e02032c0590062 0x1ce43d18a410952) (w 0x19443088291b1e 0xfa413884c705b2 0x24aa032c05907da 0x158426c80d182b6)))) (q (q (q (w 0x84434c8bf700f2 0x9c41c48a1d1942 0xfa41df8a2707da 0x398c028423380b2) (w 0x151a1e6c76d179e 0x2f3c0288eab18de 0x88c51389b7079a 0x299402843cd87da)) (q (w 0x2f3c1e688070f32 0x20345ee892a879b 0x8cc53883cd104a 0x1941f483890062) (w 0x8ce02c8a2701da 0x1ce404a8eab0f45 0x20a46c78781143a 0x289c1df823310c2))) (q (q (w 0x3b41f683e904e2 0x181c452423380b2 0x8a42e3857b0b96 0x12241458443080e) (w 0xf3604a8cad090e 0x1e466d8561119d 0x162c3d74079837e 0x2bcc337860905ce)) (q (w 0x1ec43ce87ad1c9e 0x28c73142e78f22 0x10d6184838905ce 0x206c3d68bdf142d) (w 0x1445208435092a 0x1d1c2eb8742886b 0x86c4db8bcf079a 0x10d403c8a1d0446))))))) (q (q (q (q (q (q (w 0xfa4138803100a2 0x16407683ed0546 0x369a1e6c23300ca 0x1df45208d77143a) (w 0x6043cf81231412 0x9c41e68825101a 0x16407683ed07d2 0x36d455041818466)) (q (w 0x784346833319b6 0x5841b682290456 0x67c145828d02c6 0x28c42987cd1b8e) (w 0x20a440888610f46 0xa8c03282330302 0xc41f483ed04e2 0x12b2032c05901da))) (q (q (w 0x2945548905150e 0x178c178855d0f7a 0x1c10089ee8303 0x171c2a782511366) (w 0xb4c33f8519120a 0x15740c083e305b2 0x258a0cfc5e305e2 0x395a100c5e70f26)) (q (w 0x55c3d88e4f05da 0x2f3c0d183950106 0x16402880ed034e 0xc403281a7033e) (w 0x19cc632415780b2 0x256427686591476 0x26dc11880830a8e 0x1441df83c3034e)))) (q (q (q (w 0x1940ab80ed0062 0xb8a0cfc05907ce 0x13b433f8a3b0bd6 0x20c2a285470a42) (w 0x3b401880510462 0x1641f181a7136e 0x67e0328157033e 0x258c221848711f1)) (q (w 0x13b432c832107a6 0x2f3c02880830a8e 0x398c3d6422b936e 0x15142a3812710d6) (w 0x26dc5e780510106 0x67c11583e70546 0x69c0d1803102ae 0x20e02c80ed00ca))) (q (q (w 0x20c430830b1051 0x19602c8065034e 0x1e8c3c084a90e71 0x652041c8611052) (w 0x233c38f85c90a3a 0x30a45398cbf037e 0x49e0d382dd143a 0x55e1d781a307d5)) (q (w 0x40ab81270479 0x44388c5907da 0x21c20abcc5907da 0x21fc42f87371c36) (w 0x6561f480010efe 0x31940cfc31d133d 0xec42f1867b122e 0x1940ab82d905a6))))) (q (q (q (q (w 0x1f2a115c0590062 0xeac6b18b7f14ca 0x2f3c511822b032a 0x49c0ab82d905a6) (w 0x164076803100ca 0x22642888784824f 0x363c3f48cdb119e 0xeac1d68d77037e)) (q (w 0x14741d441578762 0x69c1718195959e 0x288c0ab83e907ce 0x49c03280590062) (w 0x55e04a8736824f 0x5240a884d50601 0x6740aa810b070e 0x144443f422b8336))) (q (q (w 0x8aa118c87b0efe 0x8841f682a30622 0x2f3c511815907da 0x5666b183b11956) (w 0x358c0ac86bf10e1 0x49c655806501da 0x13dc4f2415980b2 0x1eb43d787250f42)) (q (w 0x8ae18885f68443 0xf9c15180ed179e 0x49c6558159039a 0x13c2032c05900ca) (w 0x1c7a093ccbf0402 0x49c13881bf00a6 0x6740a040538632 0x6743d14127979e)))) (q (q (q (w 0x2f3c1f68653024e 0x14c19e810b01da 0x1640188065098e 0xa8c2638146824f) (w 0x14c19d81d9024e 0xc403280ed098e 0x1584278405380b2 0x49e1df821105e2)) (q (w 0x1eb43d0849505cd 0x36ec75141418f3e 0x42c15180ed0282 0xc640ec833d1b7a) (w 0x1e41848a41126a 0x1640188065024e 0xa8c07680530712 0xf0c093414184e2))) (q (q (w 0x51e0ce83ce824f 0x76419e810b051a 0x69c5e789350632 0x121c3cf415981da) (w 0x6e2100c1a7136e 0xcf419d8a550256 0xcfc6c08b928467 0x1cbc0ad8722847b)) (q (w 0x66a128cbdf055e 0x121c5ee42e7979e 0x258c221820105ce 0x14c4db815900f2) (w 0xfb40d38bcf0346 0x19409380ed0282 0x1be203cc0590062 0x1e43d18889116e)))))) (q (q (q (q (q (w 0xfb40d38bcf00a6 0x3b402c80650282 0x171c143833a80a7 0x19ec0df8519063a) (w 0x3b42f182f10cfe 0x1e61f382d30546 0xf9c1518b870675 0x3b41f481a7179e)) (q (w 0x49e02c806500a6 0x1964576854f0df5 0x383c41341419c1a 0x1c7c18e814082b3) (w 0x37f40ac414192b2 0x8065e78cdf0336 0x1e8c4468e2b0f01 0xbac0a082011052))) (q (q (w 0x27f41698079024e 0xfa40d38bcf07ce 0x164018806500a6 0x2e1c11e407981da) (w 0x9a413a8e6b0466 0xa8c5e7807905c6 0xfa44fe83e7034e 0x19401880ed00a6)) (q (w 0xddc51b405380b2 0x157c2b08a3f0b8a 0xeb427881bf07fa 0x36ec37a40798756) (w 0x247c0ec8dad0f6a 0x49e19d8a550706 0x342c3e589170001 0xa8c093819505f2)))) (q (q (q (w 0x257403c83e907ce 0x164032803100a6 0x68c66a83ec80a7 0x11440e24079839a) (w 0x2f3c1e7828c8283 0x2f3c128819a832b 0x33240ec828d032a 0xf4c6558181179e)) (q (w 0xc403280ed00f2 0x14c0e681cb00b2 0x19402981cd19aa 0x1e466a83e680f3) (w 0x1640328053039a 0x50c295863c80f3 0x43bf887f10e2 0x73c0e582d907da))) (q (q (w 0x50e1d883891446 0x93c7358db300e9 0xec40a181c502ee 0x28844ae81410396) (w 0x2f3c0ce822080eb 0x20044b089e48283 0x7d20a0c1410e56 0x5060a087cf02ee)) (q (w 0x504000852d10e1 0xcfc085813f0cb6 0xf9c16c82230436 0x2574511807507d2) (w 0x288465580b100f2 0x19402981cd0396 0x13c2000c0590062 0x19f2018c3c3077e))))) (q (q (q (q (w 0x16631c80538852 0x6a416b82d109e2 0x6a2032c3e707d2 0x1d61f483e705ba) (w 0x7b203cc91709e1 0x1f5475140b19132 0x3ab43aa4141822a 0x5040a1c7490eb2)) (q (w 0x60613e80010283 0x217c0cac1591415 0x45475141ed8302 0x80649b861883eb) (w 0x284c16c83bf0762 0x7b61d881ec8443 0x34b419e8cf5024d 0x21ea093c3e70546))) (q (q (w 0x49c0a0885f1936 0xb4416b807903aa 0xfa41f381a90546 0x463b81ed00ea) (w 0x103c452407984fa 0x7b6401887a8283 0x252c276818110be 0x1ef41d883bf0062)) (q (w 0x9f400080790806 0x403c840300ca 0x7d43ac406584fa 0x60616c820080f3) (w 0x1d2c0fac5090a8d 0x1643d742018002 0xb4416b8bf70402 0xf9c3d681a9199a)))) (q (q (q (w 0x166000807507d2 0x884100cc810f3d 0x1e9c3cf80590062 0x1943a587af0a12) (w 0x252a110c27d0002 0xc411087bd191a 0x1e7c02c8d63077e 0xc613e80650f4e)) (q (w 0x262202cc1a51ba1 0x1f6402c85ef05a6 0x61c33f4059878a 0x9d44db869e80cb) (w 0x3ada02cc3c500b2 0xfa41f381a50546 0x13c2110c031078a 0xfa40d287a700b2))) (q (q (w 0x279202cc3c507ce 0x1eb402c8223192e 0x1c941f38001191e 0x1661e283e9034a) (w 0x11fc3de81f50f5d 0x694392849700b2 0xc41e283e907ce 0x1e7c13e80010e96)) (q (w 0x1f5441e40318442 0xc43cd87571076 0x361a018c27d0002 0x1cf41d34059919e) (w 0x1dac3ea87b083eb 0x217c0ca87a08443 0x8f6703887e832b 0x1f543a442518a86))))))))) (q (q (q (q (q (q (q (q (w 0x4110852b1c9e 0x14ac437422184fa 0x150c11082878efa 0xc74278422184a2) (w 0x196c4ac82d30dee 0x1be43d042d18cb2 0x308a173cbcf0546 0x1c943cf82ed89f2)) (q (w 0x2f3c17388dd0e96 0xfa40d2827d0002 0x14ac3c542e787ce 0x1f5414342f19166) (w 0x31f20a1c5430286 0x9f400081431afa 0x1eb47278afe8603 0x652185c7b10f3e))) (q (q (w 0x1d4151830b0602 0x9f400083e705ce 0x6564db854680eb 0x13c46bb84970e79) (w 0x31da173c17311aa 0xb9c2a384ed05a2 0x5cc73242d185a6 0x40d482d105c6)) (q (w 0x125444c42d184fa 0x151c2a18287024e 0xf9c16e83e9034a 0x31dc32a812685cf) (w 0x416882e709da 0xf9c1f4807504fa 0x1dac27c887e80eb 0x35dc3ea87ca824f)))) (q (q (q (w 0x1762168cbf70e9e 0x33cc4db827d0002 0xf9c16b82d90446 0x114a03ac075039a) (w 0x3cc2fc851f19a6 0x10a41ff84cd001a 0x38342cd8513025e 0x295432c86570ae6)) (q (w 0xc8449a833d146e 0x150a173c1d10632 0x942180cc7d050e 0x50e13e80010286) (w 0x9463a485110ecd 0x49c12884f90461 0x8f429587c28463 0x17ec30b848d0a8a))) (q (q (w 0xc0405181270462 0x50e0a1827d0002 0x1ec41858e4f1c95 0x9e413883c10286) (w 0x256417384f100ea 0x50e03a827d0002 0x9f40008c770441 0xb9e03a83bd04a3)) (q (w 0xb9c16883c104a1 0x1d413e80010286 0x2ebc2958c308287 0x13c43f4874f0f0a) (w 0x50c1d583af075a 0x50e03a827d0002 0xfb2128c2d90ab1 0x942168c2d7034a))))) (q (q (q (q (w 0xb442a38195091a 0x2aec63e42e78286 0x26dc13e80010a3e 0xcec0c48185183e) (w 0x88c10f85a107da 0xb9c27686590cb6 0xb445e78075075e 0x7340c041858286)) (q (w 0x123403a83af0286 0x40c28c770a8e 0x50c168819504fa 0x9f4000818518ee) (w 0x6060e685de80eb 0x1254246825105e1 0x418085430a8e 0x6160a1807504fa))) (q (q (w 0x325c63e85a10461 0x1d413e8001030a 0x35540c141438286 0x10e0218134830b) (w 0x50c63b80750441 0x1d8a03ac27d0002 0x9f4402413589f2 0x1d43ab879b022a)) (q (w 0x20f413e80010062 0x1c7a018c03100ea 0x6945514075975e 0x6260e881e48287) (w 0x22ca0f2c5e319a5 0x140c36f422193da 0x33da118c49b093e 0x884458425185f2)))) (q (q (q (w 0xfec21e8afa8443 0xb4617c8cf30b4a 0x3432173c1cd1abd 0x1942180c00f0016) (w 0x86c685430b8b02 0x245c62c833d067e 0x166460543118762 0xe560e582d906db)) (q (w 0x27aa171c27505c5 0x312c64443a78256 0x32f464443cd92b2 0x173462943d3946e) (w 0xfae3a387410e86 0x100e4558d111791 0x15da21ac4a31391 0x272221fc1f70446))) (q (q (w 0xf5c01844a9918e 0x1d9c27c887a899b 0x1d5427c882689ab 0x1d2427c877e89b3) (w 0x143613d8cee8a13 0x36d2065c02b0195 0xc9c316452d8362 0x5be0b782e08a6f)) (q (w 0x33d20c4c7bd0311 0x7346b442e181ea 0xb9e3de82e68a7b 0x2ada2a0ccbf12a1) (w 0x74467f45518aae 0x15a60e98d008acf 0x25c20ebc1cb03ad 0x74c1f24583836a)))))) (q (q (q (q (q (w 0x142e0e9850a87cb 0x60a2c4c9591895 0x32fc379418392b2 0x164e0e6894a8b17) (w 0x229216ac2d50a15 0x2742201c8b10806 0x1d9c458887b1a22 0x16960de83868a17)) (q (w 0x1622d7c26f119d 0x2a1c65340598e3e 0x17060ea89050cfa 0x1ea22ebc5cd110d) (w 0xef46c745d99a46 0x177e13c8cda8bbb 0x332a2f2c2ff0379 0x13dc41445f383f6))) (q (q (w 0x25bc2a04603904e 0x13621d804c8a83 0x3b421dc2cd07d9 0x223427b887e8c17) (w 0x18f61e088fe8c5b 0xa72321c62b1791 0x73408846478486 0xf0415f83e68ca7)) (q (w 0x19b6628829a8783 0x363a33cc2cb07cd 0x1a6e3e58ce109ee 0x22674480890d1d) (w 0x222203cc0790f3d 0x1a7e458887b09ee 0x25ea350c6031069 0x28243c346b183b2)))) (q (q (q (w 0xa441c046b38f52 0x1af668586b78676 0xfae2c0899707d5 0xfac45484a91145) (w 0x12a60f78c8687d7 0x1afe1c283b9153d 0x1afe35f8245153d 0xe141c182ff0375)) (q (w 0x1b2e0ba86fe8d8f 0x6840a446d382ee 0x68425e46ed8202 0x1bbe1268de4897b) (w 0xe1a379c1a10315 0x1bb237ac24b05fe 0x7c02b46ed8092 0x3041ee401f8386))) (q (q (w 0x3060548b6a80af 0x169637a824b0b49 0x159a254c2c90951 0x7960f2898f04d6) (w 0xb2437bc1ef0535 0x1c062f380b28df3 0x38d2381cb450d8d 0xc745b846778cee)) (q (w 0x1c46608883a8e1b 0x2d9a38ac3f31309 0x25a429980db0096 0xb3c06080770152) (w 0x97625b825c81b7 0x1702299c03312f5 0x5cc0c945c1876a 0x157c2b086128e53))))) (q (q (q (q (w 0xe9460183828e57 0x14dc08747558712 0x14de5338658821f 0x2123b9c1e311d1) (w 0xe944e3479384e6 0x1cb4356881a8f2b 0x1e5443f47c3901a 0x1e563bf887910f6)) (q (w 0x16542bb821b1925 0x24c39147ed9b0a 0x205408987608ffb 0x201604987469003) (w 0x2fda147c1e3051d 0x186430b85a10bce 0xea423787708bcf 0x30cc3d6446f88d2))) (q (q (w 0x2b9c26687968ee3 0xf3e3d487a3079e 0x6fa2ebc5d71111 0x68c520863d18f6) (w 0x1c3e167870e9047 0x1eb2413c5e31551 0x212242ec79f092a 0x72c1b648b791b2)) (q (w 0x22ee0fe8b6886db 0x3a258c1f30961 0xe245ff48c782de 0x23461f083dd0546) (w 0x34ca46cc9b910d9 0xcc15048dd9ae2 0x238617f8339037a 0x1ad2471c0331a81)))) (q (q (q (w 0xa7407648e99a86 0x3634087879691d7 0x2034524879e821f 0xd410348ed90be) (w 0xa6c5bd829c806b 0x23f66eb873691f3 0x182430382670aa1 0x140c28386de8aa3)) (q (w 0x23fe20384888a07 0x6aa48ccc7f0cb1 0x181a06cc0d900fa 0x118e24d854508c6) (w 0x121c6f1805d0d1d 0x31fc70649318a8a 0x1c006812e926f 0x130407586d49287))) (q (q (w 0x941078b948983 0xa3414580e500b6 0x96187819d0336 0x378c3488a5700ad) (w 0x1b562f78b8280af 0x27ea06cc0d901b9 0xf7a4a5ca5104ea 0x662012c3e1004a)) (q (w 0x38e086813701c6 0x253e0a588bf01bd 0x295a4a8c3a51b55 0x25861f083dd041a) (w 0x7bc19d88e1067d 0x9c414249638496 0x20fa142c5eb0752 0x2a427d40c38186))))))) (q (q (q (q (q (q (w 0x17ae17f8d2e8753 0xcf40fc82ff0371 0x5d40dc4965867e 0x25ae1248d0292d3) (w 0x25b65b68abf168d 0x20fa4b7c1fb0af9 0x428949718062 0x25de5a085f692eb)) (q (w 0x1f2a4bfc41d0f5d 0x33724c0c0290b0e 0x31e44c1c00f0016 0xb0c5ce8b6e930b) (w 0x265e1798832930f 0xf4a367c5e30d9d 0x25142b5499d8772 0x72425d84da933f))) (q (q (w 0xb0c5fc431f863e 0x136e6cc86228977 0x263c237826b0cfd 0x17842b6446f8bde) (w 0x12ec26d45e18a96 0x21a42a585e10772 0x15fc2cf840508de 0x35dc43388650cb6)) (q (w 0x18dc3148a47165a 0x11be55e86590a9e 0x20341798a7f0c45 0x167c32e44db88de) (w 0x35da2f0c865120a 0x269633f83b9148e 0x26942e5867312ed 0x11bc31c84db104a)))) (q (q (q (w 0x2f2c515886088df 0x1484432890509b7 0x152c32c846f0ce2 0x2662237cabd10ce) (w 0x178623788690bc2 0x148423484db0809 0x297c610446990ca 0xe241358d770b42)) (q (w 0x18e431b84690cfe 0x20ec4c785c30bc2 0x153c23788690bc6 0x7bc1544469957a) (w 0x28fc217857488df 0x15d6206856a89b7 0x15da239c4731075 0x17866658e051922))) (q (q (w 0x27a2268c24309a1 0x2d2461c3dd1186 0x1af41f340b58486 0xeac35ecd0f1a2a) (w 0x4540ff497783aa 0x2a5c32d49998e92 0x15cc14d49a5867e 0x23f40cd46118c22)) (q (w 0x29f43e549ad8f42 0x385414d8b7d0ae6 0x11c06e49b38496 0x5ac6f849b98156) (w 0x18bc06f49bf91ea 0xedc22549c390f6 0x27160b980508897 0x52a063c0c707a1))))) (q (q (q (q (w 0xf4604387a1162e 0xf44080813102a1 0x5421e8c1a10092 0x1240d083d10066) (w 0x1f24439802487a3 0x144511883d10a2 0x1fc25380de804b 0x31c082841481bf)) (q (w 0x21f448089bb0342 0x68443a80df15da 0x27140288a230092 0x1802063c3d109da) (w 0x1fc576887d1202 0x20f4438887501bf 0xf4427680511446 0x68471980c710f6))) (q (q (w 0xf44276804910e2 0xb1c01287f4818f 0x1e8404380c70546 0x123406f80d6804b) (w 0x21c40d088750a8e 0x144511883d0092 0x196c48040c7804a 0x31c06fc83d11ae)) (q (w 0x288c16382230fea 0x284c06e40c780a2 0x21c40d080c707a3 0xf42063c0250092) (w 0x684063887b0c5e 0x9402481cd10e2 0x1240d08152818f 0x27621e8c0c709da)))) (q (q (q (w 0x35606a822700fe 0xb1c11180df0fe9 0x544098803901aa 0x68443a841510f6) (w 0x9402480511446 0x40408280c709da 0xec22040d587a2 0x1fc0a881c5080a)) (q (w 0x37406b822300ee 0xf44082810101aa 0x21d401280c709da 0x3292012c0490342) (w 0x144225818f06ce 0x21c40238af90206 0x13ec3e581a10f42 0x1de085802500a2))) (q (q (w 0x112c03b816b1931 0x52203bc051004a 0x40c03b89bf008e 0x68456284fb0f96) (w 0x402880250896 0x21c58b87a080ef 0x273c0a540c780ee 0x63c0c58521018a)) (q (w 0x9422588710342 0x316063807700a2 0x151424684951385 0x2fea063c04710be) (w 0x148406388f500d6 0x40c3e5807d0322 0x1dc4e280c50202 0x68443880250896)))))) (q (q (q (q (q (w 0x1de3ad802580a2 0x1f2a01bc0370835 0x12ea062c3ab075a 0x173433540c79c8a) (w 0x37647f857a81ab 0x37e13c827519cd 0xd614e80350535 0xfb416b80c507d1)) (q (w 0x54611885448297 0x1dfa0b5c10f0339 0x6740878a231c4a 0x23f439b80510f42) (w 0x11fc115418b8fea 0x62c43f8c590762 0x17ec39b88fd055e 0x6720c5c0510fea))) (q (q (w 0x52c0d3810f0656 0x1e843fa80510316 0x1dfc1a580768297 0x1de407893d07c2) (w 0x1d6a07dc0fb0609 0x203c000818b94a6 0x1fd40a5883d055a 0x71612588d08297)) (q (w 0x8ae276880310e1 0x8c62f4844d124d 0x28ec32c8a050f95 0x196a157ccdb0a9e) (w 0xa6c01a85c50ae6 0x72c2fb827104f2 0x17ec12582af03a2 0xabe48080510296)))) (q (q (q (w 0x18a433583d9151d 0xabc43c85cd0cb2 0xabe43f883d1202 0xabc115c22b10bd) (w 0x31c451d8876855f 0x1c4c1dc88b91302 0x172c1328b190cfe 0x10ac2108a150c12)) (q (w 0x217c24a8547072e 0x14429085250a52 0xd3442887c910e6 0xabc115865f0686) (w 0x240441e880f0696 0xc1457f885e860b 0x21c2182c77f10e2 0xf7c1b082671c3e))) (q (q (w 0x5e401287370576 0x1d6c157865f060a 0x21cc1a583490686 0x1441b2880f0f92) (w 0xc3419842af907a 0xf8413082b706c2 0x1f24439817907ba 0x217a182c65f06ca)) (q (w 0x1e840cd81190132 0xe0c0aa88510f92 0x1a2c198833505d6 0xe24130839d056e) (w 0x1f2443983dd07c2 0x20f415783050efe 0x43a182c051101e 0x1dfc39b8335004a))))) (q (q (q (q (w 0x21fc1f089f50576 0x203c41e82af060a 0xc16711810e855f 0x382439b81a71b9d) (w 0x181a195c8711c4a 0x1cdc2518d1f17da 0x21fc62c82a30596 0x1dfc08788710656)) (q (w 0x203c0288335060a 0xc1643c82af0296 0x128c4f288e510f9 0xb2c3e587370c72) (w 0x316461582a3058a 0xcae68785fb0762 0xa8c1658ba51391 0xcac43f8e0907ce))) (q (q (w 0x52c182887110f2 0x153a182c2af00a2 0xec40628cdb1ac2 0x1e82195cd0f0496) (w 0x1cdc5b681551c9a 0x92c5ff83358596 0x17ec0a583050656 0xcd2157c2af00a2)) (q (w 0xd94125829b1222 0x764028814b04fa 0x24c42f4305855e 0x66c1f481a70e6e) (w 0x5543d08199021e 0xc7468a88ce8657 0x15da19ac23f1856 0x148411b4367963a)))) (q (q (q (w 0x152c1b38876872f 0xcd443f85cd0b6a 0xe0c1c282290a9a 0x52c2fd88750656) (w 0x21e415781d900a2 0x3824438432b860a 0xc1443c83b110fe 0x1e52182c0510656)) (q (w 0xcae3bf887f0a56 0x28ec43b854b1c51 0xee41da822b0f96 0x94438832b0cbe) (w 0x2c643ad87370e32 0xd341a183290576 0xf741ef89010696 0x1f2443980510712))) (q (q (w 0x20f415785fb101e 0x2f2219ac3050b56 0x28ec61588770c52 0xa7a1b3c5ab0396) (w 0x10cc2be8de1006e 0x15342a58877165a 0x17fc2a243d18b56 0x19fc194852107c2)) (q (w 0x16d43e585cb06ce 0x203c2fb8229047e 0x20f4157814b0bf6 0xd9e182822b00a2) (w 0xd9a20dc1d10861 0xabc0ec814b07a2 0x17ec2d5841b0456 0x3a2424d85448457)))))))) (q (q (q (q (q (q (w 0xe740e186910dba 0xadc15985010a0a 0x24044c6860107ba 0x21443e4887310fa) (w 0x70e182883d101e 0x151a0a8c1510a85 0x70a1b3c49f0a0e 0xcca0e1c3350456)) (q (w 0xacc1b0830d021e 0xd2c52983dd056e 0x70c3bf80250eb6 0xd9440787c910e6) (w 0x197c182883d00a2 0x128c3728d1e8387 0x20f40e187370576 0x10d20e1c335060a))) (q (q (w 0xd9c02b422b8576 0x258415b82b302a2 0x943ad834b14a6 0xcac2e6822b0e6e) (w 0x1f2443981c310fe 0xabc2fd880f10a2 0x21c42d58305107a 0xc141c48e3a80af)) (q (w 0x144125829b0546 0x15c43c82af03b2 0x34ac17441518296 0x1a447a81cd03a2) (w 0x17ec5b68b810bee 0x92c14d88cd060a 0x21e415781d900a2 0x15e0a8814b00ae)))) (q (q (q (w 0x52e1da8a050cf5 0x263a0a8c98d101d 0xa0c2a341c38496 0xa0e1d889288457) (w 0x15c43d8151107a 0xa0c43d415180a2 0x2ffa141c05100ae 0x10bc01b42af852e)) (q (w 0x7cc03d829f0af2 0xbf461a40378b32 0xdc3e58c3711ea 0x23441c4823f0492) (w 0x14402b887b07ba 0x240441e81510546 0x702159c6450506 0xe2411485b50b96))) (q (q (w 0x21dc2a583dd11a2 0xa0c41e89010566 0x21d432281510546 0x15c43d81c310f2) (w 0xda430a415180a2 0x8fc2da85cb18c2 0x27dc3ad41c18452 0xd2c2f686730507)) (q (w 0x2ffc47c88d10c2a 0x14443a880f0382 0x15c43d87bd107a 0x17b430682828383) (w 0xf8431c8c610696 0x152c0e082a31c2a 0x21d4407805110ee 0x21ec3de883d10f2))))) (q (q (q (q (w 0x2b243e541c180ae 0x7046348595018e 0x1440e1815110fa 0x21f2063c05710f6) (w 0x54602b887b028a 0xb3441e890107c1 0x21ec30c81c18546 0x2404326428380ae)) (q (w 0x18345ff80c50567 0x15c43d80510afe 0x136c14143058c8a 0x21ec32281c08507) (w 0xc1414141c180ae 0x92c2e281c116fa 0x302a141c64500a2 0xaca182c6151bbe))) (q (q (w 0x2df418280c50afe 0x21ec02881c117fe 0xc16141864500ae 0x24a2159c6450565) (w 0x302c2bf82b3018a 0xc1411f81c106da 0x1440a88ce50506 0x546063805710f6)) (q (w 0xfb4066898b015d 0x72c0f886191816 0xb3401a88f9053a 0x1dfc6ae887083e3) (w 0xb341f38389075e 0x21fc02b887b00a2 0x302c2bf82b28507 0x21ec028824b047e)))) (q (q (q (w 0x714605430580ae 0xc1401a88f90396 0x20f402b887b00a2 0x26320e2c6451202) (w 0xa0c41e81c50546 0x7160a880c7101e 0x183432e8aed0315 0x21d45e685c5140a)) (q (w 0x11820c5ce150546 0x295c311870b0652 0x152c1f083df0692 0x21dc3e4887310f2) (w 0xa0c125818a8507 0xc1643e887b0546 0x1234221848710bd 0x324c30c80870b92))) (q (q (w 0x21ec01a88f9053a 0x6743d0430d80ae 0x15b431180b9065e 0x302c141854b0afe) (w 0xc34125823f10f2 0x144407883d060a 0x31c43f805710f6 0x71443e815110ee)) (q (w 0xc1606283e68507 0x7c4166824b1926 0x71443e828303e3 0x31c02b887b00a2) (w 0x7c402841c582a2 0x217a0f8c05710f6 0x174c34886df0816 0x15b42da81df0baa)))))) (q (q (w 0x302c2a5857f0ad6 0x8a4125823f10f2 0x1f244398051061a 0x15c43d880f10a2) (w 0x21f4318863310ee 0x16d2141c87f0c56 0x21e42a583df0cc6 0xc3643b82290496)) (q (w 0x198c2d9805f0b69 0x152c1f083df0692 0xa8c186818b10f2 0x21f40f8883d0506) (w 0x21dc0e2862b0c66 0x21cc063887f02a2 0x21ec0288365101e 0x2fc27d00ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,653661660108608198324290461710),(15,16616688715104353277841031299877453839),(18,819741454113054806),(20,12886425686),(24,100611824025647),(26,8486322025807343861928),(27,8892371099298552996009),(30,8560329705972183711912),(33,5354774034573095824041765148688390),(38,8892123369431062618246),(40,12483739734),(41,1139547611298496664),(43,12214739030),(44,76472970675220451356410024),(47,124257029185622),(49,1026919682966642856),(50,9335115454173991379099),(51,35737819226129),(56,129207784136843),(58,810746350761476216),(59,6715267933501494140976),(60,837755302799138894),(61,1085494517749383337),(65,102265051545696),(68,1115169304938632429110081844723050369817632774),(82,1139543212648169648),(83,1582191371073917348503010435743750),(88,1080962878159519856),(89,9150670557827942441133),(90,1058470169931014317),(92,3288653839),(93,100067639189653),(96,1085463728873414795),(97,864774697312247872),(98,869298644482064470),(101,114910240563337),(104,270248416926490653),(105,66498631687124958158471313),(106,563013732679901244),(108,515041091276092816812334497928),(109,4888625268034374978970069171839115),(110,8560329672979988996110),(111,1067482316853862573),(113,396347555614760979),(118,1425454),(125,116010692018355),(126,6567734527056520831059),(132,2434136759790973803798492227059736),(135,12215058455),(136,837770148085883049),(140,117570471175457090184601610),(146,131955959136353),(147,1134990677303369817),(148,12684107824),(154,8486186877131357364311),(157,115459056443467),(158,4612194984015663063088),(160,8855473044873370263623),(161,1085473625686122641),(162,136905372786914),(163,8855085700668115304462),(165,1139540460647653546),(171,648565630643331087),(172,837755298369495067),(178,9298244509318241558704),(181,100065758928910),(183,102815948316811),(192,138555176657065),(193,9298280541413661106343),(194,41875732781496293791012591795954835606),(196,139104395731117),(202,131951059804248),(207,9335156012960728965301),(215,1103507265045233832),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124806650757288),(224,819752450705530966),(225,9335137998015013806255),(227,95117554827398),(228,99515601338502),(235,1135044011469643921),(238,3800466176182080118798),(242,76473708761182573218447534),(244,139101174407344),(245,10847144907794660253702),(246,1080917242789150799),(250,810742502202146832),(255,43432789852177),(256,131947905613854),(257,1035927981531660455),(258,1035923583082487942),(259,1035927981128999046),(260,8633923006042299809964),(264,1139535513248047272),(270,9150639005139001606187),(272,9298276037806114144312),(277,8892123343589384847416),(278,2170465435547780508135207559380998),(280,1139539912099848367),(281,100617260572810),(282,123315008933712692035092530),(283,120959836307539),(284,10994520702001000833034),(285,10994736874783114616842),(286,1134992874514653270),(296,8633945524040772264110),(297,1053937981860438154),(298,1053944578930204810),(302,2028456387020017684960776139390982),(305,1115162498626862568999740453831568170053509146),(310,1085496716571312273),(322,139103992946861),(323,1134992874514653262),(327,463901001343385614),(340,100617126535334),(343,6936818041613878354063),(345,7084369445964888211542),(350,2271877479334687806636249575604240),(360,623997044287575755326783643816),(362,1121528812594897041),(368,103366643605651),(369,8855504605810728960144),(370,1080969475564880016),(371,136905372475561),(374,436896997912551441),(376,9298239962829606887517),(384,1026919682631073959),(385,102266796671155),(386,869297544232239190),(387,102266662445202),(389,544997684231733304),(392,9334921798841735151766),(395,4464580493531110973495),(399,604181238061297189234534334598),(416,463924643528040486),(424,1085497266528444561),(426,35738087759897),(427,481942341645951023),(437,851283145185796126),(447,79171279904790),(458,9298244509318174482601),(459,111061009932371),(461,7121168376110976196667),(463,52778638688273),(464,9335151511563211907253),(465,9149972405865710739473),(467,100617461899411),(468,842269349196734603),(480,106114617548957),(486,76171514195260712253055156),(487,72544035548425552950181902),(489,8486340044054479618216),(490,819702966171983895),(498,9187564032779745624237),(501,5111761502069724527681246396686384),(507,14794739153262386675778),(513,76171477301774766809415730),(522,1085492868750647441),(523,1135044011470151860),(526,1139547611097038878),(529,127005875372207),(532,136905574031512),(534,1121528814205984944),(537,127008761258150),(539,16711819465),(540,127008760971415),(541,132504104591520),(543,1040455771018895529),(548,1486230763086635018),(551,9150404801458388541468),(561,62128917159984),(564,9335174030109896605774),(566,1121528812326428817),(567,100617126535337),(569,1116998272918601785),(571,74960116241692341310070841),(574,139103993348301),(584,563012082808250445),(594,100615717068947),(596,1085468127255666827),(599,16107839632),(600,1121523314097250473),(604,1522263958689046546),(605,1085470876840091821),(606,76472675437226785036771473),(608,16617236416925606785221221818539524102),(611,132504104411281),(613,1139544862318485692),(614,106115153797167),(615,138554908500148),(616,1058442131310518414),(618,1080947480969617497),(620,837753100084912186),(623,1139539913106481325),(632,1026921332435419304),(637,842269349196734606),(641,123314123386405014953541657),(644,702645111263797276),(645,9298276037808798695480),(646,130302598029450),(648,563012082338488349),(650,16644776088),(651,819754099772031030),(662,1819518574713471015),(663,307039356319737415769300418588),(665,70729023424472431063023751),(667,76171514195260714602135752),(669,1139536064882999453),(670,138555177099433),(672,623996742093032377854448730280),(678,1917155),(679,1884387),(680,19940712101622899919530775388484861986),(682,29922832695026112912244742),(684,1121528812326486185),(685,8121000024),(691,1139547061341356205),(692,1139543209426657434),(698,468430992672743497),(705,2028404386284037923462673126735878),(706,1139547611030405301),(707,1139547609687875765),(708,9298280541413661114535),(709,9298280541963551113388),(710,1116992771535577142),(711,13282160193960348811304),(712,13282196222757367775272),(713,1121515066954801321),(722,71031291808897980798419078),(723,1117020816129196200),(724,1117024664621220008),(726,396364597776531475),(727,1067478468093370536),(728,1139531664621674667),(733,1121515061384069190),(736,9335169526509195452597),(747,1080992561818869856),(748,126449676247070),(750,7121294487350735511648),(751,76171182140359338062487722),(752,9150666051479267565734),(754,842273747645841542),(755,75264524660114467851730974),(757,842273747041968275),(761,74962256293718160435437736),(762,1080994218401956012),(763,846779546498138282),(764,1135039063399170220),(766,819734303528853558),(768,4464621025927824416824),(769,102262702284858),(773,132504104468526),(776,72846377854976078946623658),(790,138546787590233),(791,1085466478122246230),(794,13724936103172250435636),(798,869290946961080477),(799,1117027413601517748),(800,136355885252788),(801,563016481056284722),(803,1058442681200779406),(809,102266863739049),(810,16711983320),(816,136903693975634),(822,8633913992795529773222),(827,9335137994166387581104),(828,106115489980561),(832,91816201084998),(833,14351864145614343323654),(834,68727597580338),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(842,990908479811305618),(843,3350793),(844,837768498281513018),(845,1116991675178483801),(847,136355548889177),(848,136351924822074),(849,163425615864559321056148537350),(851,3318043),(852,3350811),(853,128658363957391),(854,508963937799643153),(855,1085496717980688557),(856,8633913992243559088167),(857,1035913683047768086),(858,846779546028261515),(859,6936818045462370459823),(862,8412584595706281910447),(863,76472970648196653763477643),(866,3350827),(867,6936818045460759527558),(868,20771215915288153484462613428554760226),(869,8855279413732316332144),(871,76473745654670720772096200),(872,97315168198715),(873,1080966725309087856),(874,1139543210836074669),(875,6752197464743073595478),(876,14647165200672710262850),(877,3252563),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285323),(881,76472675473257231524511897),(884,74962256307231708096618664),(886,6235706646178032672913),(887,129207784300683),(888,9335079425928473149594),(889,56825306493165181198278796),(890,8670811988390866796691),(891,824255500577489065),(892,1085468127255675049),(893,132506923581645),(894,1035908187906162790),(895,1080944184179867760),(896,9150670557278186627245),(897,6936818045462168944774),(899,20106926473090276269509791982956380226),(902,139102986346675),(903,1085494517279613073),(904,126456722677824),(906,37480390175748646505087004),(909,1116972981198831736),(910,1053941280395296874),(911,1026919683100868776),(916,8117414171977022865548),(917,16175112400),(935,810742502202212376),(936,1139539913106604205),(938,6899883993024883564574),(952,1080992561818869790),(953,4464575972337149952047),(969,918831641232777354),(985,9335156013510417530907),(986,783706608773414958),(988,819735405792378934),(990,139104932995265),(992,864771402066083904),(993,8855256889684583260214),(995,80273610948686),(997,98967590600790),(999,80273610948704),(1001,8633918497494601515146),(1002,391856601444900889),(1004,139101979648157),(1006,9298244509318241714380),(1008,391856601981771793),(1010,14564335713),(1012,1135006073687965820),(1014,623997044324487282064853745838),(1019,1139541010403442861),(1020,2150190459932258264771172367613983),(1022,5756032712776511356943),(1023,842273746773524627),(1024,1031424380426772503),(1025,62128917250127),(1026,9297807599670978142223),(1041,1022423230030520473),(1043,1139543212648112304),(1070,131947905556510),(1115,8855301932278463569979),(1117,1040428282691068039),(1118,508960089509019718),(1119,125359158403281),(1120,783720353071489158),(1121,56523849499723059985375257),(1122,544999334170386520),(1123,8412557569709195894923),(1124,1080943081916342302),(1125,824254950418817166),(1126,1058448728514674830),(1127,1026919682631098536),(1129,100617059246215),(1130,842273747780214938),(1131,62126769504303),(1132,138555109056590),(1133,100617260572819),(1134,8412557571358933221526),(1135,6752310054181652938822),(1136,56524034381555443589898378),(1137,824254950485975175),(1139,4464621025927287545904),(1140,842269349196906635),(1141,96768432914478),(1142,100060793077810),(1143,30238650343438),(1144,1139543212648366288),(1145,1044962122311065775),(1146,80273610948694),(1147,1134987379708313724),(1148,8597218666330316988586),(1149,16980418780),(1152,1116998272918667321),(1153,1040432131183337622),(1154,139103523545288),(1155,136345415245854),(1156,32439284318230),(1157,136351656386614),(1158,136905573671081),(1159,1116998272918749241),(1161,69823878667341090608521391),(1162,14315123807345938333762),(1163,16980418748),(1164,1121515066753458342),(1165,106115422896301),(1166,1139516821147631770),(1167,103366643826827),(1168,1139516821147566234),(1169,100615112966278),(1170,1058448728581857446),(1172,132504104698031),(1173,32989308706842),(1174,9298280537558256320614),(1175,1121524407836917846),(1176,1393932703973444559008054141442573408223215622),(1177,1044962120432017583),(1178,103916131229862),(1179,9187564043223428407462),(1180,1040432130981970062),(1181,1134992872366907451),(1182,68723839205405),(1183,842269348726947979),(1184,544997684231585830),(1185,10201784459),(1186,128649773473822),(1187,128649773473888),(1188,116560246309013),(1189,1121528813870252205),(1190,842269899086766219),(1191,37887480728195765903539943364824760456),(1192,563012080190742557),(1193,134702658117778),(1194,68915892985504014445936782),(1195,869297544702107818),(1196,2040037),(1197,102816619348115),(1198,102816619372691),(1199,132505715417264),(1201,8670811988390866919562),(1202,842273747377504394),(1203,842261651407437968),(1204,842264949942206598),(1205,102816284008587),(1206,8670811987841110982802),(1207,1040455772025577647),(1208,105565397712943),(1209,2028404384168011861222355525255174),(1210,119311240331438),(1211,869297544702107823),(1212,103912238383212),(1213,8633913992245169733770),(1214,32439351566358),(1215,1139543208419590174),(1216,76473745560071485338746966),(1217,8412526041763293757582),(1218,72846451628415734097707150),(1219,1085495065290580110),(1220,1085497266260017296),(1222,66524816007216),(1223,1139543212648317098),(1224,846779546228482070),(1225,96218408665131),(1226,9335043359741414219832),(1227,1080966172666945587),(1228,47153715167025545888366609),(1229,864757652734271518),(1230,626467180086723777838246633640),(1231,1053899494322126878),(1232,79171280035855),(1233,139102986403957),(1234,1121523863920238758),(1235,139104060407989),(1236,103915594293390),(1237,123615875086320927760302090),(1238,79170608947226),(1239,788222854663643278),(1240,139102986403949),(1241,596758131850873833951036039254),(1242,1044962122311188519),(1243,131951059804241),(1244,62870636662092568835793031),(1246,1139544860908855483),(1248,130304007086160),(1251,563012083009683516),(1252,563012083009585200),(1253,7084252354570109820987),(1254,8855301946026721869968),(1255,14563418204),(1257,563016479713722393),(1258,136903694622889),(1259,1058442130840731787),(1261,869297544030929050),(1263,9335137998015148269772),(1268,47830836396057),(1270,68727597629496),(1272,391845605254864921),(1273,139104597278893),(1274,68723839270941),(1275,9187577554575086420121),(1276,563012083009732682),(1277,1121528813870252208),(1278,106115489833113),(1279,132502963167313),(1280,8892267458776856535065),(1282,134702725243050),(1283,43432789884945),(1284,32437673631766),(1285,43433863667738),(1287,508966138433773641),(1289,14026547288),(1290,508966138500882511),(1291,47832447049754),(1293,53332220174409),(1295,68725987016733),(1297,106115422724249),(1300,1121523865866567833),(1302,436896997308817433),(1303,396364600662482975),(1304,132504104698025),(1309,136904701575337),(1311,127558852821192),(1312,106115020071065),(1314,891353100192596835057327996998),(1315,136905372663977),(1316,391843957598208031),(1317,869297544366366874),(1319,4169428084752130891850),(1320,1121528814205984976),(1321,35737819283481),(1322,12282380423),(1323,123617277192009961460531234),(1324,11878801464),(1325,1085497266527543352),(1326,810743601982406702),(1327,11878801468),(1328,1085495067504287804),(1329,1139540462862344379),(1330,47832447049742),(1332,842269899086971035),(1335,2535581007851665260734022372622370),(1336,8855306445777454497936),(1338,1085495065357066328),(1339,139104932790485),(1340,9335174027361922941128),(1344,1121515062860415036),(1345,68723839295536),(1346,6174670878),(1347,1139547061341618381),(1348,9187564041575570153625),(1349,1049431081818857606),(1350,508960090381549647),(1352,108807788399861599707005000),(1354,4807475826508591366795195292188810),(1355,14564253847),(1357,544999334170198057),(1358,563013732679901276),(1362,1139543210835968173),(1363,53332153065545),(1364,132506990485680),(1365,1085495067505336465),(1366,30238650351641),(1367,51132592922694),(1369,1012659133566734209357168435218),(1370,58830449516621),(1374,136905372786904),(1375,103916064104594),(1376,842273197286178962),(1377,1139543212648243401),(1381,463919145969901590),(1386,68725986951197),(1387,4612194984016132972623),(1388,125359158263965),(1389,16712007797),(1390,2150183021712667094620374800023562),(1391,2150183031385328187778551494787138),(1392,1139544862318100653),(1393,131951059804252),(1394,16712106073),(1395,463901001410535438),(1396,136905372664009),(1397,1121528813870399705),(1398,1121521666105114777),(1399,47833453682707),(1400,1116958680366063631),(1403,136904701575369),(1404,10402127894),(1407,62128917282895),(1408,4464575989931483717654),(1409,106115422879917),(1414,1085496716772614289),(1415,123615875086320927760424974),(1416,1103484725191131290),(1417,134702725243034),(1419,10133692430),(1420,123616834470152191827386402),(1421,526966789893447702),(1424,16644776141),(1425,1085497268072095913),(1426,66526963753040),(1428,76473708756678421285077164),(1430,139104932790453),(1431,100617126535303),(1432,1053968764426928158),(1434,14228807859),(1435,76473745654662473696542925),(1437,138554908549300),(1439,7489887057315329925199),(1441,128100688592944),(1443,1058448728716075162),(1444,8892357563211104788625),(1447,123615100291544634567647238),(1449,563000534983188533),(1450,68725651284021),(1452,8412557571358597644445),(1453,122105197422654854925770786),(1454,102816485294234),(1455,35738087718941),(1456,106115020095645),(1458,6936818041062914080798),(1462,1058449279075868826),(1463,1085463729074946190),(1465,1085463728604979342),(1470,1040428282691272873),(1472,103366643761299),(1476,562982392705572893),(1477,134702389682322),(1478,842273197621723275),(1480,9298023808193931870364),(1481,98416425255046),(1483,1080994218401956011),(1484,127005875363990),(1485,788210208669253766),(1488,32439351566374),(1495,1876088),(1496,76169411027718040785748122),(1497,132504104689837),(1498,62870636513462784874889232),(1499,16443482301),(1500,76171182131347188388020378),(1501,127008760782983),(1503,355820107844632593),(1508,63778855903282),(1509,1121528814205796553),(1510,129207784546474),(1511,9664061455),(1512,463918595744325646),(1513,53332488609809),(1514,43433863667734),(1516,396364601467789343),(1517,702630267789516861),(1518,102265051004955),(1519,1080966175620202523),(1520,1085496717980573866),(1521,131956830978078),(1525,163425616307353245215308726278),(1528,68915892971992665942253714),(1529,58830852251686),(1530,8412526042313250930856),(1531,98967590600734),(1532,846779546095444141),(1534,842269349062525062),(1535,846779546095444138),(1536,56826413414915840278855710),(1538,1139547061005811892),(1539,864790096045736000),(1540,8892118868581959295122),(1541,9298244509318241452204),(1542,102816283992218),(1543,127008760971398),(1545,9334894774494990540970),(1546,6862977020473640075402),(1547,9335169526511208620205),(1548,1139539913509134509),(1549,1139539913509036205),(1550,842269349196808334),(1553,53332220174353),(1554,819711762869313590),(1555,1035927977034801206),(1556,106115422920864),(1557,9335151511563211866284),(1558,1058470170803527855),(1559,1892581),(1564,788210208870621214),(1566,96768768532615),(1567,9596821526),(1570,1139540463399272636),(1571,1085496717980590253),(1572,1121530463741853863),(1574,14295900304),(1575,130303873360038),(1577,544997684567400496),(1578,1085466478122246174),(1580,139101174456496),(1581,5906235422),(1582,1139543208688459806),(1583,1139532212565377168),(1584,1139547610761617589),(1588,1121523315976298665),(1590,127557845319710),(1592,58830784872486),(1594,10201538649),(1595,16644243545),(1597,106114617516192),(1598,83569393999950),(1601,1053925882802675799),(1602,139101174358189),(1603,96768768655499),(1604,102266863780006),(1605,869298643206905886),(1608,128104850071694),(1609,9298280541963685331113),(1611,15570501721),(1612,6936818041062713122950),(1614,481918149437308975),(1619,9335156008563756302517),(1621,106114214731921),(1623,1134986279256858705),(1624,702640713217220636),(1625,8744810635517526139046),(1628,96768767614991),(1629,103916131229846),(1631,16175112368),(1632,124806315221163),(1633,1135033558256771143),(1634,960671696029278924051612762146),(1635,9187577558970112794774),(1639,91816402419815),(1640,472931293161250846),(1643,79172421288017),(1644,1121523862846480534),(1645,9298240006267967209642),(1648,1116991675178483832),(1650,138546586230870),(1651,1058449279075877039),(1653,66526963794007),(1654,1139544861445783740),(1656,68915893012529460567990440),(1657,138555177107636),(1660,8892389116999019921579),(1661,1139547611096817694),(1666,138555109974133),(1667,9298276004824792498293),(1668,74960337634145321691955320),(1669,8412557571359201657000),(1671,106115422871725),(1673,869298093920968871),(1674,106115489980585),(1675,544997684500291654),(1676,544999334170386488),(1677,124806315171975),(1678,123615100178952994481725446),(1682,1139543211641364653),(1683,68915671624569631903293594),(1685,8670811983992216232071),(1686,68915893003520062491336849),(1688,102816619511955),(1689,8412557571358731862166),(1690,8412557571358731853959),(1692,12282093703),(1693,1049434931854647462),(1694,9298262511619103187123),(1695,842270998598623371),(1698,846779546565165203),(1699,8670987630975357599883),(1701,9298240006267967250602),(1705,127005875388591),(1708,977369639960068230),(1711,1135044011469734057),(1712,8671010152272834715817),(1713,106115557187614),(1717,842268248410013742),(1718,544983387358937113),(1719,1139513522210095258),(1720,100617059377302),(1721,846779546028318867),(1722,1139543209426657435),(1723,98967590600782),(1725,1035927975088218151),(1727,100617462005907),(1730,75264524642109965081100456),(1733,1139544861982597307),(1735,98967590600800),(1736,102264782405655),(1738,1035926881885814886),(1739,139101174407328),(1742,35738154819601),(1744,355825057190502431),(1746,391843957598109727),(1751,1085473624947343376),(1755,134702725259445),(1756,52779712503823),(1760,6442835990),(1761,9298239962829606625341),(1763,6442901527),(1765,270248416590946333),(1772,122408351372412926619615298),(1774,130304678666394),(1777,123315045737123898500644930),(1779,66526963687497),(1780,127005875183751),(1784,846779546430816403),(1786,74962256293718159898493070),(1789,563009883382194226),(1790,9298275991628773335127),(1791,95662813470742),(1794,127008760971407),(1797,117570471193471488694116358),(1798,136905574195431),(1800,623997044324487282614945054891),(1801,1602473784304346536324238242103311),(1803,129758144340138),(1804,1139547057717354650),(1805,563003285037096977),(1808,1139547057717362845),(1813,562982392370028573),(1814,1085473625216540847),(1816,9335137998015349260457),(1820,96768767647783),(1822,105564995239996),(1824,136903694819497),(1825,563012083009781808),(1826,1121528813870096557),(1828,16616688732437931716369072554770653190),(1831,702630267856855070),(1833,436896997510266902),(1834,436896997912944662),(1838,52779712503830),(1842,106115422855322),(1843,3579060207453001211921),(1844,8854941606371364626482),(1860,123314123386407213708361757),(1864,1012665177679282903948303024157),(1873,837755297832624150),(1874,6862891404794270179359),(1877,32437673631758),(1891,9187451429043353919642),(1894,15906660523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2067758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1a063c1c110f9 0x31c5ff831914d2 0x153c4d98a051c1a 0x1534125805710f6) (w 0x38f202fc05100be 0x17dc7188b230712 0x153c0a58c130f96 0x21ec2a685e300a2)) (q (w 0xb7c41340c780ae 0x240452d8c45082a 0x20f443a87cb0c72 0x178c33d867f09ae) (w 0x217a0a5c05710f6 0x20f416d8737177e 0x1f2c1da814a82a3 0x544718414b80a2))) (q (q (w 0x21ec02f87f50296 0x91c114854f00ae 0x31e2a68051018e 0x35bc0c380010351) (w 0x301462c831d05ba 0xec45318d8b07d2 0x1442f180c70f7a 0x15c43d854d00be)) (q (w 0x5461a9864e818f 0x40c5c75b18ee 0x203c528887d19ca 0x153c02b887b00be) (w 0x339431141c1818e 0x281470682eb10fa 0x15c43d85bd0702 0x31c2a6854f0a92)))) (q (q (q (w 0x29040c541c580a2 0x1914438852b0efe 0x7c60aa89ac8317 0x3394438818b0a89) (w 0x25d20c5c48d10fe 0x10dc32b8abd0c76 0x7040c5887d0b2a 0x21ec02f880f038a)) (q (w 0x62e063854f00ae 0x91c2de8b230f95 0x15c43d818b0bee 0x62e028854d0a9e) (w 0x172c43e8ce50cd5 0xe240628b230a7a 0x15c43d80510316 0x316063887f0a9e))) (q (q (w 0x31d20c5c41710f9 0xd3402f864f0002 0x3394062883d101e 0x31c0c581c1818e) (w 0x62e02b887b0a9e 0x15c43d85950b15 0x73416f80c70a9e 0x31402f818b03a2)) (q (w 0x1fd440787370746 0x716062883d00be 0x21fa0e0c1c110f9 0x31441e80c700ee) (w 0xa8c2c540c5838a 0x7440e08595018a 0x21ec2a780c70316 0x295c1ee40c580ae))))) (q (q (q (q (w 0x943ad834b0a06 0x21cc293852b0efe 0x31e40788510f92 0x943bf8e911d11) (w 0x240463b8de707ba 0x31c43f8a7710fa 0x1f2443982a7054a 0x21d420a87f510a2)) (q (w 0x13b402b887b10e2 0x29dc43e402587ae 0x9403b898d10fe 0x151443a8415101e) (w 0x21ec438854709da 0x9602f848d00ae 0x14ac3bf817301a5 0x20f416e8c5910fe))) (q (q (w 0x21c42a28521004a 0x123402b887b00a2 0xe0c59a851e804b 0x14ac3bf83af02e6) (w 0x21c462685450a42 0x121c221887f091a 0x217c2468737012a 0x14844d387ca818f)) (q (w 0x31642a282d90c1e 0x21ec063818910e2 0x26d443b40c7891a 0x19c529801c81a7) (w 0x1b7c41e86970556 0x131422c8421018e 0x122443885450a8e 0x9439b8095090e)))) (q (q (q (w 0x2144439805110be 0x17c3fa8057101e 0x2546d7401d891a 0xa8c111828b0296) (w 0x2944788229048e 0x15c43d8051131e 0x9602f87f5018a 0xb74033c1570515)) (q (w 0x33944bc40a58546 0xc142d0887d07ce 0x172c30c80c790fe 0x62e052814b8c2e) (w 0xfa0e0cce50565 0xd2c085875b008e 0xbd447a8331066e 0xa9439b855501c2))) (q (q (w 0x26c0508095054e 0xc24144856d010e 0x78c14784190406 0x24bc2ca859f0f96) (w 0x15fc0e0887d0b42 0x217c02b887b101e 0xfe41e805f0fea 0xa8c023c07700cd)) (q (w 0x62c41e803f0c32 0x144114824f048e 0x9443f805710f6 0x7442f805f0fea) (w 0x17c02387f480cf 0x1864228803e808f 0x9443f80470546 0x21ec5f0801d10be)))))) (q (q (q (q (q (w 0x31403385c900ae 0xf64198403f907a 0x1174334866f0c3a 0xa045ad84870dba) (w 0x1dc0ab8ae68137 0x15b425f840b0136 0x78c20283090ade 0x1684497859f0f96)) (q (w 0x21cc2bf81c110fa 0x21d440788510f92 0x17c3fa805710f6 0x17da04dc83d10fe) (w 0xb7c1c480a1839a 0x1864151807707be 0x21fc41e803f0136 0x7442f805f004a))) (q (q (w 0x2f3402b887b17c2 0x17142e585c90886 0xfe02880c500ce 0x26e2e5860d018d) (w 0x101c1468ae701a5 0x2aac0ab40c78916 0x26c30c82a3018e 0x17242e28443007e)) (q (w 0x203c028802500ce 0x74062805710f6 0x9602f87f510be 0x21f434280eb1359) (w 0x21dc1168d8505ea 0xa3457381db03c2 0x1cdc3e580950612 0xb4c16e82d9014a)))) (q (q (q (w 0x203c42888730546 0x1fd4062805710f6 0x21ec43f814b00be 0x9443c801d00ae) (w 0x248201fc05110be 0xb74052822903e2 0x21ec028803f18b2 0x17c3fa885f00ae)) (q (w 0x11d430689f6807f 0x19e2c3863918c2 0x76443b892f0aed 0x1cdc04a828d15ce) (w 0xd2c3ad80670c5e 0xa8c4c683e110fa 0x1f2a033c87b10ea 0x24bc03d85970b82))) (q (q (w 0x15fc2f7835710ee 0x14403386190c2e 0x31402b887b101e 0x217c0128879003a) (w 0xfc41e805f0fea 0xd5c497887c80cf 0x15c407857f0382 0x28203dc05f0fea)) (q (w 0x11c16f83890452 0x17c4151807707be 0x1ec3ee86130c32 0xfc41e806710fe) (w 0x14442f802510f2 0x7402f805710f6 0xedc1d98bf4803b 0x13bc27a86de804b))))) (q (q (q (q (w 0x98418a8972807f 0x38c09b8215002e 0x5e0ce813907c2 0x2912023c3910cdd) (w 0x5dc37f40518a96 0x15e0fc87031702 0x1c0c02b82490d95 0xee4058405783f2)) (q (w 0x7bc02b805f876a 0x7bc44c8d3280af 0xbac0c1840280cf 0x9ac2a785c5067a) (w 0x15c0fd806704f2 0x15c0fc870280af 0x351202bc1f90da6 0x15c19f40679a26))) (q (q (w 0x1de0bb870280af 0xf7203dcbbb1271 0x66402a8017802e 0x1f7c42c87ad033a) (w 0xba204dc849112e 0x28664382a10152 0x6643d640a58492 0x42c1c380c582aa)) (q (w 0xf7c42440c780ae 0xce414d82a317e2 0x22641c480c705f2 0x2382069c0570bd6) (w 0x38e19c82a100d2 0xe12062c0c50709 0x15c069838101c6 0xd74378850a81a7)))) (q (q (q (w 0x8cc19d876703de 0xdec1bb88b11132 0x38e06982491092 0x226407183ab12a9) (w 0xaa2071c0d3047e 0x34c07182970526 0xcc5c9833a81c7 0x4de02b8249052e)) (q (w 0x13fc424835d0135 0x4b404dc76710f6 0xbfc17c8b9317e2 0x42c44c829f0676) (w 0x4dc02b82491162 0x19c04d413781a6 0x4dc0fc86ff0256 0x924458810b01c6))) (q (q (w 0x16ea033c0d300ae 0x103c2a58acb09da 0x22940fd84388137 0x15c085886b0136) (w 0x21ec455854d00ce 0x17ac47186fe81a7 0x34e06980570496 0x153c6a38bc91155)) (q (w 0xcec17580d3114a 0x2a5c25840e38c52 0x6743d641379476 0x195c1118299010e) (w 0x15c085813701c6 0x38e03380d30492 0x9c409ccc3f0531 0x42c44c80e31a16))))))) (q (q (q (q (q (q (w 0x1eb4069824900ae 0x92406240e38676 0x34c02b810b01c6 0x21ac0ff8742818b) (w 0x34c12480c681c7 0x15e06280570672 0x31641a834d1041 0xa2a063c5d718a5)) (q (w 0xb245be40d3828e 0x52e67883e6828f 0x7d4162873d08de 0x4a0abc9771a1e) (w 0x1ad20c5cc87165e 0x62c15187310252 0x4a60f7833b05fe 0xd743118adb0e89))) (q (q (w 0x1d0439f854b07c2 0xec4b187211266 0x88c094801311a6 0xbac17f818b0546) (w 0x7bc398833b067e 0x6741e7401382ae 0xe34724819a8253 0xf7c08f83430692)) (q (w 0x1a2a08fc19d07c2 0x65c08c83710716 0xccc7058cc48233 0x27c2c181190332) (w 0x47c1c683490132 0x233208cc3df07c2 0x47e125829d0436 0x55e33e8a050bed)))) (q (q (q (w 0x5320c5c12d0dad 0x212064c14f0192 0x33ca042c50d1c2e 0x256438f81ef1a76) (w 0x706036851e829b 0x2e4a0e2c19d1ac5 0x14dc26783790382 0x88c2d18c5907ce)) (q (w 0xcc17c82e71476 0xe120e0c6590cb6 0x9a469680ad00d2 0x1c7c5818d0f075a) (w 0x256401982f90382 0x34b46ac8a708383 0x1c7c5818d0f1766 0x256401982f905fe))) (q (q (w 0x1a449041c18382 0x316469688c1015a 0x6040e283e6815b 0x2564043810b015a) (w 0x532056c0330382 0xb1468a8c5906ee 0xbe40e081cb015a 0xce44ea8c86815b)) (q (w 0x2cec486846e829b 0x32620a6c2f9029a 0x108c20b80a504e2 0x1c7a052c0690066) (w 0xb4414d82c312b2 0xce417c814d014a 0x1c7a052c0ad0492 0x1be414d80ad8586))))) (q (q (q (q (w 0xe7c3d1414d85f2 0x19fc29085430303 0x134c28983f9172e 0x196c32b8cf309da) (w 0x232c11182c90026 0x2cbc471806306ee 0xce408582f9119a 0x25642f2812d1a72)) (q (w 0x14e40b9818e8027 0x70606b87930776 0x33c1dd85390e51 0x33e16b81c10356) (w 0x2f2c0cc82530f65 0x1914172897f1586 0x13344d081288383 0x33c0e087bd01da))) (q (q (w 0xfe469c81cb044e 0x33e21e8657086e 0x19fc06b81870355 0x18c13a8273070a) (w 0x316206bc3b901b2 0x35e17c80d71a5a 0x29c417180650351 0xee43de8e6518b2)) (q (w 0x9d45e582e480cb 0x8a45e780d281b3 0x2cc2069c51b070a 0x19fc6ee81550332) (w 0x3641f280d381a6 0xee406b806501da 0x18a4067800b1832 0x15ec32b8cf30a9e)))) (q (q (q (w 0xce408582eb087a 0x256401d802d1a72 0xfec08384370026 0xbe417f85e5025a) (w 0x35c06980ec80cb 0x2c2a78c190772 0x34f42d1859f0b36 0x19432c865b0c52)) (q (w 0xb469c810b05d6 0xfec21b801312b2 0x19617c85e5025a 0x1e843d4809b0f55) (w 0x1e8c27c8aca819f 0x4b40858bd50e96 0x35e5ea87a881a7 0x35c0698bd50f41))) (q (q (w 0x179400980ed0216 0x13a420684c081a7 0x66455a80970c4e 0x31f42a58543033a) (w 0x213c3e2886710d2 0x217c3cf886110c6 0x4b400a810b05d6 0x221206bc0d30bca)) (q (w 0x16b435140d9928e 0x287c0ce8199012e 0x36740428bb4812f 0xe241bb83bb0446) (w 0x18dc67686570062 0x1b3c38f84050956 0x25c4378c1908fa 0x218442787c518fa)))))) (q (q (q (q (q (w 0xbe41b2885f0f3e 0xb469c80150216 0x153c096895900ca 0xb606b85e501a6) (w 0xc62d086af0015 0x4c069802d0fe5 0x21648284de805b 0x151c1438bd510b9)) (q (w 0x18a432c84ed0a86 0x2145ac8dc10c46 0x6fc2ca824701da 0x15ec2ce85490a9a) (w 0x4c032802d0afa 0x42c17c82eb12b2 0x4e2f2803b0672 0x1e7c3d68ad70f61))) (q (q (w 0x33c3cf402d8f56 0x21627c872080cb 0x181204bc68f007d 0x33e3d687b10ee2) (w 0x4ba069c2490299 0xffc4ba40d795da 0xbfc000812e820f 0x25640698129800e)) (q (w 0x2222097c3390026 0x1c03b414d89aa 0xb4203bc0ed0026 0x29449c82990446) (w 0x4bc19c82f919e6 0x4a052c0130492 0x11ea0c3c339127e 0x19cc0c3806d00c2)))) (q (q (q (w 0x195c25780d7176e 0xbfc11182c70cb6 0xde435f812f000e 0x29403b801312b2) (w 0x351c032813901da 0xde435f81370a9e 0x256419c810b00ee 0x3b405280130492)) (q (w 0x1de1fc810680c3 0x18413e81290025 0x1860038c0e8027 0x2964248dc307bd) (w 0x1df443789511075 0x2f6c41f40d790d6 0x26dc66b8888820f 0x4de0cc87a28253))) (q (q (w 0x1dac09cc2ad1c85 0x21e20c3c7670eca 0x4e643f887b0272 0x1c612780711771) (w 0x4c19f84170409 0x6ae17c8d5f000e 0xff420084ad0e55 0x19640a485128383)) (q (w 0x6b46268d3d1292 0x1342cf86170026 0x30241618cf31bba 0x70446e88c71766) (w 0x357c0d582490182 0x1c00982f905fe 0x23a40fd8588809b 0x6ac4ac88dc8357))))) (q (q (q (q (w 0xcfa0d5c01305f2 0x25640c241ad8026 0x33a0e0c013035a 0x61a067c7ad055a) (w 0x4e406787d50002 0x15fc06b897101da 0x33e17c8cf301da 0x1c4067817713b5)) (q (w 0xbe41028cf30ae6 0x5bc12281cb000e 0xcfc02681ab0382 0x61419f404d8026) (w 0x4c17c871f1abe 0x34b45ac81a880e3 0xbe458183e900c6 0x41d681d30396))) (q (q (w 0x38840d440cf9a1e 0xc44696801301af 0x345400083e907ce 0xbe41d889170e3e) (w 0x24458b4139819e 0x86c39c87a3067e 0x13344418d8f1a5a 0x2461f380cf05f2)) (q (w 0x7d4251869b0a8d 0xb2c16280671106 0xbe404880ed0d7a 0x2972033c3e7019e) (w 0x28c41668d8f099a 0x33c17c83e700ce 0x370408a887080cf 0x3b4266875d0f46)))) (q (q (q (w 0x32fc67840918002 0xddc04882cd0df2 0x2244321871c82df 0x6fc03a85f319b6) (w 0x1d6175871f0fd2 0xbe403a82c50ded 0x19c1bb816f0122 0x1712033c139019e)) (q (w 0x2ebc03840758496 0x33c09c80670c8a 0x25dc0f784f080cf 0x93c17081c880e3) (w 0x13c44ab83ab04a2 0x33e3228baf00e2 0x33c0e6821f19e5 0xcec48d833d14aa))) (q (q (w 0x13343da40cf80ce 0x4e648f82e10f9e 0x295403880cf0762 0xcec5d7891b067a) (w 0xcf2067c0670c8a 0x4e60338a550272 0x358c266810b1cb9 0x246c038813901da)) (q (w 0x1c6033833d0676 0x150438e8a9d1131 0x3cc69886f50522 0x73c0ea88a11a0e) (w 0x4e44b581b88273 0xcec1d787850a56 0x228448d8a55067a 0x354c2b185611b16)))))))) (q (q (q (q (q (q (q (w 0xf9a09cc4cd0ff6 0x13343fd81390d6e 0x33c03380711106 0x1c61668cbe80cf) (w 0x7a449482cb15c5 0x18fc33f8521019f 0xb1423741398cf6 0x1c4546889882df)) (q (w 0xefc27888fb0a42 0x13c4432869b0786 0x4e41e183bf02de 0xefc32984f08273) (w 0x33c0c2c5610786 0x1c3429080670272 0x19c454a40cf8676 0x6a407980ef064a))) (q (q (w 0x248c17d83a7067a 0xa8c4db860681df 0x13c449481e90596 0x6142b085cb1a2a) (w 0x1bba079c13900ce 0x7fc3d641878a9e 0xc7419e810b10d6 0x3cc3a181870742)) (q (w 0x33c0fc81fb01de 0x365c0f489290596 0x61468a856109e2 0x33e64280670272) (w 0x1ebc43e89f10ed1 0x3bc0d383ec81df 0x56c50387450596 0x3382077c86d0f5e)))) (q (q (q (w 0x3ce5b08c7b0c7a 0x68c3a28c771845 0x3bc3c680f3034a 0x3be033883510da) (w 0x3ce0a6849518f9 0x20dc3c78eab0f61 0x123430b885c8273 0x9e415f8eab0a8a)) (q (w 0x61629589a9010e 0x36440d38e1b0e5d 0x6143cc8825033a 0x21c09c82bf07da) (w 0x61664283c11352 0x24c43a481a71961 0x56455381150242 0x1df40cd819d02c2))) (q (q (w 0x1dec3b6876f0f06 0xafc1f681850eee 0xf044d480870272 0xafc03383e7190a) (w 0x1e8c0438eaa830b 0xf9c1e089a90f02 0x19c0c28829057e 0x22146388886830b)) (q (w 0x8cc4f8875c830f 0x103c2a781870dde 0x20a43d1886110e2 0x24d40ec83bd0f02) (w 0x363c18c8d53110a 0x61e0c2806702de 0xcf40c0c10b0301 0x222a0d5c67b063a))))) (q (q (q (q (w 0xa440c18cdb018e 0x22340c0833f067a 0x2224442854f0356 0x6045cc40c78546) (w 0xf9c1658739018e 0x5bc6c781871252 0x275c37440c7830a 0xdfa0c0c1fb1232)) (q (w 0x4da0c1c7a30216 0x60c0d2878102b6 0x42c03388290f46 0x2214629888a826f) (w 0x24d419089131892 0xfb41f488890546 0x172c441827d0c16 0x6140b78d8f018e))) (q (q (w 0x222c1518c528307 0x22144448cc707ce 0x2e64716831d0632 0x363c0c18137067a) (w 0x61406385cb02de 0x336c1f58402818f 0x3bc15182cb0522 0x331c1f3854f019e)) (q (w 0xbac716831d0632 0x61419f833d1732 0x26dc3044137818e 0x38c3d641838b02) (w 0x7fc43340e38306 0x38c0c1c73f0f52 0xb3415180c701de 0x2d0c64b40e38596)))) (q (q (q (w 0x18244554187829a 0x151411e82870136 0x336c520857f136e 0x246414881870cb6) (w 0x26dc2a7854709da 0xb2c15180c7030a 0x4dc08580e3059a 0x18e409f80528137)) (q (w 0x26c0c14053965a 0xf8c16580e300a6 0x20ba029c1370216 0x1e7a04dc0670d66) (w 0x60e27b8acb1d46 0x5663d081590331 0x31c03380ef0306 0x14c1f383bd0136))) (q (q (w 0x1e2077c1370216 0x13b409f81591596 0x19c04d80ef0cb2 0xc841de81370216) (w 0x1a52029c05307ce 0x171c2fc83ff08ea 0x17cc149806d0a9a 0x24640c08069019e)) (q (w 0x614469813f0392 0x35fc09b81cd018e 0x14c0fd8423059a 0x31c63b819480d3) (w 0x26c09286588137 0x354c18e82cd018e 0x14c21182cb00d2 0x312408580e280a7)))))) (q (q (q (q (q (w 0x24d41908913026e 0x14c30583ed07d2 0x13c2029c27d03aa 0x1a6029818512b2) (w 0x13c403888031131 0x19c329869b1aee 0x14e02980c7030a 0x14e029816f00d1)) (q (w 0x42c19e82eb06e1 0x14e029809080cf 0x662034c4990911 0x744609406780ce) (w 0x24627b88c480e3 0x139204dc2cf0c31 0x26404f848104ba 0xcea063ce89161e))) (q (q (w 0x15842d740cf835a 0x3be3de846881c7 0x2a22092c535150d 0x37c03a4137839e) (w 0x4fe48b8c4481bf 0xc7a0acc1b315b9 0xfcc260416f8642 0xde16480368303)) (q (w 0x36a0c1c3f304b9 0x299206dc1710342 0x35b20c2c6a300aa 0x266c3cb418783c6) (w 0x28c32380ec832b 0x245c02c41ab810e 0x20143d840598762 0x49c56a8508835b)))) (q (q (q (w 0x151c41441b38a8e 0x72c0e883d28383 0x3642b641c59c8a 0x76e0d981c9910a) (w 0xedc00080cf03b2 0x8142a780311c8a 0x185c24681c5019e 0x9e413881d303a2)) (q (w 0x33cc2bf8e450396 0x72c0e8899d03a2 0x12340ed40319c8a 0x7e40ec892312ba) (w 0x9ac0978d3f0536 0xee430b86150afe 0x9c40e981cb004a 0x153c13c803100ea))) (q (q (w 0x1344b2412f9c8a 0xc41dc812f067a 0x63431b81b2825f 0x151427685210cb2) (w 0x3340e481490a8e 0x9dc72280af05aa 0x18542bf81cb0196 0x9e41388617091a)) (q (w 0xa6c0fc81d916de 0x34138803104d6 0x74418380f101f2 0x192065c33d025e) (w 0x32c0858087033a 0xc45b7854f0b8a 0xc6722826b04f2 0x1c7a065c0530f2d))))) (q (q (q (q (w 0x68c31e40cd8e1a 0x52627d80ec825f 0x7161dc87f70cfd 0xa820edc2430069) (w 0x2ba0f0c97b0482 0xa820f1c009001a 0x21c5e780ed047e 0x7a4051814883d3)) (q (w 0x6543d74149810e 0x3160628806832b 0x206c424834d1161 0x19fc4e083e683d3) (w 0x80e40188b083e3 0x1e6c3d682bb0e49 0x88e6dc87a28437 0x89e3d680a310d5))) (q (q (w 0x20da116c1ff0e71 0x90649d8777074a 0x9163b58a011165 0x1392056c2c90159) (w 0x38c2e44247881e 0x234c491424f8b86 0x5044354251874e 0x205c09187a88283)) (q (w 0xa4029801c84bb 0x205c08b87628053 0x20ea130c24709ce 0x1562139c849092a) (w 0x15fc34042778592 0x11641f88ade8503 0x972143c4850507 0x139c2728bd9184a)))) (q (q (q (w 0x282144c4e50bb2 0x99434540a1849a 0xf74109866f16aa 0x10ac6f1426587be) (w 0x16c12c81588517 0x98a0acc37106de 0xb242374263884a 0xa3e31580d4851b)) (q (w 0x211c40c898d1159 0xa4e2078d168523 0xa5e04380a311d5 0x48c4068a070e59) (w 0x13fc50042998332 0xaa60f985e0854b 0xc1c07c80f10319 0x21c64880ec81f3))) (q (q (w 0x181a155c19d17aa 0x80c44542ad855a 0x18442e2420390da 0x19a159c6150c2e) (w 0x14c42582d1871e 0xb4e3c6883502b6 0xb4c40e8a170051 0xb4e3c6883502b6)) (q (w 0x15142a384f51d11 0x115c22f85b285b3 0x10b423889fa85b7 0x20c42a5882e85bf) (w 0xb8e613881885c3 0xfa172c0350001 0x89454542f99356 0x33647d80cc844b))))))) (q (q (q (q (q (q (w 0x21dc4538b251109 0x8fc161829a860b 0x17fc023430d83f2 0x2db2023ca830a8a) (w 0x2732188cb471722 0x14045464315839a 0x7f46fa431f8a46 0x177c2e243259776)) (q (w 0x4d609a88848657 0x372197c3e319e1 0x23e206ec087052a 0x24a214ac26b1c8a) (w 0x382a198ccbf065e 0xcd60ce8199011a 0x92c1958d4b19cd 0xd5e0b98a4a8657))) (q (q (w 0xf821b0c11317a9 0xf72153c2a706b2 0x14ac50f8ad504c6 0xd9e5c98b4684c7) (w 0xce01c80331199 0xda60e5821f0cd9 0xdc0a3859919f1 0xc4c1ee41478592)) (q (w 0x35658c8a5701aa 0x31ea189c5951c21 0x7fc398436d8346 0x34e408589230152) (w 0xbfc41d879b1732 0x354c02981fb119a 0x3762bf80dc86f3 0xb3c3988093162d)))) (q (q (q (w 0x99c345437b80a6 0xdd4705860506de 0x19441af837b1092 0xa8c2bd82290afe) (w 0x30f401d88e31076 0xcfc3e08309002a 0x210441c87bf060e 0x354c175882103f6)) (q (w 0x3222133c05306f2 0x354c1bc81fb05f6 0xcfc4a1826686bf 0x1e6c09981fb06be) (w 0x374304426780a6 0x1cc441d82a30932 0x18146fd836e81bb 0x15241ba8b4f046a))) (q (q (w 0x15ec2be82290afe 0x5401d88e30f36 0x212405082a30f82 0x74418489370846) (w 0xd7c183833f039a 0x20e43df82671096 0x20842d581fb0aca 0x14c1bc8d5305d6)) (q (w 0x8d427c883e846b 0x37211ac053107a 0x301c42489390582 0x210c17d80ad00c6) (w 0x1fbc1bc86531aa6 0x18ac31140dd80a6 0x303c425884d0a92 0xc6405089370996))))) (q (q (q (q (w 0x254c18381bd03a2 0xbac0fd865301ba 0x8d43ab88d31aa6 0x108c02987ef06f2) (w 0x303a050c0530fde 0x14c3f780dd83f6 0x6f6050854d1776 0x7ec0de806112f5)) (q (w 0x14c3f780a10a9a 0x326421f8c3c837b 0xddc1be8d0b067e 0x7ec42181bd047e) (w 0x14c3f780a10a9a 0x240c01d8c0e837b 0x2842a6896f037a 0xee02987ef03f6))) (q (q (w 0x2842a6807b181d 0x14c3f781fb0076 0x1ee0c281988077 0x2862e8822f0b69) (w 0x2a020c2c3690c31 0x38e41b741bd8722 0xdba117c2f31742 0x8d61798ba104fe)) (q (w 0x99e39680931019 0x2db213fcaf10e89 0xec44de8c2b0a36 0xa6462d435f859a) (w 0x7414c8a8486d3 0xde60aa852100a6 0xde41b481f10d3d 0xb2c029801d0252)))) (q (q (q (w 0xc741c181550c72 0x1641af82cd0762 0x7c61d883e7058a 0x14c0f8823f00e1) (w 0x1c413483e683e3 0x317a038c0530762 0x1c402c8c5905ae 0x10a431c83b107d2)) (q (w 0xfa44b3838284d3 0x16462c82d70762 0xd7e03882690b0e 0x3412985bf0a3d) (w 0xd7c5c580fb06fa 0x26f453185870bee 0x7c41d8805304d2 0x61c3d440fb80e2))) (q (q (w 0x61e3a587970f5e 0x21b43ac8d7b1ad9 0x61c0878bd5101a 0x7407d81f101da) (w 0x103c430418780a6 0x9a66b6886c84a7 0x824594831d1855 0xd7e029880c8413)) (q (w 0xd7c0878bd50f2d 0xd7e0f880530fd6 0xb5e1d882d707cd 0x28c0ec82690eb1) (w 0x9a62de819d0866 0x9a41c2851b02ad 0x16a407683b10412 0x61c1af810f05ae)))))) (q (q (q (q (q (w 0x740f8807101f6 0x67c33d415780a6 0x1c416b805902ae 0xc744c841578762) (w 0xf20cfc3b10cf6 0x7c402989210b7a 0x164104819f15f2 0xec40f8807101f6)) (q (w 0x43c16b8157030e 0x8043d1403d80a6 0xf607d8c77007a 0xec401e82dd07cd) (w 0xf40f880d6807b 0x41d883e901f6 0x158c0d7403d83e2 0x35e18e830280e3))) (q (q (w 0xdc207dcaa9027d 0x2e6209fc39305de 0x1ebc0abc087162e 0xf7c151829a830f) (w 0x2afc02981f91096 0x67e1c280090712 0x32405741af9a12 0x7642768c770542)) (q (w 0x103c0918c7109d2 0x21b4456887d0f5e 0x20740788b93114e 0x3260cf871b05fe) (w 0x21c245840f10f9 0x110c13c8ce1023e 0x21b40648c2d00ea 0x1c6c17e854f114e)))) (q (q (q (w 0x321a064c1af033e 0x227435f81ef14be 0x14c42583850712 0x271c09d89f8833f) (w 0x39c10b89728277 0x2fcc12b83df004e 0x2fd43d781ff18e2 0x2b4254874503b2)) (q (w 0x4ec45880c101a6 0x12cc0cf88b50c66 0x22b42a586270c46 0xe24029884b0dde) (w 0x13c5ae8385171a 0x226c42d82eb0192 0x229c436889d0fc6 0x3382013c3870a9e))) (q (q (w 0x92c5ae811f183a 0x1ebc532887c815b 0x9c414d81fb103a 0x2d741c2802719c2) (w 0x32605680870496 0x78c0198b99157d 0x2b41c28387015e 0x3240138b7d058e)) (q (w 0x61c5c640338496 0x92c01380ad0066 0x48c4ad881c8067 0x1ebc43e819d0216) (w 0x2a438d40ad810e 0x349c6fe40a98156 0x35c4445823f1c32 0x281c40e815511ba))))) (q (q (q (q (w 0x22740ff810b0246 0x2a43a2886d0f5e 0xf7a054c87d015a 0x2ae4198849116e) (w 0x65c68e8e551d11 0x324432d40ad813e 0x34e0438a648193 0x260a073c2cb07d9)) (q (w 0x56209dc2c70582 0x56610982f30686 0xf720c3c8b71065 0x17b4653419f8696) (w 0x6be0ea867f0cfa 0x19aa100c54b0b69 0x232430342098722 0x2fca134c7ad0f46))) (q (q (w 0x200c41242c78b02 0x206a16bc8331052 0x379c063435f9006 0x1edc4098797101a) (w 0x20742a385291016 0x31e2768775003a 0x2b2a1b4cb3713bd 0x2bb41bcc817021e)) (q (w 0x153459b8aeb101a 0x205440d80c706d2 0x151c2468521003a 0x200c40640c789da) (w 0x20444e784ed018e 0x13b450f8810818f 0x31e063881f0eea 0x2b8413881d30ced)))) (q (q (q (w 0x15142468bca86d3 0xdfe2f78bca86f7 0xb0c076809515cd 0x105439c80fb0546) (w 0x3bc1bd888506fe 0xda448286750a62 0x2562f781d30a42 0x1d7441f834b14b1)) (q (w 0x22fc57685430c36 0x167c29a809509da 0x74c2f78521120a 0x22fc32d40958312) (w 0x24142cf809514a2 0x188a04ac5ef03a6 0xb845f983dd0652 0x3ee41788211062))) (q (q (w 0x24ac3128155046d 0x1b5423380fb05e6 0x29e42bf81890c52 0x9ac2a7898f0b3e) (w 0x17bc33f83891c8a 0x2544f981d31a4a 0x25433f82710c2a 0x3141ee40958bde)) (q (w 0x1dcc45140c59042 0xdbc64e821d108e 0x79407680c505e6 0x624193854f182e) (w 0x2542b383b90712 0xd3411a83da81f7 0xbcc1b780ed043a 0xe24138822e83cb))))))))) (q (q (q (q (q (q (q (q (w 0x1eba10ec0950ace 0x8741a6844f02b6 0xe24193892b03ca 0x2542b383c90772) (w 0x1de40688c5c83cb 0xf241c4818903ca 0x31404a856704e2 0xee41c48189064e)) (q (w 0xaca062c0950ace 0x31407d85ef04d6 0x31604a856704e2 0xf241dc8ea518b9) (w 0x3b404a856704e2 0x256193801d018a 0xd2062c225029d 0x19ba07dc1cb047e))) (q (q (w 0x31ec5fb41e58bb6 0x89627b830a843b 0x1c1a117c7091521 0x1174291864b084e) (w 0x20742c685430a8e 0x202c40985650fda 0x206c32f881109da 0x1f9440842358a9a)) (q (w 0x13b41bc801c846f 0xace1f0880884e3 0x10142698e0d04e1 0x125440d881515da) (w 0x20442768547101a 0xf7c15386c884e3 0x2aac15187eb1012 0x1edc40989fb0e1e)))) (q (q (q (w 0x9c421e83791016 0x125c249881b0e5a 0x150c11b880d092a 0x7440884ed0a8e) (w 0x9c640a8aed0ea6 0x204c13084b50a5d 0x277c2a68aeb1016 0x13b424a84931036)) (q (w 0x117440880c702f2 0x207c40a801d15da 0x150c2a38271101a 0x1882130c4ed1022) (w 0x15d2138c4b50992 0x2aac15942e1884e 0x163c39682170432 0x159424a84971036))) (q (q (w 0x49210bc57f091a 0x16343254125966e 0xb3c10b82df103a 0x207c6ec82350e12) (w 0x14844058813024a 0x125c396848d0a86 0x2044401881b0a8e 0x1634117412589da)) (q (w 0x207440588131bb2 0x1c3c0008514842f 0x85c29784bf080a 0x204c2b2812504c2) (w 0x31c0bc88151016 0x200c40d854308ba 0x13b42a384970e5a 0x20442768a1b1022))))) (q (q (q (q (w 0x85c40f4125901a 0x984092849313be 0x159427685430a8e 0x17ec4068811102a) (w 0x1ee408586ec824b 0x18644dc8acb0b4e 0x36c167881712be 0x125c40d872d024a)) (q (w 0x2054000880d1006 0x20442768547018e 0x98428a801d046e 0x4940d085fc824b) (w 0x13b42a380c70a2a 0x1dc092c2611022 0x8be590812480ef 0x1cb411ac2cf05bd))) (q (q (w 0x203424a84971036 0x49440884ed0a8e 0xd44396423780ee 0x200c24b846b1036) (w 0x5cc40684b30a3e 0x1484246801d0512 0x8bc11b85430a8e 0x49440880c709da)) (q (w 0x95401a423780ee 0xb5413b823504da 0x206c39680db059e 0x20544068803092e) (w 0x1dc063848d07fe 0xffc1fc8513046e 0x20442768547024a 0x2ea063c22f00ef)))) (q (q (q (w 0x2ee1c1818f0636 0x2042092c3190605 0x3812117c80d06be 0x2fd414f829b1982) (w 0x26c459423583f6 0x26e2468caf125a 0xde0a3854d006d 0x153211bce0d0629)) (q (w 0x9365cd8c0f049a 0x98641484d905ad 0x9b6356857f192d 0x1ce201dc9710075) (w 0x30bc11a4085810a 0xa7c12586aa846b 0x9b406142b38536 0x284c12240c3810a))) (q (q (w 0xd744e9888d11ae 0x13b455e80f2848b 0x9044e5884c84db 0xc0e29c83ca85bf) (w 0x1d82185c5cd0401 0x43e5869b048a 0x74c0ea81cf180e 0x9164ac80ed113a)) (q (w 0x301c1ae82330ec1 0xc560e981d5039e 0xc5418cc69b13d9 0x152c31182eb12d6) (w 0x23cc03a8d95112a 0x256444e8d07048a 0x1fa42b0855f0aba 0x9160ea81d3039e)))))) (q (q (q (q (q (w 0x74c0ea81cf0631 0x301c23b87e9113a 0x74c12281cf03aa 0x2a0c603424592b2) (w 0x7540e981cf0fd2 0x9144168cbf0546 0x245c18188fa848b 0x73c1ef8c068607)) (q (w 0x32fc15181d303aa 0xc541c48916862b 0x13dc3004245848a 0x7541814315869a) (w 0x283c6f1430383a6 0x1f442a985cd01aa 0x301c15b888310aa 0x22640e981d5039e))) (q (q (w 0x2cfc4324319848a 0x2a0c18c8895049e 0x220c603855d008e 0x1fa41228899105a) (w 0x7540e981cf0606 0x74c0e78d950f96 0xa2a023cc2f03aa 0x2bfc56b82b701aa)) (q (w 0x1f442a9813d1006 0x7540e78c0710aa 0x91444c888303a6 0x4f6401886481ab) (w 0x9143e5889909f2 0x7540e981cf1106 0x1d406a8894848b 0x15842ae800110ca)))) (q (q (q (w 0x74c0e787e9008e 0x1d8429088fb03aa 0x195434d4047848a 0x74c0e781d509da) (w 0x11e02388830a86 0xdc43c2815b0f4d 0x245c1798389078a 0x14c02c882d102a)) (q (w 0x73c0ea81d3008e 0x1d657f886480b3 0x5cc02981a30175 0x2eba06ac047075e) (w 0x1d84400833306a6 0xd5c1758bf701aa 0x1d4290852b0f0a 0x1fa40238053102a))) (q (q (w 0x7540e981cf00b2 0x4f444c40759132 0x19245378a1481ab 0x205442a87d1068e) (w 0x7540e987e9063e 0x1646828a9b039e 0x219424a804700a6 0x227406a85051132)) (q (w 0x7642bb40d592b2 0x35468c8ba11122 0x20b44ac889d1a0a 0x157c2ae889900ea) (w 0x1640238053102a 0x32fc16e84ac80b3 0x157c20083fd0c26 0x220c02380590ac2))))) (q (q (q (q (w 0x16631688b4808f 0x1d616f82411041 0x2fd206ac9930b71 0x262209ec047025e) (w 0x1012040c08104f6 0x11c48241cf808e 0x46023801083a7 0x2a007c047001d)) (q (w 0x11c4ef400b808e 0x9060238ad883ab 0x14ea122c04715d9 0x11c38f428b808e) (w 0xb760238bf4856f 0x34d216fc0471a15 0x11c6784303808e 0xc6e02386f08633))) (q (q (w 0x13c218fc047119d 0x11c35f4329808e 0x36e02380da868f 0x26121a8c0471691) (w 0x11c676435f808e 0xde6023894e86d3 0x2d621bdc0471305 0x11c012437f808e)) (q (w 0x18e0238062804b 0xc020a5c0470295 0x11c46e4301808e 0xcbe023832e8703) (w 0x4ea1c6c0471451 0xb142ee4047808e 0x4ee31e83ed07d2 0x363c1d580d11051)))) (q (q (q (w 0xb1415f83890f02 0x20441f683e90276 0x1e0215fc7a300a6 0x363c1de80d181a2) (w 0x59419782951052 0x1ef464989290712 0xafc3d180531022 0xcb43264295859a)) (q (w 0x21c0ce862b0392 0x5942a0857f1922 0xb343d18811111a 0x72614a888b00a6) (w 0x31641e280d11051 0x3461c480531022 0x5940e4826b11f1 0x14c16687a301a2))) (q (q (w 0x2e243c040d19252 0xf0444688290393 0x14c40880951a1e 0xef40e4426b8f46) (w 0xe541978d8f1052 0xafc3d18811111a 0x9ac068892900a6 0x2c8c0f98cb28393)) (q (w 0x7241df8c591b1e 0xb3449480d104d6 0x20446e3819c81a3 0xa74114830a8393) (w 0x316444681c9010e 0x221c06888890f46 0x27220e4c053110a 0x2224446826b8252))))))) (q (q (q (q (q (q (w 0xa8c165803d110e 0x222a0e4c0d10392 0xe24197828f18d2 0xafc443854d07ce) (w 0x34444681c91112 0xa8c165826a8393 0x223444388890392 0x2820e4c1f101a2)) (q (w 0xd140f5868b0a96 0xbcc4be8337069e 0xcd404686870d72 0x68c0d2875d0e72) (w 0x28240b181610f02 0x214c3e68199033a 0x20a402988111102 0x1d72050c8871112))) (q (q (w 0x204405081130736 0x724430882900a6 0x34415f87a304fa 0x4bc520821c8143) (w 0x358c1f440d18346 0x358c33c41138352 0x1ec44e48b648353 0xf415187ad1192)) (q (w 0x1e8c08983e71252 0x1ec2089c1a91ac6 0x232401e81a995aa 0x358c1f389290596) (w 0x1e6408980d10eda 0xdac60041138f46 0xfc3488309148e 0xad410d82b10f42)))) (q (q (q (w 0x1e743d287910546 0x1db429384ed07ae 0x2cc20e4c7250a56 0x2db41758269157a) (w 0xe243aa86670cca 0x5cc27681c907be 0x15143d1852b0eda 0x1e7c3d184970a8e)) (q (w 0xb0c20e87b10e4a 0x72616782cd0f36 0xc6c31c897f1855 0x7360e881cd0c8a) (w 0x1eb40168cd11005 0x17642bf899e805b 0xb41898c0b0f52 0x7445ae824b039a))) (q (q (w 0x1d54131893c839b 0xdf43b685870f62 0x55453481730a36 0x44c3d0879b039a) (w 0x1e943c8879f0f46 0x33a0e6c3650f3a 0xcb41f041f18606 0xdb4520813c843b)) (q (w 0x94673413d859a 0x2144091800284c7 0x9a618c8ce68007 0x213c1f883ef1b41) (w 0xe001879c84d7 0xfbc2b88cb90915 0x1e72147c3f507e2 0xfd4313429584d6))))) (q (q (q (q (w 0xe3c6e542bf87e6 0xc0e038833c858b 0xa3c04982cf0e65 0x215c427879d033a) (w 0xa3c45e8858851f 0x214c1f883ef109e 0xafc17588de851f 0xfd41f7828f0216)) (q (w 0xa3e42b80031016 0x1e74147826b0fe1 0x21645b9873284d7 0x122c45e8497010e) (w 0x214c1f883ef090a 0x1fc4001880b03f6 0xe427826b052a 0x7e437789690b49))) (q (q (w 0x223401e883e84d7 0xa5c5ae8046851f 0xecc6f84295810e 0x112437086a4857f) (w 0x16e422d805d02ce 0x2ab43d141678402 0x15c419430b8eba 0xc6631d81ce8627)) (q (w 0x23345cd8d1b1859 0x30745ae837a865b 0x76a08fc24b023e 0x21c06441db8396) (w 0x42c19f810e8193 0x7dc4d2857a865f 0xafc15b41f78b3a 0xe0c1c28c1d17fa)))) (q (q (q (w 0x76e6a581da868b 0x1f7c44b86c91165 0x15fc3e186090692 0x15141f083df0cb6) (w 0x1f5a1a7c0030252 0x6c60d881b70682 0x1e7c6bb80c914c9 0x4d443b41b7901a)) (q (w 0xd0659287ae826b 0x1eba1b5cb2510d9 0x2c94041436d85a6 0x1cc21b6c02906da) (w 0x285c396805305a2 0x125c397872502b6 0x20c014836d1962 0x3aac0448cea85a3))) (q (q (w 0x218c01481210236 0x1df4412879f0f8a 0x1e7c25081990006 0xb44436873517ba) (w 0x21b427b85470106 0x226041802905a2 0x14c17582c51075 0x285c085880d067a)) (q (w 0x20943be8bdd1412 0x393a162c0290f3e 0xb460d6852b0ffa 0x2cb40fa82c31549) (w 0xcf413341f5948e 0x3aac1758a170216 0x1c94715815b1412 0x32c424b8caf0e5e)))))) (q (q (q (q (q (w 0x58c17c854686db 0x1e0c3bb876f0336 0x4e42958e4f0a4e 0xa41b6854505a2) (w 0x4e600182c50106 0x1a1c10a86930089 0x58c09080bf017a 0x281c0ff846501ca)) (q (w 0x1dbc391852f0126 0x4cc3b687830eee 0x151409c865f058a 0x20c2a384ef09ea) (w 0x25a022c0030052 0x46c04c87270e76 0x28247558a070242 0x2c3a04bc00302b6))) (q (q (w 0x1cbc3dd803f0126 0x25e00180971056 0x1a4402982b10f35 0x1e4417982ef0f2e) (w 0x16ac03240e58f4a 0x96411d8593046a 0x39419b836f0f2e 0xa8c00c80410036)) (q (w 0x5f434780bf017a 0x9f40ae815f02f6 0x1e443cc8b2d0002 0xdd200cc0030d8a) (w 0x394348837104b6 0x1e6a00dc7a50f22 0xad45fb87ad0312 0x6e00d820b0572)))) (q (q (q (w 0x5fc3cd892b0195 0x4fc00d80bf16be 0x663cc8b2d0032 0xbdc09f86350c49) (w 0x23c347818302ba 0x1b7438b80190116 0x1e443d28725007e 0x11429480970f32)) (q (w 0x151427684f509de 0x191404180290a8e 0x4e432f82c50112 0x74c59b40198006) (w 0x125c0fa850f048a 0x4e400c848d136e 0xb1404480830002 0x6e4cc876c8033))) (q (q (w 0x24c0ff8eab1b21 0x11627c85468083 0x1e8c032c2ed0e95 0xa403c801b0082) (w 0x1943cf401b8032 0x27c439140418f46 0x6c390872f0e4a 0x1ec200dc0290032)) (q (w 0x39a032c85d19f6 0x56c0334079834e 0xa5c7554083871e 0xf7c1b982a30452) (w 0x72044c38f02b6 0x87c067408b84ba 0x232c18f408f8cb6 0x28c076829509f6))))) (q (q (q (q (w 0x55408f4097810e 0x2f65328a17010e 0x2fe424818707b9 0x3aaa065ca1710f5) (w 0xbbc12c8213003e 0xdc41b980bf0156 0x1eb444b87df0332 0xc0c3878b1066)) (q (w 0x5540708053003f 0x32a055c16d02ea 0x2ac40d87ad02aa 0x2fe02b87d28157) (w 0x14640c9827b0b89 0x6a05ac0b50486 0x22ca065c1250cf2 0x288c01e878b143e))) (q (q (w 0x27f406540e59112 0x1d9c00080e5024a 0x22c419381e906a6 0x48c17583330d3e) (w 0x21ea065c87b0f5a 0x52c09240e59cd2 0x21c1658c9107ce 0xc9c0ff8a650e86)) (q (w 0x21ec0918dff0246 0x2c406984fa81cf 0x151c45281290b3a 0x21ec09182fd1596) (w 0x21241a587670002 0x21ac44487ad01ce 0x34e17580cb01ca 0x38ac3c5807f0de5)))) (q (q (q (w 0x151c1b481291166 0x9140698833024a 0x39c424834b0ece 0x196432b84ed087a) (w 0x2ac19380cb01ca 0x222443580f105d6 0x331c00040d38f5a 0x13a4240854681cb)) (q (w 0x4540ce814d01cf 0x496444887b0ece 0x7ec16081e31829 0x3e209cc00d046a) (w 0x4a4290807d0342 0x20c59285430f16 0x39405888b10d3e 0x20cc09280011ae2))) (q (q (w 0x14c2f282fb1092 0x22243d680d31036 0x345c9886b10f6 0x12c12040d38012) (w 0x1f40d080f906f2 0x61c5ef83708097 0x88203ec0531066 0x2f7c00f40f983d2)) (q (w 0x1eb41138a64803f 0xaac32b81e8827f 0x15c40d812307ba 0xc6c42481250002) (w 0x1eb443d886b123a 0x1a7a0aec3830712 0x9120afc4ed0cb2 0x6340a980f900fe)))))))) (q (q (q (q (q (q (w 0x408081a100ae 0xafc05881250092 0x1484178812906ae 0x21ac60685430a8e) (w 0x57c05587ad1112 0x12606980ab02ba 0x1fe00682ff017d 0x5aa05fc0d701a5)) (q (w 0x1b1c00087ad044e 0x2ac0768009001a 0x31a45e488a481af 0x22ac2a680710196) (w 0x18a406b8b6d1ae6 0x1b1c40d82eb01a6 0xe0c00480ab001a 0x43b340cb8156))) (q (q (w 0x21ac3d6887b0faa 0x115436f40d784fa 0x384c2298d1d09de 0x395428f809f01ce) (w 0x2edc5328123142e 0x1eb4024887b1112 0x3b402b8b471036 0x1f7c070800d01ae)) (q (w 0x21ac0658365112e 0x206a024c0030156 0x419e876706c2 0x2d1c3d6886b01da) (w 0x3e6532881a81af 0x2ac02480f701ad 0x32c65d80f881af 0x1eb4024887b01ee)))) (q (q (q (w 0x2ec207bc0ed044e 0x3e60e883ad076e 0x120c2ea82590b6d 0x6740ff8213057a) (w 0x1e2c052827d13ea 0xeac1d980f71092 0x22cc07c80b10612 0x32c44b87df00be)) (q (w 0x206c09184eb1156 0x12cc3d680d700fe 0x2ac435804910f6 0x1d0c0f989ae80bf) (w 0x6740ff80ed010e 0x1eb4091886b027e 0x48c275814100be 0x1eb406b807f1036))) (q (q (w 0x2ac024887b0966 0x24c14a87428093 0x21ac09f80ed033a 0x206c43d87ad0246) (w 0x32c02485e506ee 0x126055800d0012 0x152c45580b5049d 0x4e4452854f0c46)) (q (w 0x46b8807d00e2 0x1eb443580ab024a 0x345c980f105d6 0x34c314831d0012) (w 0x3f2004c049017e 0x38400f86250202 0x7e00480490156 0x17e3d6812510d5))))) (q (q (q (q (w 0x123c2078aaf0a89 0x1a3c35d803f03d6 0x58c04f80e70d1a 0xc5ea8199033a) (w 0x17c00488da80fb 0x1fe107807c8013 0xbcc091897d066e 0x21ec44480091036)) (q (w 0x225c3ef80e10f5a 0x26024883310d6 0x12052c0030d11 0xc34640058006) (w 0x2c6001868e8157 0x14ba05ac0031355 0xc36c40bf8006 0x34e00183f68197))) (q (q (w 0x245206bc0030db9 0xc36f40f78006 0x3f6001868281f3 0x2aca092c0030d0d) (w 0xc3fc41398006 0x5060018b4e827f 0x34720a9c00317d5 0xc6ec415d8006)) (q (w 0x5ae0018de282bf 0x3a220b6c0031c15 0xc587417b8006 0x5fe001850282fb) (w 0x5a0c3c0031261 0xc08c40178006 0xfe001803e8233 0xb62053c003014d)))) (q (q (q (w 0xc19a41898006 0x1ee001807a831b 0x2b20f4c0030d91 0xe2413240038006) (w 0x7d61b28028815b 0x1db201dc0530075 0x333a0d4c7a30352 0x2243c742138afe)) (q (w 0x8563d88053109a 0x124c2478715048d 0x8540bc8543164a 0x2234437889f0c5a) (w 0xada0bcc3650052 0x94409580f10096 0xb3c06d88f70466 0x125465788b303ae))) (q (q (w 0x4469888d10de 0x13d427780be81e3 0x8562a28547155e 0x1dac09381151595) (w 0x2243c7821501e2 0x21bc029884d113e 0xd94014888d0f62 0x123415288b481e3)) (q (w 0x2b2c04d8dfe842b 0x21bc24a88b3042a 0x4540938053109a 0x49c2a380290ed6) (w 0x4ac126422186ca 0x24e40fd8de91732 0x40ab82278002 0x22a466180f082af)))))) (q (q (q (w 0x6e4026896a81e3 0x446980cf12ba 0x55c078887e846b 0x3c63d88235106e) (w 0x8ee08c80b91211 0x1f9c44f8079109a 0x207c091819d106e 0x49c073424d90fe)) (q (w 0x22340ce81ad049a 0x21fc3d8881f0246 0x48c4378dff10de 0x93643f87b1103e) (w 0x3b400087d50ed5 0x96643f87b1049f 0x2b2a12dcacb1151 0x291c01a42658246))) (w 0xa56195824b059e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,16617317571326146981724763530482376719),(2,1805962143481282566),(4,16107331696),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1121499123834839191),(11,2028458857459192026536518371950602),(12,102265051619472),(13,12483526800),(14,1491030),(15,594269252941703341473084080178),(18,6973711529761297465501),(19,74961887160650264221007992),(20,1523798),(22,76171182126772663549026334),(24,1121528811051475117),(25,9150643509288452178040),(26,8486322025807343861928),(27,132506654728361),(29,15503646784),(30,16980123835),(31,15052993577442018517068),(32,83568722427921),(33,5354774034573095824041765148688390),(34,53332153073689),(35,810745251450986638),(36,131953945895024),(37,30908202178963684529199605522032132241),(38,9298280512273448853643),(40,891353100192614851105239138374),(41,1581239),(43,1080966727188471920),(44,138555109113945),(47,16107372656),(48,127008760971403),(49,98967926169768),(50,9187131638829556572190),(51,824191721117311002),(52,508950193299922958),(56,134702188298408),(58,1135012671697158205),(59,136903761772598),(60,106114617385105),(61,1764713253186236968920445649829894),(62,136129065422589525367342973100914443993106),(63,136129065422589525367970162399420568748050),(64,8892123372180714160269),(65,824194469896380445),(66,684626314170916880),(68,355820108649848861),(69,126456051843095),(71,1121515067021910185),(72,4464634545523806445655),(74,139104395567159),(75,463044889690501092694963773455),(77,623997041889021602946918129745),(80,128655813894240),(82,1787947744971800582),(83,193132550029904561722414415878),(84,1116995523670302840),(85,1823976541990764550),(86,117272777934883827334258722),(88,1841990940500246534),(89,9150670557827942441133),(90,15089828484155772616714),(92,3288653839),(93,66497856896849516015362202),(94,8670811983986913894431),(95,37480390175749196260900892),(96,1085463728873414795),(97,58034047800281082811310159),(98,70427898675125208245993606),(99,14564114486),(100,1121515066216488975),(101,1787984033285242952),(102,1139531664017686696),(103,136901748514982),(104,869290945887281182),(105,1805998431794724936),(106,6457108101408993591370),(107,1824012830304206920),(108,128658296299616),(109,8892118859784725340299),(110,1040455771018879110),(111,1058470169796796589),(113,130304208887976),(114,9187577558970112614550),(115,3579064714900919205903),(118,1425454),(119,1139547611097399374),(120,1135044007577198716),(121,1080947479962918993),(123,1747451636638908488),(124,1837523629186318408),(125,8486344547104082747565),(126,1751918947952836614),(131,864776898751496253),(132,2434136759790973803798492227059736),(135,12215058455),(136,837770148085883049),(137,106114616606750),(140,247611886540355916106073128991),(143,1058448728514576526),(146,1769933346462318598),(147,1134990677303369817),(148,16107307089),(151,869290946961055897),(154,126454038577241),(155,1121528812057993369),(156,123615616890470482393096210),(157,869290946088640608),(158,1085473624813707417),(159,262474421378449495211324489759),(160,15089702383366206349318),(161,1085473625686122641),(162,136905372786914),(163,1085496718316134569),(164,6899861497567674359823),(165,869297544232296616),(166,131951596798041),(168,544999332492271641),(169,17531121683048928624328710),(171,127005875183647),(172,2150183025642192584763675483971630),(174,15089589791726120427526),(175,14942425704640249831496),(178,9298244509318241558704),(179,2170472872860382057564768588488722),(181,15053106169082507141192),(182,14351832620417824284678),(183,66498890031615083761713286),(188,9297983240059264753723),(189,15052993577442286829597),(190,15089828484155772739598),(191,15052993577442018426905),(192,2028471242300489109506482273075206),(193,247614305056154502556540813318),(194,72846414644858892733243561),(195,170157800778008369019537714943777166180358),(196,15052993577441884241949),(197,824242854582894678),(198,14351832620417824243729),(202,1116998272918429726),(207,35738154885145),(212,138548934737950),(213,8670762443290964123663),(214,1134986279256711183),(215,9335137989766931775669),(216,126449676312611),(217,1134992878205673552),(219,616559428273804153857212342350),(220,91819019944070),(221,94018043199622),(222,9187451394952520015931),(223,124806650757288),(224,102260487618618),(225,9335137998015013806255),(226,1139531664554606765),(227,95117554827398),(228,9187564019033769893918),(230,9187320821355289894942),(231,14228750536),(233,16980353224),(234,1139543212648243404),(235,1135044011469643921),(237,5111761502371956351913612400763050),(238,3800466176182080118798),(240,8633913992245639692430),(241,9866182799),(242,563000536124063789),(244,2535548817784198423395765091368994),(245,10847144907794660253702),(246,1080917242789150799),(248,1121499123834781831),(250,704571),(251,136904701305001),(255,43432789852177),(256,59380809392170),(257,136355548954712),(258,1035923583082487942),(259,1035927981128999046),(260,563013732344012859),(264,1139535513248047272),(265,128104312692839),(266,623996742092536903273980370969),(267,41209759577399120171902146943897894966),(269,1080969473349263390),(270,292764215570391063),(272,76169078828667935293661215),(273,6442835983),(274,4464621029226963460152),(275,127005875183758),(277,8892123343589384847416),(278,648571128201338902),(279,131953609867318),(280,1139539912099848367),(281,100617260572810),(282,1135044007845879961),(283,75264635322555715573653648),(284,10994520702001000833034),(285,2028436574538595664733254289899535),(286,1134992874514653270),(288,14832697501),(290,136903761952921),(291,463919145969926223),(294,138550948839548),(295,9297942707660336521247),(296,824258249356419210),(297,56631291994183),(298,1053944578930204810),(300,138550143057999),(301,76170812696490282544914454),(302,1035927976699158551),(304,131953878827066),(305,8670811984542576214173),(306,3800425643785434095647),(307,819734300642762767),(308,8670839012187721556136),(309,8670987630975894544551),(310,9187518963790673289297),(312,53882311598165),(313,1080969470195408960),(315,1121528812326477993),(319,1116971880478400527),(320,128104312660038),(321,2150183034105558860369305910444102),(322,139103992946861),(323,262473514905463728072425013318),(324,1035927975759634514),(325,139103053611165),(326,132503433502889),(327,102812659482688),(328,9150639008438073245744),(329,4464621031426389368911),(330,41875732769117499300063257297316864145),(331,792726998207422479),(332,819734302857355290),(338,8892267458776789426201),(339,35737282355225),(340,9150666051479267565737),(341,1049431627211726870),(342,508966136890007599),(343,6936818041613878354063),(345,1040434330072375462),(347,98968060395688),(351,842272646657949843),(355,544997684500291622),(361,1116994972639232031),(362,1121528812594897041),(363,131953878302778),(365,58830449418317),(366,810744701695393960),(367,842273747646120104),(368,463924643528056905),(369,1053968768856514614),(370,8486322025807008301209),(371,136905372475561),(384,98967590600871),(385,1103482525563814038),(386,136354877718608),(387,102266662445202),(389,83569326612506),(390,8892172917275381571719),(392,623992811276126011666770133146),(393,1080964527627829306),(394,4464621025927757307959),(395,4464580493531110973495),(396,1121531011081502901),(402,9150666051479267565703),(404,100617394946216),(405,9298240006267967332527),(406,71031845229234590057611402),(407,11141316631),(408,72844901917263758749925537),(416,1116946039740956702),(418,465521978510487084133728239750),(419,9334894775043940892811),(423,41875732781492666828910621699179290672),(424,1085466478256726161),(426,35738087759897),(431,8892389088408227872910),(432,355814610286403609),(435,71031291772857638706036870),(437,1116946039740956750),(445,810744151738220686),(447,842273747042107549),(448,842273747377684630),(454,136904768585881),(459,111061009932371),(467,100617461899411),(468,842269349196734603),(486,76171514195260712253055156),(490,819702966171983895),(526,1139547611097038878),(529,127005875372207),(532,136905574031512),(541,132504104591520),(548,1486230763086635018),(551,9150404801458388541468),(561,62128917159984),(566,1121528812326428817),(569,1116998272918601785),(574,139103993348301),(584,563012082808250445),(594,100615717068947),(596,1085468127255666827),(600,1121523314097250473),(604,1522263958689046546),(605,1085470876840091821),(606,76472675437226785036771473),(611,132504104411281),(616,1058442131310518414),(620,837753100084912186),(637,842269349196734606),(644,702645111263797276),(648,563012082338488349),(651,819754099772031030),(662,1819518574713471015),(665,70729023424472431063023751),(670,138555177099433),(678,1917155),(679,1884387),(680,19940712101622899919530775388484861986),(685,8121000024),(692,1139543209426657434),(706,1139547611030405301),(707,1139547609687875765),(708,9298280541413661114535),(712,13282196222757367775272),(713,1121515066954801321),(728,1139531664621674667),(733,1121515061384069190),(748,126449676247070),(754,842273747645841542),(755,75264524660114467851730974),(762,1080994218401956012),(769,102262702284858),(800,136355885252788),(809,102266863739049),(816,136903693975634),(822,8633913992795529773222),(837,14315123789751604543522),(840,15089887040847405711394),(844,837768498281513018),(845,1116991675178483801),(847,136355548889177),(848,136351924822074),(851,3318043),(852,3350811),(856,8633913992243559088167),(858,846779546028261515),(872,97315168198715),(877,3252563),(881,76472675473257231524511897),(886,6235706646178032672913),(887,129207784300683),(893,132506923581645),(894,1035908187906162790),(895,1080944184179867760),(896,9150670557278186627245),(902,139102986346675),(903,1085494517279613073),(904,126456722677824),(909,1116972981198831736),(935,810742502202212376),(936,1139539913106604205),(990,139104932995265),(995,80273610948686),(997,98967590600790),(999,80273610948704),(1002,391856601444900889),(1004,139101979648157),(1008,391856601981771793),(1012,1135006073687965820),(1023,842273746773524627),(1025,62128917250127),(1041,1022423230030520473),(1070,131947905556510),(1117,1040428282691068039),(1121,56523849499723059985375257),(1122,544999334170386520),(1126,1058448728514674830),(1129,100617059246215),(1130,842273747780214938),(1131,62126769504303),(1132,138555109056590),(1137,824254950485975175),(1139,4464621025927287545904),(1140,842269349196906635),(1142,100060793077810),(1143,30238650343438),(1147,1134987379708313724),(1155,136345415245854),(1156,32439284318230),(1157,136351656386614),(1159,1116998272918749241),(1164,1121515066753458342),(1169,100615112966278),(1170,1058448728581857446),(1183,842269348726947979),(1184,544997684231585830),(1186,128649773473822),(1189,1121528813870252205),(1190,842269899086766219),(1193,134702658117778),(1198,102816619372691),(1202,842273747377504394),(1205,102816284008587),(1206,8670811987841110982802),(1213,8633913992245169733770),(1214,32439351566358),(1216,76473745560071485338746966),(1219,1085495065290580110),(1222,66524816007216),(1226,9335043359741414219832),(1227,1080966172666945587),(1233,139102986403957),(1240,139102986403949),(1252,563012083009585200),(1268,47830836396057),(1270,68727597629496),(1273,139104597278893),(1277,1121528813870252208),(1279,132502963167313),(1282,134702725243050),(1284,32437673631766),(1285,43433863667738),(1289,14026547288),(1290,508966138500882511),(1291,47832447049754),(1295,68725987016733),(1297,106115422724249),(1302,436896997308817433),(1303,396364600662482975),(1309,136904701575337),(1311,127558852821192),(1312,106115020071065),(1314,891353100192596835057327996998),(1315,136905372663977),(1316,391843957598208031),(1319,4169428084752130891850),(1320,1121528814205984976),(1328,1085495067504287804),(1330,47832447049742),(1332,842269899086971035),(1338,1085495065357066328),(1339,139104932790485),(1345,68723839295536),(1347,1139547061341618381),(1367,51132592922694),(1370,58830449516621),(1374,136905372786904),(1376,842273197286178962),(1381,463919145969901590),(1386,68725986951197),(1387,4612194984016132972623),(1394,16712106073),(1396,136905372664009),(1399,47833453682707),(1403,136904701575369),(1407,62128917282895),(1408,4464575989931483717654),(1414,1085496716772614289),(1416,1103484725191131290),(1417,134702725243034),(1420,123616834470152191827386402),(1421,526966789893447702),(1426,66526963753040),(1430,139104932790453),(1443,1058448728716075162),(1449,563000534983188533),(1450,68725651284021),(1454,102816485294234),(1463,1085463729074946190),(1465,1085463728604979342),(1472,103366643761299),(1478,842273197621723275),(1483,1080994218401956011),(1484,127005875363990),(1485,788210208669253766),(1510,129207784546474),(1512,463918595744325646),(1513,53332488609809),(1514,43433863667734),(1516,396364601467789343),(1521,131956830978078),(1529,58830852251686),(1531,98967590600734),(1532,846779546095444141),(1542,102816283992218),(1543,127008760971398),(1547,9335169526511208620205),(1549,1139539913509036205),(1550,842269349196808334),(1553,53332220174353),(1556,106115422920864),(1558,1058470170803527855),(1564,788210208870621214),(1571,1085496717980590253),(1575,130303873360038),(1578,1085466478122246174),(1581,5906235422),(1590,127557845319710),(1592,58830784872486),(1594,10201538649),(1595,16644243545),(1597,106114617516192),(1601,1053925882802675799),(1603,96768768655499),(1604,102266863780006),(1605,869298643206905886),(1611,15570501721),(1621,106114214731921),(1623,1134986279256858705),(1633,1135033558256771143),(1635,9187577558970112794774),(1644,1121523862846480534),(1648,1116991675178483832),(1651,1058449279075877039),(1653,66526963794007),(1671,106115422871725),(1685,8670811983992216232071),(1705,127005875388591),(1712,8671010152272834715817),(1717,842268248410013742),(1719,1139513522210095258),(1720,100617059377302),(1722,1139543209426657435),(1723,98967590600782),(1735,98967590600800),(1738,1035926881885814886),(1746,391843957598109727),(1755,134702725259445),(1760,6442835990),(1763,6442901527),(1779,66526963687497),(1780,127005875183751),(1786,74962256293718159898493070),(1824,136903694819497),(1831,702630267856855070),(1833,436896997510266902),(1834,436896997912944662),(1843,3579060207453001211921),(1891,9187451429043353919642),(1894,15906660523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2067758 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c0ec844501a9 0x31c40438099013e 0x22bc0ce84eb0a96 0x994276854f052a) (w 0x22a466181ff0e8e 0x21bc72a87e7113e 0x2c4206ac81f0246 0x13ec3f4865900e2)) (q (w 0x6740aa8087035a 0x48c51d87b10332 0x21bc12c87b110fe 0x26c2a34071903e) (w 0x159403884ed1006 0x21fc126825901aa 0x1c6446886f0f62 0x21bc12d81fb019d))) (q (q (w 0x3b204dc87f022a 0x88441b809b0faa 0x1c4078876b024e 0x223443787b110fe) (w 0x26e127887e80e3 0x11424a82150625 0x21bc43f876b0442 0x21ba022c053109a)) (q (w 0x223403880591006 0x2cc13c84ba81ab 0x5e419e883705be 0x22a406a88b3116a) (w 0x21bc038809b1ae2 0x253449140f18f62 0x3c446988370256 0x151c65782cf02f2)))) (q (q (q (w 0x21bc04d8045116a 0x1ec4446807100b2 0x3c645480d51166 0x23dc3a382cf190d) (w 0x42c095812d03fe 0x3c40fd8b9910de 0x26c02280d51166 0x1c4446886f0f62)) (q (w 0x18642bf8316808b 0x21fc2468caf059e 0x22d4022881f111a 0x164446854700e2) (w 0x131c657409b80e2 0x8aa06ac88d0a8e 0xb3406a876b06a6 0x22d4446809b109a))) (q (q (w 0x11440f807100b2 0x28c477876a8137 0x22ca06ac0ed0002 0x1ec406a809b1006) (w 0x1c402c888d10de 0x3da022c045103e 0x2abc01f405981fa 0x138404dc13900e3)) (q (w 0xe2c2a840d5823a 0x18241f083df0432 0x164406b870881e3 0x182430382190b9e) (w 0xccc30f84e6823b 0x5461a9811702a2 0x5e620f845d0301 0x6b61a68b1b0c9d))))) (q (q (q (q (w 0x31c2073c0e70339 0x3f4345421583b2 0x886207848a8433 0x2172126c9971035) (w 0x31b2127c48d1296 0x182447384ed0afe 0xa2c0d742599006 0x14844ca425b878e)) (q (w 0x121c22c85448517 0x23c2c942b1891e 0x941578344856b 0x1bfa012c1f303fa) (w 0x79c05340098012 0xabe4018766814f 0x20643d58a1710f1 0x1ef42fa42b980a6))) (q (q (w 0x41413d84790c82 0x63c0c8867f0cfa 0x1e240d183c50dc6 0x1eac15c815502b6) (w 0x28243c441059062 0x21e409181050a72 0x14c40c88310f56 0xe640f280d2820b)) (q (w 0x34e1b181090d9a 0x34e069830f16a5 0x42625a84ef09cd 0x64643c84f50a85) (w 0x644069820f066d 0x22bc08483d70266 0x48c41882f3020a 0x14c40c87ab10f2)))) (q (q (q (w 0x21e467587db1126 0x48c41882f30666 0x21e43d580531032 0x1d0403c80ec81a7) (w 0x5040c6809d0267 0x1f6c27a803f01ee 0x206443c81231126 0x6020c6c7ab00a6)) (q (w 0x6062a3841f0046 0x14c40c818d142d 0x20c408488790f56 0x1eac02988190246) (w 0x22bc069852710f2 0x6042744109820a 0x42450b816317b2 0x1f6c3d588790246))) (q (q (w 0x14c40c88311126 0x41445780d30a4e 0x13a420f854681a7 0x416293816b007e) (w 0x206443c80d314c9 0x1d02069c7ab00a6 0x126c24e88ab098e 0x27404681328213)) (q (w 0x288c3c4815d14ca 0x1eac02988190fb6 0x23615c80d310f2 0x150c01f81090a89) (w 0xfe43c8893011a 0x1e240d183af0175 0x55401f85210a56 0x34c01e88af0572)))))) (q (q (q (q (q (w 0x27c0a0403f80a6 0x21c3588336811b 0x8c638409d833a 0x2b9443640bb8042) (w 0x217c4308ceb0a86 0x34e221851f0a42 0x12e40b481210339 0x1b0436186db0d4e)) (q (w 0x97c0a982390176 0x12cc0aa80d30b66 0x18a431380eb0986 0x394a069c54b0c46) (w 0x32c09088610826 0x1b9c3cf885f014a 0x8042dc845b0892 0x130c3e2886301a6))) (q (q (w 0x152c31380eb0c46 0x16c02e85b88197 0x5a40be885e80b7 0x1bac05286a90176) (w 0x59c22d84490dce 0xe1c11482010b72 0x16c06582eb01d2 0x20940aa87c50a96)) (q (w 0x2966db865880b7 0x1d7205dc01d0052 0x1d72065c5fb01e6 0x32c069c5210a8a) (w 0x110c0d5848681d3 0xa5a075c751050a 0xac433f82a3172e 0x2fc1e487d908c6)))) (q (q (q (w 0x2fe2fd875f0e92 0x42608d84e10271 0x4240be80030331 0x151407580bf02f6) (w 0x32c07487590e96 0x13d4277874d0ebe 0x2fe3ad875d024e 0xb54042849701a5)) (q (w 0x31dc077875b0c6e 0x19fa042c75d09da 0x17bc3a980850062 0x31dc05f814d012a) (w 0x325a042c75d024e 0x39040e740958556 0x43c04a40bf8462 0x1d3c15a87590e96))) (q (q (w 0x31dc2768639010a 0x31dc32c875d024e 0x1342f2408589da 0x58c04680b4809b) (w 0xe440de806702d6 0x1d343af80530eae 0x58403f40678eb6 0xbcc50b897d066e)) (q (w 0x1d7c0338753021e 0x19e3ad874b0e9a 0x7dc5238589019d 0x1c24207805080ff) (w 0x2c3406b81351906 0x1234079848f04da 0x2f4c2a28aff0e42 0x1d3c277875f18ea))))) (q (q (q (q (w 0x1364052865f00fe 0x13d4042875900ce 0x13b463b875d0eb6 0x2f5411f80ec80a3) (w 0x14fc3a4810906fe 0x1d3c028852b02d6 0x1d343af80a500fe 0x19c26c865f0e96)) (q (w 0x1d6c27a80850eb2 0x1463ae84ed18ee 0x6cc0ae848f01f1 0x2543a7407f8a12) (w 0x3b460e807f1d8e 0x2f540aa8087013e 0x1d4c0878a1714ca 0x13b403384d900a2))) (q (q (w 0x13bc3a6875f18ee 0x1d2c3ac875d09ea 0x146042865f0eb6 0xd1a033cd750ad1) (w 0x2fe4076407f82ee 0x19fc2e58275055a 0x53407985450a42 0x20f409383b900ce)) (q (w 0x23c05d87cb00a6 0x14427c801d0052 0x71a042c4ed18ee 0x134606817502ee) (w 0x3b41538690809b 0x3cc247830d02fe 0x1f24014854516aa 0x74029883d10e6)))) (q (q (q (w 0x61a046c25709f2 0x2f540518a0b021a 0x14fc1bf823f01da 0x13400a808d047a) (w 0x217c3d080850cbe 0x21cc05d808f0f96 0x141c00e80290f92 0x14463b84ed09f2)) (q (w 0xf242d88296802b 0x2cb429c8d8f008e 0x11e04387a310c2 0x2abc211840f0269) (w 0x11454181bd0546 0x8b405880f9008e 0x58c0b0809f01da 0x6640ce8bd50f02))) (q (q (w 0x31dc27688290112 0x13cc27e88810f9a 0x4544308053107e 0x11e43880510f46) (w 0x6740618155012d 0x14c03388890332 0x1443d1811510c2 0x21c402380a51b1e)) (q (w 0x21600a84ed18ee 0x3b40ce81f90291 0x363c0428dc1009a 0x1e8c08a8047014a) (w 0x14463b84ed10c2 0x1e8a023c01510e2 0x21c4147834b1186 0x69409d404d9022))))))) (q (q (q (q (q (q (w 0x8ec1168781107e 0xd840ce815b01da 0x22043e688290616 0x2163d18871022e) (w 0x45c19982eb0099 0x2044147834b10e2 0x3b1c083819e809b 0x30740508d8f107e)) (q (w 0x3b40aa8087017a 0x1346e0830b033a 0x45c43087a3010a 0x31dc27680471022) (w 0x11e00a887100a2 0x21843d181150129 0x14400a8871008e 0x5540438d6a802b))) (q (q (w 0x11e0cc819d17aa 0x3b2026cb130cb1 0x55402640518962 0x2561458542811b) (w 0x20f41ae89ed10fe 0x25e029887d10e2 0x21b444580e70f5d 0x1234152885c8147)) (q (w 0x1e8c62d87af0f36 0x11404a87cc814b 0x156c1ae89ed002e 0x25401d8710812b) (w 0x67427480a300aa 0x14c052811513d2 0x204201dc015012e 0x544406879701ce)))) (q (q (q (w 0xec00e810f0146 0x584053403b802a 0x6b4273409582c6 0x7a42bf8a60812f) (w 0x151c24684930c96 0x27b4051c35b0a86 0x5431588030ece 0x2963b4874d0ebe)) (q (w 0x18642f7821f0199 0x1c8438683510c2e 0x125c290833f067a 0x1d9c085810f091a) (w 0x200c07385470a86 0x1d743a5875b002a 0x29e01d87590076 0xec3ac803b0149))) (q (q (w 0x1d5c053876b0eba 0x2e46d240a58076 0x1d64073875c814f 0x43c3a5875b002a) (w 0xee05280530076 0x150c02385211301 0x7401d801503ee 0x29642f88710052)) (q (w 0x70c0ea808f0409 0x1204638408f88fa 0x23c43c8547033a 0x19c0f880cf03b2) (w 0xa400e803b002a 0x153c43b885f10e2 0x5442f80a503da 0x11b439b408f90e2))))) (q (q (q (q (w 0x151c16f8c23091a 0xec00a8067067a 0x217c4388029003a 0x23c42f81ed0216) (w 0x185a033c01510e2 0xdfc46a80e300c6 0x1dfc24681d702e6 0x287c2a3873700be)) (q (w 0x217c4388c231006 0x74014806710fe 0x5e202fc03b002a 0x150c2a388630f8a) (w 0x67402a802301ce 0x10a031c4e70332 0x1a74349835901fe 0x7fc204808906aa))) (q (q (w 0x20a40028125002e 0x1f34440883f10c2 0x139c25b84b500c6 0x6640ce802300aa) (w 0x5402f811509d2 0x8e03184e8800b 0x22140f8854d01b9 0x3b45658047023e)) (q (w 0x554043822310c2 0x140cc819d0046 0x17c08a803b002a 0x20441a58016800b) (w 0x161c31c8428802f 0x5c41f40438076 0x8c02a87cd1102 0x4540028199033a)))) (q (q (q (w 0x2182002c01500be 0x221200bcacb0046 0x5e00b886701ce 0x17e06781ef0651) (w 0x1c944fd86d100c9 0x151c611848d10ba 0x1e7c01d80150f32 0x3b345ae40638f46)) (q (w 0x21740b9814514a2 0x287c2a3876d091a 0x1e8c03180430f62 0x151a021c03b002a) (w 0x1e8c01d8015049e 0x150c0f4819e80c7 0x235c203805080cf 0x11420e87ad145a))) (q (q (w 0x43c1a58e5500ce 0x2fdc10581f70f2e 0xec00a87a300c6 0x1e7c3c887a50f42) (w 0x10e002879b0086 0xcbc028c28119b1 0xec00a8acb0216 0x1ea42ec8acb021e)) (q (w 0x1400a879f0f42 0x251452240638086 0x31540af85e70e12 0x123442e849300ca) (w 0x150c2a388030e4a 0xec32280151846 0x17643d287a30f3e 0x1403187a10f52)))))) (q (q (q (q (q (w 0x74c4d140058086 0x16742cd86230422 0x7642be857b0a92 0x8bc20382f3066e) (w 0x1ef401e84e904c2 0x14c00e803b002a 0x1040a187248087 0x8c727885d1916)) (q (w 0x43c00a85430a8e 0x52a020c053003a 0x3b4042822d0596 0x370440887a310c2) (w 0x10c022853d0082 0x14029810f0076 0x5c2ec84e88083 0x43c00e80150087))) (q (q (w 0x16002804100a6 0xec0858cd9021d 0x200c3b385950046 0x1d2c3ad803b002a) (w 0x252a020c0050eb2 0x540fb874f1426 0x8a01dc0050076 0x1d6c00a803b021e)) (q (w 0x10415780050e96 0x143ae80150eb2 0x66c02e82208077 0x124c12381830132) (w 0x150c2a38121155e 0x1d64020c40f1596 0x543a5803b0ec6 0x1d743ad874d0ebe)))) (q (q (q (w 0x25744914005800a 0x140ce8087127e 0xcec35a85e4802b 0xa8c1ef83891bd2) (w 0xa441e81fb0566 0x1201dc005003a 0x2b445a405d82ae 0x3f46b783830006)) (q (w 0x9407082fd0f1a 0xb3c1bd81fd0372 0x27c02a803716e6 0x307413f87e31136) (w 0x113a012c155010e 0x6e40018da5057e 0x2bfc0ec81f30602 0x9434f8df5064a))) (q (q (w 0x2f460e8b8d0a9a 0x1f8c425823b0d42 0x21c09184f71136 0x242c50b815514ca) (w 0x14000803b00ba 0x20fc05383e08007 0x21b2012ca65121e 0x242c01284f70006)) (q (w 0x14000803b00ba 0x14000803b120e 0x3f4027816e8007 0x12fc28b80f7035e) (w 0x22ec30b81cf0bde 0x114167870f150e 0xdc24b82170e5a 0x204c4068de70bf6))))) (q (q (q (q (w 0x207411780c70f6e 0x484246852108ba 0x151c2a181230236 0x159400280010046) (w 0x94408406380ba 0xc02e8063004b 0xee00280010076 0xb3c11584230329)) (q (w 0x316c24b885d0e4a 0xec3d787a30f3e 0xe00180050002 0x2cb41bd82850355) (w 0x124407b403b810e 0x1edc403881b02da 0x9040c740639026 0xba41ef80750342))) (q (q (w 0x144403d40658546 0x6d417982f5049a 0x19414f81d9066e 0x1964190832300c6) (w 0x141bd865b0afe 0x27c043819902aa 0x196022801d033a 0x13440d582a3069d)) (q (w 0x2af401d8af700ca 0x19e51d819d010e 0x840f580ab0d75 0x5844be83370692) (w 0x1f14406882505e6 0x1542b2827d00ce 0x112010c199033a 0x27c01d8141020a)))) (q (q (q (w 0x210441d882115fe 0x2af401088490f7e 0x740ce81991476 0x1dd429084bc8043) (w 0x99c40d808915fe 0x5540ce8005100e 0x20ac10c403b8332 0xd240da82f305ea)) (q (w 0xec6d283370686 0xdec12b81e103b2 0x66402a8087165a 0xee00e819d013e) (w 0xbcc1268ad71061 0x15fc0ec8063066e 0x2bdc0328a3f03c2 0x66451d803b008a))) (q (q (w 0x842a68abd010e 0x1f201dc19d013e 0x25f419b811d041a 0x208442482f302c2) (w 0x210413988471012 0x19142b2803b0f7e 0x8455e801d0332 0x2740ec80608077)) (q (w 0x203441282f3066e 0x86010854d0076 0xee0268c1d06f5 0x6740aa80870042) (w 0x2bfa010ca3b0332 0x2af440d84950136 0x46c40987b7101a 0x13d401084e10246)))))))) (q (q (q (q (q (q (q (w 0x86276801d09de 0x20a427d804d1b1d 0x21c11d81550e72 0x48c5328a1703fe) (w 0x1f3444088611022 0x740008021107e 0xc2768a3b00ba 0x91401d4021800a)) (q (w 0x12c40c1882908aa 0x101c20884090476 0x1f3444088611022 0x5540438055107e) (w 0x67401184e909ce 0xc00280010332 0x8e010805d003a 0x48c0638abd045d))) (q (q (w 0x17400e80030046 0x30e411b40218042 0x33c09589531912 0x89c5cc8d530846) (w 0x562011c00503f6 0x1764be804d87b2 0x339c5fb83b90351 0x1743cc81cd04c6)) (q (w 0x1eb442e82590546 0x413e85ab157a 0x28ec3cf87a30f4a 0x7145fb4061800a) (w 0x196401687990c72 0x76419b82eb05e6 0xa8c10d88bb181e 0x217457f82590a42)))) (q (q (q (w 0x1842a68abd0f5a 0x1e843d1879b1476 0xc01187970f3e 0xb601080050002) (w 0x125c4fd82cf0e49 0x1863cf848d10ba 0x151427680d50059 0x8c3cb80610a8e)) (q (w 0xc00280010f3e 0x1e843d187910f4a 0x62c1c040038042 0x8600e80050052) (w 0x2332011c1110d31 0x9ac1c088e3015e 0x1412880230496 0x1f8439740238dde))) (q (q (w 0x78c560402d900e 0x92c616851d023e 0x184016882480c3 0x1bbc01080230a9e) (w 0x4ac6b8402d8a9e 0x141288b9b06be 0x1bbc00288d3015e 0x242c409804080c7)) (q (w 0x674532825d00cb 0x13dc00b40678362 0x203200bc19704fe 0xa6400b8a6500ce) (w 0x1c040108063002f 0x4001854f0dde 0x180c0e04075800a 0x401680df106a))))) (q (q (q (q (w 0x2f4203dc54f000a 0xdac59288a704fe 0x1d4094807b03ea 0x8c03040758006) (w 0x403180248047 0x1d4438854f000a 0x1a4444407b8006 0x1ce4207809300f6)) (q (w 0x1d44388861110a 0x1eec02040698006 0x20d441286031056 0x8403dc82f00eb) (w 0x42a786ef0e02 0x3d43764085800a 0x2d1c188896d006a 0x70c4928a6904d6))) (q (q (w 0x1c0416780050496 0x2160428828811f 0x14128828d05b9 0x48c48440938dde) (w 0x26c03288168137 0x21c5b981b103b2 0xc002800100ce 0x13dc091809680cb)) (q (w 0x19441d886d101a 0x24c04286ef0042 0x1a41678701011e 0x1400080030a9e) (w 0x1c040108093004a 0xc2a786ef059e 0x19e03480050002 0xd9a042c07b0051)))) (q (q (q (w 0x9ac1c0851d1a56 0x25e37780df185a 0x404b80851051 0x23b2042c54f000a) (w 0xbac024880308e6 0xcc5a38ac109ee 0x1ec1258c2d0a3a 0x742a780050002)) (q (w 0xc0348067010a 0x20a405e88108067 0x4042801d0066 0xce0348003000a) (w 0x12542078aaf027d 0x1a7c453804995fe 0x6c4401806989ee 0x35c44f98d7680f7))) (q (q (w 0x4ac290862911b2 0x1f1c1288ceb0122 0x403d886710da 0x1712042c009000a) (w 0x7640088c4f0486 0x103c09589411ae2 0x218444287cf04a2 0x234c00480851116)) (q (w 0x42a786ef0b56 0x225c0204009800a 0x6c403d8069114a 0x203418a886a8023) (w 0x94008883b10da 0x19c01981f50012 0x24a004c5ab0006 0xc62008c2cf188e)))))) (q (q (q (q (q (w 0xce1c686590b3e 0x1409b82450d32 0x8d414a806080cf 0x1bec00281c3048a) (w 0x4403140698a9e 0x205c3f0873e8023 0x1cb413381dc80c7 0x77c39d807c80f7)) (q (w 0x1ec091809b03fe 0xa640b081b100c6 0x35da03dc06700c7 0x91432c8ae90632) (w 0x299203ec005026e 0x223c40b825d0476 0xb72042c1b1108a 0x409b82450066))) (q (q (w 0x4644084033800a 0x1ec41f87cd1102 0x1f401982a3059e 0x8403480670022) (w 0x1bbc0048c470df6 0xc2a780050002 0xf3460d82b680cf 0x1412882330ca6)) (q (w 0x2cb41a7407b8a9e 0x13b427a82bb036e 0x151c41d873510d6 0xa4016812900c6) (w 0x1bbc004806700f6 0x1400080030a9e 0x13bc27a8282805b 0x293c2078aff092a)))) (q (q (q (w 0x20bc412882b05ae 0x13408c407d9066 0x225c126881b1492 0x2140d880491092) (w 0xa4002800104fa 0x25404d404d8006 0x1f144068a1714ca 0x2dc03e804d10ce)) (q (w 0xa42d5827d005a 0x1bbc004806700f6 0x1400080030a9e 0x48c02e8118805b) (w 0x220443088291022 0x76a026c83f0f9a 0x13401682431836 0x16ac13e802900f6))) (q (q (w 0x1400086ef0012 0xb600180670a9e 0x2d1c53b80bf056d 0x147428c8587048a) (w 0x37c616832b179a 0x24033802d0496 0xc2a780050002 0x1400880008013)) (q (w 0x8aa008c0030a9e 0x13dc016c98d0546 0x1e6c3d187af032a 0xa400480110f2e) (w 0xcc36880448023 0x1bec3cd8799083a 0x153c62380090022 0x4600280010006))))) (q (q (q (q (w 0x23a011c3650045 0x311c008802300d2 0xc2a780050002 0x13bc27a82868023) (w 0x176442e88030a8a 0x1e7c3d287a30f5a 0x4400485ab0052 0x110c5f140238006)) (q (w 0x240088023185a 0xc2a780050002 0x9443298ce08013 0x36c39f4011800a) (w 0x20c24b82510f0e 0x219c41783051b2a 0x1400087a9108a 0xa403a87988047))) (q (q (w 0x9fc0ee87448067 0x443d782d301b6 0xcfa008c029000a 0x42c3d5804d842a) (w 0x13dc2ad8b010082 0xa40d8840f0022 0x46c09080fc8023 0x9c407b804f0086)) (q (w 0x94427b8ceb05c2 0x35dc436854b05b6 0x1f14434836b0f3e 0xa4011801110c6) (w 0x2400280010ca6 0x125c73340118006 0x20c3c380db0e7e 0x2114433882f0dfa)))) (q (q (q (w 0x8e01480050f52 0x17632d82811231 0x10c0858051067d 0x1982028c05d09da) (w 0x16202ec4ed09ba 0x150c08d8ab504e2 0x152c027805d0086 0x218c3e288690f8e)) (q (w 0x1764207840d0826 0xca41d3802300a2 0x194c46980290022 0xc00480050002) (w 0x8ac31580a28023 0x223c3eb886709ee 0xb0c01488a7108a 0x140008c17008a))) (q (q (w 0x15ba027c0030022 0x1662078bd113fe 0x16441d88d90411 0x2dbc043804f0066) (w 0x172c627826f03b2 0xa460b80b3008a 0x400882c30006 0x14845e9404f800a)) (q (w 0x12c040873f0326 0x12943c382330202 0x8c041800d0256 0x1ea44228867105e) (w 0xb0c0e8800311a6 0x13c00280310002 0x15fc4c340238022 0x103c02c856f010e))))))) (q (q (q (q (q (q (w 0x15fc53a40318586 0x152c6388bf300ba 0x764011803110d2 0x744161804f1912) (w 0xa400280010022 0x7fc3d140118012 0xcfc167810b0e72 0x8e00280010cda)) (q (w 0x8c1618c4f0c29 0x15ac638857f03b2 0x221c44280d9081e 0x24001801110c2) (w 0x4600280010052 0x8425482df12d5 0x592011c0050002 0x8fc14d83b90426))) (q (q (w 0x21e401182c30976 0x8e002800110ee 0x1c6c1248177004d 0x25ac0dd8a04804f) (w 0x9c009865900be 0x4b402184ed09ee 0x41c0810b0256 0x8d40594013800a)) (q (w 0x1425d83b904f2 0x1400080230026 0x4b400a87a28047 0x9e00280010216) (w 0x1ffc18688e90f9d 0x1400080270702 0x7641298c70804f 0x21c44438885004e)))) (q (q (q (w 0x2400180110046 0x219c042882e8023 0x18a011c01d0f52 0xcc3d7886d00ca) (w 0xc0088023003a 0x2dcc19180c4804f 0x3c10386590cb6 0x13b427b8027148e)) (q (w 0x7400180050002 0x1c008800d0262 0xe5c144403380d6 0x1bc03980330a86) (w 0xce0018011003a 0x3c08180c50cb5 0x13b427b8027148e 0x440068131003a))) (q (q (w 0xcc060801b000e 0x81a006c0050002 0x1b414e82a10592 0xa2429084b30a3e) (w 0x6c0b8800d0a86 0x400380330182 0xc008801d000a 0x81c057897a801b)) (q (w 0xce01c8532801f 0x53c015802f0541 0x2c08180330057 0xd4167801b001e) (w 0x13b427b8027148e 0x7400180050002 0x2400682550022 0xd4167800e804f))))) (q (q (q (q (w 0xbe1648184801f 0x31c43cd821d0f2d 0xce00e8291002e 0x1143cd8a830f31) (w 0x143c03b825b0246 0xcc015801d000a 0xb3c005801b0206 0xbc01a800f0546)) (q (w 0xa24085848d09c6 0x95401380430a8e 0x140008023001a 0x240018011003a) (w 0x2f440ce879e801b 0x6e5f98868801f 0xf543cf40278062 0xa7c0438bd1001e))) (q (q (w 0x74011802703b2 0x185c24686150afe 0x72c16182e504de 0x240028001001a) (w 0x672006c0110006 0x21843d1800f8476 0x220441488111b8e 0x34013c83f0f9a)) (q (w 0x7645b9400d8022 0x1ebc207801718e2 0x229c054886d115a 0xae00e80050002) (w 0x205c6ca808d142d 0xea017c01d0f52 0x6640ce8155010e 0x48c17185ba8063)))) (q (q (q (w 0x13b400e803109c2 0x2fdc0e481cc8067 0x291c0178033006b 0x427684f70056) (w 0x2032017c01d000a 0xe609187b70082 0x1e6c3cb81950059 0x22c015855b0072)) (q (w 0xc004801d0086 0xe2015c00d0022 0xd4016c1231026 0x22c246802b04ee) (w 0x401780430a8e 0x740048003000a 0x3ea015c00d0022 0x14000802b0586))) (q (q (w 0xae001800d0022 0x9942768a470065 0x400487a3004a 0x2184408800d000a) (w 0xac4428011003a 0xce400a400d8006 0xe04003896b0216 0x2592003c0290042)) (q (w 0xdfc085823d00fe 0x1c0e5823f008e 0x217c43d87a115fe 0x5ac02240078052) (w 0x3c418485851632 0x36544538aff092a 0x1f5c43388a5105e 0x60a008c845111e)))))) (q (q (q (q (q (w 0x103c04f84eb155e 0x21b43f1889b15fe 0x15427a84f70d3e 0x6a00ac19d0332) (w 0x7642bf801b881e 0x5448c865b00a2 0x40ce808706f6 0xcfa010c4ed000a)) (q (w 0x134456402583b2 0xa402883288053 0x44010810b09c2 0x3400384f709ea) (w 0x432980030012 0x200c4524011800a 0x6c4020402190ce 0x21ac01282c68053))) (q (q (w 0x842ad802910d2 0x80c18180e4804b 0x44021810b004a 0xc004800d000e) (w 0x4600280010ca6 0x17645fb80510681 0x1c00887a910ba 0x43298003001a)) (q (w 0x26c450a4011800a 0x1e1c1e6857f0792 0x2bfc044865b0a42 0x219c452882f114e) (w 0x2bfa012c1d1108a 0x1254270810900e2 0x5443687e31136 0x15ba00ac4f70d3e)))) (q (q (q (w 0x32242bf81d90036 0x13dc01280150cb6 0x24001800d09da 0x35c296401b83a2) (w 0x127c11288c504e2 0x21a4435854b058e 0x1174010855b0052 0x21a2012c5430a8e)) (q (w 0x7c31188030a96 0xcf431482eb060e 0x42c0128203198e 0x1c00d80430042) (w 0x40018009001a 0x4412b81d1000a 0x96405c8c708023 0x1eb43d585d917a2))) (q (q (w 0x1e7c3cd87a910ba 0x11c08481888037 0x219c0108787092a 0xa0200fc88f0fae) (w 0xc4067865b09c2 0x1400084ed002a 0x4a41d48964802b 0x5402185470216)) (q (w 0x72c11f837f003e 0x6c00880570026 0x340028001000e 0x3222003c0030012) (w 0x15fc19d8657063a 0x31c42b5888b03b2 0x2184438840f0526 0x222c0ec80ce8023))))) (q (q (q (q (w 0x2184207829318e2 0x221444480d90022 0x340038871110e 0x10a003c0090006) (w 0x48c0074011805a 0x1f7c44b88331036 0x3e00e886b1092 0x15ac07e855701ed)) (q (w 0x111c5e8854b013e 0x12540248aaf15de 0x6c457f840f149e 0x15423181828027) (w 0x26c0f386270172 0x152c1798a65142e 0x1f14434880d104a 0x13d4007801310c6))) (q (q (w 0x8c00d801109de 0x740048003001a 0x3e0038027000e 0x229c01882ab0cb5) (w 0x3f438240118116 0x299452281e70132 0x225c40d854b18e2 0x103c0098aef1156)) (q (w 0x13dc27784f50022 0x3c002800109da 0x2400681b10036 0x460018007003a) (w 0x4e021802d0041 0x21a4406805b142d 0x6c009801110ce 0x34002800104fa)))) (q (q (q (w 0x1c00e80090006 0xc2008c00f06ca 0x560918a650192 0x222c3d18a2f09da) (w 0x140008293081e 0x24443800f003a 0x344448003110a 0x218400380111022)) (q (w 0x131c00240038022 0x1c1348018800f 0x1409e82cd028e 0x1e400c40098006) (w 0x3e0018005001b 0x2e0058301181d 0x4bc0d1882318f6 0x66a008c0051482))) (q (q (w 0x14740bb832d010e 0xeac5ae8b8102aa 0x92c6878d61037e 0x44007803d0656) (w 0xa004c0030012 0x131c00c401b9a1e 0x660018011000a 0xdc00c83310875)) (q (w 0x1e2a00cc003059a 0xa8c09489c915aa 0xeac61483e7034e 0xaa200fc003000a) (w 0x11400f800b0a7a 0x64007803d0036 0x28401f854d0022 0x40048003000a))))))))) (q (q (q (w 0xb2c0314009800a 0x35dc6c782dd0d32 0x290409781a318f6 0xc029801d001e) (w 0x2e00280010012 0xcc405082e7002d 0xb3400383ed00c2 0x42a78053003a)) (q (w 0xc004800b000a 0x14520801e800f 0x5434d400f8006 0x4c276801b0a2e) (w 0xfc0078053003a 0x42a7832b0142 0xf40228007000a 0x3e00180090016))) (q (q (w 0x2b5400a8a230ee9 0x3c6558129002e 0xcac050801309da 0x2c01e8045000e) (w 0x14c00e80050002 0x1e004854f0006 0x1c00180d10019 0x44a004c0050002)) (w 0x14000800906ca 0x70006 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h55 h57 h59 h61 h64 h92 h95 h97 h109 h111 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2067758 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4030,(R u1 Z13 1),(R u1 Z13 1)⟩,Z964,(R u98 Z1740 98),Z2878⟩,⟨⟨Z293,(R Z4133 u112 112),Z293,Z293⟩,Z1132,Z1965,(R Z3229 u128 128)⟩,⟨Z486,Z1282,Z2235,Z3773⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z1495 u95 95) u125 125),Z2652,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4050,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),(R u34 Z1801 34),(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185)⟩,⟨⟨Z319,Z4152,Z319,Z319⟩,(R (R Z1181 u95 95) u119 119),Z2029,Z3441⟩,⟨Z530,(R u82 Z1332 82),Z2329,Z3895⟩,⟨Z814,Z1514,Z2691,(R (R Z3970 u79 79) u107 107)⟩⟩,⟨⟨⟨Z147,Z4071,Z147,Z147⟩,Z1052,Z1850,(R Z3015 u121 121)⟩,⟨(R (R Z378 u16 16) u136 136),Z1211,(R u34 Z2122 34),Z3521⟩,⟨Z600,(R (R Z1393 u95 95) u123 123),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3913⟩,⟨(R u18 Z894 18),Z1540,Z2745,Z3988⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4105 u103 103) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),(R u34 Z1918 34),Z3194⟩,⟨Z406,Z1230,Z2179,Z3642⟩,⟨Z630,Z1418,(R u98 (R u82 Z2586 82) 98),Z3933⟩,⟨Z934,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2779,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1751,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨⟨Z302,(R Z4137 u112 112),Z302,Z302⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3321⟩,⟨(R Z510 u66 66),Z1288,Z2242,Z3799⟩,⟨Z713,Z1500,Z2656,Z3956⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4056 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u34 Z1812 34),Z2965⟩,⟨⟨Z329,Z4157,Z329,Z329⟩,Z1189,Z2056,Z3449⟩,⟨Z536,Z1343,Z2344,Z3899⟩,⟨(R (R Z825 u79 79) u112 112),Z1526,Z2699,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,Z1063,(R Z1874 u45 45),Z3091⟩,⟨Z384,Z1215,(R u34 Z2134 34),Z3581⟩,⟨(R Z612 u92 92),Z1399,Z2488,Z3918⟩,⟨(R u82 Z903 82),Z1546,(R (R Z2752 u119 119) u125 125),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4109 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),(R u98 Z1936 98),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z423 1),Z1234,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3666⟩,⟨(R Z644 u45 45),Z1453,Z2604,Z3938⟩,⟨Z938,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2787,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4041 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z974 18),Z1764,Z2904⟩,⟨⟨Z308,Z4142,Z308,Z308⟩,Z1156,Z2014,Z3328⟩,⟨Z517,(R u18 Z1302 18),(R (R Z2270 u107 107) u112 112),Z3816⟩,⟨Z721,Z1504,Z2671,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4060,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u98 Z1827 98),(R u57 Z2971 57)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4163,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1196,(R (R Z2062 u103 103) u112 112),Z3493⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u109 Z2361 109),Z3903⟩,⟨(R u18 (R u1 Z833 1) 18),Z1530,Z2719,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4081 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1070,(R u109 Z1898 109),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z394,Z1222,(R u98 Z2154 98),Z3602⟩,⟨(R Z616 u92 92),Z1403,(R (R Z2539 u97 97) u121 121),Z3922⟩,⟨(R u82 Z910 82),Z1550,Z2757,Z4002⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4115 u107 107) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R u98 Z1943 98),Z3220⟩,⟨(R u65 Z440 65),Z1247,Z2226,Z3701⟩,⟨(R u109 Z653 109),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3942⟩,⟨Z949,(R u34 (R u1 Z1666 1) 34),Z2795,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z985 18),(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z315,Z4146,Z315,Z315⟩,(R Z1176 u95 95),Z2021,Z3385⟩,⟨Z524,(R u82 Z1319 82),(R u111 (R u109 Z2304 109) 111),Z3849⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),Z1509,Z2680,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1044,(R u98 Z1837 98),Z3004⟩,⟨Z363,Z1201,(R Z2086 u45 45),Z3500⟩,⟨(R (R Z590 u16 16) u140 140),Z1381,(R u109 Z2365 109),(R Z3909 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1535,(R (R (R Z2726 u55 55) u61 61) u181 181),Z3984⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4095,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u34 Z1910 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z402,Z1226,(R u98 Z2163 98),Z3635⟩,⟨Z620,Z1411,(R u34 (R u18 Z2560 18) 34),(R Z3928 u103 103)⟩,⟨Z917,Z1617,Z2768,Z4006⟩⟩,⟨⟨⟨Z277,(R Z4119 u107 107),Z277,Z277⟩,(R u82 Z1120 82),(R u98 Z1950 98),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z449 65),Z1262,Z2230,Z3726⟩,⟨Z671,Z1479,(R Z2643 u119 119),Z3946⟩,⟨Z960,(R u98 Z1735 98),Z2805,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4032,(R u1 Z15 1),(R u1 Z15 1)⟩,Z965,(R u98 Z1742 98),(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨⟨(R Z296 u66 66),(R Z4134 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,Z1971,Z3317⟩,⟨Z497,(R Z1283 u121 121),Z2236,Z3774⟩,⟨(R (R Z695 u16 16) u142 142),(R (R Z1496 u95 95) u125 125),Z2653,Z3953⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4051,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),(R u34 Z1802 34),(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185)⟩,⟨⟨Z320,Z4153,Z320,Z320⟩,Z1182,Z2031,Z3445⟩,⟨Z531,(R u82 Z1334 82),Z2341,Z3896⟩,⟨Z815,Z1515,Z2693,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4072,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1053,Z1852,(R Z3016 u121 121)⟩,⟨(R (R Z379 u16 16) u136 136),Z1212,(R u34 Z2125 34),Z3524⟩,⟨Z604,Z1395,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),Z1541,(R (R Z2747 u119 119) u125 125),Z3991⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4106 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1088 18),(R u34 Z1922 34),Z3195⟩,⟨(R u1 Z411 1),Z1231,Z2185,Z3651⟩,⟨Z632,Z1420,(R u98 (R u82 Z2587 82) 98),Z3934⟩,⟨Z935,Z1646,Z2781,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z970,Z1752,Z2897⟩,⟨⟨Z304,(R Z4139 u112 112),Z304,Z304⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3323⟩,⟨Z512,(R u18 Z1290 18),Z2247,Z3800⟩,⟨Z718,Z1501,Z2664,Z3957⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4057,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1025,(R u34 Z1813 34),(R u57 Z2966 57)⟩,⟨⟨Z332,Z4158,Z332,Z332⟩,Z1190,(R (R Z2058 u103 103) u112 112),Z3488⟩,⟨Z541,Z1344,Z2345,Z3900⟩,⟨(R (R Z826 u79 79) u112 112),Z1527,Z2700,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z185,Z4077,Z185,Z185⟩,Z1064,(R Z1877 u45 45),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z386,Z1216,(R u34 Z2135 34),Z3582⟩,⟨Z613,Z1400,(R u57 Z2499 57),(R Z3919 u79 79)⟩,⟨(R u82 Z906 82),Z1547,Z2753,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4110 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),(R u98 Z1937 98),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z424 1),Z1235,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3670⟩,⟨Z650,Z1455,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3939⟩,⟨Z940,(R (R Z1656 u95 95) u128 128),Z2788,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4042,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),Z1766,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z309,Z4143,Z309,Z309⟩,Z1158,Z2016,Z3352⟩,⟨Z518,(R u18 Z1303 18),(R (R Z2271 u107 107) u112 112),Z3817⟩,⟨Z722,Z1506,Z2673,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4061,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u98 Z1828 98),(R u57 Z2972 57)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4164,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1197,Z2064,Z3495⟩,⟨Z565,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u109 Z2362 109),Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),Z1532,(R (R (R Z2721 u55 55) u61 61) u181 181),Z3981⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4085 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1072,(R (R Z1901 u97 97) u103 103),Z3111⟩,⟨Z395,Z1223,(R u98 Z2157 98),Z3613⟩,⟨(R Z617 u92 92),Z1404,Z2541,Z3923⟩,⟨(R u82 Z912 82),Z1551,Z2761,Z4003⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4116 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R u98 Z1944 98),Z3221⟩,⟨(R u65 Z443 65),(R u57 Z1248 57),Z2227,Z3703⟩,⟨(R u109 Z654 109),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2624,Z3943⟩,⟨Z950,(R u34 (R u1 Z1668 1) 34),Z2799,(R Z4022 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z997 82),(R (R (R Z1794 u97 97) u103 103) u107 107),(R Z2911 u128 128)⟩,⟨⟨Z316,Z4149,Z316,Z316⟩,(R (R Z1177 u95 95) u119 119),Z2025,Z3390⟩,⟨Z525,(R u82 Z1322 82),(R u111 (R u109 Z2306 109) 111),Z3854⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z1510,Z2681,(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4067 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R u98 Z1838 98),Z3007⟩,⟨(R (R Z374 u16 16) u136 136),Z1202,(R u109 Z2097 109),Z3505⟩,⟨Z592,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2374,Z3910⟩,⟨(R u82 (R u65 Z862 65) 82),Z1536,Z2732,Z3985⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4099,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u34 Z1911 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z403,Z1227,Z2166,Z3637⟩,⟨Z621,Z1412,(R u34 (R u18 Z2561 18) 34),(R Z3929 u107 107)⟩,⟨Z922,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2773,Z4007⟩⟩,⟨⟨⟨Z282,(R Z4120 u107 107),Z282,Z282⟩,(R u82 Z1121 82),Z1955,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1264,Z2231,Z3745⟩,⟨Z680,Z1481,(R (R Z2645 u119 119) u123 123),Z3947⟩,⟨Z961,(R u98 Z1736 98),Z2859,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4033,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨⟨(R Z298 u66 66),(R Z4135 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1141,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3318⟩,⟨Z498,(R Z1285 u121 121),Z2240,Z3793⟩,⟨Z700,(R (R Z1497 u95 95) u125 125),Z2654,Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4053 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),(R u34 Z1810 34),(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185)⟩,⟨⟨Z322,Z4154,Z322,Z322⟩,Z1184,Z2034,Z3446⟩,⟨Z532,(R Z1337 u92 92),Z2342,(R Z3897 u79 79)⟩,⟨Z817,Z1516,Z2696,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4073,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1057,Z1855,Z3071⟩,⟨Z380,Z1213,(R u34 Z2128 34),Z3525⟩,⟨Z606,Z1397,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3916⟩,⟨(R u82 Z901 82),Z1542,(R (R Z2748 u119 119) u125 125),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4107 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1089 18),(R u34 Z1923 34),Z3196⟩,⟨(R u1 Z417 1),Z1232,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3661⟩,⟨(R Z640 u45 45),Z1447,Z2594,Z3935⟩,⟨Z936,(R (R Z1653 u92 92) u95 95),Z2782,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4038 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z971 18),Z1754,Z2898⟩,⟨⟨Z305,(R Z4140 u112 112),Z305,Z305⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2011,Z3325⟩,⟨Z513,(R u18 Z1293 18),Z2265,Z3810⟩,⟨Z719,Z1502,Z2665,Z3959⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4058,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,(R u34 Z1814 34),(R u57 Z2968 57)⟩,⟨⟨(R Z347 u79 79),Z4160,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1191,(R (R Z2059 u103 103) u112 112),Z3489⟩,⟨Z546,Z1349,Z2348,Z3901⟩,⟨(R (R Z827 u79 79) u112 112),Z1528,Z2707,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4078,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u109 Z1886 109),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z388,Z1217,(R u98 Z2145 98),Z3585⟩,⟨(R Z614 u92 92),Z1401,Z2511,Z3920⟩,⟨(R u82 Z907 82),Z1548,Z2755,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4112 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),(R u98 Z1938 98),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z426 1),Z1236,Z2223,Z3690⟩,⟨(R u109 Z651 109),Z1464,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z3940 u79 79)⟩,⟨Z941,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2793,Z4018⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u18 Z982 18),Z1768,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z310,Z4144,Z310,Z310⟩,Z1161,Z2019,Z3357⟩,⟨Z519,(R u18 Z1305 18),(R (R Z2272 u107 107) u112 112),Z3823⟩,⟨Z723,Z1507,Z2678,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R u98 Z1829 98),Z2991⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4167,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1199,(R u57 Z2067 57),Z3496⟩,⟨(R (R Z587 u16 16) u140 140),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u109 Z2363 109),(R Z3906 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1533,(R (R (R Z2722 u55 55) u61 61) u181 181),Z3982⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4088,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,Z1905,(R (R Z3118 u123 123) u128 128)⟩,⟨Z400,Z1224,(R u98 Z2158 98),Z3632⟩,⟨Z618,Z1406,(R u34 (R u18 Z2551 18) 34),Z3924⟩,⟨(R u82 Z914 82),Z1552,Z2762,Z4004⟩⟩,⟨⟨⟨Z244,(R Z4117 u107 107),Z244,Z244⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z3222⟩,⟨(R u65 Z446 65),(R u57 Z1251 57),Z2228,Z3704⟩,⟨(R u109 Z663 109),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2641 u119 119) u123 123),Z3944⟩,⟨Z951,(R u34 (R u1 Z1669 1) 34),Z2802,(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z999 82),Z1799,(R u57 Z2921 57)⟩,⟨⟨Z317,Z4150,Z317,Z317⟩,(R (R Z1179 u95 95) u119 119),Z2026,Z3417⟩,⟨Z528,(R u82 Z1323 82),(R u111 (R u109 Z2317 109) 111),Z3866⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z1512,Z2682,(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4068 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1048,(R u98 Z1839 98),Z3010⟩,⟨(R (R Z375 u16 16) u136 136),Z1205,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3506⟩,⟨Z595,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2375,Z3911⟩,⟨(R u82 (R u65 Z864 65) 82),Z1538,Z2733,Z3986⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4101,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),(R u34 Z1916 34),(R (R Z3123 u92 92) u128 128)⟩,⟨Z404,Z1228,Z2172,Z3639⟩,⟨Z624,Z1413,(R u98 (R u82 Z2577 82) 98),(R Z3931 u112 112)⟩,⟨Z924,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z2776,Z4008⟩⟩,⟨⟨⟨Z287,(R Z4122 u107 107),Z287,Z287⟩,Z1129,Z1959,(R (R Z3226 u125 125) u128 128)⟩,⟨Z455,Z1267,Z2232,Z3756⟩,⟨Z681,Z1490,(R (R Z2646 u119 119) u123 123),(R Z3949 u103 103)⟩,⟨Z962,(R u98 Z1737 98),Z2872,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4034,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,Z1746,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨⟨Z300,(R Z4136 u112 112),Z300,Z300⟩,(R (R Z1150 u31 31) u151 151),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3319⟩,⟨(R Z509 u66 66),(R Z1286 u121 121),Z2241,Z3794⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),Z2655,Z3955⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4054 u107 107),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1021 u92 92),(R u34 Z1811 34),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185)⟩,⟨⟨Z323,Z4156,Z323,Z323⟩,Z1187,Z2053,Z3447⟩,⟨Z534,Z1341,Z2343,Z3898⟩,⟨Z820,Z1525,Z2697,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z172,Z4074,Z172,Z172⟩,Z1058,Z1868,Z3087⟩,⟨Z383,Z1214,(R u34 Z2132 34),Z3546⟩,⟨Z609,Z1398,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3917⟩,⟨(R u82 Z902 82),Z1545,(R (R Z2750 u119 119) u125 125),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4108 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),(R u98 Z1932 98),Z3197⟩,⟨(R u1 Z421 1),Z1233,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3665⟩,⟨(R Z643 u45 45),Z1452,Z2598,Z3936⟩,⟨Z937,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2783,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4039 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z972 18),Z1763,Z2901⟩,⟨⟨Z307,Z4141,Z307,Z307⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2013,Z3327⟩,⟨Z515,(R u18 Z1299 18),Z2269,Z3813⟩,⟨Z720,Z1503,Z2670,Z3960⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4059,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,(R u98 Z1826 98),(R u57 Z2969 57)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4161,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1192,(R (R Z2061 u103 103) u112 112),Z3491⟩,⟨(R (R Z560 u79 79) u107 107),Z1355,(R Z2354 u45 45),Z3902⟩,⟨Z830,Z1529,Z2710,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z194,(R Z4079 u103 103),Z194,Z194⟩,Z1069,(R u109 Z1887 109),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z393,Z1218,(R u98 Z2151 98),Z3587⟩,⟨(R Z615 u92 92),Z1402,(R (R Z2538 u97 97) u121 121),Z3921⟩,⟨(R u82 Z909 82),Z1549,Z2756,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4113 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R u98 Z1942 98),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R u57 Z1242 57),Z2224,Z3697⟩,⟨Z652,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩,⟨Z948,(R u34 (R u1 Z1663 1) 34),Z2794,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4044,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),Z1769,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z314,Z4145,Z314,Z314⟩,Z1167,Z2020,Z3359⟩,⟨Z522,(R u18 Z1306 18),(R (R Z2274 u107 107) u112 112),Z3848⟩,⟨Z735,Z1508,Z2679,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,(R u98 Z1836 98),Z3003⟩,⟨Z353,Z1200,(R u57 Z2080 57),Z3498⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u109 Z2364 109),(R Z3907 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1534,(R (R (R Z2724 u55 55) u61 61) u181 181),Z3983⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4091,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,(R u34 Z1906 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z401,Z1225,(R u98 Z2160 98),Z3633⟩,⟨Z619,Z1407,(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨(R u82 (R Z916 u66 66) 82),Z1606,Z2767,Z4005⟩⟩,⟨⟨⟨Z275,(R Z4118 u107 107),Z275,Z275⟩,(R u82 Z1119 82),(R u98 Z1949 98),Z3223⟩,⟨(R u65 Z447 65),(R u57 Z1254 57),Z2229,Z3706⟩,⟨(R u109 Z664 109),Z1478,(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z952,(R u34 (R Z1729 u2 2) 34),Z2804,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4049,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R u34 Z1800 34),(R u57 Z2922 57)⟩,⟨⟨Z318,Z4151,Z318,Z318⟩,(R (R Z1180 u95 95) u119 119),Z2028,Z3428⟩,⟨Z529,(R u82 Z1331 82),(R (R u109 Z2327 109) u125 125),Z3868⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),Z1513,Z2690,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z139,(R Z4070 u112 112),Z139,Z139⟩,Z1051,(R u98 Z1841 98),(R Z3013 u121 121)⟩,⟨(R (R Z377 u16 16) u136 136),Z1210,Z2117,Z3517⟩,⟨Z598,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2446,Z3912⟩,⟨(R u82 (R u65 Z866 65) 82),Z1539,Z2736,Z3987⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4103 u103 103) u107 107),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R u34 Z1917 34),Z3177⟩,⟨Z405,Z1229,Z2174,Z3641⟩,⟨Z626,Z1414,(R u98 (R u82 Z2583 82) 98),Z3932⟩,⟨Z926,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2778,Z4009⟩⟩,⟨⟨⟨Z288,(R Z4123 u107 107),Z288,Z288⟩,Z1130,Z1962,(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z484 u2 2),Z1273,Z2233,Z3765⟩,⟨Z691,(R Z1494 u95 95),Z2647,(R Z3950 u107 107)⟩,⟨Z963,(R u98 Z1739 98),Z2875,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
