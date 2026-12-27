import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030849681) (lf 1859683) (lf 141838208024582)) (node (lf 114910844559501) (lf 1116992775226982552) (lf 7449927759) (lf 114910844559501)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 70376663924798) (lf 8117288054694580748428)) (node (lf 15637815465) (lf 132505178546321) (lf 133051376877596) (lf 15637815465))) (node (node (lf 84122371432583) (lf 102816485367955) (lf 127558852591782) (lf 84122371432583)) (node (lf 14161436819) (lf 1126002723126591642) (lf 134706483585203) (lf 14161436819)) (node (lf 4362346521) (lf 5436448843) (lf 3326211) (lf 4362346521)) (node (lf 837765199746654346) (lf 14832836821) (lf 136351656640566) (lf 837765199746654346))) (node (node (lf 86321394720907) (lf 2007221) (lf 495455339820105802) (lf 86321394720907)) (node (lf 100065759912082) (lf 851282596235411612) (lf 134706416484532) (lf 100065759912082)) (node (lf 123708011454609) (lf 114912858300559) (lf 3309941) (lf 123708011454609)) (node (lf 26941189316623) (lf 1117012018828214424) (lf 123159127523406) (lf 26941189316623))) (node (node (lf 113809185431691) (lf 16711606453) (lf 7584194667) (lf 113809185431691)) (node (lf 221195) (lf 12953559201) (lf 16712016089) (lf 221195)) (node (lf 127005875314855) (lf 62128917192781) (lf 102264782405656) (lf 127005875314855)) (node (lf 35737416622125) (lf 1843297) (lf 136354475212896) (lf 35737416622125)))) (node (node (node (lf 9799024774) (lf 106114751733905) (lf 133606435250403) (lf 9799024774)) (node (lf 7674638256168252850316) (lf 279256166205636634) (lf 62129856716849) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 1056881) (lf 8117414157133615890572)) (node (lf 1400875) (lf 1728595) (lf 1425454) (lf 1400875))) (node (node (lf 900812294652502150) (lf 133603213631667) (lf 136905372803303) (lf 900812294652502150)) (node (lf 117108525703317) (lf 4094124077) (lf 1126034063570518194) (lf 117108525703317)) (node (lf 6510092321) (lf 13758980237) (lf 3326245) (lf 6510092321)) (node (lf 12684992683) (lf 14832803989) (lf 126456320278586) (lf 12684992683))) (node (node (lf 95118293082253) (lf 65424633258023) (lf 130307900334283) (lf 95118293082253)) (node (lf 10268893333) (lf 4362592303) (lf 8121147447) (lf 10268893333)) (node (lf 1417385) (lf 122609439695047) (lf 95667175669776) (lf 1417385)) (node (lf 4058562945784431853606) (lf 1810525) (lf 133054732320846) (lf 4058562945784431853606))) (node (node (lf 113811198697611) (lf 12282306713) (lf 132507057627309) (lf 113811198697611)) (node (lf 85772310036618) (lf 1679561) (lf 16846250171) (lf 85772310036618)) (node (lf 127005338427527) (lf 114912858316945) (lf 128653061865496) (lf 127005338427527)) (node (lf 35737416622097) (lf 123710025212121) (lf 131957099724906) (lf 35737416622097)))) (node (node (node (lf 13355786375) (lf 8855301943827497320616) (lf 1892455) (lf 13355786375)) (node (lf 3422773267) (lf 138001394393259) (lf 132506990739664) (lf 3422773267)) (node (lf 34087008124942) (lf 15638012041) (lf 8658034785) (lf 34087008124942)) (node (lf 129204361732267) (lf 14228807826) (lf 131953073193006) (lf 129204361732267))) (node (node (lf 13624254603) (lf 1089971177462849682) (lf 136904835915945) (lf 13624254603)) (node (lf 1237015) (lf 4362575901) (lf 2007157) (lf 1237015)) (node (lf 106113677893785) (lf 15906611405) (lf 3178821) (lf 106113677893785)) (node (lf 11879686285) (lf 66526963769369) (lf 136351925076026) (lf 11879686285))) (node (node (lf 1171471) (lf 531458844581576726) (lf 138004481728683) (lf 1171471)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 2039929) (lf 7969714099905612644488)) (node (lf 1368103) (lf 999913480378728646) (lf 113259361976336) (lf 1368103)) (node (lf 97318524510375) (lf 761885) (lf 1917034) (lf 97318524510375))) (node (node (lf 927837190414786698) (lf 16711688373) (lf 131957301805228) (lf 927837190414786698)) (node (lf 86322065875085) (lf 1630279) (lf 70376529559612) (lf 86322065875085)) (node (lf 1035927981128999046) (lf 132506252353743) (lf 102265050841116) (lf 1035927981128999046)) (node (lf 106114751783085) (lf 123710025179297) (lf 136355683172466) (lf 106114751783085)))) (node (node (node (lf 11208417415) (lf 63225878470707) (lf 127008828350631) (lf 11208417415)) (node (lf 12013723795) (lf 846779546229620890) (lf 1990771) (lf 12013723795)) (node (lf 2214830097) (lf 129206509478091) (lf 8657838145) (lf 2214830097)) (node (lf 102816082649227) (lf 14564368595) (lf 1490998) (lf 102816082649227))) (node (node (lf 11476885643) (lf 12685058227) (lf 1117020816129196200) (lf 11476885643)) (node (lf 100615582834835) (lf 103916399665309) (lf 136905641320661) (lf 100615582834835)) (node (lf 123708011454621) (lf 495439944778072078) (lf 3318163) (lf 123708011454621)) (node (lf 15906218125) (lf 136904298930377) (lf 126456722931776) (lf 15906218125))) (node (node (lf 5301723147) (lf 12282290327) (lf 1062978719843958954) (lf 5301723147)) (node (lf 3959660571) (lf 576496490592567344) (lf 576527280676601944) (lf 3959660571)) (node (lf 100617059377319) (lf 999912930287337614) (lf 131951059927056) (lf 100617059377319)) (node (lf 96768768688270) (lf 123160135106764) (lf 126458870415456) (lf 96768768688270))) (node (node (lf 97316511015053) (lf 16711688345) (lf 7584210991) (lf 97316511015053)) (node (lf 121506572181645) (lf 126457663258823) (lf 1056831) (lf 121506572181645)) (node (lf 11342766217) (lf 123709085556881) (lf 123155772080156) (lf 11342766217)) (node (lf 97318524493969) (lf 1013431976714764448) (lf 97318524493969) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 106114751766673) (lf 63229100089443) (lf 1138823)) (node (lf 6493974569610265067656) (lf 1116998272785121432) (lf 7449927727) (lf 6493974569610265067656)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 2056415) (lf 8117414157133615939732)) (node (lf 1384585) (lf 132506252353681) (lf 136349911810076) (lf 1384585))) (node (node (lf 92919001391241) (lf 133603213615283) (lf 127008761233574) (lf 92919001391241)) (node (lf 86321931657363) (lf 1548349) (lf 138005018599603) (lf 86321931657363)) (node (lf 6509830169) (lf 14027432139) (lf 3350935) (lf 6509830169)) (node (lf 1053937981860438154) (lf 16443449557) (lf 113262180548666) (lf 1053937981860438154))) (node (node (lf 95117487743115) (lf 12685058197) (lf 495455339820105770) (lf 95117487743115)) (node (lf 100065759912070) (lf 864795044384964764) (lf 136355885252788) (lf 100065759912070)) (node (lf 1008894837687255184) (lf 122609573945543) (lf 3187075) (lf 1008894837687255184)) (node (lf 61026184060967) (lf 6174687258) (lf 126457662455886) (lf 61026184060967))) (node (node (lf 96216999387271) (lf 12953510057) (lf 132507057873101) (lf 96216999387271)) (node (lf 483355) (lf 12953460897) (lf 136905574121688) (lf 483355)) (node (lf 127004935774343) (lf 62128917192721) (lf 105563317338136) (lf 127004935774343)) (node (lf 62125695688749) (lf 576514084792107040) (lf 128658296356966) (lf 62125695688749)))) (node (node (node (lf 9597689991) (lf 132504104607913) (lf 15705358563) (lf 9597689991)) (node (lf 7674638256168252850312) (lf 279256166205571098) (lf 132507057856721) (lf 7674638256168252850312)) (node (lf 17593931055118) (lf 15638077641) (lf 1056865) (lf 17593931055118)) (node (lf 32438747488267) (lf 7718199315) (lf 123156980039726) (lf 32438747488267))) (node (node (lf 2885804043) (lf 133602945163411) (lf 132506789404873) (lf 2885804043)) (node (lf 810733705035423890) (lf 4094124061) (lf 1126034063570387122) (lf 810733705035423890)) (node (lf 53330676293661) (lf 14832771277) (lf 3162419) (lf 53330676293661)) (node (lf 11611234445) (lf 16443416725) (lf 128655343566906) (lf 11611234445))) (node (node (lf 112710479126669) (lf 65424633258007) (lf 130307900334251) (lf 112710479126669)) (node (lf 119307280490633) (lf 532543) (lf 7986896999) (lf 119307280490633)) (node (lf 1482921) (lf 113813078204559) (lf 100065222246416) (lf 1482921)) (node (lf 4058562945784431853582) (lf 794717) (lf 136353267253326) (lf 4058562945784431853582))) (node (node (lf 113811198697607) (lf 16711606441) (lf 131957302051020) (lf 113811198697607)) (node (lf 102264984453258) (lf 1745097) (lf 138004951548090) (lf 102264984453258)) (node (lf 127005875298439) (lf 123709085573321) (lf 133051108442136) (lf 127005875298439)) (node (lf 62126769446959) (lf 123710025212113) (lf 133056611369066) (lf 62126769446959)))) (node (node (node (lf 10134610055) (lf 1466419) (lf 4353927054535982596134) (lf 10134610055)) (node (lf 10403094675) (lf 102816351084699) (lf 132506990739632) (lf 10403094675)) (node (lf 34086605471758) (lf 8560262142083443769480) (lf 8658034753) (lf 34086605471758)) (node (lf 102815948431499) (lf 16242073746) (lf 102266795671606) (lf 102815948431499))) (node (node (lf 10403045515) (lf 1089973376486105234) (lf 136905372803273) (lf 10403045515)) (node (lf 3691192343) (lf 106115557187765) (lf 8121131123) (lf 3691192343)) (node (lf 123705863938201) (lf 14832738445) (lf 3293509) (lf 123705863938201)) (node (lf 15906250925) (lf 136904298930389) (lf 113262583201856) (lf 15906250925))) (node (node (lf 3154255887) (lf 531458844581478422) (lf 129207851638955) (lf 3154255887)) (node (lf 1269787) (lf 516151) (lf 4722911483303528562776) (lf 1269787)) (node (lf 30239724216359) (lf 936862535504150670) (lf 1179664) (lf 30239724216359)) (node (lf 97318524510351) (lf 6510321693) (lf 1966192) (lf 97318524510351))) (node (node (lf 927837190414786694) (lf 16711590041) (lf 7584211051) (lf 927837190414786694)) (node (lf 121506572230805) (lf 127007486189767) (lf 70375992688700) (lf 121506572230805)) (node (lf 1384489) (lf 123709085573265) (lf 105563585773596) (lf 1384489)) (node (lf 97318524526737) (lf 123710025113761) (lf 97318524526737) (lf 97318524526737)))) (node (node (node (lf 13355901063) (lf 11289920815357093109778) (lf 127558852821190) (lf 13355901063)) (node (lf 14161207443) (lf 1126003273486450858) (lf 64329148424243) (lf 14161207443)) (node (lf 4362346525) (lf 129206509461643) (lf 3162371) (lf 4362346525)) (node (lf 129205167055019) (lf 14832804051) (lf 123157516910646) (lf 129205167055019))) (node (node (lf 13624369291) (lf 12148170901) (lf 1117024664621220008) (lf 13624369291)) (node (lf 100615582834823) (lf 103916399599773) (lf 136905641320629) (lf 100615582834823)) (node (lf 106113677861009) (lf 495439944778039310) (lf 3260771) (lf 106113677861009)) (node (lf 8707709976289488486540) (lf 123709622395033) (lf 131954281152576) (lf 8707709976289488486540))) (node (node (lf 3154239495) (lf 100617260679318) (lf 1126029664986939562) (lf 3154239495)) (node (lf 3959644179) (lf 576496490592567328) (lf 136905641238745) (lf 3959644179)) (node (lf 96218610196615) (lf 1712209) (lf 136349106503696) (lf 96218610196615)) (node (lf 96768768655502) (lf 121510263619740) (lf 128657893703776) (lf 96768768655502))) (node (node (lf 114908697059469) (lf 16711491737) (lf 7449960551) (lf 114908697059469)) (node (lf 121508719730837) (lf 113263121064070) (lf 974959) (lf 121508719730837)) (node (lf 15637749927) (lf 132505178579089) (lf 126454307012636) (lf 15637749927)) (node (lf 132503030849705) (lf 1013431976714698912) (lf 132503030849705) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 194620672491619) (lf 1204359)) (node (lf 7674566190327676371080) (lf 1531963) (lf 7449731119) (lf 7674566190327676371080)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 2048222) (lf 8117414157133615939724)) (node (lf 1908905) (lf 8265082710607389065360) (lf 100067235512366) (lf 1908905))) (node (node (lf 110511187435657) (lf 133602810945683) (lf 1908841) (lf 110511187435657)) (node (lf 99516339626131) (lf 4362575931) (lf 133605898215603) (lf 99516339626131)) (node (lf 4362346513) (lf 14832738507) (lf 3178789) (lf 4362346513)) (node (lf 1053944578930204810) (lf 14564368533) (lf 1523770) (lf 1053944578930204810))) (node (node (lf 95118293049483) (lf 16443220149) (lf 495455339819909162) (lf 95118293049483)) (node (lf 1253401) (lf 4362592315) (lf 8121147507) (lf 1253401)) (node (lf 1008911880453062808) (lf 114912858267791) (lf 83572547584016) (lf 1008911880453062808)) (node (lf 61026049810471) (lf 6174621722) (lf 128656685744206) (lf 61026049810471))) (node (node (lf 113809185431687) (lf 12953510041) (lf 132507057873069) (lf 113809185431687)) (node (lf 102814874558611) (lf 106115489988768) (lf 16846315755) (lf 102814874558611)) (node (lf 100617059360903) (lf 123709085573325) (lf 1245208) (lf 100617059360903)) (node (lf 35737416622121) (lf 576514084792041504) (lf 131956831289446) (lf 35737416622121)))) (node (node (node (lf 10134560903) (lf 132503030800529) (lf 16242229475) (lf 10134560903)) (node (lf 7674638256168252833928) (lf 279255615845777434) (lf 132507057856689) (lf 7674638256168252833928)) (node (lf 34087008157718) (lf 14027399305) (lf 1056833) (lf 34087008157718)) (node (lf 58827831894059) (lf 1522279351851835410) (lf 126455514972206) (lf 58827831894059))) (node (node (lf 9597722763) (lf 133603213598867) (lf 132506789404841) (lf 9597722763)) (node (lf 954862087250813074) (lf 4362575925) (lf 1099011914909499570) (lf 954862087250813074)) (node (lf 53330676293657) (lf 15906513101) (lf 3277107) (lf 53330676293657)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 131953878499386) (lf 15906218155))) (node (node (lf 918820095555379338) (lf 279253416822489110) (lf 138004616011947) (lf 918820095555379338)) (node (lf 14563877013) (lf 4228341807) (lf 7986896951) (lf 14563877013)) (node (lf 1482925) (lf 122609439694991) (lf 102264245534736) (lf 1482925)) (node (lf 4058562945784431820814) (lf 6510321693) (lf 1835104) (lf 4058562945784431820814))) (node (node (lf 783705509597364358) (lf 16711606425) (lf 131957302050988) (lf 783705509597364358)) (node (lf 1286173) (lf 1745101) (lf 70376529690716) (lf 1286173)) (node (lf 819750800968704134) (lf 132505178595529) (lf 136349643374616) (lf 819750800968704134)) (node (lf 62125695688721) (lf 123710025212065) (lf 136355146301546) (lf 62125695688721)))) (node (node (node (lf 11208351879) (lf 32439284441139) (lf 128108608643239) (lf 11208351879)) (node (lf 14161191059) (lf 138001260109995) (lf 132506990543024) (lf 14161191059)) (node (lf 1318945) (lf 1663051) (lf 8657969249) (lf 1318945)) (node (lf 129205167038635) (lf 5973385299) (lf 105565330604086) (lf 129205167038635))) (node (node (lf 11476787339) (lf 7852236853) (lf 136905372803241) (lf 11476787339)) (node (lf 3691175955) (lf 106115557187757) (lf 8121131061) (lf 3691175955)) (node (lf 106113677893777) (lf 15906480269) (lf 3342661) (lf 106113677893777)) (node (lf 12684992653) (lf 123709622493337) (lf 1572928) (lf 12684992653))) (node (node (lf 5301739535) (lf 12282388647) (lf 1126029664987136202) (lf 5301739535)) (node (lf 3959660571) (lf 516143) (lf 576527280676700264) (lf 3959660571)) (node (lf 30239724199943) (lf 999913480378728590) (lf 123154966773776) (lf 30239724199943)) (node (lf 96218744414351) (lf 123709890928797) (lf 1982578) (lf 96218744414351))) (node (node (lf 927837190347636870) (lf 12953395353) (lf 7584211047) (lf 927837190347636870)) (node (lf 103914386186381) (lf 113812943986823) (lf 1056887) (lf 103914386186381)) (node (lf 11879653543) (lf 132505178595473) (lf 113260167282716) (lf 11879653543)) (node (lf 132503030849709) (lf 123709622460577) (lf 132503030849709) (lf 132503030849709)))) (node (node (node (lf 13356032135) (lf 102816619602099) (lf 127558852821158) (lf 13356032135)) (node (lf 12013756563) (lf 1126003273486450842) (lf 531488535422451762) (lf 12013756563)) (node (lf 6509830173) (lf 113263389532298) (lf 3187075) (lf 6509830173)) (node (lf 129204361715851) (lf 16443416787) (lf 128655075131446) (lf 129204361715851))) (node (node (lf 13624500363) (lf 16443154611) (lf 1925227) (lf 13624500363)) (node (lf 819738705199775878) (lf 106115557138589) (lf 134706483601589) (lf 819738705199775878)) (node (lf 123705863905425) (lf 114912858300615) (lf 3342691) (lf 123705863905425)) (node (lf 1433647) (lf 136904298930329) (lf 133053792796736) (lf 1433647))) (node (node (lf 5301985295) (lf 12953510069) (lf 1126029114627145898) (lf 5301985295)) (node (lf 221203) (lf 4722659250934311682080) (lf 16712114409) (lf 221203)) (node (lf 127005338443943) (lf 62128917192783) (lf 85772107743256) (lf 127005338443943)) (node (lf 96218677297294) (lf 15101321423) (lf 131956428636256) (lf 96218677297294))) (node (node (lf 114908697059465) (lf 864791196094234776) (lf 7449960527) (lf 114908697059465)) (node (lf 121508719730829) (lf 126457260597382) (lf 974911) (lf 121508719730829)) (node (lf 1450153) (lf 132506252353737) (lf 128653330300956) (lf 1450153)) (node (lf 106114751783057) (lf 1013431976446263456) (lf 106114751783057) (lf 106114751783057))))) (node (node (node (node (lf 1204363) (lf 132503030833297) (lf 194621209395299) (lf 1204363)) (node (lf 7674638247921714299016) (lf 279256166205636650) (lf 1974385) (lf 7674638247921714299016)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 1056889) (lf 8117414155484147122316)) (node (lf 15637749897) (lf 8855378520966094717072) (lf 105564793733166) (lf 15637749897))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 66528037642343) (lf 900812294115631238)) (node (lf 99516339658901) (lf 4094124085) (lf 1126034063570518226) (lf 99516339658901)) (node (lf 6509830161) (lf 15906480331) (lf 3309861) (lf 6509830161)) (node (lf 11879686315) (lf 16443482325) (lf 123157785346106) (lf 11879686315))) (node (node (lf 112711552835723) (lf 30239992635415) (lf 138004616012003) (lf 112711552835723)) (node (lf 84122774184073) (lf 4362592311) (lf 8121147495) (lf 84122774184073)) (node (lf 160532187676712) (lf 122609573945487) (lf 85771570872336) (lf 160532187676712)) (node (lf 2287612463763440320526) (lf 5503533082) (lf 131955220676686) (lf 2287612463763440320526))) (node (node (lf 113811198713999) (lf 16711688375) (lf 130307900154029) (lf 113811198713999)) (node (lf 102814874558603) (lf 178126521466952) (lf 16846315707) (lf 102814874558603)) (node (lf 127005875364007) (lf 132505178595533) (lf 123155503644696) (lf 127005875364007)) (node (lf 62125695688745) (lf 576514084523606048) (lf 133056342933606) (lf 62125695688745)))) (node (node (node (lf 11208302727) (lf 132504104607889) (lf 16242262243) (lf 11208302727)) (node (lf 3422740499) (lf 103916399648923) (lf 132506789224625) (lf 3422740499)) (node (lf 34087008157710) (lf 15638143177) (lf 8658034801) (lf 34087008157710)) (node (lf 102816082665643) (lf 133604958691475) (lf 128654538260526) (lf 102816082665643))) (node (node (lf 11476770955) (lf 837769598330101906) (lf 136904835915977) (lf 11476770955)) (node (lf 954862087519248530) (lf 4362575917) (lf 1126033512673722546) (lf 954862087519248530)) (node (lf 88521223381137) (lf 14027432077) (lf 3350935) (lf 88521223381137)) (node (lf 12685025453) (lf 1777753) (lf 133053390143546) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 531458844581576742) (lf 130307900137643) (lf 918828891648401546)) (node (lf 14563877001) (lf 516155) (lf 7986798647) (lf 14563877001)) (node (lf 12081004712) (lf 122609439662223) (lf 105562780467216) (lf 12081004712)) (node (lf 4058562945234340462606) (lf 761941) (lf 1884262) (lf 4058562945234340462606))) (node (node (lf 927820697673220230) (lf 12953493657) (lf 130307833036972) (lf 927820697673220230)) (node (lf 103914654638235) (lf 14228750536) (lf 70376529690684) (lf 103914654638235)) (node (lf 1035923583082487942) (lf 114912858284177) (lf 100066027552796) (lf 1035923583082487942)) (node (lf 62126769446929) (lf 123710025179345) (lf 136355548954736) (lf 62126769446929)))) (node (node (node (lf 13355835527) (lf 32439284424723) (lf 128108608413863) (lf 13355835527)) (node (lf 10403111059) (lf 138001260044443) (lf 132506722107568) (lf 10403111059)) (node (lf 2214830105) (lf 7181295691) (lf 8657969217) (lf 2214830105)) (node (lf 129204227498123) (lf 7852466261) (lf 113261912113206) (lf 129204227498123))) (node (node (lf 13624270987) (lf 1482931) (lf 1080992019110232232) (lf 13624270987)) (node (lf 3691175943) (lf 106115557187741) (lf 13724918087124272185396) (lf 3691175943)) (node (lf 123705863938193) (lf 1695823) (lf 3342675) (lf 123705863938193)) (node (lf 15906349229) (lf 136903762026649) (lf 123158187999296) (lf 15906349229))) (node (node (lf 3154239499) (lf 12282388631) (lf 1126029664987136170) (lf 3154239499)) (node (lf 237595) (lf 1581121) (lf 576527280676700248) (lf 237595)) (node (lf 56628540203047) (lf 999913480378695822) (lf 126453501706256) (lf 56628540203047)) (node (lf 96768768688294) (lf 123709890863261) (lf 2031736) (lf 96768768688294))) (node (node (lf 79724190736521) (lf 16711688361) (lf 7584211023) (lf 79724190736521)) (node (lf 121506572230797) (lf 127007486173319) (lf 1056879) (lf 121506572230797)) (node (lf 1384615) (lf 132506252353741) (lf 1277980) (lf 1384615)) (node (lf 106114751783081) (lf 1013431976714764496) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 7305658333200028598407) (lf 133602945179827) (lf 1044962122311188646) (lf 7305658333200028598407)) (node (lf 14161240211) (lf 1126003273486385306) (lf 134706483716275) (lf 14161240211)) (node (lf 2214797329) (lf 128656552321162) (lf 3293443) (lf 2214797329)) (node (lf 129205167022219) (lf 14295916693) (lf 133053121708086) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 1548469) (lf 61030076604459) (lf 7453250302387237781643)) (node (lf 83573018345606) (lf 106115557073053) (lf 136905641074869) (lf 83573018345606)) (node (lf 123708011454617) (lf 122609573945547) (lf 3285391) (lf 123708011454617)) (node (lf 26941189349391) (lf 136903761928345) (lf 1687630) (lf 26941189349391))) (node (node (lf 96216999387275) (lf 12282405017) (lf 1941613) (lf 96216999387275)) (node (lf 3959644171) (lf 576496490592469024) (lf 16712114393) (lf 3959644171)) (node (lf 100616656707719) (lf 53331750412305) (lf 100065759117336) (lf 100616656707719)) (node (lf 1450033) (lf 15034212558) (lf 133055940280416) (lf 1450033))) (node (node (lf 114909770817679) (lf 1116998272919437480) (lf 7449960495) (lf 114909770817679)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 909375) (lf 6936696433977169445004)) (node (lf 11879653513) (lf 123709085524113) (lf 131951865233436) (lf 11879653513)) (node (lf 132504104607919) (lf 1013430876934635680) (lf 132504104607919) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ce0f681ef0b0d 0x17cc2a481eb0a9d 0x11d423b85c28a93 0x17d618482ee8be7) (w 0x16362f284790b19 0x163423a84830b21 0x17de0f482de8b1b 0xd522fcc0e30219)) (q (w 0x102420d45fb86d2 0x17fe09483e68bfb 0x1402300c2cb0221 0x5ec21d460388ea) (w 0xda41b782ee8c0b 0xdbe0cd81dc86d3 0xf9a303c1570391 0x34c14f460986b6))) (q (q (w 0x18360f582de8c17 0x173a2cac2d30b29 0x11ec2f2460f898e 0x183c2eb461188e6) (w 0x1856071810e8c27 0x185e2eb84c90b31 0x155230cc18d0395 0x2230dc129024a)) (q (w 0x150c295461d845a 0xc1420b84388a57 0x188615282d88c3f 0xa2311c2410985) (w 0xdc22d400f801e 0x2cc088462583b2 0x8ba313c2d30246 0xa9416d4629846e)))) (q (q (q (w 0x1072315c50b0252 0x9bc0a7462d82ce 0x18c61b883fc8c5f 0xff2319c2c505b9) (w 0x9d4317463586fa 0x18e61b282ee8c6f 0x96a31dc1f105c9 0x7dc0a7463d82ce)) (q (w 0x6bc2d285890566 0x190615a86368c7f 0x14a2298c53105cd 0x772291c1470a46) (w 0x95400485298066 0x63c14f829b013a 0xa7401c829a8c87 0x191e0cd81d68c8b))) (q (q (w 0x1412324c40908ad 0x10a42e7464b87ba 0x141c2f0464d8ba6 0x14542f0464f8a16) (w 0x10b421046518a1e 0x814172465382ba 0xea407d80ae8cab 0xdc03640af8486)) (q (w 0x772036c35706a2 0xb542c340fb82ce 0x6b40eb42438596 0xea61b881f5092a) (w 0x140c0cc8529053d 0x16fc24085ce8a53 0x1a40cc81d88b0f 0x196616a81cc8caf))))) (q (q (q (q (w 0x1254249830b0871 0x11ec23a85e88cb7 0x5640fb81da8cbb 0x198626585d48cbf) (w 0x19442ee85110bdd 0xacc10e829a8ca3 0xc2418784968cc7 0x17a423f85908ccb)) (q (w 0x11e4239858e8ccf 0x116c207458f8cce 0x11fc2ed46678076 0xf442bc458b8b16) (w 0x6a40db845a8cd3 0x19b619684708cd7 0xd5a337c4b309ad 0xac416d467185ee))) (q (q (w 0xaac0c6828a8ce7 0x5240a682808ceb 0x19e610c82888cef 0x11ba33dc4610885) (w 0x19f624b8493065a 0xb0224ec2190939 0x8fc14e467f847e 0x150c28d4681846e)) (q (w 0x150e0a380010a4a 0x2341c42509a9 0x110a28dc51d0a36 0x118427944038806) (w 0x1a1625884ee8a3b 0xa2a343c219050d 0x692344c1d90312 0x77c16e468b834e)))) (q (q (q (w 0x1a3e15182da8d1b 0xbba348c1df05bd 0xec22e469386da 0x117c27746958072) (w 0x1a6622f84f28d2f 0x1a6e01a803708b9 0x93a0e6c1570399 0x2cc128469d8432)) (q (w 0x1a8610c82508d3f 0x1a8e0d481af03b1 0xb72352c17503b1 0xdc41fb42dd8546) (w 0x1aa621284d88d4f 0x7ac2c881e90ab1 0x5dc0b74559837a 0x1aae1d082ee8b23))) (q (q (w 0x124424a81810871 0x1abe1dc82ee8d5b 0x1302358c1490505 0x1352359c4e30482) (w 0x61421b46b58966 0xdac31c46b789c6 0x1ae61b883508c73 0xb9235dc59104b5)) (q (w 0x85c2a146bd847e 0xdf41774543842a 0x1afe114825a86fb 0xf041fe832b07f1) (w 0xa82360c2e905da 0x3642bb46c38452 0x1b1e1b183e68d8b 0x138a1d3c3a7094d)))))) (q (q (q (q (q (w 0x8a425746c9830a 0xa9414446cb89ce 0x131428046cd859e 0x1b4628585008d9f) (w 0x1b4e18583010841 0x11ba339c50d0ce5 0x145c28046d58662 0x1b6610584928daf)) (q (w 0x1ae236dc4610881 0xc1c01446b987ba 0x10a424b43078022 0x38c167810c8dbb) (w 0x1b8607183c48dbf 0x1b8e1dd83b505dd 0xdf2357c3b30d5d 0x35c1e2437d86ee))) (q (q (w 0x6cc36a46e5862e 0xa6a373c4970922 0x43a374c23d048a 0xec426c46eb80aa) (w 0x1bb6273850489b3 0x1bbe2a281190ab9 0x234044800b0051 0x1bc61e583c48017)) (q (w 0x1b2352c6a503b9 0x12a2036c357002a 0x8f426146f38452 0x43237ac4a7095e) (w 0x15408846f781ae 0x1bee1e583e28df3 0x58437ec42d0839 0xd7e1af83e68dff)))) (q (q (q (w 0x1402380c4810a01 0x6b40d0470385a6 0x14d629a82e68e0b 0x1bf22c2c2d30b09) (w 0x58e0a7847102c6 0x1a7a383c4e50a09 0xd6c1f2469f85a6 0x1c2e24584e28e13)) (q (w 0x1872128c2d304a1 0x1c0d0470d833e 0x1c4606c82888e1f 0x38c36647138556) (w 0xd5400b83508d9b 0x1c5e1a882fd0e2b 0x1c66211801b04b5 0x10c438dc1770839))) (q (q (w 0x107400e82fa8e3b 0x108a390c41b0e3f 0x1814211472385ee 0x38c14546058836) (w 0x1c9e21484e28e4b 0x1c5a394c0b30219 0x1cae17786390632 0x134a173c53305cd)) (q (w 0x109e21384c70a1e 0x1252299c50f0a01 0x15419c472d86f6 0x1cc6138814e8e5f) (w 0xf8a399c3cb07c9 0xf418e4735875e 0xa1a39bc45708aa 0xe841fe47398426))))) (q (q (q (q (w 0xf74353473b87f6 0x1cf621484908d4f 0xa8239fc5090a01 0x5e4007474181a6) (w 0x5e62728648801f 0x18822ffc5190bfd 0x145436342c5858a 0x18ae165862a8c43)) (q (w 0x1b7a324c51907c5 0x147c00046c7823e 0x629080008a3f 0x51a290c525028d) (w 0x14fc29d41478a4e 0x147e29c851e8a4b 0x2173c53905cd 0x5ec30f40018a5e))) (q (q (w 0xb1628682c48a4f 0x199a166c2cd0ce9 0x142c37d452f8072 0x14ee05083908a73) (w 0x125229fc47b0a01 0xe40d1461f8662 0x18ce15286328ccf 0xe9a33ac0e30511)) (q (w 0xe7425743a78736 0xdc18f439d8952 0x11ba3a1c35706a2 0x1d1624884970366) (w 0xb923a3c4b90e4d 0xf443724749857e 0x1d2e04d83908dcb 0xf5c1bc813707f5)))) (q (q (q (w 0x1d3e34884948e9b 0x12aa381c4c90e05 0xc5c39747518712 0x1d4e028810e8e5f) (w 0x125a3aac4290dcd 0x1d1a346c4290d1a 0xfac28247478766 0x126e24d83c28eaf)) (q (w 0x9c43acc277029d 0x13cc22f84948eb7 0x13c424d87128ebb 0x1d7e101814e8937) (w 0x1d8622e81ad08e1 0x223b1c4770a01 0x12cc2134765802a 0x42e06b810a8ecf))) (q (q (w 0x1da610282b505c9 0x124a3b5c4290e41 0x36424d476d88ca 0xfb4282449b87a2) (w 0x41404980ac87db 0x12cc276476f8212 0x1dce1c483c28ee3 0x12423bac20f05c9)) (q (w 0x1bd23bbc3050602 0x115237ac4e50812 0x4a416d47798812 0x108c182841c8ef7) (w 0x1dfe073829e8efb 0x14123c0c37d07f5 0x10ac3a2478389d2 0xc5c19c478585d2))))))) (q (q (q (q (q (q (w 0x1a36384868c8f0f 0x5b23c4c35d07c9 0x1e2e20e841b003a 0x8ce12d82370465) (w 0xbba3c6c46308a9 0xc0c390478f8866 0xedc17747918836 0xcac2fa43b7877e)) (q (w 0x10cc35943bf8742 0x118c24845f585d6 0xa7c04e82308f27 0xc2c35947958536) (w 0x89c12d479785d6 0xae410e829c8f33 0x10dc0a584c08f37 0x1e4e1be87928983))) (q (q (w 0x1bc23cec71d0f15 0x2c4086479f81c6 0x1e8e114829c8f43 0x1e9625d82230955) (w 0x12a23d3c0490105 0x126a29dc4a70a76 0xc64177449b8556 0x10d4214816e8f53)) (q (w 0x1194103849482df 0x1eb604c829c8f57 0x1e323d7c03506a9 0x12cc278478d8632) (w 0x1ece1c782ee8f63 0xb9e1738541096d 0xb9a25bc3250d55 0x129a11ac235072e)))) (q (q (q (w 0x8d427642e78972 0xc642fd423589e6 0xe5e19384908633 0xb922a0c3670d25) (w 0x17ee1028495036e 0x1b621cbc3970e89 0xc143a24693885a 0xdb417484e50e86)) (q (w 0x1aae0b5872286db 0x1b660b582f70841 0xf123a2c3030e85 0xb8c24a47b5879a) (w 0x1ee617184968f6f 0x104a3ddc097017d 0x33408447bd8802 0x13f427c866e8f7f))) (q (q (w 0x1f0e20486048f83 0xa823e2c3d30c91 0x102422e47c78336 0x1f2e0fe81da8f93) (w 0x14823e6c2ad05b5 0x147a3e7c1e103ca 0xbba06ec0dd01c2 0x51a070c3d707aa)) (q (w 0xa7a0f0c1e103ca 0x9d40a741e58572 0xe8c1cc84a68fa3 0x1f4e1d786fa8747) (w 0xa7a3eac06303b5 0x7a431947d78336 0x1f6e20483a28fb3 0xe423eec1f503b1))))) (q (q (q (q (w 0x5c40ee47df8732 0x1a2c0ee46a58d4a 0x6940eb468b83b6 0xecc3c986ae8fc3) (w 0x1f9610081da8fc7 0x1d2a3f3c15d0839 0xc8c18f474b8732 0x115c193831c8fd3)) (q (w 0x80c3a447eb88ba 0x1fb6116829c8e93 0x40a3f7c74d0dc5 0xaf40a747f181ca) (w 0x1fc23fac2bf0fe7 0x24c08447f1814a 0x5ec0b84093820a 0x1de420487608fef))) (q (q (w 0x88c25d84a88ec3 0x1fee0ae81d68ff3 0x1ff615a82b3029d 0x1ffe14f809d0535) (w 0x43a06cc0d90599 0x130435b480181ae 0x7d432d44c18d66 0xc8c1c248038292)) (q (w 0x6bc11c82c2900b 0x202604c8008900f 0x12bc253823d045d 0xd5e3f483569017) (w 0x5b23f4c4290fed 0x5b620d842302f6 0x1c1622e870508a9 0x203600a80170845)))) (q (q (q (w 0x1072407c66505dd 0x6ec0a748118852 0x115c193845c9027 0x205e1d1853a902b) (w 0x154602e80530aa1 0x3a240cc05d0221 0x49c2a7481b8212 0x119422b481d8b6e)) (q (w 0x192c37885cc903f 0xa7c069803b063a 0x115c0db845d062a 0x8dc0a78195102a) (w 0x12a405086290d92 0x2072378c4a7102e 0x1742d9461b8c36 0x20760f8814e902f))) (q (q (w 0x6a40d2482183ee 0xcc3b2482383ae 0x16623b2c1d903ae 0x209e132882585a6) (w 0x164e16982cf0b25 0x20723dac3170f69 0x161240ec27504de 0x139c118458585aa)) (q (w 0x1d92414c29f0532 0x63c415c29f0ffe 0x16561658594905b 0x22417c18f029d) (w 0x95414c483180d2 0xb2c2da483383ae 0x188a413c827106b 0xa7241bc4a9073a)))))) (q (q (q (q (q (w 0x7a41cc2a10352 0x1df417d483b85ee 0x20fe0db829a907b 0xa6a420c4090845) (w 0x5dc0eb4843847e 0xe6c1c8484582fa 0x1a2a423c4ab0737 0x210a345c1dd0322)) (q (w 0xdf424b4843846e 0x168c27c835e9093 0x212e27487ea86bf 0x1f023f6c4e70fd9) (w 0x8c415047c18762 0x213e27481a2909b 0x2146282829703b9 0x13a1b1c3630e65))) (q (q (w 0x66c42548538666 0x21560cd845c9097 0x11123a8c4b10ea1 0x21140a74857862e) (w 0x19a61e5866890b3 0x12aa42dc4010885 0x21763f684e7013e 0x75c42fc19b0cf9)) (q (w 0xde41bf82ee90c3 0x4c00c81da90c7 0x1164272840c90cb 0x64440f486788b6) (w 0xbac1be878490d3 0x21ae1ce82ee8f0b 0xfda436c4290925 0xe04177486f86fa)))) (q (q (q (w 0xc3c18185fc90e3 0x21ce218841c861f 0xe4243ac43b0f15 0x1bc243bc2fb000a) (w 0x1df243cc4a9043e 0x10ac177487b84aa 0x10bc177487d88c6 0xdcc033835490ff)) (q (w 0xc943a1488187ba 0x1c5e281871705fa 0x1592441c30b0875 0xe1a442c5cd0762) (w 0x175a443c2eb05da 0xd40eb4889910a 0x75c0b3865a9117 0x22360a481a9036e))) (q (q (w 0x76a312c19d0c49 0x1b8c31a488b9116 0xe0c2a8463585d2 0x1394378488f86e2) (w 0x6040bd81da8de3 0x224e21a867c9123 0x20ca394c1170e51 0x98c12e814f031e)) (q (w 0x22560ae814e9067 0x66440448978816 0x53a404c29d053e 0x15c0004899840a) (w 0x11fc30c45358a6a 0x1de627287788c33 0x18ca3edc4e50fb5 0xae43f846338a1a))))) (q (q (q (q (w 0x1fe627387f88fe3 0x14723d8c5070f61 0x6443ee451d8a12 0x1f3628387cc9137) (w 0x1e221b6c50306d9 0x13943b045158a2a 0x4ae09587c48ec3 0x1b3a3c4c1491125)) (q (w 0xf7439547c58a0e 0x224e28684f08e57 0xb7a44ec51105b5 0x11f43c342c7858e) (w 0x2286239873e913f 0x1402451c2c90c19 0x144c3a748a58a0e 0x1c40018072914f))) (q (q (w 0x30400280c280e3 0x306167861480e7 0x1f62061c22d10b9 0x4b444e46158a1a) (w 0x1c0e28387028fb3 0x1a3242ec5171145 0x130c254468d8a32 0x594119489d873a)) (q (w 0xac444948a38b26 0x17f4204871e9127 0x7420b87f68e3f 0x12540db814e9153) (w 0xdb61b684a89157 0x98c456c25d029d 0x22c6174846e915f 0x196a459c3230639)))) (q (q (q (w 0x197c0ec81ad04ce 0x108a32fc1db02ce 0x125420788b5868a 0x96c0c881ad0456) (w 0x196a45bc16703ae 0x10e245cc16702b2 0x27c25748b19162 0x22f6228840e9177)) (q (w 0x22fe20e877d0875 0x68225bc4b707f5 0x230622b8455007a 0x1de401e81a70341) (w 0xeac05648c382f2 0x115c40a8470815b 0x231e12e8820918b 0x175241ec83d0845))) (q (q (w 0xfcc28248c98966 0x19dc3f481d69197 0x25c07447e9831e 0x7fc1708832919b) (w 0x234616785a4919f 0x2342469c19103ad 0x1682467c097119e 0x53c2cf82710d6a)) (q (w 0xb840c287e90fda 0x13f427c8497084a 0x4fc2c982d303fe 0x42e02a810a8d6b) (w 0x152c35a83710b2e 0x219405882d30282 0x233c08a809703fe 0x167406b87b48d6b)))))))) (q (q (q (q (q (q (q (w 0xdd40ec85970336 0x15bc2c9814300fe 0x7fc41382d30b36 0xb4c467856f0d6a) (w 0x9c43e085a08f6b 0x1fb40a7859f0f83 0x157c17081850fd2 0x166c3da8497104e)) (q (w 0x2194169856f0d6a 0x233c2c9809703fe 0x6143e0814e8d6b 0x167c274818f0cfa) (w 0xa7414c855f0b36 0xadc09881390fda 0x7fc46785930d6a 0x157e04c809705a6))) (q (q (w 0x166e45782671119 0x1ad60ff82e5104a 0x219412c888b0011 0xc4401447b583fe) (w 0x1ad42af87b48623 0x152c085856e8f6b 0x195c09d81310b2e 0x1ed42c98009017a)) (q (w 0x7fc05888650abe 0x2f635a811505a6 0x42e27e84f909b1 0x4ee1ba83710285) (w 0x13660ff82b31155 0x119432185030e85 0x10e429388af05d2 0x7fc24a84d904ce)))) (q (q (q (w 0x10e60b3816502b2 0x10e4419803300dd 0x5640ff848b09b2 0x394004443982ca) (w 0xcc037813b0917 0x59435a8833104e 0x99c45c8439092e 0x7fc41281d703b2)) (q (w 0x22241f185cc8873 0x209c09a81410cd2 0x56413387fd0872 0x4540ff84f903ae) (w 0x22ba21cc8250d6a 0x10e64128439031e 0x125c1ee85270e85 0x4ee033813b0286))) (q (q (w 0x15c409d86e50b45 0x4ee16785ab104e 0xec4167835f0a99 0x12b41b687b28287) (w 0x135c25884b30b5e 0xec40a180690012 0x4ec09a81390b4e 0x16c423284690816)) (q (w 0x9542b0865f1006 0x59c41388af04ce 0xb3c27e84f902ca 0x209435a811503fe) (w 0x6b4401413b8872 0x240ff88af116e 0x222c0ed81d700d6 0x128c465414383fe))))) (q (q (q (q (w 0x14451880d0b4e 0x109403f806f0216 0x96c24984950cb6 0x22bc1318561035a) (w 0xb3c2d88143104e 0x10e441280bd0d6a 0x4ec44581db03ae 0x1fe412826703fe)) (q (w 0x25c14c884f0539 0x112c24940bd800e 0x4ee16a85888217 0xa6a0a1c6a9092d) (w 0x1fc09d435f89ce 0x4ee114883680ff 0xb941b6c2b5115d 0x10e641082e48763))) (q (q (w 0x136235804d0375 0x12b615a81f11065 0x3a226cc0070ec9 0x764037854b800a) (w 0x4e40c784ad09b2 0x16240f882e50282 0x1c5c1fb455f856a 0xbb41b283c107ba)) (q (w 0x1e0c282804d05d2 0x1ac1ee81d702ce 0x136409c81410abe 0x63c25682e503b2) (w 0x209c03f81f1056a 0x136457858904ce 0x53a1b2c167117d 0x1b942f444ad843a)))) (q (q (q (w 0x3a226cc5c70afe 0x157e3ff829f0076 0x13a42b7c19b1055 0x19b420c83528b27) (w 0x16be1e8851c8b2f 0x12b2321c2b10a39 0x197e150829f0576 0xd7a354c06303b9)) (q (w 0x13a422b435f8452 0xbd617a83528d6b 0xa6c15080330d45 0x1ece0d7888a8e2f) (w 0x115a3dac69b06dd 0x19f23e0c8c50366 0x1d4427847e99162 0x7dc3fd44f18786))) (q (q (w 0x210c42c47518336 0x209e135814e8fdb 0x10a43ce483384c2 0x216602a80c0909f) (w 0x53a451c18f0ffd 0xb3c14548ab84c6 0x120c23f85e29163 0x233e1678618916f)) (q (w 0x111246ac4290f15 0x1b82222c18d08fe 0x2cc2b248d7862e 0x1a76167869c8167) (w 0x166246cc0d70ae1 0x48c2aa40b38166 0x55c32c4555823e 0x15c4029880091b7)))))) (q (q (q (q (q (w 0x237603f85008ae3 0x237e02981270181 0x1242470c375092d 0xd7a224c6e70892) (w 0x48416d4491832a 0x238e19a84708dcf 0xf62472c1150221 0xf6608180ff0096)) (q (w 0x14022bcc11b0af1 0x13342ea48e7859e 0xc3403e802691d3 0xd40168812804f) (w 0x15642a485ba805b 0x121423f85c480fb 0x15660be82108a93 0x204e2bb83d70dc5))) (q (q (w 0x842475c007045d 0x5fe044808502fe 0x504108c1fd05c9 0xa6c12a81d691db) (w 0x23c611484aa91df 0x1ac2479c20305c9 0x2cc08646b1829a 0x22247bc2cf11eb)) (q (w 0x76a47cc1b90366 0x14c087415b82b6 0x16d247ec0e311f7 0x77c08a81390c66) (w 0xc14181849707fa 0x16d247fc6b907ba 0xaac279850d05c6 0x1ddc22f88ff0aee)))) (q (q (q (w 0xc0c1fe886f0792 0x1ae41778305092e 0x302181c37d07ba 0x232426a44f380a2) (w 0x1dde0db882a8d73 0x53a47fc6610a01 0x1622480c1f303f2 0x5a4391490383d6)) (q (w 0x241623f85008e47 0x1c5a110c2210539 0xc5437047178332 0x1754464849c8dc3) (w 0x241e20485ce893b 0x20f2484c4cf11d2 0x5940ed490b901a 0x173c20486fc921b))) (q (q (w 0x1c9237ec15102ae 0x1402392c2a5059e 0x624392490f8b0e 0x37c28d47258b6a) (w 0x24460ef82c481bf 0x21ca343c6870ba9 0x244e204887382ba 0xa9428682cf05b5)) (q (w 0x21f643e8494922b 0x6b433e491786fa 0x174c326891990da 0x1c942d2491b8822) (w 0x24760fa814e8e4b 0x19ec2e9491f83f6 0x248e28688e69243 0x17323cfc3150f3d))))) (q (q (q (q (w 0x24962c3862b0c96 0x102422f86850951 0x249e152850d02f2 0x143449389250a01) (w 0x24962e885b5059e 0x1bc422b84b10d2d 0x166449286171212 0x17442da82a50a1a)) (q (w 0x249616786748d2f 0x16d42ea82190d99 0xb3c47f46cd8b32 0xdcc1fe48ff8a1a) (w 0x1a5c366437387ba 0xdcc25b88808d2f 0x154c3c2837107ba 0x45409481250b9a))) (q (q (w 0x1b362df8915096f 0x174c23d85cf08fa 0x22062da843d08e6 0x1fbe1ee87ef06e5) (w 0xfe4493c3d510c5 0x24a63a686e307fa 0x16642e784cf1245 0x1732495c8810b6a)) (q (w 0x2122496c50d0ef6 0x244621487471222 0x24be2a989290aed 0x12a420083170881) (w 0x174c230868508c2 0x185c32585bf1222 0x1434167892d1246 0x16d4440892b054a)))) (q (q (q (w 0x11ec47f44418d2e 0x174a342c5b50b9e 0x16d4239847d0d9a 0x248c2da443d887a) (w 0x1a1421e859911d2 0x169439286970882 0x14dc1e7838c887b 0x10fc00083c5078e)) (q (w 0xa2c05a80b70056 0x38c16786df0182 0x173c2df84b70003 0x11cc23d847d0ba6) (w 0x12642da82a50b32 0x14343bd402b8ba2 0x154c4938576871b 0x46c1de83f907fa))) (q (q (w 0xb6c2b28115024a 0x185c1c685cd0dce 0xa9428682cf1246 0x46c49785cc871b) (w 0xf1e08a8129024a 0x16d4272802b0719 0xf1c2b2402b8a06 0x864492438d8242)) (q (w 0x166421e802b0baa 0xae2d285b5054a 0xf1e257839d0721 0x7fc1e7c4f30d11) (w 0xb3c2e784750ba6 0x1dcc257443d81c6 0x102400085d0887f 0x38c24c83cb087e))))))) (q (q (q (q (q (q (w 0xe7448b88488003 0x17442e9840903fe 0x192c2df847d08ee 0x169421e80010b9a) (w 0x1b1a000c02b0b32 0x4c42a985650166 0x7fc172843d826a 0x11062e784750ba6)) (q (w 0x19f221fc0e3087d 0x4c448d84150cee 0x7fc17281d903b6 0x10242e884730ba6) (w 0x17341e584f3087e 0xb9221fc50507ba 0x11dc09c85d303fe 0x110421f85bf07be))) (q (q (w 0xa8c15585770a0a 0x601585a50002 0x2cc13781310871 0x1b7c12582888873) (w 0x38c167850b0a02 0xa263a3837c8497 0x7f435e86a30fa1 0x1442a9813f11da)) (q (w 0x1b7c06086eb0166 0x192c2df80e3059e 0x92e2cc824b0b9a 0xaac2bb84390dbd) (w 0x92e12584398546 0x1f421e7c2cf079d 0x159221fc2e5057e 0x9bc21f44418c4e)))) (q (q (q (w 0x4125443f8262 0x185a000c02b0b4a 0x174c0a788a104e2 0xb3c0ff81f703e2) (w 0x12de1b886dc8497 0x38c2e8824b079d 0x1694000843909ca 0x1a8c33f40018056)) (q (w 0x15da125c2e5087e 0x10e6167843f0e22 0x10fa29bc88909ad 0x15dc47b8677903a) (w 0x86407189250556 0x42d285d50b32 0x11f42e840018056 0x47c13785648d0b))) (q (q (w 0x7f40f88553029e 0x2cc350468983ee 0x5e437285d08d2f 0x19c03181710b7e) (w 0x15dc13a824b03ae 0x10fc33f81b70352 0x4642a9811505ca 0xac344843f0aee)) (q (w 0x624458424b8002 0x1fd40bb80e303ae 0x92c2b281170aee 0x1a2417282a30b4a) (w 0x92e00081150056 0xb9415184390b49 0x175447482190d2e 0x408a86890496))))) (q (q (q (q (w 0xac2d28599059e 0xae28483628003 0xa9400082131249 0x146a125c5a50b6a) (w 0x185c2804363816e 0x19fe05986de8873 0x7dc0f88237029d 0x19dc33f41f785ca)) (q (w 0x15da33fc24b0b4a 0x1694167867f0e26 0x19d233fc0010426 0x19fc08a81f70546) (w 0x410985a5059e 0xd3c21140018496 0x543fb41f783b6 0x19d628b82de8497))) (q (q (w 0x11cc23a89070ba1 0x1a2623d85ce8cff 0x42234bc4331091 0xb3c33c43a5874a) (w 0x1a8624185008cf3 0xa1a363c1eb0c65 0x1b960e486cd8492 0x18ae2e6862b0b69)) (q (w 0x146a373c4e50c95 0x111c3ce418b8316 0x16fc1b8864b0e7a 0x174c2e885cf0c9a) (w 0x11e423f8483090a 0xb3c37244478b12 0x111618b84448a37 0xa2c3e780b70315)))) (q (q (q (w 0xb1410a82170226 0x38c15282cf124a 0xe341ee85bf00ba 0x16242da8599122a) (w 0x62e00085a50c56 0x174a10ac409109d 0xcc4177421783d6 0x93a198c4950cca)) (q (w 0x139441b462b859e 0xb3c39c86e58812 0x173c23f85d10b4a 0x1a1c00085890906) (w 0x1a1e2d28599059e 0x1e7c388c4e50f91 0x1c4c34e85d48e27 0x6240e284fb0e4b))) (q (q (w 0x17342d285990d0e 0x120c2e7847f0ba2 0x207a343c0010b12 0x2a40a781090356) (w 0x94239cc4e5046e 0xbbc1d387390166 0x71c0a886fd0efa 0x10243c684fb0b32)) (q (w 0x11e42e984830b9e 0x174427284850b7e 0x6820e3c21308fe 0x22424a88f9005e) (w 0x154c389820f06ea 0x1b940e3805100a6 0x11e42e985cd059e 0x120c2e7847f0ba2)))))) (q (q (q (q (q (w 0x10f415184850b7e 0x62c34382ab0aee 0xbe2d280010b12 0x148c29e84050939) (w 0xaa4241847f09f6 0x54c12741a1854e 0xbc2ea82190342 0x13ec2cc85a5059e)) (q (w 0x1a1c2eb80010b12 0x6240e28724805f 0x17342cc85a5005e 0x173c23f85d109f6) (w 0xbe00085890906 0x166437282130c55 0x11fc2e884fb0b4a 0x42c484830b9e))) (q (q (w 0x70c27d869c8343 0xbc0e181a10baa 0x42c485a50b32 0x68610788e0805f) (w 0x162402982790881 0x16642e681a10aa6 0x174c2df802f0c9a 0x162423c8483090a)) (q (w 0x10e2017c18b0002 0x169416785cd0a16 0x91c08941a1805e 0x239c2d241c3839e) (w 0x73a0e3c50b038b 0x238210cc2cf0d9a 0xa1a123c5d30c9a 0x91c0f181e70a86)))) (q (q (q (w 0x146c2df82cf03be 0x16c02e80530aa6 0x42c4821900ae 0x16640e384cf0b4a) (w 0xa3406d80de83c7 0x36e12481530a42 0xb3c0e782cf02aa 0xa9c15485990b12)) (q (w 0x2cc2a1824c81bf 0x77c123827903ce 0x54e2cc82cf0392 0x54c02d82cf01b5) (w 0x17402985bf0aa6 0xa9c06f805700b6 0x71c26781e30552 0x169400085890b32))) (q (q (w 0x1b442e640db8316 0x1e7206fc5a5059e 0x12e440a82ef085e 0x133c48485cf0de2) (w 0x6342e884e501be 0x16642d280db0312 0x36e2e680010b12 0x68406d88e911cd)) (q (w 0x16642e6850b005e 0x1b420f402f8b4a 0x83c21582f30892 0xf5c19883c10606) (w 0x1cec1fe83fb1026 0x120c2e785770272 0x12142df837107ba 0x1b62c484790ba6))))) (q (q (q (q (w 0x1b415580d50cf1 0x16fc37384470baa 0x166423f84850ba2 0x4473806d8b12) (w 0x16942eb85070c2e 0x174206dc02f0316 0x2d41b140df8c32 0x5560e1859882a7)) (q (w 0xf741b9874d0d5d 0x14c2df85530343 0x15dc09c815500ba 0xb3c146828b0556) (w 0x9e4059415581c6 0x36c07182cf0226 0xdca0e1c5a50316 0xf740a083190d5e))) (q (q (w 0x17402985bf0aa6 0x6342e881c300a2 0x1b42c480db02aa 0x1694000818b005e) (w 0xbe1ee86308003 0xfec1fe83d70d5d 0x36e02e81ce80db 0x55602d80570a3d)) (q (w 0xcc20c5c0a1045d 0xdc424b418d8742 0x71e36385d28387 0xf3a0f1c4091079) (w 0xa94071863303be 0x79e2e681290b4a 0x1d7210cc19108b5 0x18540ef855306ea)))) (q (q (q (w 0xa9428c83cb0c66 0x16242d285cd0252 0x6cc22d424983ce 0x9240e3424d834e) (w 0x16242e681290b4a 0x17406041c783ce 0x79c2c481c70b7e 0x71e2d285cd0252)) (q (w 0x125424b84690f1d 0x9261bd887083cf 0x1464384425183ce 0x834103814e850f) (w 0xa9e0248088851b 0x1f820e3c1c70b69 0x13142ea42a99116 0x10ac1c084968607))) (q (q (w 0x16d448a85a48633 0xd8e309890e8663 0xe321b9c6af07f1 0x16d419881c707ba) (w 0xcc41c685b48703 0x1016067808c879f 0x1314269442b8402 0x109446185d51192)) (q (w 0x118c3c986ad092a 0x162402e80df0bae 0x1b8c1dd804b0856 0xb3c1d783bd076a) (w 0xe042df850d022a 0x159408d85770b4a 0x4942a983830242 0x37e0e383310b6a))))))))) (q (q (q (q (q (q (q (q (w 0xc6634b831906c5 0xf5c177825f051a 0xe0c06f83ff07aa 0x4842bb85530aca) (w 0x4167811b024a 0x14341988115038e 0x37e1c085b50b4a 0x10ac2e884450b11)) (q (w 0x1694371804b08c6 0x125422f8331022a 0xbba1b1c1c70706 0xffc1ea83d70632) (w 0x154c2b2838306c6 0x46c09281210aee 0x77c1c683dd0b7e 0x1694167850d01be))) (q (q (w 0x16d40e38331022a 0x101412f890081bf 0xc661ff86e30096 0xb162da82c50b49) (w 0x9c0eb825901a1 0x42435181a900c6 0x9a412f814f0092 0xc641f788630152)) (q (w 0xb140ef81eb0b12 0x37c2e981150002 0x4942a9811b0aee 0x71c1e781210aca) (w 0x53a013c5b50662 0x23402480df84d2 0x9412f82c503be 0xfac1ea83d705de)))) (q (q (q (w 0x15dc2a98565004e 0xf3c08d81250242 0x4540e385b50002 0x46c2bb40278662) (w 0x96616788fc838f 0x98c3fa88f3029d 0xb16000802704ba 0xc66308865d0bc5)) (q (w 0x1dfa198c18f0cf9 0xe0628183638332 0xb0a1ddc42d11c1 0x140c14e82a10352) (w 0x6dc0d6829e8587 0xf5e2048814879f 0x1aa2202c46708b5 0x1294378442b8336))) (q (q (w 0x6bc436443d8942 0x6542024441836e 0x111623f86d0880b 0x151a223c06b03b9) (w 0x11cc2e3444981ae 0x120c2e1446788fa 0x140c322449d890a 0x129628485dc8943)) (q (w 0xdd421a820d092d 0x63c0f981d889a7 0x147e02582ee8a37 0x76a291c195103d) (w 0x73229ec1f902b2 0x4542fb41cd8906 0x4bc2a985890a32 0x173428c82da8a87))))) (q (q (q (q (w 0x16d4308c5770562 0x54c2984615822a 0x20041ca832100ae 0xf8c17f83c3078a) (w 0x35c1e6810d07ca 0xc8402d85348a63 0xf14400838b072a 0xf941f182ff0786)) (q (w 0x15dc2ea80d7079a 0x90c2a1861480b7 0x116a190c5cd0b6a 0x97c0a7438b8636) (w 0x67c1c5439584d2 0x12840d1438b8a06 0x1cd21e2c5030536 0x11e42e345358792))) (q (q (w 0xd6c2ff4543890a 0x18560f588168bff 0x15ca1e7c503079d 0x15fa30cc8171002) (w 0x6fc060457f8562 0x38c15286330516 0x6fe029855281c7 0x4a416585190bed)) (q (w 0x17da145c5890aa6 0xb2c28042a58596 0x81c15345f78a32 0x18ae0948600854f) (w 0x18c615c82230789 0x2354153814f0812 0x17da319c37509a6 0x9cc0a745f788f2)))) (q (q (q (w 0x174c1ba84d3054e 0x174a153c0510bee 0x133c2e786330c1a 0x162402882a711d2) (w 0x166409485190596 0x53c1e78494854f 0x9cc1ba84d3051a 0x43c2fb80d30ba6)) (q (w 0x18c2269c1290596 0x91c10a828d040e 0x133c30685cf0ba6 0x166415384d311d2) (w 0x4a428c82cb0b12 0x4a416583210c22 0xb2c16f42158516 0x1f3c0a98252848f))) (q (q (w 0xb6c16f82ad0382 0x15c09485190596 0x78406e810e80af 0xb2c16d82df055a) (w 0x18ac05b81290a32 0x185c2c4859900ae 0x9b402bc3df042a 0x3760c9829e816f)) (q (w 0x2ec032816b1075 0x140c3cd41c18042 0x856073848a83c3 0x125421683cf029d) (w 0x8540f0828d11c2 0x174c2e783750382 0x2120e0c4790906 0xf941ca835b0092)))))) (q (q (q (q (q (w 0x8541e5802100ca 0x37a153c1290a32 0x140c114829d0576 0x1b3c2ea40df83c2) (w 0xb2c06f81e18bae 0x16240e082a70a32 0x706001854a81bf 0xa9e28c868f06bd)) (q (w 0x4a428c82cb00b5 0xa9e01c82a680b7 0xab616d860d0afd 0xc7c143875306a5) (w 0x102420c862305da 0x1e6404f859111e2 0x4ec15380e90172 0x162428183cb00b6))) (q (q (w 0x70406981290596 0xa2c02b80b701be 0x65422b42878642 0x16a153c503079e) (w 0x162412f82c30452 0xa2c02b80b701be 0x15e1ef82870642 0xaec14f81ab01fd)) (q (w 0xaec06e405b8a06 0x8f40a740b78a06 0xc00280ea81bb 0x1634204858e81bf) (w 0x15e02b8026850f 0x232145c04b0201 0x15c42a64321804a 0x1466216849689a7)))) (q (q (q (w 0xf3a2a5c4c50b91 0x144c306454d81a6 0xeee10683ba8ae3 0x17322bfc5130549) (w 0xb2c071405780ae 0xb2e18e845a81c7 0x1faa2fbc1850e35 0xc0c2eb460d8a06)) (q (w 0x1846231872c8607 0x53a1dfc3bf0201 0x133c2cc46238572 0x19842e744cf8b9e) (w 0x115c0d488c08c57 0x28431446318a06 0x28628184a70952 0x140c253818b0951))) (q (q (w 0x18a60d980828317 0x16d2319c1b708ad 0xba43e1405780ae 0x197608e85728c8b) (w 0x53a330c1a7029d 0x19e6281829d056a 0x1072298c11d0a61 0x914254468782ea)) (q (w 0x178a11cc5030472 0x1da40a742458996 0xadc09882e48953 0x1a7636285a48d1f) (w 0x14c62bb85310b31 0x15c13781310951 0x9e402b41318002 0x161429885888953))))) (q (q (q (q (w 0x4c6254864f0262 0x174c2a981270055 0x9bc34787d10406 0x14c409880570002) (w 0xae2c285890a16 0x174a098c2b511e5 0xac2e644a988f2 0x15c132805704ea)) (q (w 0x4a409185628057 0x48c3af854480af 0x4742ae4531824e 0x6b43bc468f8246) (w 0xc7c17a46a98e22 0x1b1644486fa85eb 0xf840de802b04ce 0x1b3647d85528d8f))) (q (q (w 0xb9412e82630a61 0x6f401586c7022a 0x1fd4347453187c2 0xf840de802b0d8e) (w 0x48c2a245318a62 0x98c29846c7824e 0x15dc06c85d08a63 0x14c42da40d98b4a)) (q (w 0x1b9600986be8a63 0x1d22162c1350589 0xf843624135826a 0x3161338123018a) (w 0x1b1626284c70bcd 0x109a373c8890a71 0x22242e985cf1192 0x152c2e544278bae)))) (q (q (q (w 0x170c26585c88a97 0x67e0cf845c8997 0x4ea2e4c42d0cf9 0x1b3209dc4910816) (w 0x151237dc2d50d3a 0x53c2b0813511be 0x314132826304ba 0x1c1c3d8856a8dfb)) (q (w 0xaac06a82cd0ad2 0x15b437e855d07a6 0x14c413282670ac2 0x15b2166c0c505ae) (w 0x158613280c504ce 0xb5437687c50ad5 0x1e0c2b4847f0ac2 0x31416b8531059a))) (q (q (w 0xb360c0841c818b 0x1172062c2650189 0x128c40645618abe 0xc3401445698a0a) (w 0x17c2014c0830112 0xc362d885830936 0xc4224dc2bf0ca9 0x6e44714187830e)) (q (w 0x15b627388f08623 0x2da03ec1bd00f9 0xb1401340b781ce 0x195627386f2858b) (w 0x1ed2379c4e70f49 0x13a420246fd89d2 0x26604c80bc880b 0x13205ec2d30e51))))))) (q (q (q (q (q (q (w 0x4bc3f7404d85aa 0x1a5e17586968e13 0x732389c12f1251 0xb442b841cd85a2) (w 0x1c6e28884d68ae3 0x135216cc2c905b1 0x11f439f47258a0e 0x102427284a68e53)) (q (w 0xc2618487968e5b 0x94239ac513058d 0x47437b4251840e 0x1ce616a88188def) (w 0x53a08ec11d1001 0x6b40a746638cc6 0x1d760d381a28e93 0x17323b9c4610bb5))) (q (q (w 0x1e0c37d477b818a 0xb54280847f0ba2 0x4e40a0877f8606 0x1bea3c6c1150ef6) (w 0x4e43c681150dda 0x1bee133877b0282 0xff41e0c73b0781 0x1e3612e88988e77)) (q (w 0xf023c7c26305ca 0xe941fc43c18cca 0xb540f043a587aa 0x199608f854687ab) (w 0x19921eac4a907a9 0x1dfc254c6ef022e 0xfe41da87808ccb 0xf5437d878e8ddf)))) (q (q (q (w 0x83c1e083fc8eff 0x126c3f943c18706 0x1dfc2e683c10cca 0xf5437d8263018a) (w 0x22ba1e0c26704ca 0x1cea1eac35f034e 0x199636083fd0e8a 0x199431c83a501b1)) (q (w 0x154446743a58e0e 0x1c1c2d285d1074a 0x17340a782030362 0x99412e8263018a) (w 0x1bec17283d503be 0xaf406c42038782 0x1bb40d78263029e 0xf0215ec3c10406))) (q (q (w 0x36215ec2bd0e0e 0x98c35e814f057e 0x80c37d82bd06da 0x231206cc3c10e0e) (w 0x5643234203836e 0xdb61138008857b 0x177c2ee87670bb1 0x14e42f043a58a72)) (q (w 0x4541328889074a 0x1624131840f06ca 0x66c33143a581b2 0x12042e343c189d2) (w 0x109a1eac5f30bca 0xb8c0eb442784ca 0x59c28288bf08a2 0x16241d2842708a3))))) (q (q (q (q (w 0x14021d2c26301b2 0xe9418c8303009a 0xc0c18c81c4874b 0x7c42c943a5874a) (w 0x173a1e0c5890782 0xc0c16785d30c06 0xe941e084278b4a 0x16221d2c26301b2)) (q (w 0x16221e0c40f06ca 0x3641d283c108a2 0x179a1d2c2e104c6 0x17421e0c5eb08f6) (w 0x19bc1e044518d12 0x119403f85d70a02 0x7fc12e865b029e 0x222413183030b12))) (q (q (w 0xf0606c83a504ca 0x125421183451079 0x53c0d688bd101a 0x7fc12e81d703b6) (w 0xf04282858902ce 0xf061d280d904c6 0x170229cc7e90cb5 0x20322f2c5d90902)) (q (w 0x6440378803081e 0x76c44583a9035a 0x14fc2e745e783ae 0x59c232853f8ba2) (w 0x9740a785e71172 0x7fc0a0830304c6 0xf0406c807f0b12 0x231c1d843a5874a)))) (q (q (q (w 0x61445f43b18b12 0x3641d283b08783 0xb9415f88aa8763 0x16222f3c8c70d7a) (w 0x109a2f5c8c701b2 0x22f40eb43b18762 0xec41b281670a0a 0x3642c485eb04c6)) (q (w 0x109e35e814e8763 0x814172888d0b11 0x3641d283b1115e 0xec63838318874b) (w 0xec430986ed0389 0x16aa1d8c3a5038b 0xb3c27f85ad0cf6 0x13fc02888e489ff))) (q (q (w 0x1004251825b0162 0x75c0c4826306ca 0xec4282816703b6 0x1bb42c4870705c6) (w 0x18ea1d8c3a501b2 0x222c41142bf857e 0x714463816705ca 0x1bb42c487070762)) (q (w 0x23720e2c3a501b2 0x5ec15443b18c26 0x16a2154c67d0a72 0x45406085ab08f6) (w 0x1441d881b705ca 0xaa440181ad03b2 0x364376858903fe 0xaa61d281c50e0e)))))) (q (q (q (q (q (w 0x76c432856904b5 0x16921d8c1ff02ce 0x8ac12d80b10bf2 0x45403f83b10012) (w 0x222c0d281a905ca 0x16240ff816703ae 0x1c1c06c82a90dda 0x160203fc3a5038a)) (q (w 0x30206cc56b022e 0x9642d440c1822a 0x170a0e2c4830aae 0x1d7c254425988fa) (w 0x7640d580288553 0x72430a81ce874b 0x128e2c886be8763 0xb7a27fc3190a01))) (q (q (w 0x122628083e70912 0x1b0a2abc1290cb9 0xf43d7456989ce 0x164624185ce8ad7) (w 0xd4417483270d59 0x5640eb45a98e86 0x9642f1415983f6 0xd462a0835084b3)) (q (w 0x96423d84810b89 0x150604f839084b3 0xc7204ec09d1175 0x4a42da45ab8682) (w 0x7740be882e8b5b 0x68c42145c383b6 0x17ae34884968bc7 0x1e222f9c4290f21)))) (q (q (q (w 0x2354214841d02ea 0x1c7425f827c8bf3 0x66435244bf8e4e 0xb6615182d88c2b) (w 0x17a623384770bd1 0x17be28385090bdd 0x46c2a3463980fe 0x15542b34547824a)) (q (w 0x4842b345558d8e 0x158a02bc0570b6e 0x157231dc573022e 0x12ec393455d8242) (w 0xcae195861e8c8f 0x12062d984810b71 0x119e23385e90b89 0x17722aec11b0ab9))) (q (q (w 0x15e42db45b38ee6 0x11f42ed45578aae 0x59c3f245798b82 0x187e18085fc8bd3) (w 0x2f22aec55d0c75 0x88c41740bd81ae 0x17260a485c88c77 0x18ee14f863b0539)) (q (w 0x122a32ec1690fa9 0xe61af87a30072 0x43a245c0b7029d 0xa8c415466381a6) (w 0x1292332c2db03be 0x1740e544a58a16 0x19be02e810e8397 0xb7a33dc1df0e69))))) (q (q (q (q (w 0x13342f846658cca 0x13142d044c98992 0x17b2262c4c90b3e 0x53a264c5cb08fa) (w 0x2114281859f9086 0x17c63d985288b43 0x13e4133827911e9 0x1a9606b850d0b7a)) (q (w 0x3b4352827901b1 0x1cc206cc50d0b7a 0x160409c82770936 0x36628685bd01b2) (w 0x43a2c0c5c30b11 0x236c32640d581aa 0x99c2c485510b32 0x121c27b820f03fe))) (q (q (w 0x14342da44f783be 0x118c24a84f70a1b 0xee420587e30e56 0x14321dcc6af06fa) (w 0xee439e84690eb6 0xee629d837d0d5e 0x13843c083f50f71 0x137c28683b90a06)) (q (w 0xfd61be83fe8773 0x1eda270c2e30d2d 0x232c27082ef08c6 0x79a1fac4e507ea) (w 0x12ec0a74463840a 0x191c0a744e18a76 0x118c270840b09ef 0x9dc1be886f0a06)))) (q (q (q (w 0xee628683b907ea 0x20a406984f90219 0x102c25380a1071e 0x12543a4814f08ca) (w 0x99c17182e10166 0x454286827104f2 0x1d1c1fb83ff0a06 0xee41d984b90d92)) (q (w 0xb8636f84d28143 0x219c18e86250b12 0x62c25481a90816 0x2cc3b4849b05ca) (w 0x13e428183f3029e 0xb8e1c186a705da 0xb8c28284e70001 0x1d1c138827904ce))) (q (q (w 0x1c2c271848f0d92 0xee41d984b90142 0xb8e0ed85888143 0x28606c80a10a19) (w 0x4421d9c0b10221 0x4e424d43b989f2 0x1434133800087eb 0x1252231c0d909ce)) (q (w 0xe9c20584650eae 0x9c40a782050e8e 0x364286846304ee 0x126c1ed40d98142) (w 0x81419583ed01b2 0x9c413b8463029e 0x5c2050c0a10a1a 0x103c39040d9802a)))))))) (q (q (q (q (q (q (q (w 0x12dc138814f08ca 0x1a5c214827710da 0x125427588ca8657 0x6a40d6818f05ca) (w 0x540ec875b07b7 0x5c63c4832b02e2 0x5c40eb83db0e61 0x92c0ec41718f12)) (q (w 0x644249824b83ae 0xcac0b8875b08ca 0x1742050c0a10932 0x1b7c46c4171862e) (w 0xf44370432b821a 0x14c224810c87b7 0x4e408a83b909f2 0x4fc13380b30282))) (q (q (w 0x7fc05043b98b12 0x1582050c2670772 0x63c0dd43b98336 0x11261e483e487db) (w 0x1be2231c0d30219 0x103c211449b8162 0x12de0b582f70f06 0x512269c18d07f9)) (q (w 0xcea270c0870092 0x1384045433b80ba 0x158633183ce89c3 0x224a2dec0d30cbd) (w 0x6cc36e43d387a6 0xebc1f346638e7a 0x2a4124808487cf 0x121428040c7818e)))) (q (q (q (w 0x1a9602e81128d2f 0x232356c0d30225 0x32e02581010196 0xffa360c2c90dad) (w 0x16aa09ec13d0dc6 0x11e436045ab8646 0x1b0e0b2836e8d83 0xa82363c4471061)) (q (w 0x158a36bc227012e 0x1c5a2b1c54f023e 0x140c2f886df84aa 0xd5e1ab83588be3) (w 0x1f1a278c3d109e1 0x59c21146e189d2 0x214400e83568df3 0x14c42db46fb8f06))) (q (q (w 0x212c1c083b88a63 0x1c621dcc3dd0a06 0x5f424945b782d6 0x1742c0470b886a) (w 0x1f8c393471980a2 0xc9418e472b8852 0x67e274819e8e63 0x1e5239dc89b029d)) (q (w 0xf442647439086 0x22dc2804745800e 0x1d7e28685008eaf 0x1cda23dc47b0bb5) (w 0x20b23b3c4550646 0x484163477383ea 0x1dfe1ee85be858f 0x106a332c19b0cc9))))) (q (q (q (q (w 0xdba3c7c7210602 0x106418082fb002e 0x33c07083fe8833 0x33e024808d004a) (w 0x1bf435182391129 0x1c4430683b9006e 0xee60cd83dd0812 0x76a336c66d0ecd)) (q (w 0x140c1eb46fd9042 0x1d9e281883887af 0xce23c9c09d078d 0x644319417182e2) (w 0x13441246338a06 0xdd424a404d91a2 0x1e6e27387a28f2f 0x13a415286650b11))) (q (q (w 0x53a16bc2d70a1a 0x75c3fd84150eda 0x22a3b6c19b123e 0x8823cec0630042) (w 0x1e74110c009042a 0x53a3cec20106c6 0x125c3ce8773030a 0x140c1c6479d8402)) (q (w 0x45410885b50f3a 0x45410885b5038e 0xcd40cd846e8f3b 0x8c0bd808d03ae) (w 0x46c2bb82b9029e 0x1e740db86410b6a 0x80424b8495022a 0x9c13280008f3b)))) (q (q (q (w 0x16b432087748f3f 0x1e7c3ce83830b9a 0x61442f45ad822a 0x1dd43fe82b5108a) (w 0x80408a81210b6a 0x1dd22d6c5ad0aca 0x16b401380010b36 0x15922cdc1150402)) (q (w 0x15dc1328117822e 0x9c162c001058a 0x15dc13a81168b5b 0x1af415b814f022f) (w 0x45410781310eea 0x4842da420f8b5a 0x3dc09e4775841e 0xf140108611011a))) (q (q (w 0x1a0411f8237042a 0x33c24b8185029e 0xe34281802b0706 0x16d42d6859b022a) (w 0x71c3ba8565041e 0x16d2067c20f0b6a 0x71e107811b8236 0x8c01a81e5029d)) (q (w 0x226020808d0112 0x4c08483e901a1 0x1a0203cc02100f2 0x796025813d01ee) (w 0xae40108079010a 0x3fa03cc0a70a06 0x29c03c821503ca 0x45428181210aca)))))) (q (q (q (q (q (w 0xa3415c820f0b6a 0xe341c185ad019e 0x173203cc20f0b6a 0x16d403c80cf8252) (w 0x71c2bb4079841e 0x4c4457407980f2 0x1c0a0e3c115058a 0x174c0fe858908f2)) (q (w 0x1e435e85990bae 0x71e0e3811504e2 0x82417282b7022d 0xb1409881c7029e) (w 0x46e08d8117822a 0x202407f807701a1 0x9ec1348438838f 0x4540e382b9029e))) (q (q (w 0x15dc08b80270a1a 0xa2c37141c78236 0x71c03a420987d2 0x174c23b8503106a) (w 0x24051805b00f2 0x15dc08a81210aca 0x9c2da838d0236 0x240419041c7822e)) (q (w 0x40415c80e107d6 0x2024068420f81fe 0xa2e07080fd004a 0x53c480817703b5) (w 0x140c107828b0fe2 0x8240e3802700b6 0x28c1c6877f07ba 0x16d409085650012)))) (q (q (q (w 0x45408d8577022e 0xb1616c81028517 0x26406842d98146 0xb6407080fd004a) (w 0x824013805b0a1a 0x4842b280090146 0x7ac08a811b0aee 0xe3414585890ba6)) (q (w 0x26603c81170b6a 0x26408083eb02fd 0x16c10481c70516 0x9c08a80090146) (w 0x1e43bf811b0aee 0x4842b2838d07ba 0x22204cc1170b6a 0x40410783eb0ab2))) (q (q (w 0x15942818079022a 0x15dc05b80410242 0x16d41c680270236 0x7e42ac40fd822e) (w 0x29c431814f0112 0x26405b80fd0152 0x15dc0138079022a 0x4842b285030236)) (q (w 0x22608b85b5071a 0x26643180cd07fd 0x16d409085650152 0x45408d8577022e) (w 0xa7c0d38558819b 0x23403180cd015e 0x9c03c8115010a 0x84002838d0a06))))) (q (q (q (q (w 0x159405488630112 0x15dc08b85b50242 0x3e409e40af8236 0x2a443180af0096) (w 0x4842b2811b0aee 0xb12057c1170b6a 0x162404581eb07d6 0x4c0a785c302fa)) (q (w 0x82406886810032 0x22401080af00b6 0xe3409085030aca 0x143403c85d3022a) (w 0x15dc08b85b5004e 0xae4084405b8236 0x162443285c30102 0x2c400c80130d4a))) (q (q (w 0x34c08a83ef01a2 0x841c6877f106a 0x8542da81210aca 0x9c08d857700b6) (w 0xaec2ac4081822e 0x214046810900c6 0x454040813d0096 0x4842b2802100f2)) (q (w 0x15dc02d82150b6a 0x1e608b80270236 0x20606880130109 0x1e440983eb01ee) (w 0x1594010838d022a 0x16c10a85b50242 0x45c013811b0aee 0x2a4079809880f3)))) (q (q (q (w 0x16c090856500f2 0x15dc08b85b5022a 0x45c2da80cf0236 0x154c09385cc80b7) (w 0xadc3df407980b6 0x174c287807f0002 0x175c1fd8781065e 0xef41da86e31026)) (q (w 0x2260768079022a 0xdac2f785430871 0x384102826504f2 0x9d41fe83f9029e) (w 0x10fc2c482d50112 0x4942da867704de 0x1e402d8553022a 0x7340bc85ce8113))) (q (q (w 0x8142e987290ba2 0x19843a1814f0366 0xadc13c82750c2e 0x77c13285990002) (w 0x9bc21f804d0b12 0x49402a85b50cee 0x22428183dd0b7e 0x1e603c805b0aa6)) (q (w 0x15da044c6970b7d 0x16c2a980790232 0x1e408f856480f3 0x1bba02dc05b0aa6) (w 0xb6a03cc63501c2 0x16d441a809980b6 0x2be15182b70a1a 0x1642c486fb0b7d))))))) (q (q (q (q (q (q (w 0x14840a3815302aa 0x16c16d87cd055e 0x9ec2eb80b500a2 0x43c08681730b32) (w 0x14342da805b01a6 0x1e7c10a882501ce 0x174c146808c80b3 0x16613a8058816b)) (q (w 0x29c0788629029d 0x137c120827e819b 0x173402d87d2819f 0x342073c50d0e26) (w 0x43402880b1019a 0x336069805b021e 0x332076c9030ba5 0x8402c882501ce))) (q (q (w 0xb7a066c79f042a 0x143441280fd80b6 0x92407641178b6a 0x3c40a7808d07da) (w 0x85401080a9014e 0x1e8406840ed83be 0x45c07680e701e3 0x34c02d85b5019a)) (q (w 0x8402c8825015e 0x18ba057c79f042a 0x16602c80af026a 0x2c40bb87190221) (w 0x232057c14b104a 0x5f443183ff01f2 0x16c05780d10152 0x1c242df812f0002)))) (q (q (q (w 0x15c42e940af8046 0x7e41068589019b 0xef437185d70196 0x16d405783e907de) (w 0x4bc2cc805b04ea 0x29c15d814e815f 0xfa40978209020a 0x32e371804b0e26)) (q (w 0x84073c7530109 0x12c06580d3042a 0x209402d83ef0dc6 0x32e3898001025e) (w 0xffc43180a901e1 0x3b6010812f00b6 0x3dc07983eb0101 0x34c10a802101da))) (q (q (w 0x1982040c713025e 0xa7c14e80ff0476 0xaec31140ed8a06 0x3b6076808c81e3) (w 0x3b402481e5029d 0x4bc07083eb004a 0x3b607887130a06 0x40c1ff80a910c5)) (q (w 0x32c04080f101da 0x32e000812f104a 0xfbc371804b01cd 0x8c05780d30102) (w 0x209402d87130196 0x56a040c001025e 0xf7c01580671202 0x4bc000821500b2))))) (q (q (q (q (w 0xefa057c14b0102 0xecc06840cb80f6 0x39e028882500b6 0x175c066c2490199) (w 0x9ec0be808d0b12 0x16c004804100be 0x2a413a85b50b32 0x4bc01180e70146)) (q (w 0x234189851e81db 0x5f40c285d7019a 0x18c00b858904f6 0x16c07380a901da) (w 0x16d4011812f0b32 0xdec046406384ea 0x2a412440cd8096 0x185c0a1812f0196))) (q (q (w 0x4bc06683b70bae 0x2bc13a850d0046 0x1222065c063075e 0x12c1db861700b6) (w 0x143404085cd104a 0x18c1d782750b6a 0x232065c0cb0ba6 0x173409780cb0bfe)) (q (w 0x9d42da80230102 0x16c3488063075e 0x9d42da850d104a 0xa8c224810280c7) (w 0x5f4045835b05b6 0x1734097882500b6 0x16d428680230102 0x23603180af04ea)))) (q (q (q (w 0x241778301003d 0x5dc04180410096 0x8c09780c902fa 0x23403180a30152) (w 0x12c0be808a8097 0x8e011812f00c6 0x16c23186810001 0x146c0a78503104a)) (q (w 0x12e05880230002 0x1f7c25588c909ad 0x8dc13985d70c2e 0x8406883af019e) (w 0x29c0258221000a 0x140c1c0851b029e 0x3c409782110a1a 0x2192025c0010046))) (q (q (w 0x9cc06885d70cf6 0x29c08183d90742 0x16c010851b029e 0x8442da80810b32) (w 0x164000802301e2 0x1e5a031c12f0096 0x11f42e985bf0402 0x40c36a86d108e6)) (q (w 0x1744474814f014e 0x166427484e70a36 0x3c404085cd104a 0x12c02c80010046) (w 0x884417408b825e 0x18c0458363053e 0x3c4097804b00b2 0x16fa025c0010046)))))) (q (q (q (q (q (w 0x18e1b485d30a2a 0x94042808b8492 0x64c01f832505de 0x2a405183c90012) (w 0x16c02480ff020a 0x401180f10b9a 0x204025802b00b2 0x1041104025825e)) (q (w 0x1640a780a701fe 0x3c409780810056 0x12c01280010046 0x106340814e804b) (w 0xac02c80ff0092 0x8c078812f0096 0x18a046c0810002 0x41404280c70792))) (q (q (w 0x2a4053814f0092 0x3c42e6805b011a 0xac02c80010046 0x8409780810096) (w 0xf240454063804a 0x53c0248105010a 0x4bc02d80a9014e 0x175c28885348117)) (q (w 0x3fc0688333076e 0x84031808b0206 0x3c42e6805b004a 0xac02c80010046) (w 0x9609780810096 0x139c2e888e90889 0x12c2c4802509d2 0x2042e688250b32)))) (q (q (q (w 0x16c1d940258002 0x12e0128051104a 0x9bc1d7850d07c5 0x12403b814f01a2) (w 0x16c08180ff0792 0x3c404085cd025e 0x12c01280010046 0x16403283de8097)) (q (w 0x4040812f042a 0xd7405a4059804a 0x1942df83e506b6 0x20a2010c05b0042) (w 0x14340108009006a 0x12408283c9026a 0x12c05180a7029e 0x8c078802500b2))) (q (q (w 0x409780810b9a 0x17c45180088043 0x13a43b684568047 0x16242e88465031e) (w 0x161c242847d0ba6 0x962df814d08ee 0x3f2025c05b0d99 0x20aa02cc4fd09ea)) (q (w 0x18e0c782b503e2 0x1d6200bc01705f5 0x185a03bc4e700c6 0x2cc40c408184ee) (w 0x2042da408b877a 0x1534086408180b2 0x814015886d0166 0x133c27e805b0a0a))))) (q (q (q (w 0x166447484e70c2e 0xf7a046c3e10002 0x13f402d83370116 0x4d42a9408b8c2e) (w 0x174c37b85770c42 0x1734015808d0166 0x16c04585bf0c96 0xebc27e858909ce)) (q (w 0x9c403b8081029e 0x166447480590b6a 0x139c28280010c2e 0x22e2cc88e90002) (w 0x1e2c24f84630ecd 0x138c13c80b30dda 0x16c040814f0116 0x1642da827100ee))) (q (q (w 0x133c30b859911d2 0x1da040c4fd0002 0x16c337408b84e2 0x6240e540a389fa) (w 0x13ec05180d3053e 0x22c27e858909ce 0x4d42bb40a38ffa 0x159431380bd037e)) (q (w 0x192c2e685050056 0x9c40a780a30b7e 0x204218808b0b12 0x23a42738617099e) (w 0x1642da80010b32 0xb3 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1523894),(5,515043509127709532471063355532),(7,109962371203209),(11,113263121064079),(16,100066095472785),(17,619026846056082533640423202950),(18,113262248435823),(19,1573050),(20,435805674616520401644369838214),(21,123160269013145),(22,71333560143779537324466315),(23,1085491219751624864),(28,75566829690313692826280070),(32,1126002722723922074),(37,79168998334490),(38,15101075519),(43,123158188458017),(44,12214788144),(45,33),(49,1126006022265495725),(54,9187491980683265704093),(56,113261375783055),(57,12215058583),(59,9187573029532230647983),(60,8892344075500691628185),(62,1080969473349263407),(63,1117014766332076160),(68,927811899901853743),(69,1121529910831571119),(70,72844901894744660966826081),(73,8117414157133615882380),(76,70373106761788),(78,1126033512673271955),(80,9187564039925564448897),(86,1103480874954039442),(89,12215058455),(91,1004405532851937419),(96,10805010446),(97,1099011912359174291),(98,869295341987176495),(106,279255614637711374),(108,1035927981128999055),(109,4058639514674678546470),(110,134702188298408),(111,12483518599),(112,123709890822301),(113,35738087710752),(120,103916399558813),(125,1040432130981970062),(126,70373106761776),(133,8892389116999019921579),(139,12886392880),(142,53330474934286),(149,53332220059677),(152,869297544030847121),(154,106114483200145),(157,619044982009659795562175062189),(172,1085468127255675049),(173,792729753027199111),(177,71637378225854510466957447),(182,8523413684433464967302),(183,9187564044322335940742),(184,1053902791313580046),(188,1094504467595583658),(195,128103306305670),(197,73753441132048326315131060),(198,1085489020795486384),(207,1058470170803527819),(208,9187491972433707245713),(223,9664061455),(224,10470252679),(225,1085495068646301872),(226,8486340022609371324448),(230,463901001410535438),(240,1117025757085679678),(241,8966176092742692946054),(243,9187564032779745624237),(251,69823805015482679726301350),(257,75566719230552023475134634),(264,869298093920878737),(266,102814874558598),(267,131945757810735),(268,9224435015573008933037),(281,8929061901822569136274),(282,316948922037989877398458957896),(284,1094498969231794357),(289,12886327359),(290,1053968764628787306),(291,70373106647072),(293,8597218666330316988586),(294,1126029113016328365),(296,1121528812594897041),(300,128658297176175),(323,1094506666081501295),(324,9187573055923462873297),(326,132503232192657),(338,576496489585704977),(339,8670987650767372263578),(340,58337312421501896609693729),(342,72541305137525238454935584),(350,8670811988390934077609),(351,869290946961080477),(353,67404698835511979269128346),(355,576496490122706969),(357,75566571647576290148827274),(358,1040455770616176806),(363,8670811923512096456721),(366,6973445756352802979872),(368,56220806644783688360132630),(369,96768164479022),(371,9224493566767822184658),(378,579418810166048820720061988999),(385,16644980855),(387,109412682498185),(388,136905439715529),(390,74962329877993985443561534),(391,1094503917571219657),(392,16108069005),(396,131957100691567),(405,837755296758890518),(408,72846414752945833545949355),(413,495439944778039343),(424,8892330559207405863110),(427,8634076139426088599690),(431,1094478076094898346),(434,74962256293718160435437736),(438,842273747645841542),(439,1058448728514674830),(441,9187491980684071370912),(446,132506252378321),(453,8707921671312779993227),(458,12282331289),(459,1085496168627699915),(461,14832787602),(462,1126033512673747122),(465,1126033512673779925),(466,3570137421548684402711922130141318),(467,1126033512673812693),(468,8892344067255361183910),(472,510089328794377766164209418278),(475,136903761952921),(476,73450914551758589800177839),(477,1085494517682217105),(480,9150666052579115155622),(482,70730388542092227409985708),(483,1126033512673460370),(487,1067475719784079514),(489,63778184503325),(490,131956832059503),(491,8966176092743834116266),(493,13623582749),(499,977351494393790496),(506,1085491218207842461),(513,4243246592293017018410),(514,1058458625931436205),(524,581901642305974649086738391215),(531,869291496649851040),(533,8670811983992216232071),(540,1116992771736846398),(542,9187573052623585460403),(544,1121528813870096557),(547,932341341542989959),(552,15705358447),(563,131957100494959),(573,1053965465556934752),(576,1035941176878686272),(581,8228090128972100378763),(584,8966176069101918019757),(589,680086978603253777),(590,126457662529583),(592,1004406083547447435),(593,73450729886136376067539078),(594,16107962497),(596,85772108693537),(598,842273747646120104),(603,73148535482360048163152007),(607,5050916748232006472816148891484312),(608,75264561576132710451806408),(610,136355683680375),(612,1117021364273741935),(613,1089997567486255182),(615,15436529783),(617,72846082666535204345479328),(620,1080992567255072880),(624,4543774792309250267780996622565512),(632,75566829645245252704116762),(633,9597050912),(635,75264598474125007253766312),(639,8855491124145817567294),(646,1572993),(652,1085494517749383337),(653,842269349196734606),(654,62129588371516),(657,9224457533572756496557),(658,3285347),(659,136355079839911),(660,8228094636420488282251),(661,3186995),(663,9224462037722206527627),(664,67708074011067850603102255),(665,545000433682071614),(667,74961665642069550936539252),(668,74962293200719305290121384),(669,1126034063570518228),(670,824254950418817166),(671,1053968765232791614),(672,14228807835),(675,85771571175457),(676,128656685785135),(677,1117025762320244814),(680,113259361722383),(682,123155504037921),(683,123158188490785),(686,105563586494497),(687,9224286370945775779996),(688,71637082902291895296458766),(689,864774701003046945),(692,1094477526070542490),(693,999913480378474635),(694,1099011913835569335),(695,9224430486133851685039),(696,4464621008333423632416),(700,1053965471932342368),(703,544971292194111505),(704,842272097506017326),(706,12215238719),(707,15436726383),(709,1053965469784858720),(710,131956831797359),(711,131957100232815),(712,15435948079),(713,1058449279075877039),(714,12886392895),(715,4868365158278864008908126553432206),(719,1126002722723938472),(720,1004405532986278058),(724,614091105900292574227858055366),(725,114912589373578),(727,62129588109341),(729,1080992568462647392),(731,1040455771018903687),(734,75564763632450092364177435),(737,842272098110193806),(740,1085496168560328873),(753,75566497644413467288240266),(754,1035951073422860384),(755,869295345141809309),(756,8892371075658985644174),(757,72846340857850704607821856),(759,16644964481),(760,8228090130621837713547),(761,9187564043226314383566),(762,1121529364297220297),(763,15503999145),(764,75264524655623515695136942),(765,1085481872359006368),(766,1094503917638443206),(768,35736275566606),(769,576525631073607742),(770,9150666051479267770566),(771,33249260347934903160397866),(772,941322697374892064),(773,1126003273486385179),(774,8670987650768647307402),(775,15436030071),(777,16644882551),(778,69520134529876093897367686),(779,16644489335),(780,62266763962474437368209440),(781,123158188392481),(782,1094477525801844870),(783,8966176093294126833865),(786,9224435015571264102539),(789,16242229367),(790,1044962122311065775),(792,71335294344913888814252206),(793,8670987650767506497709),(795,12953419929),(796,1117024663882965175),(797,75566829690313692289499290),(798,1040432131183337622),(799,869298643810074670),(800,106115557187737),(801,508965587939500061),(802,74962367014719950362878150),(803,9187573055923462799541),(804,436899747295928352),(805,16779059407),(806,136904834941030),(807,16644833409),(808,136355549806721),(809,1085494517078286505),(810,1099011914909311159),(811,932347939015483531),(812,495422350444249102),(813,9150670557827942449320),(814,1040428282691068039),(815,75564763632450092364177562),(816,98967926169768),(817,1121528813870252205),(818,619041050934462980788845002784),(819,1053937981860438171),(820,15033663581),(821,1126029113016426669),(822,75566719221539875277357228),(823,355818458577109018),(824,8523395675534191083655),(825,35738288914461),(826,508942496181911584),(828,67404735729000126688329882),(829,797203658860584992),(830,1085496168627437740),(831,133605897412719),(832,137451504312474),(833,1049409090042642548),(834,15704383567),(835,1044962122311016617),(836,15435948139),(837,6862977020473640075402),(838,5050916748227246654317405447618592),(839,85772108308513),(841,1085497268072095913),(842,1126029114626760843),(844,130300718579772),(845,1126029114626662539),(846,12483526683),(847,64874877435929),(848,576525630402183215),(849,103915594293390),(851,1085491220020134095),(852,1094503917571096749),(853,1040455772629557383),(854,85216312082446),(855,136904298930380),(856,136352328163480),(857,1121529363693240532),(858,1062978719843836074),(859,9187577558973267247304),(860,1089941486688977000),(861,8486326530506415587462),(862,106115020226720),(863,1094477526070509718),(864,64878769872943),(865,8670811988390866698375),(866,133056342990967),(867,7637740269920173834383),(868,136905573990569),(869,1094498968359362743),(871,576527280475324478),(873,127007620407462),(874,130307833176236),(875,9224214310601817776275),(876,1044962121035997319),(877,508967238213845066),(878,1121528813870252208),(879,75564763632452841478873227),(880,1058448728716075162),(882,8965959893569615552647),(883,1117015863091535904),(884,1126034609567867050),(885,355818457570426897),(886,16309272763),(888,9187577560622870315190),(889,1121529911972421813),(890,9150679564477508780242),(891,53330474934294),(892,1040455772025577647),(894,869293695874416782),(895,1085494518957400233),(896,576525630402322494),(898,75566534713553545852207242),(899,16309379294),(901,136905372827817),(902,8966176068551625236614),(903,837765199746654355),(904,1094503917571096746),(906,999913480378728583),(907,9224214307853374431371),(908,842272097505501199),(909,545000433883291736),(910,136904701657257),(911,8966176093294126809288),(912,1044962122311254216),(913,1040455772629491847),(914,66528373276776),(915,1121530463808970968),(917,9187577559523358728417),(918,1099011915513651410),(919,495454788252196881),(920,121509860958346),(921,70375254392864),(922,544971292731113504),(923,9224435015574619799756),(924,43433863675926),(925,8892389088408227872910),(926,1121528814205984976),(927,64878770241598),(928,1126002723126591515),(929,9224462011331243327658),(930,619043167144997189638667059339),(931,9187573055923462873301),(932,130304208887976),(933,14564352151),(934,1013431975707648145),(935,72846488431803294284234784),(936,8671010152272834715817),(937,78619242397722),(938,9187564044875917402320),(939,8634112124787028901935),(941,16711688364),(942,1053939631262097546),(943,105561036013630),(944,8966198612941531087050),(945,576525631073411134),(946,792729753094414482),(947,1004405533187612826),(948,1085473625619144864),(949,9187564043226314293448),(950,72846451641952372308476079),(951,544757697290793403921059741836),(952,576527280475308124),(953,9224457507731615899821),(955,75566608324875160833597610),(956,1094504467595583690),(957,1008912431685042223),(958,127008761258150),(959,15101321294),(961,15772401851),(962,1085496168560730313),(963,495454788252196878),(964,1121528814071316649),(965,8560329705972183711912),(966,1085473625350742184),(967,1044962122311278798),(968,1044962122311344334),(969,1126033512673460379),(970,75566792796825545340256426),(971,1085497266461343889),(972,842273746773524627),(973,1094478076094898330),(976,83017288908826),(979,53199119357155448965939336),(980,1058462474557808840),(981,1085496716772614289),(982,9224218816399394660499),(989,85222352937094),(990,8375353294700285845542),(992,9224453029973129044138),(993,74962367014719950362837190),(994,66528171900990),(997,869290946491195534),(998,544971293200916512),(999,1747432393037717551),(1003,9224430486133851676826),(1004,4464548950739855573017),(1005,1094503917571219669),(1006,1085463729074946190),(1010,1085463728604979342),(1011,1044962122311000233),(1014,1126002722925281450),(1016,8117409665079062012051),(1020,1121529913046163637),(1021,1040428282691272873),(1022,106115557187752),(1023,1126003273486385299),(1024,34087008182286),(1026,8265082710607321956496),(1027,864795044317896860),(1029,75566829861463123251609746),(1030,127008760782983),(1031,1085486821436653744),(1032,1121528813870399654),(1034,1126029114627170474),(1037,544750442702745451429784289418),(1039,9224457533572756381866),(1042,1491007),(1043,136901480054956),(1044,56826413423925238221193362),(1045,9224218816400871252138),(1048,932341339932188806),(1049,16711606444),(1050,1572927),(1051,1126036262593773746),(1054,1040455772562309254),(1055,9224439492782746607786),(1056,1094503917571063974),(1057,137451504312490),(1058,11745444009),(1059,9224471048769349501074),(1060,1085495068646342832),(1061,8670987641421523443850),(1065,995390085313699978),(1066,9224430507025579335855),(1067,495455339819950122),(1068,43434668982289),(1069,1022377595801264170),(1070,62126769430560),(1072,72846340763301508094984358),(1073,123709286916241),(1074,96768768532615),(1075,1062978720112394410),(1076,9224457533572756398253),(1077,9224466535822732624050),(1078,1121528814205984944),(1081,1121523315976298665),(1082,614090803558139179633424580776),(1083,954879133305340103),(1084,75567051303474946289451189),(1085,1040455772226904243),(1086,72846451650961772264423600),(1087,1121524415823773900),(1089,1117024664621293736),(1090,123155503849561),(1091,1080981022584717456),(1092,136354475475033),(1094,74962292998031483535220909),(1095,1085491219280551951),(1096,128104850071694),(1099,8634098642579275219111),(1102,9224489063168194543794),(1103,58829241442318),(1104,64878770217022),(1105,9224218816400804126867),(1106,66528373227582),(1107,72846488431799445993537568),(1108,128106460790951),(1109,106115154477228),(1110,106115154411688),(1111,12953510060),(1113,114912791191690),(1114,8523413690482456576143),(1115,128658296397871),(1116,74962293209700666021634215),(1118,138004951490731),(1119,9150666051479267508390),(1122,9224453029973129003178),(1124,16241336437),(1126,85772310077578),(1128,1523775),(1129,1058442681200779430),(1130,75264524642109965081100456),(1131,58830046748731),(1136,1085495067438088337),(1140,16241319991),(1141,837769598330101899),(1143,75564800543959785655361706),(1149,279249017567920145),(1152,98967926202513),(1154,576525630670618671),(1156,129207850950711),(1157,1040455772562309263),(1158,824255500577259655),(1159,1035941172583776318),(1161,9187573052624927580329),(1164,75264524655624065786445995),(1166,1085466478122492072),(1167,132503232192687),(1168,1080924390889898026)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a4040c4090e39 0x28e26786170b32 0x9dc2da8789042d 0x1642c480a303be) (w 0x1e2449040a38c2e 0x1fec2e884010312 0x13ec051891310e6 0x16644748617099e)) (q (w 0x22051c05903be 0x88c11f80c30942 0x16bc2e840a78976 0xaec0db857702f2) (w 0x63c28d80230546 0x154c32e80a7029e 0x141402c81df03de 0x28c04585b509ce))) (q (q (w 0x133c30b859911d2 0x11043b940238002 0x191c1cc880e8117 0xcb4045814f0de6) (w 0x22e273886d0dba 0x28c04580230ba5 0x430b859911d2 0x8e267805903be)) (q (w 0x4c40a086f70b99 0x15dc30b82790166 0x154c0f585b5026a 0x8c2c4805903da) (w 0x9f2045c4fd0002 0xfbc1db85cd011a 0x11a414d849f0e4e 0x21b436e84410e92)))) (q (q (q (w 0x22c2e9850511aa 0x139c30b84cf029e 0x77c000859911d2 0x16601180a300b2) (w 0x139c282823f0789 0x1fe44848223029a 0x185c474802300b2 0x110a011c5990002)) (q (w 0x88c273829b0312 0x1744230867f0802 0x16600087f90812 0x1434045c5950a01) (w 0x1fe433f80590566 0x140202cc0230002 0x1434046c5d108e6 0x18cc46240a380ee))) (q (q (w 0x165405184090336 0x139c011850500ee 0x28e02c84870002 0x16142c484790e7d) (w 0x1622051c0230146 0x140423c867f10e6 0x29e011850d0b2a 0x204054c8a10ba1)) (q (w 0x8c05380770b0a 0x21fa040c0590002 0x1bc43c583d70972 0x139c2048505032a) (w 0x8c00085850152 0x29e02c8081029e 0x16540d981790151 0x228c03b818f0eca))))) (q (q (q (q (w 0x2040a780a70c76 0x139c01180590146 0x8c28040598002 0x20609f802a80ef) (w 0x175c2e884730a65 0x28e02c88250046 0xa9c01d83d70639 0x9d40a786a9032a)) (q (w 0x2274109869f0aca 0xa72053c40909ce 0x139c11182390f26 0x173401586e68153) (w 0x139c02d80a70c96 0x29e20487070152 0x16c05385710b69 0x1642eb80230b32))) (q (q (w 0x1662c480010146 0x29e0db81b30b25 0x53c0ae82cd0ff5 0x1640cd8179014e) (w 0x28c20487070152 0x8c04540598002 0x76406c81d68117 0x173c23a873e8147)) (q (w 0x166416980590046 0x434069868080b3 0x1de2c28076815f 0x2d6284858908f2) (w 0x2f6087805106dd 0x1992063c169088d 0x23402d80c989d2 0x8c28685950b6a)))) (q (q (q (w 0x1cfa046c001016a 0x20942e884730046 0x23143a8840c8197 0x13a4031819b0ffa) (w 0x14a42cb838a819b 0x854004855f00d2 0x141437585bf018e 0x1f5c06987ff00b6)) (q (w 0x231441581fd0aa6 0x13a4031819b090e 0x18c462840d104a 0x164066819b09d2) (w 0x424380b50196 0xd1420f4059811a 0x10b40ae81db092e 0x1cd2031c14f123e))) (q (q (w 0xc0400b408d80b6 0x57428c81db083e 0x77c16340b5885a 0x9c433e850d0b6a) (w 0xd140ec40cb829a 0x247c03186dd031e 0x18e2eb84290836 0x18c13980cb0ac9)) (q (w 0x175c21487270f22 0x17d4031876a8197 0x32c2eb84df0482 0x1642e985990002) (w 0x21a40cd859e80c7 0x175c439806309d2 0x18e00080590ba6 0x1654065c2df0b69)))))) (q (q (q (q (q (w 0x16c24b81df03fe 0x1c92066c0590ba6 0x1e3a067c023084a 0x141420d80cd0692) (w 0x40cd84e908ba 0x19f2066c507019e 0x16d2067c4930eee 0x3460ef81ff0e6a)) (q (w 0x1642e9859900b6 0x141c01184d481b3 0x106c1a2878e81cf 0x7640738425092e) (w 0x16c06880590ba6 0x34602c85d30b32 0x19f203cc13300f1 0x63c06c80e78d06))) (q (q (w 0x141c46480cd01a2 0x174c000802300c6 0x63c073406380b2 0x3360ff85070336) (w 0x7fc068c8450145 0x401180cd01b3 0x22a066c0590ba6 0x141c000819b08a2)) (q (w 0x524064867c8117 0x16c04580a30496 0x141c02c85d30002 0x232045c5b50b2a) (w 0x3342da808b03be 0x210a045c0630b32 0x66c48f808d89d2 0x3362e980c98a7e)))) (q (q (q (w 0xc542df85870671 0x13a422e835b0682 0x7643c4849700a2 0x174c00080a30496) (w 0x66c29f40e780b2 0x334073c0e701db 0x4011850d0b2a 0x22c2eb806300b2)) (q (w 0x3640c7875a819b 0x22c2eb80cd01b3 0x18c02c85d30002 0x174c06c80008117) (w 0x39c00040cd80b2 0x3342ca850d0046 0x165406484b30bae 0x12cc2eb80cd0a1a))) (q (q (w 0x8c00080630116 0x18e2ea80590ba6 0x174c206808d0ed9 0x18c207819b00b2) (w 0xac29b40638002 0x1ce42df408b8bae 0x9bc32580b3011b 0x22c00084e900b6)) (q (w 0x175c46485070a0a 0x18c2c480230e7a 0x13a420680590ba6 0x1d0a045c001081e) (w 0x420784e90896 0x9bc444871a8193 0x222066c4d10b9a 0x232428380cd06e2))))) (q (q (q (q (w 0x33413885d6819b 0x161401180c90116 0x1642e980630b12 0x112c349814e8117) (w 0x174c0458795032a 0x103c274840d00b2 0x141c277408b8002 0x9dc22f85d71192)) (q (w 0x22c15187fd0d26 0x103402c85d30002 0x3261e585cc8117 0x86010857f0aa5) (w 0x16c2e6871b110a 0x16d403185890046 0x3362bb88c90116 0x16c1c182a50aa5))) (q (q (w 0x17341e980cc81b3 0x162402c85d301b2 0x22c2da850d00c6 0x19ec28c40cd9192) (w 0x3343a78465029e 0x1434207840d00b6 0x18c2c2808b0b6a 0x39e2cc80590ba6)) (q (w 0x16c079c2d70aa5 0x161404585b5081e 0x13b207bc00100c6 0x1b7422f80d90192) (w 0x162407b828d10da 0x22c2da850d081a 0x175c02c85d300c6 0x182436e40c981ce)))) (q (q (q (w 0xebc079805b051a 0x12c439587270b9a 0x16c07385d70192 0x1642e980630b0a) (w 0x14342068001081e 0x1a0a064c08b0b6a 0x3342f5850d0046 0x161402d85d71192)) (q (w 0x143402c85d300c6 0x3f2066c08b0b6a 0x143406cc0630b0a 0x1c9a073c08b0b6a) (w 0xe0c12085cd07ce 0x39c0ef849706b6 0x32407b80cd0852 0x16c206808b0a1a))) (q (q (w 0x222045c0590ba6 0x18c2c485850046 0xd6c02d87328113 0x174c04483710b9a) (w 0x18c03b408980b2 0x18c105878a80ef 0x1642e984970116 0x22c06c85b48117)) (q (w 0x77c03b84830b9e 0x162402c85d3092e 0x1ae203bc08900c6 0x10a42eb84250046) (w 0x1de02c85d300ee 0x1dc044c6a10b9d 0x18c2c485850046 0x2843b4875a80c7))))))) (q (q (q (q (q (q (w 0x141c28585d70b9a 0x403180778a1a 0x1412031c0590ba6 0x88c42340818102) (w 0xa6a045c0c309ce 0x262050c29d0cce 0x402c85d300ee 0x149429640998b6a)) (q (w 0x104c047821b080e 0x23e0ab824f04a6 0x16d4061c05b0ce5 0x26615180988193) (w 0x120c26a84b5011d 0x126401182850b32 0x175c212807700c6 0x10b42e78001086a))) (q (q (w 0x1ff448280590ba6 0x174c03b80230132 0x92a047c00100b2 0x18fc3fe842d01da) (w 0x174c03b8023050a 0x4047858900b2 0x1622047c8250132 0x174204cc585120a)) (q (w 0x1dcc04040cd920a 0x174c03184e70c6e 0x206000808f00b2 0x20405980af0501) (w 0x18c273805b05ca 0x206412808f0002 0x15da057c8250191 0x16d402d80af0042)))) (q (q (q (w 0x1a7c048821a8043 0xb7c3e7852b021a 0x166402d80b30f9a 0x18c24c8023050a) (w 0x402c85d300ee 0x15942da85d7104a 0x174420485228123 0x139c241847f0b9e)) (q (w 0x175c0108090815f 0x10543a981da8043 0x34c29c85050152 0x20ac31d819b029e) (w 0x20401085890ee6 0x174c03184e700b6 0x2094047800100b2 0x1ef43784081830a))) (q (q (w 0x79c19781ba8123 0x53c177819508ca 0x8c04884bb0972 0x23c212800100c6) (w 0x120c2e98433086a 0x204326859902ae 0x1dc01180cd00b2 0x1642e988250002)) (q (w 0x53c20587f88123 0x2442c487730ade 0x174c04084350852 0x403184e700b2) (w 0x66c2054081811e 0x88c3fc80918536 0x1622064c4e7123e 0x10a432680c90d42))))) (q (q (q (q (w 0x403b80630046 0x174c0408825011e 0x120c30340c980b2 0x141420480a8819b) (w 0x2840c480cd0b9e 0x8140a782230536 0x139c2cc81bd0042 0x402c85d300c6)) (q (w 0x6040ef8825011e 0x32a010c0c90102 0x77c010858903fe 0x1dc02d88250102) (w 0x8600080590ba6 0x174c0ff81df022d 0x1dc04c808180b2 0x8c00080590ba6))) (q (q (w 0x10243c5408f8ba2 0x62406680998b9e 0x1ff40a782230536 0x139c2cc820b040a) (w 0x402c85d300c6 0x16242c281df0042 0x18a050c08f0102 0x23c04080210132)) (q (w 0xa6c0c480cc8133 0x102434340c983be 0x8403185cf0132 0xb74064408f811e) (w 0x77c2e9807700b6 0x16403184e70b6a 0x23c05085850002 0x26604085890b32)))) (q (q (q (w 0x88c14681bf0399 0x2042c4808f0132 0x174c031859903be 0x1402040c00100b2) (w 0x1642e9802300ee 0x166424182d10002 0x1e2c204867c811f 0x21aa04cc14b029a)) (q (w 0x2862fe84090602 0x28433e81ad107d 0x125c249832d09ce 0x8c05785008143) (w 0x1664168800100ee 0x8e02c85d300c6 0x58c19e870d08b9 0x19f42fe84090f1e))) (q (q (w 0x427380a10046 0x26424b8493065a 0x2040de808f0b9e 0x1642e980630042) (w 0x23e19880ce8047 0x84047819b01a1 0x1642e9806309ce 0x401185890102)) (q (w 0x39408e85768133 0x2441285cd0542 0x14432b81c30c3a 0x66c0eb81d9002a) (w 0x18c2738021011e 0x162404080590ba6 0x1e3a050c0010046 0x23c05080990812)))))) (q (q (q (q (q (w 0x2040118589092e 0x174c03184e70042 0x5a000c00100b2 0x225c32981db0da6) (w 0x5f43304017829e 0x1832011c2e50043 0x20d406140598812 0x20613385ee80c7)) (q (w 0x99c03f408f8a1a 0x28640680fa8133 0x1fea061c3d10af9 0xad447740c983f6) (w 0x32e28181f1031e 0x33618d819d08b9 0x41a04bc0970f59 0x5d41b740cf873e))) (q (q (w 0x16aa068c19b03b2 0x18ac28040d9806e 0x56448e81d681cf 0xa540ee40ed843a) (w 0x140c33640f38a0a 0x3e60dc845a81ef 0x3843a6813706e5 0x21c0d581a281fb)) (q (w 0x3b60cc80ec8207 0x44a086c4e9103d 0xb242da41178aa2 0x16d432185768237) (w 0x6ea08ec64d0ba2 0x93408e411f8326 0x5140428083067e 0x53c24580430cd2)))) (q (q (q (w 0x61c28184110862 0x21600183dd0056 0x20d4042858d01cd 0xf742528229043a) (w 0x1f416f408584ce 0x20d42c48531023b 0xac252855504ce 0x184042412787ba)) (q (w 0x10740734085824e 0xa7c1c5852f0b1e 0x64c28181af0366 0x10e0218028824f) (w 0x20d408e412f8006 0x10a08ec3dd0aae 0x14c4093811d00c2 0x53c2458589028a))) (q (q (w 0x99c1358255106a 0x874114802b010a 0x10e1ee84a50006 0x664034825503b9) (w 0x1d5a021c04300c3 0x64c206862b021a 0x10841a18662810b 0x53c12a80850852)) (q (w 0x20d42c4821d0452 0x184133826b0a1a 0xb6c29840438086 0xf3c2ae84950706) (w 0x9b40a7848b051a 0x99c41a85890a1a 0x10c038821d04d6 0xd4019829f0546))))) (q (q (q (q (w 0x20d408740338a06 0x154414f803581a6 0x140c030c207035e 0x124a042c55d0326) (w 0xe4c1d684dd0ac2 0xdf435783eb111e 0x47a08ec83506ee 0x11a4023803f051e)) (q (w 0x5140978385100a 0xcc1848085023a 0x2ac2ae814f0326 0x10c13385890916) (w 0x8a4135826d044e 0x154401a403f843a 0x61c1e781b9010e 0x15740018497092a))) (q (q (w 0xfc030826d04ce 0x53c24581930aba 0x9b413385890066 0x87413580430a06) (w 0xcc12a80ec8067 0x6642f885a08067 0xfe10e8826806b 0x20d42ae82ad0b69)) (q (w 0x99c04785890087 0xd401f80b704da 0x193c3bd40338066 0x32c01ac2670b12) (w 0x11e0cd86b4807f 0xfe01f821d1155 0x18613180cb1159 0x4ec2ec84030bbd)))) (q (q (q (w 0x85433440858a06 0x12643b8840f0b6e 0x6542c585db010a 0x98c12e8679018a) (w 0xad4281829b0312 0x99c01f8061115e 0x177c42d889c810b 0x162c0c485b3010a)) (q (w 0x65412e80c50bb6 0x22bc28182b50536 0x216133803f00c2 0x227420a87a10d7d) (w 0x1b3c2ef40878a06 0x214249865b010e 0x6b406980c50b16 0xb5408a8195034e))) (q (q (w 0xad4281829b0046 0x19e41338061115e 0x193c131803f04ba 0x193c062403f84ce) (w 0x1624133803f0bc2 0xafc0a7403f80c2 0x216132868e80c3 0x98c042825d00c1)) (q (w 0xf8a030c589022a 0x9bc2eb864f110a 0x2161e580611156 0x20da043c03f0b49) (w 0x59c12a81910816 0x53428186fd03b2 0x22e427f408f83e2 0x6b40c8808f0d8a)))))))) (q (q (q (q (q (q (q (w 0x193c37e81d902ce 0x23e0f8814d0bae 0x23a055c16711a5 0x21404382cf09e6) (w 0x22e2030c58900c2 0x21637e81d9035a 0x1860de826700c1 0x21e2ec84c70c05)) (q (w 0x7c40d481d702ce 0x178401f85a7059e 0x1842ee82670ca2 0x169c1678086811f) (w 0x13cc37e40878bc2 0xb9408a808702ce 0x53432885dd011e 0xfc03085a703e2))) (q (q (w 0x534042408784ce 0x2ac2bc408583e2 0x1e1c2ed408f8bca 0xd1c0c885c1011e) (w 0x22e424a81d706b6 0x21c042805103e2 0xb92047c06104ce 0x169c04781b70182)) (q (w 0x21c0428051007e 0x1860f8806104ce 0x21628183db08a9 0xd601a8061115d) (w 0x18628682430a01 0x102043c2890cc5 0x2034345404182ee 0x23e0b3883d0006)))) (q (q (q (w 0x1fc05bc77f0069 0x209441a84f904ce 0x31606981008183 0x1a8a040c0810131) (w 0x14c06a40cb8ea6 0x141c2d8855b0b06 0x193c09c8141022a 0xfec3c6818c80a7)) (q (w 0x193c1b88053005e 0x26404080c104ce 0x193c03f402f8b12 0xbe131802e80a7) (w 0x99c03f85070b95 0x16a2017c02f0133 0x1254293816708ca 0x99c1b881c30752))) (q (q (w 0x7fc12e8263029e 0x264133807f0c9e 0xbe05b8081005e 0xbc01f826700a5) (w 0x2643bf80808133 0xbc03b807e8103 0xfa03bc2670102 0xbe01780770efe)) (q (w 0x25a00ac0150dc9 0x10201fc6d70352 0x1e6c27385690352 0x153a020c22904b6) (w 0x1de2a385730232 0x2152040c4e90fad 0x654086409989d2 0x356242833a816f))))) (q (q (q (q (w 0xe2076c2a90ab9 0x29c023403989ce 0x29e0a4812e808f 0xec2080c03b0e89) (w 0x145c16d410d8236 0x2d60fd80b48233 0xe9208ec2c90559 0xb2416f411f8292)) (q (w 0x4be2898500824f 0x219c249841508b1 0x75c23287dd006e 0x12a01bc1f50322) (w 0x11e4086404b85aa 0x47e0f9811e821b 0x56a09dc05d0b11 0xd4029413d80d6))) (q (q (w 0x200409c8576806b 0x154c02a804d022a 0x14e01a8141005e 0x4e60f886a305c9) (w 0xcdc2a88589115e 0x4fe0288053005e 0x1440fe8139084d 0x4ec029813f04c6)) (q (w 0x141c2eb413b805e 0x2234172413f80fe 0x17420a0c053040a 0xce418a83170cd6) (w 0x4fc2c48503090a 0xb942fd835b0282 0x14c09d802f040a 0x34c025413b915e)))) (q (q (q (w 0x1fc281829f0b12 0x8c17281f10bde 0x97409d8131056a 0x8e12e88ab00a6) (w 0x154c2d2805b10b1 0x179a025c02f0046 0x2294186407f80a6 0x2a09fc6130bde)) (q (w 0x19ac06c831d05d2 0xf5409f889d0816 0x75c02f816704aa 0x6d413281a90272) (w 0x84403f86bd0582 0x140c017833703fa 0x8c09d8035009a 0x2e029804b04c6))) (q (q (w 0x98c12e8135029d 0x134280404b8096 0x121409d85ef006a 0x14e017800b0b12) (w 0x174420486990109 0x15dc15583d111ae 0xbc02986130b4a 0x12c011813b0bde)) (q (w 0x2c2c4848503c2 0x13409d802f0bde 0x2e09d8639006a 0x2a011c8bd0845) (w 0xbe013800b84ce 0xbc2b4840d016d 0x6a443388b30076 0x6dc0d784950882)))))) (q (q (q (q (q (w 0x18ac0e28500805f 0x2c30d88350a1a 0x1e5c19f87830e0e 0x6a4433802f06e2) (w 0x6dc0d784950882 0x125406c87dd0b12 0x6a422081af10ce 0x2c412402f836e)) (q (w 0x1a6c0684035906a 0x10b43f3404b9096 0x1362818869029e 0x11c02c88eb1139) (w 0x140c0a783650322 0x116a026c409009a 0x7d424a80539166 0xde2328191006e))) (q (q (w 0x76202fc4710e6d 0x20a203fc69b0f82 0x216281860d0d2a 0x115202cc19100b1) (w 0x4e628183350652 0x183209dc69501d5 0xa0a03fc50300fe 0x5f415e413f8016)) (q (w 0x50e02e85c68283 0x11720a2c6c703b9 0x16e20a3c4550e92 0x20a9c5bb08ea) (w 0x9e01381558016 0x51c0abc4bb10f1 0x1b41bf80fc82b3 0x7ec00b849680db)))) (q (q (q (w 0x9642c4842d0fce 0x5e0a4814b0a92 0x14402e87cb0b11 0x234419581130952) (w 0x2c3af40fd8d3a 0x5e00b84668297 0x56e0b081850841 0xa6c3ff849f0109)) (q (w 0x6d40d5835e810b 0x5ce24c85f482c3 0xbba0bfc61d0dc1 0x16d20c3c7db061e) (w 0x2c02b418d8016 0x6a612f86608327 0x40a0d9c06b0d85 0x12dc31541038eba))) (q (q (w 0x1bb425b41b98dda 0x1254234831e837b 0xbd20e1c0030e2a 0x71600182e90616) (w 0x22da0e3c00b0c35 0x1624060814b0f06 0x6f60de81b9066e 0xd5c00d80f304b5)) (q (w 0x6f403581650366 0x143409340f38006 0x154c2c481e90016 0x52e18c814a824f) (w 0x56c35885e3027d 0x140c001800b05ee 0x63209fc3dd0056 0x3cc1ee81c7024e))))) (q (q (q (q (w 0x2c28682de824f 0x1ac0b281db03be 0x63419b80c1024e 0x3ce07983dd038e) (w 0x49e12d81850959 0x174a0d9c00b0d62 0x30404441bd90ba 0x184c005850d066e)) (q (w 0x56c44140898b12 0x22417b86d906ea 0x1eac2cf415b81e6 0xc0c36085d30776) (w 0x140c09f84531082 0x1aac0ad867106a6 0x1624044816b05ee 0x2260798065031a))) (q (q (w 0x52a09fc1c50875 0x1f9409f86d90c26 0x2240b2842b0a7a 0xcdc06080f300ca) (w 0x138209fc26d0113 0x6842ae414b87ba 0x56e00581150326 0xd4a0c9c1bd0b11)) (q (w 0x70c18f814b0022 0x94405b828d05da 0x8a4206819306ea 0x194001818d0016) (w 0x53c079813f02b6 0x46044826b04c2 0x119414d85030385 0x81c3cb81ad036e)))) (q (q (q (w 0xf1c073414b86ea 0xaec14d81950816 0x304281876701d2 0x14005850d066e) (w 0x6e428040e78006 0x440a5858d01ce 0x2c2868261029e 0x22419b80c104d6)) (q (w 0x10a40de401181e6 0x6340ad80110db2 0x162409f808901e6 0x76c13089008023) (w 0x194044801102ca 0x196013801181e6 0xf1c04f809b0081 0x1852020c2290d96))) (q (q (w 0x1402044c00300d2 0x26e41a850d04b2 0x5940c781f503ad 0x65429782ca81cf) (w 0x3ce23284e90bfa 0x143441a811d0c31 0x4fe1e0841c823b 0x23120a5c20308ad)) (q (w 0x96a0adc19b008e 0x1400d8233052a 0x8e45e8023107a 0xb920c9c21f078d) (w 0xd428041a18c82 0x56e274815a8373 0x19f20e1c4d307f5 0x4c1b741c583a2))))))) (q (q (q (q (q (q (w 0x66c42140138032 0x13a437440198a06 0x10b408541c78336 0x1172064c0b50192) (w 0x42e28181d9069a 0xd5a064c1fb0191 0x24620e5c359007a 0x59c3cc41cd8852)) (q (w 0xa6c0d787ec83c3 0x17520f2c16703ae 0x4a42b341e79082 0x7ae38385d48253) (w 0x17520f6c1550a19 0x1bb42ea41ef89ce 0x7f625785d483f3 0x14020ffc409086d))) (q (q (w 0x7b40dc420383da 0x3fc42987f0840b 0x53407282b9014a 0x1dc0d084a881cb) (w 0x9a072c11501ca 0x198c27b40ff850a 0x81e34285be8343 0x102c2c485e90aa5)) (q (w 0x14402e80550ba6 0x1744087851d0082 0xac41e880270002 0x16d428180d7106a) (w 0x15dc02d83dd0b7e 0x8a434082c28413 0x18c2da420b8a06 0x15d4380857a80c7)))) (q (q (q (w 0x18c0f6883507ba 0x34c105869c80c7 0x32c3f6420d8002 0x16c41a819b06be) (w 0x140c000820d0412 0x9b43dd84a28197 0x9c10581c10196 0x18e00080630c26)) (q (w 0x32e33780e30b45 0x22440a7821f0b6d 0x18b404781e31216 0x1a74065858902ce) (w 0x16d402d88350082 0x18c204850307ba 0x12340ec40638412 0x67434d86050e6e))) (q (q (w 0x14ec00482eb05da 0x140c026823d044a 0x78c454815d0812 0x1fe0c8807e809b) (w 0x1024281864500bd 0x2dc216814e811f 0x2065c4090152 0x9b4000406380c6)) (q (w 0x3640a3817081c7 0x7061ad850300a2 0x4c40c5841501f9 0xfcc059827d026a) (w 0x1adc271877f01c6 0x1b240a7838306fe 0xe7c08440fd87de 0x12401382bb0ada))))) (q (q (q (q (w 0x53c07e800b00c6 0xfcc1f584b90d92 0xb8207ec86307de 0x9f41fa87690952) (w 0x3aa084c0350166 0x24c0dd8105032e 0x6ac02280528127 0xbc03184910126)) (q (w 0x11942c481090016 0xf74443848f006e 0x3f407183f307d6 0x140c364814f09c6) (w 0xdf40ff402f87de 0x1b24185802f0a76 0xbe1f7850309c6 0x19ac04982e500c5))) (q (q (w 0xc8c1978405049a 0xfcc1f58503065a 0x16242a8833880a7 0x9340f883150127) (w 0xf74281806305ca 0x412075c3f306b6 0x9340d888b30076 0xfcc1f583dd0a06)) (q (w 0xec02281048213 0x6ac07c403b9166 0x140c075803b0ede 0xee1f983eb07ba) (w 0xc5445986250125 0xec0d7866b036e 0xf543bf835b0a06 0xad4031403b87ba)))) (q (q (q (w 0x124404240458576 0xf742818195008a 0xe1c30f803a810b 0x38c1ee805306fa) (w 0x9ac000403b8972 0x3f401d814f00a7 0x1602017c02f09ba 0x1dfc0b880510aa2)) (q (w 0xf740a78177002e 0x5e01780fd06b6 0x102c14488870edd 0x18c13e804102c2) (w 0xfcc1f583dd0a06 0x52401780fd01c6 0x9c0aa8017008a 0x112c35682a0802f))) (q (q (w 0x67a017c0350a06 0xbe400f80090202 0x140c118802f097e 0x1c2c059807307ba) (w 0x44c062855c803f 0x7c003804f0222 0x1e2403885890aa2 0x2cc176888710c2)) (q (w 0x1b2413586b30756 0x6140bb817d0306 0xfac01a83dd0292 0xc2407183f307de) (w 0x103a00fc027002e 0x1aec0b7878f01e6 0xfc17d87670f32 0xf742818005044e)))))) (q (q (q (q (q (w 0x103a017c3770612 0xee3b5886d08ca 0x18ac20680b70135 0xaec3b7403b8076) (w 0x136433a85b4808b 0xcbc20280450952 0x221c1c3807d0646 0x38c1f983eb07ba)) (q (w 0x11601a85890612 0x138c01983ab1035 0x6bc247829f0536 0xec1be86610362) (w 0xf742818045005e 0xc241f783f307d6 0x75c36f806e805f 0x140c07381f50fba))) (q (q (w 0x242a01dc18f07ba 0x10140b380fb081e 0x221c1c384c10646 0xfbc1ee818f0076) (w 0x9f40a7802f0612 0x5c0718027003e 0x364053401f82aa 0x7043bf402f9166)) (q (w 0xe0c1ee84670292 0x108c31580608077 0x20c3518307001e 0xfcc0da81af0076) (w 0xe0c233840f0292 0x243408f403b87ba 0x6ac14d8026808b 0x140c00782550106)))) (q (q (q (w 0xa4c06f400f87e6 0x6ec014800d04b6 0xfac02487a7020a 0x3c021814907e6) (w 0x11ac1f980450b12 0x3e0f6838306f2 0x1d4030880d0c55 0xa61ee8467081e)) (q (w 0x6ec014818f004d 0x9f4007807b005a 0xe0c1bc846b0292 0xc2400f81550076) (w 0x6f2007c0e3002e 0xa62c485b500b6 0x7c1c1800f03e6 0x3b408e400f82aa))) (q (q (w 0x7cc0d781090b12 0x5241c180e307ba 0x5541c18028805b 0x51c20680ab003e) (w 0x9f4007802d005e 0xfcc1ee85030292 0x55400f801701c6 0x197406a8588801f)) (q (w 0x103421082f105f6 0x174171402987ba 0x17c233817100a2 0x6140bb817d0052) (w 0xde43bf800f029e 0x5c184801f0706 0x3e1ad83dd0a06 0x3c00bc2610001))))) (q (q (q (q (w 0x7e01a8762801f 0xa609281210a89 0xb60f680350871 0x16f200fc1ed003d) (w 0x1624375819b04d2 0x174440082a50aee 0x16c2a98055113e 0x9c1ad80350a06)) (q (w 0x16d40f6877f0002 0x103a017c0010016 0x6cc31684210832 0x9c00783dd0d7e) (w 0xa9201dc00102ce 0x7b4487404383da 0x11424d803a808b 0xa401a80430b12))) (q (q (w 0xf74000877f031a 0x1cbc2e8402f805e 0x184c18180410812 0x140c2a9802f09f6) (w 0x3c000877f004e 0x104000402f86b6 0x17dc21d403b804e 0x3c1ee86130f1e)) (q (w 0x10e017837f0706 0x119c2c4807f01ed 0xe0c3bf83dd090a 0x10c0dc4045805e) (w 0xc0a021c1ed008a 0x1404022c6130812 0x7b401a800f0086 0x174418b86da801f)))) (q (q (q (w 0xe0c3bf84010ba6 0x3e021800f005e 0x1dfc00784770ba5 0x1cb2007c02f0706) (w 0x1752017c6f5097a 0x10240ab404382f2 0x88c2ea404989ca 0x15611285d4809f)) (q (w 0x175202ec4a70ba9 0x13942ea405f8956 0x1be20485d480c3 0xf8a038c499081d) (w 0xe3c2ea407383da 0x1ee0f684ec80eb 0x13aa03ec1ed07c9 0x8a42ea407f8932))) (q (q (w 0x26e25c85d48127 0x1752053c22d0ba9 0x7b416d40ab8456 0x2de24c840c8167) (w 0x1752062c6bf0ba9 0x1d1c2ea40d58dea 0x37e2fe85d481b3 0x1752071c3a70ba9)) (q (w 0x1de42ea40e7873a 0x3b60f6823481d7 0x1752079c53b0ba9 0xe8c2ea40f78f86) (w 0x3f637885d481f3 0x1752080c7610ba9 0x22742ea41098ff2 0x44e38f85d48223))))))))) (q (q (q (q (q (q (q (q (w 0x175208ec6550ba9 0x15b42ea411f86be 0x49637985d48243 0x1752098c80b0ba9) (w 0x1c442ea4135878e 0x58614385d482af 0x18aa0b7c4990605 0x126426541718932)) (q (w 0x5e624c854a82ef 0x131204ec09d0ba9 0xe42ea41858932 0x62e21e85d48073) (w 0x17520cac1ed048d 0x2a42ea41978ad2 0x67e1dc85d48153 0x1752057c0af0ba9))) (q (q (w 0x21c2ea408b8116 0x17540f684f0810f 0x5600a85d48357 0x17520d8c2e70ba9) (w 0x5642ea405980b2 0x64e0c985d482b3 0x17520c3c1870ba9 0x1042ea417f82fe)) (q (w 0x8e24c80228083 0x17520d0c1a10ba9 0x23c2ea404d809a 0x32e06585d4811f) (w 0x1752031c0630ba9 0xec2ea4085810a 0xbe01785d48077 0x962024c0490ba9)))) (q (q (q (w 0x80a0d9c4670852 0x59c01141b5830a 0x96406082028047 0x117c42b417782ee) (w 0x11340bb82590312 0x964122820482ef 0x20f20bbc44d02ee 0x54406d41b980e2)) (q (w 0x6642c485490372 0x624001807f006a 0x36e22685c502ee 0x1c92052c0a5020d) (w 0x10942f681b98966 0x11b4038841d1022 0x68c011859d099a 0x11340bb80db035a))) (q (q (w 0x294061807a8377 0x7343a485ed0966 0x7440ae81690012 0x11bc23683350376) (w 0x68c14b82910daa 0x6b422f80db034a 0x73203dc44d02ee 0x1072061c81103a2)) (q (w 0x113403f40db838a 0x16242a4820280ff 0x1c42fc8185006a 0x1fc236819902ee) (w 0x16220aec1ad089a 0x46c10181bb88fe 0x215c0bc411b8b12 0x2c3b581bb0236))))) (q (q (q (q (w 0x11bc23682e902ba 0x62422f807f0332 0x5dc2268071035a 0x30c0da407b80f6) (w 0x5dc03881a30046 0x6b4226807b08da 0x1fc0dc84c880ff 0x109401180c3030a)) (q (w 0x5dc03881a301b6 0x6b4226807b08da 0x7bc0134023806a 0xba417e40238046) (w 0xc9c38a82ed06a2 0x8c281846f06ce 0x15da03dc1ad089a 0x1d2405280e51002))) (q (q (w 0xa5c148807b0b92 0x14403381d30012 0xd5438a81a50346 0xd9c19383350ad6) (w 0x113428186d508de 0x8c19b80c1035a 0x8e22681ad08da 0x1e2a03dc12d0251)) (q (w 0x2540fe407f82b6 0x2960cd8070812b 0x3060be85f70ff6 0x2d606480710169) (w 0x76c0cd80711215 0x9840a740c383ae 0x31c05287228193 0x1dac2f98172814b)))) (q (q (q (w 0x36e23d85d8818f 0x1412072c4650431 0x214117411b801e 0x1c12042c23d01ba) (w 0xbb407b831d0196 0x4d404280f305d6 0x1bc030864b0a0a 0x5a40b580df02f6)) (q (w 0x3de001800503ce 0xc941fb80850269 0x26c26d82ef0646 0x3dc07e842f02b2) (w 0x37c0bd806f00c2 0x160f3816b000a 0x4c409a818b0099 0x23a026c06100de))) (q (q (w 0x15402480e710fa 0x164306814f03a2 0xf740cf804d000e 0x1840b681eb001e) (w 0x79c06f817b00de 0x2540834049800a 0x4e431880ab013a 0xc74398844f0012)) (q (w 0x18402087050c1a 0xe441cd80ce809b 0x41c09980ac80ab 0x10bc2614059820a) (w 0x17402c80e301c2 0xf440f814b00aa 0x64c0a3814f0062 0x18c02680070d2a)))))) (q (q (q (q (q (w 0x5ec037806107ba 0x59c005800501be 0x160f581e70092 0x18440a887b05dd) (w 0x68403f403180de 0xc409880d50e3a 0xc7400381350722 0xbbc1798301060a)) (q (w 0x1bc40a818702ae 0x18a018c00500c2 0x2c09d81eb020e 0x62c1cf811d0622) (w 0x6c404d814b00ea 0x38c073804301b2 0xf603780610062 0x74004831b0225))) (q (q (w 0x11c40a488bf0876 0xc17d404980de 0x1d402486a7063a 0x20540c381570086) (w 0xc407182eb000a 0x13601e806f00c2 0x207c353816305f5 0x1440a81870086)) (q (w 0x1bc01880e305d6 0xf4026802f00c2 0x20540ab80430092 0x18401882eb000a) (w 0x21d2017c03d00de 0x11c43e081d90292 0x2ac18e834b0d4e 0x55c021802f000e)))) (q (q (q (w 0xbac0028815030e 0x18401880e301ce 0x1ea2003c03d00de 0x1374089402f85e6) (w 0xc6037806101e6 0xc6018887701a9 0x184017873705d2 0xbe075800500de)) (q (w 0x1cdc1ee833d07ed 0xbc17680f901c6 0x14037806101d6 0x32c0ed8704805f) (w 0xc406801d091a 0x141fb82fb0226 0xbb408086a705d6 0x38c003802f089e))) (q (q (w 0x46c037806101f2 0xc4002401d80c2 0x1043874031803a 0x74406e878b026a) (w 0x40442480f302ea 0x184174877d060a 0x6b4227800500de 0x1600e8007005e)) (q (w 0x1401883dd03d5 0x7bc2748070800b 0x2c40088116800f 0x60c2c480c50106) (w 0x53c3f6815f02fa 0x7bc0058835002a 0x3d415c82bb042a 0x76069811f01de))))) (q (q (q (q (w 0x158a017c1670179 0xd3402540318052 0x264023814f01a2 0x964102403d8152) (w 0x11e07880388087 0x174c230836101d9 0xd6c17f80530342 0xebc2e888851112)) (q (w 0x63403d807300fa 0x1cea024c3cb07c2 0x54c24080e5069a 0x12e0a4814d0a06) (w 0xdc072834d0fb9 0x2ca026c1910a06 0xd40874055806a 0x17618c820480b3))) (q (q (w 0x1861ea800508cd 0x73a037c0350391 0xd43e24073806a 0x1ee01a88a680eb) (w 0x1f6203ec0350d19 0xd4097407f806a 0x21601a81188107 0xba047c03511f5)) (q (w 0x740cb402f806a 0xd610a8026803b 0x1fb2012c025004d 0x7bc0204095800e) (w 0x26605780268083 0x81201ec5030079 0x3ec05b409b890a 0x1a60ce80cd00d2)))) (q (q (q (w 0x16204ec2a300a9 0x19c3f240ab80a2 0x77c0ca406782ce 0x2be04d85be815b) (w 0x198c0de40b387ba 0x2cc0b7805b1066 0x162059c18d001e 0x198438c81af0c16)) (q (w 0x16fc06082611066 0x30c281816f00b6 0x1c421140bd82d6 0x4e0b5801b0026) (w 0x247c3bf801f0ba5 0x2f4009825b043a 0xf7405985890186 0x652009c16b004e))) (q (q (w 0x22c3a583ff022a 0x77c11f824100be 0x3c28188650b86 0x31400a8093031a) (w 0x7e009802702d6 0x40c2a880310c01 0x3405d801f0b12 0x18c002801d0162)) (q (w 0x63400980c5002a 0x3c001800b02d6 0x232006c02707ba 0x4e1ee80b100b6) (w 0x43403984950285 0x624225806f03be 0x18c00e81510816 0x3c00580c50082))))))) (q (q (q (q (q (q (w 0xf74006849d004e 0x5c410240138026 0xf7424e8013003b 0x740204013801a) (w 0xf7412c80270816 0x2dc00a401f801a 0x59400f884b06de 0x9c00680130b12)) (q (w 0xa7a001c00307ba 0x3628181a7035e 0x4e0ed802103b9 0x1c8200ac2010b11) (w 0xf7403882590f0a 0x8614688e0803f 0x1622019c03306d9 0x63c2c4406f83ea))) (q (q (w 0x21604285d280e7 0xd42bb82b100fa 0xf7c03280330ece 0x16d4013888902e2) (w 0x8141e580010016 0x9ac4448017029e 0x16c2e688890002 0x15dc15881aa80fb)) (q (w 0x140c1ef8065008e 0x1d9c069800b0b6a 0x24c1358261029e 0x22e44480270002) (w 0x51c228407d80fa 0x1a8c0f0834d016e 0x1c5c14d80e9119a 0x940008503031e)))) (q (q (q (w 0x236013814f0ece 0x174c32680210aa5 0x162423c8483011e 0x1d9c0698035011a) (w 0x53c01280650066 0x4013801704d6 0x1f42b288890246 0x812010c08b0b9a)) (q (w 0x66c0f2407d82de 0x81c2c384850b12 0x22e10e85030b7e 0x9c000802107ba) (w 0x2d42c4408d80fa 0x11dc242814f0ba6 0xf742df80250b0e 0x23403e8021004b))) (q (q (w 0xac43318084811b 0x21600585b50aee 0xd42bb82b100a9 0x9ac019814f0ece) (w 0x23401380170b6a 0x401080030016 0x1340d9801e802f 0x11dc24285890ba6)) (q (w 0x16c00b401f87ba 0x15604e8038802f 0x2c00180630b6a 0x8400b8001004e) (w 0xc0238062802f 0x8600080270016 0x16d200bc05b002d 0x1c6a041c5d70106))))) (q (q (q (q (w 0x5bc2eb85cd0966 0x114024408d802e 0x175c00580830c1e 0xee04685030076) (w 0xf0c25883890241 0x1161e680d70e36 0x15dc01c82a300fd 0x4400585b5008a)) (q (w 0x175c01384fb07be 0x173400b808d0076 0x22c01240398002 0x9c1ee8075004b) (w 0x154031403b8002 0x2c00185b50076 0xe400085d7004e 0x201cc56500b6))) (q (q (w 0xd4042403b9066 0x3c00180330ece 0x9c000803907be 0xd40958576808b) (w 0x1942e680330ece 0x401c801707ba 0xec0228033804e 0x81401c81710b6a)) (q (w 0x8401983de806b 0x401c883304d6 0xe2010c0350b6a 0x11d42ee403584c2) (w 0xee06d85d9009a 0xd601c8035104d 0x16d201fc03f017d 0xce1ef80350066)))) (q (q (q (w 0xcc01a801f0efd 0x7e00080210072 0x19431e803f029d 0x14c281809304c2) (w 0x19a432440338072 0x9c0198000806b 0x53a019c3df003e 0x10413081610132)) (q (w 0x401c858900a6 0x7c01380210066 0x12c01a803a8067 0x194205814f008e) (w 0x14c00b804104c2 0x102a00bc3df0072 0x200cc1090032 0x7c0138021002e))) (q (q (w 0x16442c440178066 0x5e0108033002e 0x8fc08285410249 0xfc43578335029e) (w 0x1cf43aa808701b2 0x3c02980050342 0x53a002c3dd00c2 0x12742c48019006e)) (q (w 0x18c030800504b2 0x7c029801707ba 0x8401c8503004e 0x9b4002c15500b6) (w 0x12007c00100fa 0xdb43a04017872a 0x1694052819b005e 0x14015850300d2)))))) (q (q (q (q (q (w 0xd3c0d480fa8033 0x18b437c81f70302 0xac0b3801900e2 0x3fc1ef8001000a) (w 0x7e3e0810a8033 0x86335834d0d45 0x200cc05b0031 0x2dc4348017802e)) (q (w 0x1401585030032 0x140c0c8801e805f 0x2dc1ef802f002e 0x7e002802b0032) (w 0x1252017c1710085 0x1dcc0ec81b7068e 0x140c00b81f5031e 0x9c002802b005e))) (q (q (w 0x5c402e801f0032 0x9a00bc01f0032 0x5c1ee8001004a 0x97c002400f801e) (w 0x4c05c8830802f 0x59c00b8011018a 0xf7c000800f000a 0x46002802b004e)) (q (w 0x27c07483950111 0x102c0e386e100be 0x140c0a680a9009e 0x102a00bc00f000a) (w 0x140c020811f0042 0x3a200cc18f001e 0x28c00681af1146 0x53c0c780190112)))) (q (q (q (w 0x102a006c0170a06 0x5e00780410282 0x200fc0a70221 0xac1ef800d002e) (w 0x360088027000a 0x2a402782b90121 0x2010c00f0a06 0x34010814f0032)) (q (w 0x1401580270022 0x8540bf401987be 0x9620580d100d6 0x4f40fd83190059) (w 0x9401e80530012 0xf7c00c80170112 0x3c0138011001a 0x9400f80050056))) (q (q (w 0x6402980170112 0x84007850307be 0xac0138011001a 0x9a4023400d800a) (w 0x3400780050006 0x3c00680630002 0x1414001c155004e 0x3637c8588800b)) (q (w 0xd52007c00300f1 0xc0fc40118006 0x660018782802f 0x72a00fc00300d9) (w 0xc0e140218006 0x960cd85888007 0x1622015c1d70b11 0x59c2c4402d8332))))) (q (q (q (q (w 0xce0ea8588805f 0x162201ac0950b11 0x1b842c440378102 0xee05085888073) (w 0x162201ec1450b11 0x19c2c4403f83c2 0x4e00985888083 0xa00fc137003d)) (q (w 0x1da001c383002a 0x1c4063400f801e 0xdd41cb80108087 0x11627480268023) (w 0x9a012c025004d 0x1cc01340478532 0xb601680268093 0x9a00bc017004d))) (q (q (w 0x197c01340198032 0xd601a80268097 0x9a026c197004d 0xe40134037806e) (w 0x13e07880268073 0x9a029c097004d 0xfc0134055824e 0x1e0038026807f)) (q (w 0x9e13580490191 0x81202ec0190ba1 0x5c0b8805d0d12 0xc007803080bf) (w 0x105c0104003822a 0x22d2007c02505c6 0x19f424a800f0066 0x186a007c049004a)))) (q (q (q (w 0xbc09f40038006 0x8400380048043 0x3a002c05f0002 0x1040118003015a) (w 0x8fc004883d00a6 0x340a780550036 0xb403886ff083a 0x63400580250092)) (q (w 0x17c0008005005e 0x123c246807a800f 0x1bc0018035083a 0x1c01585d7002a) (w 0x14017818d0016 0xe00b805f0002 0xe401b804b100d 0xbea002c00b008a))) (q (q (w 0x3401d803f007a 0xac00280710efa 0xbc013804d04d6 0x16000805f0006) (w 0x1412b804f008d 0x4001802704d6 0x142ae8194800b 0x77c136818d0016)) (q (w 0xbc00180270056 0xa2002c00100be 0x2c0558057003e 0x14069826d031a) (w 0xbc00182610026 0x162003c05f0002 0x1406980070aba 0x4c028826d0016)))))))) (q (q (q (w 0x4017800304c2 0x21742da400380be 0x174c00180010016 0x1400c8042800b) (w 0x642a4801c800f 0xa003c003000e 0x26003816f0136 0x1c0bc80af0005)) (q (w 0x23842a940078012 0x6fa004c1df03d2 0x2432c80510022 0x14214881102a2) (w 0x64038818d0006 0x8140b88001000e 0x1623f805c8003 0x1403e80010006))) (w 0xb805b0006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h43 h79 h92 h95 h107 h109 h119 h123 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u97 := (R (R Z4082 u43 43) u107 107)
  have u45 := (R (R (R Z4114 u43 43) u107 107) u109 109)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u62 := (R (R (R Z4123 u43 43) u107 107) u126 126)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1218,Z2488,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z395,(R u92 Z1444 92),(R u63 Z2823 63),Z395⟩,⟨Z719,(R u98 Z1826 98),(R (R u63 (R (R Z3247 u47 47) u61 61) 63) u191 191),Z719⟩,⟨(R u82 Z1009 82),Z2056,Z3958,(R u82 Z1009 82)⟩⟩,⟨⟨Z172,Z1267,(R (R Z2645 u119 119) u123 123),Z172⟩,⟨(R u65 Z452 65),(R Z1499 u95 95),Z2948,(R u65 Z452 65)⟩,⟨(R u15 Z783 15),(R u34 Z1906 34),Z3327,(R u15 Z783 15)⟩,⟨(R Z1070 u81 81),(R u98 Z2154 98),Z4048,(R Z1070 u81 81)⟩⟩,⟨⟨Z275,(R u92 (R u82 Z1329 82) 92),(R (R Z2721 u61 61) u181 181),Z275⟩,⟨(R (R Z561 u79 79) u107 107),(R Z1551 u126 126),(R (R Z3016 u114 114) u126 126),(R (R Z561 u79 79) u107 107)⟩,⟨Z823,Z1988,Z3848,Z823⟩,⟨Z1135,(R Z2273 u107 107),Z4105,Z1135⟩⟩,⟨⟨Z330,(R u92 Z1424 92),(R u62 Z2755 62),Z330⟩,⟨(R u45 (R u15 Z633 15) 45),(R u92 Z1644 92),(R u92 Z3117 92),(R u45 (R u15 Z633 15) 45)⟩,⟨Z952,Z2025,Z3924,Z952⟩,⟨Z1184,Z2435,Z4139,Z1184⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1225,Z2525,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z403,(R (R Z1470 u61 61) u157 157),Z2869,Z403⟩,⟨Z723,(R u98 Z1836 98),(R u63 (R u62 Z3266 62) 63),Z723⟩,⟨Z1023,Z2064,(R (R Z4023 u43 43) u107 107),Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1274,Z2678,(R Z191 u66 66)⟩,⟨Z498,(R u62 Z1509 62),(R Z2960 u123 123),Z498⟩,⟨(R u15 Z787 15),(R u98 Z1938 98),Z3496,(R u15 Z787 15)⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),Z4059,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1356,Z2732,Z287⟩,⟨(R u92 Z594 92),(R u63 Z1562 63),(R u63 Z3025 63),(R u92 Z594 92)⟩,⟨(R u82 Z906 82),Z1995,Z3900,(R u82 Z906 82)⟩,⟨(R Z1151 u151 151),Z2329,Z4111,(R Z1151 u151 151)⟩⟩,⟨⟨Z342,(R u92 Z1428 92),Z2795,Z342⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1735 98),(R u127 Z3165 127),(R (R Z666 u79 79) u109 109)⟩,⟨Z962,Z2041,Z3935,Z962⟩,⟨Z1190,Z2462,Z4158,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1230,Z2594,(R u65 Z118 65)⟩,⟨(R u1 Z423 1),Z1482,(R (R Z2906 u119 119) u128 128),(R u1 Z423 1)⟩,⟨(R (R (R u15 Z749 15) u47 47) u143 143),(R u98 Z1841 98),(R u63 Z3270 63),(R (R (R u15 Z749 15) u47 47) u143 143)⟩,⟨Z1053,(R (R (R Z2112 u97 97) u107 107) u109 109),Z4030,Z1053⟩⟩,⟨⟨(R u65 Z227 65),(R Z1285 u81 81),Z2682,(R u65 Z227 65)⟩,⟨Z512,(R u62 Z1516 62),Z2965,Z512⟩,⟨Z815,(R u98 Z1948 98),Z3632,Z815⟩,⟨(R u82 Z1114 82),Z2242,Z4063,(R u82 Z1114 82)⟩⟩,⟨⟨Z300,(R (R Z1364 u28 28) u155 155),Z2744,Z300⟩,⟨Z613,(R u63 Z1571 63),Z3071,Z613⟩,⟨Z917,(R Z2005 u119 119),Z3906,Z917⟩,⟨Z1156,(R u62 (R u45 Z2339 45) 62),(R (R Z4119 u43 43) u107 107),Z1156⟩⟩,⟨⟨(R Z350 u79 79),(R u92 Z1433 92),(R (R Z2805 u114 114) u126 126),(R Z350 u79 79)⟩,⟨Z702,Z1746,(R (R u62 (R Z3200 u61 61) 62) u190 190),Z702⟩,⟨(R Z967 u81 81),Z2045,Z3945,(R Z967 u81 81)⟩,⟨Z1210,Z2468,Z4165,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1248,Z2636,(R u65 Z128 65)⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),Z2912,(R u65 Z446 65)⟩,⟨(R u15 Z779 15),Z1881,(R u63 Z3274 63),(R u15 Z779 15)⟩,⟨Z1063,(R u98 Z2145 98),(R (R Z4039 u43 43) u107 107),Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R Z2697 u114 114),(R u65 Z237 65)⟩,⟨Z541,Z1532,Z2994,Z541⟩,⟨Z819,(R (R Z1982 u47 47) u167 167),Z3756,Z819⟩,⟨(R u82 Z1121 82),Z2266,Z4073,(R u82 Z1121 82)⟩⟩,⟨⟨(R u15 Z315 15),(R u92 Z1375 92),(R Z2749 u119 119),(R u15 Z315 15)⟩,⟨(R u45 Z628 45),(R (R Z1628 u28 28) u160 160),(R (R Z3096 u28 28) u188 188),(R u45 Z628 45)⟩,⟨Z948,(R Z2010 u119 119),Z3914,Z948⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2376 u109 109) u126 126),Z4135,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z382,(R u92 Z1439 92),(R u63 Z2815 63),Z382⟩,⟨Z715,(R (R Z1793 u97 97) u107 107),(R u63 Z3236 63),Z715⟩,⟨(R u82 Z999 82),Z2052,Z3952,(R u82 Z999 82)⟩,⟨Z1214,(R Z2484 u128 128),Z1214,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1222,Z2499,(R u65 Z24 65)⟩,⟨Z400,(R u92 Z1446 92),(R u63 Z2824 63),Z400⟩,⟨Z720,(R u98 Z1827 98),(R u127 Z3255 127),Z720⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2057,Z3959,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z184,Z1268,(R (R Z2646 u119 119) u123 123),Z184⟩,⟨Z486,Z1500,Z2956,Z486⟩,⟨(R u15 Z784 15),(R u98 Z1932 98),Z3328,(R u15 Z784 15)⟩,⟨(R Z1072 u81 81),(R u98 Z2157 98),Z4053,(R Z1072 u81 81)⟩⟩,⟨⟨Z276,(R u82 Z1331 82),(R (R Z2722 u61 61) u181 181),Z276⟩,⟨(R (R Z563 u79 79) u107 107),(R Z1552 u126 126),(R (R Z3017 u114 114) u126 126),(R (R Z563 u79 79) u107 107)⟩,⟨(R Z825 u79 79),Z1989,Z3866,(R Z825 u79 79)⟩,⟨Z1136,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z4108,Z1136⟩⟩,⟨⟨Z332,(R u92 Z1425 92),Z2782,Z332⟩,⟨(R u45 (R u15 Z634 15) 45),(R u92 Z1649 92),(R (R Z3118 u123 123) u128 128),(R u45 (R u15 Z634 15) 45)⟩,⟨Z953,Z2031,Z3925,Z953⟩,⟨Z1186,(R (R Z2458 u47 47) u176 176),Z4153,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1226,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u65 Z115 65)⟩,⟨Z404,(R (R Z1471 u61 61) u157 157),Z2897,Z404⟩,⟨(R (R (R u15 Z746 15) u47 47) u143 143),(R u98 Z1837 98),(R u63 (R u62 Z3267 62) 63),(R (R (R u15 Z746 15) u47 47) u143 143)⟩,⟨Z1037,(R u45 Z2083 45),Z4025,Z1037⟩⟩,⟨⟨(R u1 Z206 1),Z1277,Z2679,(R u1 Z206 1)⟩,⟨(R Z506 u66 66),(R u62 Z1510 62),(R Z2961 u123 123),(R Z506 u66 66)⟩,⟨Z793,(R u98 Z1942 98),Z3553,Z793⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z4060,(R u82 Z1108 82)⟩⟩,⟨⟨Z288,Z1357,Z2733,Z288⟩,⟨Z606,(R u63 (R u15 Z1563 15) 63),(R u63 Z3029 63),Z606⟩,⟨(R u82 Z907 82),Z1997,Z3901,(R u82 Z907 82)⟩,⟨(R Z1153 u151 151),(R u62 (R u45 Z2332 45) 62),Z4112,(R Z1153 u151 151)⟩⟩,⟨⟨Z345,(R u92 Z1429 92),(R (R Z2800 u114 114) u126 126),Z345⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1736 98),(R (R Z3175 u109 109) u126 126),(R (R Z670 u79 79) u109 109)⟩,⟨Z963,Z2042,Z3937,Z963⟩,⟨Z1191,Z2463,Z4159,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1235,(R Z2616 u179 179),(R u65 Z125 65)⟩,⟨(R u65 Z437 65),Z1490,(R (R Z2907 u119 119) u128 128),(R u65 Z437 65)⟩,⟨(R (R (R u15 Z750 15) u47 47) u143 143),Z1850,(R u63 Z3271 63),(R (R (R u15 Z750 15) u47 47) u143 143)⟩,⟨Z1057,(R (R (R Z2116 u97 97) u107 107) u109 109),Z4034,Z1057⟩⟩,⟨⟨(R u65 Z231 65),(R Z1286 u81 81),Z2690,(R u65 Z231 65)⟩,⟨(R u15 Z518 15),Z1527,(R u62 Z2966 62),(R u15 Z518 15)⟩,⟨Z816,(R u98 Z1949 98),Z3639,Z816⟩,⟨(R u82 Z1115 82),Z2261,Z4067,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1366 u28 28) u155 155),Z2745,(R u15 Z308 15)⟩,⟨Z618,(R u63 (R u15 Z1572 15) 63),(R Z3092 u188 188),Z618⟩,⟨Z922,(R Z2007 u119 119),(R (R Z3907 u43 43) u107 107),Z922⟩,⟨Z1158,(R u62 Z2345 62),(R (R Z4120 u43 43) u107 107),Z1158⟩⟩,⟨⟨(R Z351 u79 79),(R u92 Z1436 92),(R u63 Z2808 63),(R Z351 u79 79)⟩,⟨Z704,Z1778,(R (R u62 (R Z3201 u61 61) 62) u190 190),Z704⟩,⟨Z970,Z2046,Z3946,Z970⟩,⟨Z1211,Z2470,Z1211,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z1260 u17 17),(R (R Z2641 u119 119) u123 123),(R u65 Z129 65)⟩,⟨(R u65 Z447 65),(R Z1495 u95 95),Z2922,(R u65 Z447 65)⟩,⟨(R u15 Z780 15),Z1894,Z3317,(R u15 Z780 15)⟩,⟨Z1064,(R u98 Z2148 98),Z4041,Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),(R Z2699 u114 114),(R u65 Z238 65)⟩,⟨Z546,Z1534,Z2995,Z546⟩,⟨Z820,(R (R Z1983 u47 47) u167 167),Z3771,Z820⟩,⟨Z1126,Z2267,Z4075,Z1126⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1393 u95 95) u123 123),(R Z2750 u119 119),(R u15 Z317 15)⟩,⟨(R u15 Z630 15),(R (R Z1629 u28 28) u160 160),Z3111,(R u15 Z630 15)⟩,⟨Z949,Z2011,Z3916,Z949⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2380 u109 109) u126 126),Z4136,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z383,(R u92 Z1440 92),(R u63 Z2817 63),Z383⟩,⟨Z716,(R (R Z1794 u97 97) u107 107),(R u63 Z3241 63),Z716⟩,⟨(R u82 Z1000 82),Z2053,Z3955,(R u82 Z1000 82)⟩,⟨Z1215,(R Z2485 u128 128),Z1215,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u65 Z25 65)⟩,⟨Z401,Z1447,(R u63 Z2826 63),Z401⟩,⟨Z721,(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z721⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2059,Z4017,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z185,Z1271,Z2647,Z185⟩,⟨Z491,(R u62 Z1504 62),Z2958,Z491⟩,⟨(R u15 Z785 15),(R u98 Z1936 98),Z3488,(R u15 Z785 15)⟩,⟨(R Z1074 u81 81),(R u98 Z2158 98),(R (R Z4054 u43 43) u107 107),(R Z1074 u81 81)⟩⟩,⟨⟨Z281,(R u82 Z1332 82),(R (R Z2724 u61 61) u181 181),Z281⟩,⟨Z565,(R u63 Z1557 63),(R u63 Z3019 63),Z565⟩,⟨(R Z826 u79 79),Z1991,Z3895,(R Z826 u79 79)⟩,⟨Z1142,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z4109,Z1142⟩⟩,⟨⟨Z333,(R u92 Z1426 92),Z2783,Z333⟩,⟨Z650,(R (R Z1656 u95 95) u128 128),(R u127 Z3161 127),Z650⟩,⟨Z960,Z2039,(R (R Z3929 u43 43) u107 107),Z960⟩,⟨Z1187,(R (R Z2459 u47 47) u176 176),Z4154,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1227,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u65 Z116 65)⟩,⟨Z405,(R (R Z1473 u61 61) u157 157),Z2898,Z405⟩,⟨(R (R (R u15 Z747 15) u47 47) u143 143),(R u98 Z1838 98),(R u63 (R u62 Z3268 62) 63),(R (R (R u15 Z747 15) u47 47) u143 143)⟩,⟨Z1038,(R (R Z2088 u33 33) u43 43),Z4028,Z1038⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2680,(R u65 Z221 65)⟩,⟨(R Z509 u66 66),(R u62 Z1513 62),(R Z2962 u123 123),(R Z509 u66 66)⟩,⟨Z796,(R u98 Z1943 98),Z3559,Z796⟩,⟨(R u82 Z1109 82),Z2166,Z4061,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1362 u28 28) u155 155),Z2735,(R Z295 u66 66)⟩,⟨(R u92 Z607 92),(R u63 Z1568 63),(R u63 Z3031 63),(R u92 Z607 92)⟩,⟨(R u82 Z910 82),Z1999,Z3902,(R u82 Z910 82)⟩,⟨(R Z1154 u151 151),(R u45 Z2333 45),(R (R Z4115 u43 43) u107 107),(R Z1154 u151 151)⟩⟩,⟨⟨(R Z347 u79 79),(R u92 Z1430 92),(R (R Z2801 u114 114) u126 126),(R Z347 u79 79)⟩,⟨Z671,(R u98 Z1739 98),(R (R u62 (R Z3198 u61 61) 62) u190 190),Z671⟩,⟨(R Z964 u81 81),Z2043,Z3938,(R Z964 u81 81)⟩,⟨Z1192,Z2465,Z4160,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1236,Z2624,(R u65 Z126 65)⟩,⟨(R u65 Z441 65),Z1491,(R (R Z2909 u119 119) u128 128),(R u65 Z441 65)⟩,⟨Z777,Z1852,(R u63 Z3272 63),Z777⟩,⟨Z1058,(R u34 Z2119 34),Z4035,Z1058⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),Z2691,(R u65 Z232 65)⟩,⟨(R u15 Z524 15),Z1528,(R u62 Z2978 62),(R u15 Z524 15)⟩,⟨Z817,(R u98 Z1950 98),Z3641,Z817⟩,⟨(R u82 Z1119 82),Z2262,(R (R Z4068 u43 43) u107 107),(R u82 Z1119 82)⟩⟩,⟨⟨(R u15 Z309 15),(R u92 Z1369 92),(R Z2747 u119 119),(R u15 Z309 15)⟩,⟨(R u15 Z621 15),(R u63 (R u15 Z1573 15) 63),(R (R Z3093 u28 28) u188 188),(R u15 Z621 15)⟩,⟨Z934,(R Z2008 u119 119),Z3909,Z934⟩,⟨Z1167,Z2368,(R (R Z4121 u43 43) u107 107),Z1167⟩⟩,⟨⟨(R Z352 u79 79),(R u92 Z1437 92),(R u63 Z2811 63),(R Z352 u79 79)⟩,⟨Z705,Z1779,(R u63 Z3233 63),Z705⟩,⟨(R u82 Z997 82),Z2047,Z3949,(R u82 Z997 82)⟩,⟨Z1212,Z2479,Z1212,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1262,(R (R Z2642 u119 119) u123 123),(R u65 Z130 65)⟩,⟨(R u65 Z449 65),(R Z1496 u95 95),(R (R Z2934 u61 61) u185 185),(R u65 Z449 65)⟩,⟨(R u15 Z781 15),(R (R Z1900 u97 97) u109 109),Z3318,(R u15 Z781 15)⟩,⟨Z1065,(R u98 Z2151 98),Z4045,Z1065⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),Z2700,(R u65 Z239 65)⟩,⟨(R Z559 u79 79),Z1538,Z3001,(R Z559 u79 79)⟩,⟨Z821,Z1985,Z3774,Z821⟩,⟨Z1129,Z2268,Z4076,Z1129⟩⟩,⟨⟨(R u15 Z320 15),(R u92 Z1421 92),(R Z2752 u119 119),(R u15 Z320 15)⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1630 u160 160),(R u92 Z3112 92),(R u45 (R u15 Z631 15) 45)⟩,⟨Z950,Z2019,Z3918,Z950⟩,⟨(R (R Z1181 u95 95) u119 119),(R u127 Z2416 127),Z4137,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z386,(R u92 Z1441 92),(R u63 Z2820 63),Z386⟩,⟨Z717,(R (R Z1796 u97 97) u107 107),(R u63 Z3243 63),Z717⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2054,Z3956,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1216,(R Z2486 u128 128),Z1216,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1224,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z28 65)⟩,⟨Z402,(R (R Z1469 u61 61) u157 157),Z2859,Z402⟩,⟨Z722,(R u98 Z1829 98),(R u63 (R u62 Z3265 62) 63),Z722⟩,⟨(R u82 Z1012 82),Z2060,Z4019,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2652,(R Z190 u66 66)⟩,⟨Z497,(R u62 Z1507 62),(R Z2959 u123 123),Z497⟩,⟨(R u15 Z786 15),(R u98 Z1937 98),Z3495,(R u15 Z786 15)⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),Z4056,(R u82 Z1103 82)⟩⟩,⟨⟨Z283,Z1355,Z2731,Z283⟩,⟨Z593,(R u63 Z1560 63),(R u63 Z3023 63),Z593⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1993,Z3896,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1150 u151 151),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z4110,(R Z1150 u151 151)⟩⟩,⟨⟨Z336,(R u92 Z1427 92),Z2789,Z336⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u127 Z3163 127),Z652⟩,⟨Z961,Z2040,Z3931,Z961⟩,⟨Z1189,(R (R Z2460 u47 47) u176 176),Z4155,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1228,(R (R (R Z2539 u81 81) u97 97) u114 114),(R u65 Z117 65)⟩,⟨(R u1 Z420 1),Z1479,Z2904,(R u1 Z420 1)⟩,⟨(R (R (R u15 Z748 15) u47 47) u143 143),(R u98 Z1839 98),(R u63 Z3269 63),(R (R (R u15 Z748 15) u47 47) u143 143)⟩,⟨Z1051,Z2100,Z4029,Z1051⟩⟩,⟨⟨(R u65 Z226 65),(R Z1282 u81 81),Z2681,(R u65 Z226 65)⟩,⟨(R Z510 u66 66),(R u62 Z1515 62),(R Z2964 u123 123),(R Z510 u66 66)⟩,⟨Z814,(R u98 Z1944 98),Z3613,Z814⟩,⟨(R u82 Z1113 82),Z2223,Z4062,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1363 u28 28) u155 155),Z2736,(R Z296 u66 66)⟩,⟨(R u92 Z611 92),(R u63 (R u15 Z1569 15) 63),(R u63 Z3036 63),(R u92 Z611 92)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2002,Z3903,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1155 u151 151),(R u62 (R u45 Z2335 45) 62),(R (R Z4118 u43 43) u107 107),(R Z1155 u151 151)⟩⟩,⟨⟨(R Z348 u79 79),(R u92 Z1432 92),(R (R Z2804 u114 114) u126 126),(R Z348 u79 79)⟩,⟨Z700,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u62 (R Z3199 u61 61) 62) u190 190),Z700⟩,⟨(R Z966 u81 81),Z2044,Z3944,(R Z966 u81 81)⟩,⟨Z1202,Z2466,Z4163,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1247,Z2630,(R u65 Z127 65)⟩,⟨(R u65 Z443 65),Z1493,(R (R Z2910 u119 119) u128 128),(R u65 Z443 65)⟩,⟨(R u15 Z778 15),(R u45 Z1866 45),(R u63 Z3273 63),(R u15 Z778 15)⟩,⟨Z1059,(R u34 Z2131 34),Z4038,Z1059⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1316 82) 92),(R Z2696 u114 114),(R u65 Z233 65)⟩,⟨(R u15 Z529 15),Z1529,(R Z2989 u50 50),(R u15 Z529 15)⟩,⟨Z818,Z1958,Z3706,Z818⟩,⟨(R u82 Z1120 82),Z2265,Z4070,(R u82 Z1120 82)⟩⟩,⟨⟨(R u15 Z314 15),(R u92 Z1370 92),(R Z2748 u119 119),(R u15 Z314 15)⟩,⟨(R u45 (R u15 Z622 15) 45),Z1606,(R (R Z3094 u28 28) u188 188),(R u45 (R u15 Z622 15) 45)⟩,⟨Z935,(R Z2009 u119 119),Z3912,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),Z2370,(R (R Z4122 u43 43) u107 107),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z380,(R u92 Z1438 92),(R u63 Z2814 63),Z380⟩,⟨Z706,Z1791,(R u63 Z3234 63),Z706⟩,⟨(R u92 (R u82 Z998 82) 92),Z2051,(R (R Z3950 u43 43) u107 107),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1213,(R Z2482 u128 128),Z1213,Z1213⟩⟩⟩,⟨⟨⟨Z139,Z1265,(R Z2643 u119 119),Z139⟩,⟨(R u65 Z450 65),(R Z1497 u95 95),Z2947,(R u65 Z450 65)⟩,⟨(R u15 Z782 15),(R (R Z1903 u97 97) u109 109),Z3325,(R u15 Z782 15)⟩,⟨Z1069,(R u98 Z2152 98),Z4047,Z1069⟩⟩,⟨⟨Z244,(R u92 (R u82 Z1325 82) 92),Z2716,Z244⟩,⟨(R (R Z560 u79 79) u107 107),Z1540,Z3007,(R (R Z560 u79 79) u107 107)⟩,⟨Z822,Z1986,Z3823,Z822⟩,⟨Z1132,Z2269,(R (R Z4103 u43 43) u107 107),Z1132⟩⟩,⟨⟨Z329,(R u92 Z1423 92),Z2753,Z329⟩,⟨(R u15 Z632 15),(R (R Z1631 u28 28) u160 160),(R u92 Z3113 92),(R u15 Z632 15)⟩,⟨Z951,Z2020,Z3923,Z951⟩,⟨Z1182,(R (R (R Z2430 u79 79) u107 107) u109 109),Z4138,Z1182⟩⟩,⟨⟨Z388,(R u92 Z1442 92),(R u63 Z2821 63),Z388⟩,⟨Z718,(R u34 Z1810 34),(R u63 Z3245 63),Z718⟩,⟨(R u82 Z1008 82),Z2055,Z3957,(R u82 Z1008 82)⟩,⟨Z1217,(R Z2487 u128 128),Z1217,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
