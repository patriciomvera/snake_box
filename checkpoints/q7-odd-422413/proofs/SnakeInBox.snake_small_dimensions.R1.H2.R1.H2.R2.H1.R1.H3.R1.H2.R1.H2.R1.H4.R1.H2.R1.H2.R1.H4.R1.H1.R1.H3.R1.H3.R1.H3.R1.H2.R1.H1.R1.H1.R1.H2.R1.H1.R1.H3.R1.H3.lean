import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13825064995) (lf 548871) (lf 548871)) (lf 11611234445) (lf 16443416725) (lf 16712130775)) (node (node (lf 9731956875) (lf 123159664394326) (lf 9731956875) (lf 9731956875)) (lf 16443187381) (lf 15101305045) (lf 3187075)) (node (lf 7969714099905612644488) (lf 614467) (lf 128108608413863) (lf 3162451)) (node (lf 10773348927599370633250) (lf 15906611405) (lf 9298240007368016167116) (lf 3359103))) (node (node (node (lf 2617368583) (lf 16644333688) (lf 2617368583) (lf 2617368583)) (lf 97318524477583) (lf 66526426882133) (lf 13872528070709319761976)) (node (node (lf 82209907429036952849072136) (lf 138553498501216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515577) (lf 9298167940976408625308) (lf 3195173)) (node (lf 1286173) (lf 1026937276964864194) (lf 108807751456828358694338600) (lf 3490145)) (node (lf 11745435815) (lf 1712209) (lf 132506789224625) (lf 123154966773776))) (node (node (node (lf 110512261243017) (lf 13825065027) (lf 110512261243017) (lf 110512261243017)) (lf 7583703057) (lf 119311441764505) (lf 2056435)) (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 172627352502314) (lf 123709890896033) (lf 3326265)) (node (lf 10738647182) (lf 8486430125394151096454) (lf 59930564976683) (lf 3391851)) (node (lf 7046897705) (lf 123709085573321) (lf 134706483716275) (lf 117657945423896))) (node (node (node (lf 86321394720907) (lf 16241279043) (lf 86321394720907) (lf 86321394720907)) (lf 12148170899) (lf 9150593986187708924056) (lf 1139544861982818492)) (node (lf 14429659287) (lf 139100905906333) (lf 827491) (lf 3195205)) (node (lf 15100813465) (lf 14564270217) (lf 62129722712141) (lf 3309941)) (node (lf 90068884478223274941366282) (lf 63227757764691) (lf 112434676557187076642734132) (lf 117658213859356)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 52232775721031) (lf 2023667)) (node (node (lf 11745239183) (lf 128657222615126) (lf 11745239183) (lf 11745239183)) (lf 9002857885867424759956) (lf 16980353237) (lf 3326211)) (node (lf 7969822190145161560200) (lf 1859779) (lf 9076843046387410583718) (lf 3424599)) (node (lf 1417385) (lf 44535523139655) (lf 1974385) (lf 3473791))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 66526426882121) (lf 136905641107641)) (node (node (lf 114910844559503) (lf 15705350250) (lf 114910844559503) (lf 114910844559503)) (lf 3825541145) (lf 1576312652513853518) (lf 3162407)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 132506789404841) (lf 3309923)) (node (lf 11745419399) (lf 44535523123217) (lf 132506722107568) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 15033172035) (lf 1138699) (lf 1138699)) (lf 132503030849705) (lf 136903762043081) (lf 68727329235005)) (node (node (lf 12013756563) (lf 138554169589866) (lf 12013756563) (lf 12013756563)) (lf 1548349) (lf 123709823778976) (lf 3473723)) (node (lf 53328528777241) (lf 5973286983) (lf 1630361895557480490) (lf 3309933)) (node (lf 15637749927) (lf 123709085573265) (lf 1126035163149394098) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 16912449603) (lf 112711552966797) (lf 112711552966797)) (lf 1482805) (lf 16779018394) (lf 2048246)) (node (lf 1237127) (lf 4094107697) (lf 1876195) (lf 3342661)) (node (lf 123705863938193) (lf 12175328511995280900106) (lf 68727060930605) (lf 3408249)) (node (lf 783720904639398026) (lf 1744981) (lf 139104664576213) (lf 126454307012636)))) (node (node (node (node (lf 1335435) (lf 15435874339) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 12617996333166656798742) (lf 2039929)) (node (node (lf 13892706443) (lf 138552827412566) (lf 13892706443) (lf 13892706443)) (lf 16577405095) (lf 16980353181) (lf 3482023)) (node (lf 1270030489893355530) (lf 1679555) (lf 66528037642343) (lf 3244381)) (node (lf 1876141) (lf 12322848423588720590862) (lf 62129454063665) (lf 85771570872336))) (node (node (node (lf 13355835527) (lf 11677769774) (lf 13355835527) (lf 13355835527)) (lf 3288719401) (lf 66526426865689) (lf 1121531563521802424)) (node (node (lf 7674638247921714299016) (lf 16242221170) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11511308765289616048152) (lf 53332555735073) (lf 3359023)) (node (lf 10805797015) (lf 127007486189767) (lf 136905372803241) (lf 3424615)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 64329148555315) (lf 138548129792016))) (node (node (node (lf 5033517067) (lf 1597541) (lf 5033517067) (lf 5033517067)) (lf 797232803100295312) (lf 123709622493337) (lf 14020102025498824769596)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 1024061) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 2214797329) (lf 7047159881) (lf 137454793089250) (lf 3441009)) (node (lf 15637881001) (lf 132505178579089) (lf 68727597867123) (lf 136349643374616))) (node (node (node (lf 1171471) (lf 13825253454) (lf 1171471) (lf 1171471)) (lf 4094107701) (lf 68725987057749) (lf 1056893)) (node (lf 1253401) (lf 8657444897) (lf 1892455) (lf 3162443)) (node (lf 352291) (lf 7315497035) (lf 139104396091627) (lf 3187075)) (node (lf 3288703019) (lf 6241853525) (lf 136905641074869) (lf 136349911810076)))) (node (node (node (node (lf 873787397950750854) (lf 16107462768) (lf 873787397950750854) (lf 873787397950750854)) (lf 1360113478899417102) (lf 1108004270018969750) (lf 66527500640313)) (node (node (lf 113811198697607) (lf 128657893703776) (lf 113811198697607) (lf 113811198697607)) (lf 135252279705766) (lf 123709890863261) (lf 3490065)) (node (lf 10537361555) (lf 1876169) (lf 66527500754985) (lf 3375457)) (node (lf 56628003282983) (lf 114363102445710) (lf 13577380161131920359472) (lf 9664225296))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702993) (lf 66526426767385) (lf 16980599027)) (node (node (lf 5570224147) (lf 128658296356966) (lf 5570224147) (lf 5570224147)) (lf 16711622825) (lf 106390194929471084095471648) (lf 3506479)) (node (lf 87971266216078) (lf 127007486173319) (lf 9150666052578913616040) (lf 3211625)) (node (lf 2751782921) (lf 62127843385361) (lf 1666395641519816754) (lf 95667712540696))) (node (node (node (lf 10403045515) (lf 15704342595) (lf 10403045515) (lf 10403045515)) (lf 1466419) (lf 136904298930329) (lf 1139548161054703836)) (node (lf 10268893319) (lf 8389107765) (lf 8634112179769926238370) (lf 3506497)) (node (lf 10805813401) (lf 15638012103) (lf 1126029664987136170) (lf 3539313)) (node (lf 3154485291) (lf 132506252353681) (lf 68727597867093) (lf 95667980976156))) (node (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 12685058227) (lf 68725987057693) (lf 8657969249)) (node (lf 119307280507029) (lf 1441222253529661472) (lf 1612345848116068390) (lf 3440975)) (node (lf 1400995) (lf 6241755149) (lf 139104127639725) (lf 3416479)) (node (lf 7315267629) (lf 16443449557) (lf 9298262528114529304756) (lf 548899))))) (node (node (node (node (node (lf 155659) (lf 13825761358) (lf 155659) (lf 155659)) (lf 15906218155) (lf 1761367) (lf 2040055)) (node (node (lf 96216999387275) (lf 14362124374) (lf 96216999387275) (lf 96216999387275)) (lf 12685058197) (lf 15101305037) (lf 3195139)) (node (lf 7969822190145161576596) (lf 680003) (lf 135805189808295) (lf 3277139)) (node (lf 1384611) (lf 14832738445) (lf 8855504637150434525356) (lf 3383707))) (node (node (node (lf 4764852231) (lf 16912449571) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 53332287348809) (lf 136905775554793)) (node (node (lf 82209907429036952849055752) (lf 15435874405) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3825639449) (lf 6510338135) (lf 3227941)) (node (lf 88521223397517) (lf 1630279) (lf 108807751488355205353373736) (lf 3514795)) (node (lf 127005338443943) (lf 53331750412365) (lf 132506990739664) (lf 9664503824))) (node (node (node (lf 756688309946753158) (lf 13826023502) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524526737) (lf 123709622509769) (lf 2056427)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 172627352502298) (lf 123709622460577) (lf 3359035)) (node (lf 10335993998) (lf 8486466154191170060422) (lf 1630362445917470794) (lf 3457387)) (node (lf 11879653543) (lf 132505178595529) (lf 138005018599603) (lf 123155503644696))) (node (node (node (lf 95118293049483) (lf 16241942642) (lf 95118293049483) (lf 95118293049483)) (lf 16308936883) (lf 16846135451) (lf 1056863)) (node (lf 1237139) (lf 103915929829532) (lf 860261) (lf 3227973)) (node (lf 15100813457) (lf 15638012041) (lf 62129722712109) (lf 3342709)) (node (lf 96218878664843) (lf 63227757748243) (lf 139104933028083) (lf 123155772080156)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 52232641470535) (lf 16577781975)) (node (node (lf 13892722831) (lf 131955757547606) (lf 13892722831) (lf 13892722831)) (lf 12416606375) (lf 14832803997) (lf 3350935)) (node (lf 1269787) (lf 598083) (lf 1108013067185733798) (lf 3473751)) (node (lf 1482921) (lf 52232238784587) (lf 62129722695761) (lf 3506559))) (node (node (node (lf 13355786375) (lf 113261375242286) (lf 13355786375) (lf 13355786375)) (lf 96218677297294) (lf 66526426882073) (lf 136904835801273)) (node (node (lf 97317584773261) (lf 16107044965) (lf 97317584773261) (lf 97317584773261)) (lf 8120639529) (lf 1843297) (lf 3211559)) (node (lf 8117414157133615939724) (lf 56630687948871) (lf 136904835915977) (lf 3342691)) (node (lf 15503581351) (lf 62128917192783) (lf 1085497268139327664) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 15033983072) (lf 1812062219) (lf 1812062219)) (lf 132503030849681) (lf 119311441666201) (lf 68726792364093)) (node (node (lf 99516339658901) (lf 133057014022256) (lf 99516339658901) (lf 99516339658901)) (lf 499765) (lf 123709555343520) (lf 3506491)) (node (lf 2214830097) (lf 7047028807) (lf 138004616012003) (lf 3342701)) (node (lf 12416589993) (lf 132505178595473) (lf 1108019665061036210) (lf 128653061865496))) (node (node (node (lf 774704907479523466) (lf 16913031292) (lf 774704907479523466) (lf 774704907479523466)) (lf 3825639475) (lf 16779018394) (lf 8658067577)) (node (lf 14429642887) (lf 4094107681) (lf 1908965) (lf 3211591)) (node (lf 123705863905425) (lf 1679437) (lf 110016382146554406048989228) (lf 3424633)) (node (lf 1053936882281627786) (lf 5973385299) (lf 139104664576181) (lf 128653330300956)))) (node (node (node (node (lf 1597579) (lf 15436374118) (lf 1597579) (lf 1597579)) (lf 26941189349415) (lf 12617996332616565440534) (lf 66528306077785)) (node (node (lf 113811198697611) (lf 15033213024) (lf 113811198697611) (lf 113811198697611)) (lf 16577405079) (lf 139103322218709) (lf 3547567)) (node (lf 10537361555) (lf 1745091) (lf 62129454243913) (lf 3293533)) (node (lf 1876149) (lf 12322848423038629232654) (lf 13577380161132188991568) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 15369355310) (lf 11208417415) (lf 11208417415)) (lf 3288719377) (lf 66526963769417) (lf 9187586568371679461560)) (node (node (lf 7674638256168252850316) (lf 16643981413) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622745) (lf 53332287299617) (lf 3408175)) (node (lf 10805797007) (lf 127008023060679) (lf 132506789159081) (lf 3457383)) (node (lf 1384489) (lf 53331750395921) (lf 64329148424243) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 1876163) (lf 9597722763) (lf 9597722763)) (lf 1080961229026328720) (lf 136903762026649) (lf 14020102025498287898684)) (node (node (lf 47830433718291) (lf 138554706460786) (lf 47830433718291) (lf 47830433718291)) (lf 8389107765) (lf 106994141352965631956762658) (lf 3408193)) (node (lf 53328528744465) (lf 99135754527527676485877768) (lf 1126029664987136170) (lf 3457393)) (node (lf 15637749897) (lf 132506252353737) (lf 66528306159701) (lf 138548666662936))) (node (node (node (lf 25839664226315) (lf 15369617486) (lf 25839664226315) (lf 25839664226315)) (lf 7852204085) (lf 53332555767837) (lf 8658034801)) (node (lf 48930482233367) (lf 1441184869865881632) (lf 57731273482311) (lf 3244363)) (node (lf 417827) (lf 6241787981) (lf 132507057873101) (lf 3219847)) (node (lf 4094009387) (lf 7852466261) (lf 139104664330421) (lf 138548935098396)))) (node (node (node (node (lf 1105927) (lf 16241279011) (lf 1105927) (lf 1105927)) (lf 1360113478899384334) (lf 135254360244374) (lf 13872528070710125199448)) (node (node (lf 13892968591) (lf 131956428636256) (lf 13892968591) (lf 13892968591)) (lf 135252279705750) (lf 139103322218653) (lf 3522833)) (node (lf 10537361547) (lf 1745101) (lf 66528037642313) (lf 3408225)) (node (lf 56628003266567) (lf 13960339598) (lf 132507057856721) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 133052584837166) (lf 40133852274697) (lf 40133852274697)) (lf 7583703085) (lf 103972048106303450790821912) (lf 16980599019)) (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 16711622809) (lf 106390194929471083827036192) (lf 3522863)) (node (lf 87971266216078) (lf 127008023044231) (lf 1925227) (lf 3309929)) (node (lf 7046766631) (lf 62128917192721) (lf 1666395641519685682) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 15705071722) (lf 11476787339) (lf 11476787339)) (lf 7717953587) (lf 136903761928345) (lf 1139548161054703804)) (node (lf 1253527) (lf 8389107757) (lf 8929260084949279064226) (lf 3522881)) (node (lf 10805813393) (lf 14564335817) (lf 137454725906602) (lf 3359091)) (node (lf 7181017131) (lf 8265082710607389065360) (lf 68727597867061) (lf 10469531676))) (node (node (node (lf 43433863536651) (lf 133054732320846) (lf 43433863536651) (lf 43433863536651)) (lf 12148170901) (lf 68725718556701) (lf 1056881)) (node (lf 101715631349911) (lf 1441222253261226016) (lf 1612345298024710182) (lf 3457359)) (node (lf 1466531) (lf 14832771277) (lf 139104396091597) (lf 3441021)) (node (lf 7315365933) (lf 14564368533) (lf 9298276040562678857908) (lf 1597475))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 52232775721043) (lf 16577880295)) (node (node (lf 113809185431691) (lf 15369683030) (lf 113809185431691) (lf 113809185431691)) (lf 16443220149) (lf 16980386013) (lf 3260675)) (node (lf 7969822186296669536392) (lf 811075) (lf 1108013067185963206) (lf 3293523)) (node (lf 1417379) (lf 1062970472298815628) (lf 9298226494919463764140) (lf 3408255))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 66526963769431) (lf 136905641238745)) (node (node (lf 97317584773263) (lf 15436914790) (lf 97317584773263) (lf 97317584773263)) (lf 8120639541) (lf 6510338127) (lf 3309861)) (node (lf 121506572230805) (lf 47834058006599) (lf 136905372803303) (lf 3539297)) (node (lf 11342766215) (lf 44535523155985) (lf 132506990739632) (lf 15369109520))) (node (node (node (lf 900812294115631238) (lf 14362001475) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849709) (lf 136904298930391) (lf 2072701)) (node (node (lf 10403111059) (lf 133056611369066) (lf 10403111059) (lf 10403111059)) (lf 172627352436762) (lf 123709823844560) (lf 3391803)) (node (lf 1318945) (lf 8486466157489704943750) (lf 1630362445917470762) (lf 3539307)) (node (lf 12416524455) (lf 114912858284177) (lf 1126035163149394146) (lf 10201374744))) (node (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 16308920467) (lf 2048220) (lf 25636634718)) (node (lf 14429642899) (lf 138551150149788) (lf 893029) (lf 3260741)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 68726792478765) (lf 3252619)) (node (lf 129204361732267) (lf 12470386349580669698066) (lf 136905641320661) (lf 10469810204)))) (node (node (node (node (lf 1597575) (lf 1876003) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 12617996333166656897094) (lf 2023655)) (node (node (lf 113811198713999) (lf 133055269191766) (lf 113811198713999) (lf 113811198713999)) (lf 12416606359) (lf 16980353229) (lf 3416479)) (node (lf 1946378259) (lf 11953940565911115726914) (lf 1108012517094375590) (lf 3490135)) (node (lf 1876137) (lf 12322848423588720623686) (lf 62129722695729) (lf 3539327))) (node (node (node (lf 10134610055) (lf 117659421818926) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 66526963769429) (lf 1121531563521933528)) (node (node (lf 114910844690577) (lf 16108003440) (lf 114910844690577) (lf 114910844690577)) (lf 8120639513) (lf 53332690051161) (lf 3260711)) (node (lf 8117414155484147122316) (lf 98531217821732469624815622) (lf 136904835915945) (lf 3359079)) (node (lf 127005338427527) (lf 53331750412305) (lf 1990771) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 827459) (lf 5033287691) (lf 5033287691)) (lf 132503030833297) (lf 136903762043033) (lf 14020102025498824900700)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 499757) (lf 1859683) (lf 3522875)) (node (lf 53328528777233) (lf 5973352521) (lf 138004616011947) (lf 3285391)) (node (lf 11879653513) (lf 132506252353741) (lf 1126035163082145970) (lf 131951596797976))) (node (node (node (lf 918820095555379338) (lf 117661569302606) (lf 918820095555379338) (lf 918820095555379338)) (lf 4094074931) (lf 2048154) (lf 8658067569)) (node (lf 1761431) (lf 4094042145) (lf 1941733) (lf 3424585)) (node (lf 1008894837687255184) (lf 5436448843) (lf 110016824868412175078228012) (lf 3449251)) (node (lf 1053937981793255562) (lf 6241820755) (lf 139104933028053) (lf 131951865233436)))) (node (node (node (node (lf 1335443) (lf 15704809578) (lf 1335443) (lf 1335443)) (lf 26941189316623) (lf 135254427492550) (lf 66528306077753)) (node (node (lf 11745222791) (lf 15369764960) (lf 11745222791) (lf 11745222791)) (lf 16577257623) (lf 123709890928797) (lf 3383707)) (node (lf 10537361547) (lf 1679561) (lf 62129454243881) (lf 3318163)) (node (lf 1026919682631073954) (lf 114912858267791) (lf 13577380161132188991536) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 126455514972206) (lf 13355901063) (lf 13355901063)) (lf 7583703087) (lf 53332287234073) (lf 1121531562716496056)) (node (node (lf 7674638256168252833928) (lf 16644874360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711622837) (lf 106390194929471084095537232) (lf 3440943)) (node (lf 10805764239) (lf 127008023109831) (lf 8855486620552901755048) (lf 3506535)) (node (lf 3288670247) (lf 62128917192777) (lf 63228563054643) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 15435874371) (lf 10403029131) (lf 10403029131)) (lf 1080961229026295952) (lf 136904298930377) (lf 139105067245789)) (node (node (lf 10268893331) (lf 138555109113976) (lf 10268893331) (lf 10268893331)) (lf 8389107757) (lf 106994141370980030466244642) (lf 3440961)) (node (lf 6509830169) (lf 14027399367) (lf 129758144512170) (lf 3482023)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 66528306159669) (lf 10469269532))) (node (node (node (lf 25839664226311) (lf 126457662455886) (lf 25839664226311) (lf 25839664226311)) (lf 7852236853) (lf 68725987057741) (lf 8658034785)) (node (lf 48932092846103) (lf 1441222253529727024) (lf 1612345848116297798) (lf 3359055)) (node (lf 811043) (lf 7315529805) (lf 132507057873069) (lf 3375485)) (node (lf 7315234859) (lf 7852499029) (lf 9298276040563618513076) (lf 11677319203)))) (node (node (node (node (lf 1006706695) (lf 16241680498) (lf 1006706695) (lf 1006706695)) (lf 1360112928808026126) (lf 1777753) (lf 13872528070710125199416)) (node (node (lf 7600842263877932630150) (lf 133055940280416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 135252279607446) (lf 139103053717661) (lf 3277083)) (node (lf 1269907) (lf 1876173) (lf 66528037642281) (lf 3440993)) (node (lf 10846892702916925472774) (lf 114363102445710) (lf 132507057856689) (lf 113259361976336))) (node (node (node (lf 92918464454791) (lf 136351119769646) (lf 92918464454791) (lf 92918464454791)) (lf 3288670225) (lf 123709622509781) (lf 2072827)) (node (node (lf 5570453523) (lf 133056342933606) (lf 5570453523) (lf 5570453523)) (lf 1116994424494424216) (lf 106390194929469984315408416) (lf 3162419)) (node (lf 10738679958) (lf 8486466157489772093634) (lf 59930565173323) (lf 3342697)) (node (lf 3825606697) (lf 123709085573325) (lf 1666395090623021106) (lf 13087473688))) (node (node (node (lf 11476885643) (lf 16107044931) (lf 11476885643) (lf 11476885643)) (lf 7717937171) (lf 8265118743802991411352) (lf 1139548161054572732)) (node (lf 14429659287) (lf 8389107741) (lf 8929278099347788546210) (lf 3547567)) (node (lf 15100813469) (lf 15638077641) (lf 1941613) (lf 3391859)) (node (lf 3154468875) (lf 8855378520966094717072) (lf 112434528969722038816768052) (lf 13087506460))) (node (node (node (lf 43433863536647) (lf 136353267253326) (lf 43433863536647) (lf 43433863536647)) (lf 16443154611) (lf 68725718491165) (lf 1056865)) (node (lf 119309428072601) (lf 1597507) (lf 128108608643239) (lf 3490127)) (node (lf 1859747) (lf 15906513101) (lf 139104396091565) (lf 3473789)) (node (lf 11879686315) (lf 16443482325) (lf 16712130803) (lf 1335363))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 11879686285) (lf 48934106587207) (lf 16577880279)) (node (node (lf 9731956871) (lf 126458199326806) (lf 9731956871) (lf 9731956871)) (lf 16443154581) (lf 15101304989) (lf 3293443)) (node (lf 7969822190145161576584) (lf 1630403) (lf 1108013067185963174) (lf 3359063)) (node (lf 1482915) (lf 1695823) (lf 9298240007367613317292) (lf 3441023))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 96768768688270) (lf 53332287348761) (lf 136905641238713)) (node (node (lf 114909770817679) (lf 15704342629) (lf 114909770817679) (lf 114909770817679)) (lf 66524279119897) (lf 6376054863) (lf 3326245)) (node (lf 8117288054694580748428) (lf 56630151028807) (lf 132506789404873) (lf 3162467)) (node (lf 15503532199) (lf 53331750412361) (lf 132506990543024) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 14362894422) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524493969) (lf 123709622509721) (lf 68727329366109)) (node (node (lf 12013723795) (lf 136355146301546) (lf 12013723795) (lf 12013723795)) (lf 172626681348122) (lf 123709823844512) (lf 3440955)) (node (lf 2214830105) (lf 1646665) (lf 1630362445917274154) (lf 3244397)) (node (lf 11342766217) (lf 132506252353743) (lf 9224480056519836844210) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 16644595832) (lf 112710479126669) (lf 112710479126669)) (lf 1089970077883973778) (lf 1802394) (lf 2056439)) (node (lf 14429642899) (lf 138551150084252) (lf 958565) (lf 3293509)) (node (lf 123705863938201) (lf 58829174317131) (lf 68727060930637) (lf 3375481)) (node (lf 129204361715851) (lf 12470512450370236071954) (lf 136905641320629) (lf 15369207836)))) (node (node (node (node (lf 1204363) (lf 1876131) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 12617996333166656897046) (lf 2023639)) (node (node (lf 11745222795) (lf 136353804124246) (lf 11745222795) (lf 11745222795)) (lf 12416508055) (lf 14832738461) (lf 3449251)) (node (lf 1946378251) (lf 1646787) (lf 1908841) (lf 3211609)) (node (lf 1482925) (lf 12322848423588720623630) (lf 62129722499121) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 123156980039726) (lf 11208351879) (lf 11208351879)) (lf 3288719405) (lf 53332287332377) (lf 1121531563521933496)) (node (node (lf 7674566190327676371080) (lf 16241279077) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 66524279021593) (lf 53332555800657) (lf 3244331)) (node (lf 8117414157133615890572) (lf 118211393167559) (lf 136905372803273) (lf 3408231)) (node (lf 15503515783) (lf 62127843434513) (lf 64329148555347) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 1876035) (lf 2885902347) (lf 2885902347)) (lf 132503030800529) (lf 136904298930389) (lf 14020102025498824900668)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 499741) (lf 63229100089443) (lf 3350935)) (node (lf 6509830173) (lf 7047094345) (lf 138004481728683) (lf 3375473)) (node (lf 15637815465) (lf 123709085556881) (lf 2007157) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 123159127523406) (lf 918828891648401546) (lf 918828891648401546)) (lf 7852171315) (lf 1810525) (lf 8658067553)) (node (lf 14429642887) (lf 3825606689) (lf 2007269) (lf 3490121)) (node (lf 319523) (lf 6241755211) (lf 110016824881924623227781164) (lf 3473785)) (node (lf 1417261) (lf 7852433491) (lf 139104933028021) (lf 133051376877596)))) (node (node (node (node (lf 1597587) (lf 16107044899) (lf 1597587) (lf 1597587)) (lf 1360113478899417126) (lf 135254427492502) (lf 66528305946681)) (node (node (lf 13892706439) (lf 126458870415456) (lf 13892706439) (lf 13892706439)) (lf 101167016493206) (lf 139103322218701) (lf 3211535)) (node (lf 1286299) (lf 1745097) (lf 66527500755017) (lf 3342687)) (node (lf 1368103) (lf 13960339654) (lf 13577380161132188794928) (lf 95667175669776))) (node (node (node (lf 13356032135) (lf 128654538260526) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 66526963769369) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 16913309820) (lf 1204243) (lf 1204243)) (lf 12416524441) (lf 106390194929471084095537184) (lf 3457327)) (node (lf 10403111055) (lf 118211393151111) (lf 9150634525732254580904) (lf 3539303)) (node (lf 3825541159) (lf 53331750363153) (lf 1666395641519816786) (lf 10939990040))) (node (node (node (lf 11476770955) (lf 15436636262) (lf 11476770955) (lf 11476770955)) (lf 1080961228892078224) (lf 123709622395033) (lf 139104664527069)) (node (lf 10268893331) (lf 8389107741) (lf 133606435250403) (lf 3473729)) (node (lf 6509830161) (lf 14564270279) (lf 137454793089194) (lf 3506545)) (node (lf 1400875) (lf 132505178546321) (lf 68727329415221) (lf 10940022812))) (node (node (node (lf 43431850270727) (lf 128656685744206) (lf 43431850270727) (lf 43431850270727)) (lf 12416622771) (lf 53332555702301) (lf 1056889)) (node (lf 48932092846089) (lf 1441222253529727008) (lf 1612345848116297766) (lf 3408207)) (node (lf 1368227) (lf 7315628109) (lf 139104127639757) (lf 3391869)) (node (lf 4094042157) (lf 14832836821) (lf 9150688575524852891828) (lf 11678277678)))) (node (node (node (node (lf 1543626759) (lf 16643981347) (lf 1543626759) (lf 1543626759)) (lf 97318524510351) (lf 53332287348821) (lf 13872528070710125068344)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 135251876954262) (lf 139103053652125) (lf 3178789)) (node (lf 1269899) (lf 1876181) (lf 108807456308923179341512744) (lf 3473761)) (node (lf 10847144904496058220550) (lf 13893157006) (lf 132507057660081) (lf 117657408552976))) (node (node (node (lf 110511187370119) (lf 138550143057966) (lf 110511187370119) (lf 110511187370119)) (lf 7583703081) (lf 136903762043093) (lf 16846315755)) (node (node (lf 10134659219) (lf 136354877866086) (lf 10134659219) (lf 10134659219)) (lf 4094058539) (lf 123709890961569) (lf 3211577)) (node (lf 10738679950) (lf 7896134315035445444742) (lf 59930565173291) (lf 3359083)) (node (lf 7046832169) (lf 132505178595533) (lf 135806129692899) (lf 113259898847256))) (node (node (node (lf 765696608578928779) (lf 16107724912) (lf 765696608578928779) (lf 765696608578928779)) (lf 11289920812058490978322) (lf 9150562459341049888920) (lf 1139548160517701820)) (node (lf 10268893319) (lf 139100905971869) (lf 1876069) (lf 3178821)) (node (lf 10805780625) (lf 15638143177) (lf 68727060930667) (lf 3424627)) (node (lf 7181033515) (lf 8855446076609772716176) (lf 112434676543674628493180980) (lf 113260167282716))) (node (node (node (lf 9961593089371192508422) (lf 138552290541646) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12685090997) (lf 12839492372788570325020) (lf 3162371)) (node (lf 6789122479188201341064) (lf 581699) (lf 135805324288167) (lf 3539279)) (node (lf 434221) (lf 14027432077) (lf 132507057627309) (lf 3539325)) (node (lf 12684992683) (lf 14832803989) (lf 16712130791) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235e3d08237105d 0x1e5a46cc4e50ad9 0xe3246dc241046a 0x13d246ec3ab094a) (w 0x13da46fc2ff060a 0xc82470c16f02ea 0xd541cd48e386b6 0x1e0c39648e5873e)) (q (w 0x225c288889e91cf 0x23ae21b87c891d3 0x1f32476c7830da1 0x23be466889b086e) (w 0xbec36dc6930db5 0x22fc475889691e3 0x23ce3b6876a91d7 0x1db43a848f58daa))) (q (q (w 0x135c282476b8ed6 0x112e225832091ef 0x186a47cc7830d61 0x1e0433248fb8a22) (w 0x1e0c38c48fd8d2a 0x24063c1878091ff 0x12ec481c6650e32 0x13d44738766920b)) (q (w 0x1b0a483c51111f6 0xeec3d349098f06 0x1a44399490b9176 0x1d9a487c4fb121b) (w 0x244633289019202 0x14e2489c8ed0d61 0x1e0c3a749158392 0x1d1a48cc781122f)))) (q (q (q (w 0x15b4351891b8eca 0x15b448d86e2923b 0x1c8c34c456d861a 0x246e47c874e8d33) (w 0x8d417d491f842e 0x1e2e3c586649243 0xa7a491c2cf0fd9 0x3640a04925832e)) (q (w 0x24a604d8228924f 0x862495c0dd082d 0x18642cc492d83be 0x1d3c17d84bb125f) (w 0x1e9a498c6d10e32 0x502499c79f066a 0x1dc435e493582c6 0x97e0c0825f0d3e))) (q (q (w 0x14da35ec0ed0285 0xbd249bc3590a02 0xb4c327493985a2 0x169249dc66b0bb6) (w 0x106249ec5a906fa 0x1cb249fc35506b6 0x144427c8593122e 0x16524a0c66b0abe)) (q (w 0x157c28886210ed6 0xefc19049438cd6 0x196a4a2c3550682 0x1b424a3c1ff0406) (w 0x15c42d149499212 0x25360d585069297 0x15424a7c5e30b91 0x115c26549518ae2))))) (q (q (q (q (w 0x1ddc3bc871a92a7 0x255e1e384ca92ab 0x4f24acc60b0cd1 0x2576416895b81ba) (w 0x4fa4afc0db0279 0x201c00c49618136 0x25960478963908e 0x21ac41f808f0031)) (q (w 0x1c8c3904967904a 0x12e44b5c6d912d3 0x1bee3aa86fa92db 0x1bf24b7c3d30995) (w 0x1de436946fd8e46 0x1de436249718eee 0x25d633888a092e7 0x624b6c96d05f1))) (q (q (w 0x624bbc82510d6 0x1ba24bcc80b1096 0x25ee353830d0d16 0x124c4bec3c10641) (w 0x25fe26384cb092e 0x25f24c0c335072d 0x1e1c332497d8906 0x125c1de84c88f0f)) (q (w 0x25fc22b84510642 0x125c24983209307 0x112e220844a892f 0x10524c2c1ab0449) (w 0x121423549878c0e 0x1a4435b49898c7a 0x263636b821b1317 0x263e4bc809110dd)))) (q (q (q (w 0x201c43680910031 0x26464c784a3108e 0x264e25284a71101 0x23e43ba49919322) (w 0x21bc04d882e932b 0x21b404d882c932f 0x20ba4ccc9970946 0xc824cdc82d0946)) (q (w 0x203c00c499d877a 0x624cfc321101f 0x268e08e89a1823e 0x26962538847100e) (w 0xa6a4d3c8f50c3d 0x96416149a98c1e 0x13b427786589357 0x26be2428464935b))) (q (q (w 0x1db438449b18c7a 0x1c1e3c187068e13 0x1adc4d9c7550f11 0x1a4c35d46b78cca) (w 0x26d638486f88d77 0xc824dbc1ab053d 0x1c1c38c49b9891a 0x26ee3bc87768e0f)) (q (w 0x60435f87730d41 0x26f624083208d7f 0x6524dfc091027d 0xc324e0c885100e) (w 0x13bc32d49c38dbe 0x20940ca49c589da 0x1a2c3534825916e 0x1824334468b8302)))))) (q (q (q (q (q (w 0x271e047813e8d4f 0x18c24e4c0d50279 0x13bc2e349cb8bc6 0x23e438c49cd89d2) (w 0x27464b582f8939f 0x274e0bb817b053d 0x106a4eac08f0285 0x26c0a149d7860e)) (q (w 0x276e31e866893b3 0x171a48ec91d0301 0x135c2a949dd8bc6 0x26364c682f893bf) (w 0x624f0c11d0279 0x128c25c49e3823a 0x279e3c186f493cb 0x178c31649e98e32))) (q (q (w 0x149444349eb8bfa 0x19dc44f49ed9116 0xc1c1a149ef8cfa 0x20dc4a0883493e3) (w 0x250641e8839107e 0x1fca4f9c0930735 0x1e024fac2d1059e 0x27de33282f911da)) (q (w 0xb3c3f449f985ba 0x27f616787ee93f7 0x27fe3ec82dd107d 0x280618383090a19) (w 0xac2501c51109f1 0x6235fc8b30d7e 0x62502c7f71052 0x274e30789d713a6)))) (q (q (q (w 0x3041ff8125019d 0x210c4018018819f 0xffe2678898824b 0x200e27484ef0b89) (w 0x4b24a2c9450b51 0x6c2503c49f05c2 0xd7429b41b182ee 0x18ba504c5a70b4a)) (q (w 0x16a2505c4eb09de 0x1d4a506c35b06be 0x109441e4a0f8d22 0xdf42c34a11905a) (w 0xa441144a1389da 0x1cfa50bc22d142b 0x3544d04a198f06 0x26860a0813f01b2))) (q (q (w 0x8ac0e581fd04ad 0x26840af82910452 0x227c425842b0f86 0x128c437809b1016) (w 0x250a148c589094e 0x18341508897142e 0x21bc04d889f0522 0x502148c4a70946)) (q (w 0x45c0a149438526 0x92c0b68293142f 0xa4444d8943142a 0x21bc04d88a11132) (w 0xe7a148c4a3094e 0x75c1158a15806e 0x1b4434a86c3058a 0x47c16e897905ee))))) (q (q (q (q (w 0x50c3f1810b023a 0x51414880fb02b2 0xa84331809b1286 0x128c45084a710de) (w 0x1a5436182c48523 0xb7417d86d103be 0x50c3f182330216 0x57c07d81590f42)) (q (w 0x3ee0a282a10cc6 0x286e16b81df0589 0x287608581170fc6 0x1b0c50e82930285) (w 0x2876304889c8527 0x1a543b3861f0ba2 0x3ec3e1842b0526 0x228444f82a10cc6))) (q (q (w 0x128c148882f1132 0xa4601a839e81f7 0xbea07dc0fb1285 0x199c23642938466) (w 0x264450fc11d1287 0x128c43780fb012e 0x1f8a07dc403094e 0x1652510c2dd02b2)) (q (w 0x1db43af4a239236 0x289648b873e8ebf 0x28223c1c7830eb5 0x183c4404a2783a2) (w 0x15742d24a2981f6 0x1874256850f0c9a 0x1dd43b386630c3e 0x28965128544895b)))) (q (q (q (w 0x1cfa515c1590279 0x1824446473f91da 0x1ddc32885d111db 0x11e417b86d30d1a) (w 0x45c3f089f5029e 0xa84331888f1122 0x94207dca2901f6 0x183c07d4a298396)) (q (w 0x25c417b40fb9286 0x11e416e8a2d8ca2 0x1d3a517c663029e 0xcdc1cf4a318f06) (w 0x11b408b84a09467 0xc441898a3588ca 0x4742364a378cce 0x28ee3b386209473))) (q (q (w 0x24404b8a1f12c5 0x3ac0728018947b 0x29062768584947f 0x290e30586071179) (w 0x290c44386051119 0x1da64dd87689487 0x24404b8a1f0031 0x291636882f6943f)) (q (w 0xbdc523c9490585 0x5544d087c09493 0x13ea4d0c807028a 0x3ea525c5bd0816) (w 0x1dc433f40fb8c06 0x604002869f149b 0x263e04b898e949f 0x1d72528c1df1131))))))) (q (q (q (q (q (q (w 0x8b417d4a538ef2 0x1874288888b095a 0x128c33186d10ece 0x29560ef821c895b) (w 0x16e412c8297032e 0x12b434a86b10eb6 0x1744267813d028a 0x2234443811d01c6)) (q (w 0x18243068963111e 0x266404880970c06 0x183c444889110da 0x1c407d84a50946) (w 0xa5c0cb84fa895b 0x16e42db82590816 0xa4a358c72d0eb6 0x51435886950da2))) (q (q (w 0x25e408e80e3027a 0x24404580970f42 0x26642e884cf10de 0x227444b89931102) (w 0x1824306860f113e 0x12b445088990c06 0x1f0a256c0fb0cc6 0x8cc15682f91442)) (q (w 0x11aa396c1450cc6 0x1b44396475b88de 0x38c09e86b10d2a 0x26644408899099e) (w 0x25e408e808b0f42 0x264c4378091012e 0x180c44f472d943a 0x1cba396c72d143b)))) (q (q (q (w 0x2872510c75d0ef2 0x182444e872d0ba2 0x1cb430688968e5b 0x12b407d88a10c1e) (w 0x1cb61b08044895b 0x295e45f860b111d 0x295c2ff8601110d 0x29661d0839694af)) (q (w 0x296e2fe86011119 0x296c4688607111d 0x23b630788ec94bb 0x297e10c891305f1) (w 0x2986331823305a2 0x4f40a28a6383be 0x258c3cf811d01c6 0x266404b808b0122))) (q (q (w 0x183c444889110da 0x1c425684a50946 0x1a0433f8004895b 0x1a061aa89f08cff) (w 0x1c1cf839b0c1a 0x3a4071801894cb 0x29a62e7864e94cf 0xe6a535c11d12f1)) (q (w 0x8a2340c39f0d02 0x7f40f54a6d942a 0x1b143bc86b294df 0x299e5328a6694e3) (w 0x62c0d28267052d 0x15742af889b1412 0xb4417c864f045a 0x1a544bc86d10eea))))) (q (q (q (q (w 0x1ac408f811d028a 0x133c53381430282 0x227c44e88970ba2 0x21bc30186090c1a) (w 0x225445088991102 0x12b407d86631016 0x20b207dca371326 0x8cc0eb822d044e)) (q (w 0x1b4c3cf82c505f2 0x1a54346815f0d86 0xab43ba87770f82 0x5042e88a2f0ca2) (w 0x180c53388ed111e 0x128c4d088070cc6 0x8a2358c47905a2 0x1f824d0c22b14de))) (q (q (w 0x224408581170d62 0x3ec251899310da 0x3ee4a18a37095a 0x26840bb81790455) (w 0x26864a482c4895b 0x28be33182d105ee 0x21ea07dc60f01f5 0x21f2533c89d094a)) (q (w 0x2282539c89f094a 0xc8253ac87f094a 0x1a4c3664a778786 0x1b362e886508d27) (w 0x198c23c82d70ca1 0x29ee266855094f3 0x64519c09b1465 0x250c02e811d03d2)))) (q (q (q (w 0x29f626d85510406 0x7a43f0809b0d61 0x2244085805d022e 0x183426d85510406) (w 0x21b4333888502f2 0x12942d68a370c1e 0x199c23680fb0946 0x157453d84f48d63)) (q (w 0x12f453c86530c26 0x51438c87750e5e 0x1b140a086950d1a 0xc8c01a83a10d86) (w 0xb5c1cf839b058a 0x258c3f0809708f2 0x42c02e811d022e 0x199c448886d1286))) (q (q (w 0x75c25280fb0cc6 0x128c3588a5d1486 0x21ec4588a7c897b 0x199c51b84bd0c0e) (w 0x13c40bc84a501f6 0x12f625186b11486 0x136a34ac4a311d9 0x201c2ad86b18c1a)) (q (w 0x128c07d8667110a 0x28dc34a85ad097a 0x5f427484da8d87 0x1b0c305855b0d8b) (w 0x12f407d8667146e 0x50225ec6950b5a 0x11bc2324695812e 0x284c2cf82288d87)))))) (q (q (q (q (q (w 0x154401b820303d2 0x25c1cf839b0ab6 0x183c362899310de 0x3ec33386090c1a) (w 0x25e425e880b1096 0x250c25e811d023e 0x169c1ae83da81f7 0x16c2ad44bd8b4a)) (q (w 0x21bc251886c900f 0x290e2888620946f 0x16e253cc5710aa5 0x245c37a4a7d8b9e) (w 0x1a4634886d68deb 0x245e33182cf1491 0x1972348c6910ea5 0x19623a9c5cf0592))) (q (q (w 0x17f426d4a498ae2 0x182435844db8bfe 0x29fe099846c8d63 0x11944dcc4891371) (w 0x2a0e4d1846c9503 0x2a1642584a51085 0x86251bc993146d 0xcbc5404a239446)) (q (w 0x1d0e3aa8742950f 0x1d56256805d0455 0x4923a0c7790e81 0x1192544c979094a) (w 0x2a02545c6670912 0xc1c07d8667110a 0x28dc1cf839b06aa 0x22545404a8d8c1e)))) (q (q (q (w 0xc1c1aa8a8d0946 0x3ec333839f0736 0x197a07dc60f146e 0x1a4c1604a818aba) (w 0x2a3e29385a2951b 0x28da48dc91b0431 0x11aa51ec0fb147a 0x15742d14a919372)) (q (w 0x2a561fe865e9527 0x1c0251ec60f1479 0x2a5e36f87018ee2 0x292a54cc30d07ca) (w 0x1a34347875d0e62 0x1a3610e86b30d6a 0x212c4058a1f146d 0x28f407d84030946))) (q (q (w 0x1a3e3b886f081f7 0x278a378c5d110fd 0x12044be475d90ce 0x25f61e384c49017) (w 0x278e04b809b1409 0x1972493c097124d 0x8cc3d54a1f8bda 0x84411a8a3d9072)) (q (w 0x28f646d8a3c9497 0x194a521c6631485 0x26f42324a9b8abe 0x2a7e2408466953b) (w 0x2a8601980370835 0x165a551c64108d9 0x12fc20b4aa58abe 0x2aa609e8467154f))))) (q (q (q (q (w 0xe7a398c76d0e61 0x120c1904aab866a 0x105c1fb8320955b 0xe6a49fc37b127e) (w 0xcbc1cb4aaf8136 0x2ace24084c49563 0x14da55ac18f04ad 0x2ade2d185a7039e)) (q (w 0x2ae621e84430641 0x132255dc3370835 0xf1c2d34abd82ba 0x2b0622a8320957f) (w 0x1192561c1890579 0xa042fc4ac58cce 0x2ab2563c62d0c6a 0xd5c20b4ac98902))) (q (q (w 0x9540c482529597 0x95608f846684a7 0x18b2566c64108c9 0x14d2567c50f0b9e) (w 0x2b46316863103a2 0x95c0e581cf0c69 0x2b4e114822b03c6 0x267256ac1e70455)) (q (w 0x4dc1cf499d8782 0x165a56bc30708da 0x157c11b81df1236 0x21ac42d807113c6) (w 0x2b5c31e8643073e 0xf241e3879b10be 0x5c18383970742 0x194a48dc6630026)))) (q (q (q (w 0x77c2af8219132a 0x22c1cc49958cc6 0x2b6604d839e95af 0x6c256dc3c7072d) (w 0xa7c14d8add838a 0x38c09e80c915bf 0x1ef43db801895c3 0x1452686de8f6f)) (q (w 0x60c00c46df861a 0x29361e983208307 0x2b8e31684ef158d 0x106a572c081027d) (w 0xdec2634ae78062 0xc6c22f8ae98996 0x129c4394aeb862a 0x129c4b14aed910a))) (q (q (w 0x25ec0c04aef824a 0x13241ad84c692f7 0x2bce1fc865895e3 0x2bd643b84a71111) (w 0x2bde3cf84a70f39 0x2be641584a71059 0x2bee44584a710f1 0x2bf60408163027d)) (q (w 0x226226cc4e909b1 0x20ba57fc877094a 0xcfa580c82b094a 0x274425b4b0386ae) (w 0x2c161dd84ba93a3 0x105a3abc7230ead 0x291c17c4b078c0e 0x272e2fe89ca948f)))))))) (q (q (q (q (q (q (q (w 0x1972584c48708d1 0x7443184b0b890a 0x2b2c20d4b0d8c5a 0xdec1c180b09597) (w 0x2c4616b82c4961f 0x187a589c2610535 0x1744480c6651202 0x2c5e48184b6962b)) (q (w 0x2c661ae83550a15 0x196258dc445082d 0xb7417b4b1d8416 0x269c17b4b1f8ce2) (w 0xe042c249a78cee 0x2c862af85428b0b 0x12ea591c5250b51 0x18ba383c4110e0e))) (q (q (w 0x11441904b258bfe 0x143c2d44b2788ae 0xbec3108b29845a 0x113c5604b2b855a) (w 0x29361e68a4c9583 0x16a42d182090b09 0x12dc175861e965b 0x16942bf8320965f)) (q (w 0x18e432c4b31941a 0x2cc01480469667 0xcd420d4b35816a 0x17445978650966f) (w 0xab43104b2f884a 0x2cee2bb85509673 0x1c8259ec15f0281 0x22c1cd47578eae)))) (q (q (q (w 0x144c1da8592967f 0x2d0e08b813e9683 0x57c09c4b4582b6 0x27a41c641398102) (w 0x15c441f49e98976 0x9dc2ba8194968f 0x2d263188b0d15a2 0x19cc3358b471071)) (q (w 0x2d2e1d58592968f 0x2d360d385290a0d 0x19925a7c3a70975 0x11e458b4b518f0a) (w 0x1ddc3bc878496a7 0x19343bcc6650eef 0x1ba6374830c8f0b 0x1cca5aac7750c9d))) (q (q (w 0x144427a86651366 0x3843dc47339072 0x2d5e4b886529367 0x12d25acc59b0c59) (w 0x2d223c0c78111fe 0x1c8c38648ff889e 0x19943bb86528e1b 0x2d260b183dc8eef)) (q (w 0x1e325adc161098d 0x19941638b5d8d26 0x1fdc41489a296bf 0x20a43fb8a829347) (w 0x23ec3b585929507 0x1dae41a88390a22 0x1f625b0c145027d 0xe842c94b6385ae))))) (q (q (q (q (w 0x105401a841696cb 0xe6c018839696cf 0x2dae16b82c296d3 0x2da25b6c63f0cd1) (w 0xb5c3bb4b6f878e 0x120441f87d901f6 0x1194545846f0916 0x2a2e5b6855d0c7e)) (q (w 0x2b4433c8ac1105d 0x2b4641488331072 0x20fc33788ff105d 0x172426b8ad10ae2) (w 0x20f42fe85e50b8a 0x1fdc18d8a8b168e 0x10522f2c63f1066 0x1e5a47fcb670682))) (q (q (w 0x2da41a14a8b8116 0xeac2cb4343872e 0x2d1e22284c495a3 0x6c2488c91111f5) (w 0x2dc614c829b0066 0xc841c0863f08c9 0x179641988290bca 0x1ee248cc9190cc9)) (q (w 0x144427a4b7382d6 0x2dde0d3850696eb 0x98c2e34b798a5a 0x1b8c1864b7b8bce) (w 0x141c01b833e8dc7 0x24542864b7d8a0a 0x149431649158a0a 0x2e062f18b3296ff)))) (q (q (q (w 0x2e0e41487f7147d 0x11925c2c99d0685 0x72429a4b878906 0x2e2e2e786509713) (w 0x105420d80e108c1 0x1b9e373830c971b 0x2e3e27a8715064e 0x17ea5c8c2ad0f71)) (q (w 0x2e4e2e285cd04fa 0x148a5cac1f90ad9 0x2e5e27a84fb0376 0x2a2a5ccc44511fd) (w 0x1e043324a8b82ae 0x44c04380188f03 0x1e5c08a8a3f0282 0x53c0ab895d0fb2))) (q (q (w 0x100c41487f7028a 0x28fe54b830c8fef 0x13d254bcb5d0cc9 0x244441c4b5d8a1e) (w 0x1cce39988349737 0x11925cdcb9b1069 0x12245994b9d8902 0x2a5e54b82c28913)) (q (w 0x2e725cfc2ad1365 0x12044174ba18c7e 0x2e8e41684a308ca 0x17a4599c4931665) (w 0x19ac33a883f105e 0x13241fb84ca974b 0x2ea628785a4974f 0xcac2fe87331079)))))) (q (q (q (q (q (w 0x29ec41a8607105a 0xe843c04a7b8c7e 0x119423783431757 0x18fc4148a7b1056) (w 0x2e844178a110bca 0x29ee5b686070bfa 0x1c8439186cb1621 0x12d43ec81d70216)) (q (w 0x11bc245855708da 0xe84244883f08ca 0x20bc5088a7b156e 0x179431f88331742) (w 0x1b2e5b686070bfa 0x1cca390ca4d156d 0xd0c41587338656 0x154423284cd06f6))) (q (q (w 0x29ee41688351052 0x29ec55b837b08c9 0x20a441986cb0642 0x20f430385e50c7e) (w 0x2e12365cb6d0bfa 0x20cc07d8af91746 0xcac46e4a7b9052 0x1b2c2df855091bb)) (q (w 0x2db43038a7b0bca 0x1c8441745bf8c7e 0x19cc33a8ba51072 0x2db42fe883d0b7e) (w 0x16fe2f288291066 0x2844365c50f0c35 0x1c8641e882916fa 0x168a53dc3350829)))) (q (q (q (w 0x135c2a84b118a4a 0x179431f85bf16db 0x2e160cb84f68b7f 0x4f45d0c0590281) (w 0x2e9615689a69747 0x1b125d6c3230721 0x5f426c46c58612 0x99e0bd826689b3)) (q (w 0x17e22fbc4ef0bed 0x5f426e45f989de 0xd16183834489bb 0xcfa19ec3070679) (w 0x5e40f4433f860e 0x7ae0bc81ea83d3 0xd0249bc4eb126d 0x13bc2fa4341860e))) (q (q (w 0x17ee27785fa8beb 0x160a0f6c17903d9 0x13ac29a458389da 0x14e627585388a6b) (w 0x16022c3c4ed0b0d 0x13ac29b458189da 0x278e04889e28a6f 0x29ba26dc17d09b5)) (q (w 0x5f43584a6f82f2 0x2c0e1838b028d63 0x2dfa4efc63f13bd 0x182c59b4b7f8bfe) (w 0x7860b881e0966f 0x147a47dc67311f5 0x139c2ef451f89c6 0xcb617f832c8bbf))))) (q (q (q (q (w 0x14821b4c30106d1 0x138c291452189c6 0x178627385e08a47 0x6722eec4e70bb9) (w 0x13942b7419d82de 0x15ae272856a8adf 0xf921f3c30307cd 0x5bc0cf43e58606)) (q (w 0x134e0ba84d2833f 0x1352268c17509a1 0x1a450344d582ea 0x2c2e31e8b0a940f) (w 0x2de256ac08f15a9 0x19cc4834b798c06 0x1d76410875c920f 0x2c12532c09114c9))) (q (q (w 0x5cc12f4b058cf2 0x97e40f86be82e7 0x1c1a35fc9d7127d 0x19f44e847078946) (w 0x274625289e8927f 0x27e24a2c3071289 0x19dc49849e98ce2 0x27e60478ad29263)) (q (w 0x12343c6870009 0x1a0c00246898d12 0x1634280048d07 0x602342c69f0301) (w 0x1a8c0c0469f8d42 0x60635281808d43 0xc32351c6e10619 0x1bbc1a9430d8dca)))) (q (q (q (w 0xd4e37683528d4b 0x1992254c7170951 0x1e2433246e18f1a 0xd4e3b683528ccb) (w 0x1a6a352c7230d49 0x1dc4393469b8dba 0x1aa63b886a88dbb 0x1a7a341c7730d05)) (q (w 0x1dcc351469f8ee6 0x1a863b286a08d47 0x1ab2371c7650dc5 0x1d3400246ad8e9a) (w 0xc363a6830c800b 0x1c4a372c7150e09 0x1c5434346ed8e2a 0x1b9e38a86e68d0f))) (q (q (w 0x1a22360c6cf0d81 0x5dc00c46898d9e 0x61e0c3801882ef 0x620bec17d0031) (w 0x5ec00c417982f2 0x6160c2801882f7 0x62367c7fd0031 0x207400c46ef9026)) (q (w 0x1c4e40c80188e0b 0x6238ac7d70031 0x205400c47179042 0x663ca80188e47) (w 0x652005c00b0329 0x540ca40118022 0x6563ff8194802b 0x1342269c30509a5))))))) (q (q (q (q (q (q (w 0xc1426a44d1860a 0x134e27084d289ab 0x1352268c4e109a1 0x214c40744d589c2) (w 0x136618484d88e4f 0x24da26ec4e909b9 0xc2426d474d8392 0x1ac618486b089b7)) (q (w 0x1b3a0bec30902f9 0x214c0ca46cf85fa 0x1d964c98998832b 0x1bba3b6c64308c9) (w 0x218c38246ef90ae 0x1c4e42f87128e0b 0x1c5a38ac7dd0e29 0x216c391471790ce))) (q (q (w 0x663cd80188e47 0x1b9a3b8c6711271 0xe5a210c4290842 0x14dc2d444298646) (w 0x2adc52082090312 0x1e26174861c8ee7 0x26ec3b385950c9e 0x19945a888fd141e)) (q (w 0xc843208b9c8f1b 0x5ea3cac8291066 0xbda3ebc0110016 0xd344bd47fd859e) (w 0x1da63b488fa8fff 0x203e28b851912f5 0xa7a409cb630ca1 0x23f4368481595ba)))) (q (q (q (w 0x207648c85969033 0x2b32410c1970539 0x58422f49378906 0x1e5649b87949273) (w 0x4fa49bc57b156d 0x20cc54e49998216 0x8245204a9d9052 0x160a569c5a30b52)) (q (w 0x2ccc56ec65d0416 0xf2446d85969667 0xb6c3454b638742 0x236c4ff82f8973b) (w 0x4fc0298126975f 0x38c0be4bb1822a 0x1a4417c4bb381d2 0xf2446d8b6305a2))) (q (q (w 0x1ee42158b2a96c7 0x2d5e5ab82f8976b 0x4ac05f82830199 0x132205fc13d024e) (w 0x12641e7828382d2 0x2ee640c82fa976f 0x2eee17d88f50c41 0x4400a800b1409)) (q (w 0x20e42af8776977b 0x38c14d4777906e 0x14945964bbf84ca 0x2f0e2af88389783) (w 0x27da40ec55f1039 0xb4417b4bc5947a 0x5744ff8bc4978f 0x106a5e2c14502c6))))) (q (q (q (q (w 0x15742d3433b8676 0x26ec11686531793 0x26f25e5cb5113d2 0x161a4dec8291066) (w 0x157c3b54bcd8406 0xbc0bb476b8ba2 0x2f46373873a979f 0x1d225e9c60d0cd1)) (q (w 0x147a5eac56b0dce 0x20e25ebc69f0e72 0x21c0a0476b8ed6 0x2f6e0b087b897b3) (w 0x2f6a5eec0e90281 0x1b4416882f7055a 0x2d8a5edc14511fa 0x25f441c8b638abe))) (q (q (w 0x18f45ed883e97bf 0x2a7441e89bd098e 0x1c4068814097c3 0x15a42b3897a97c7) (w 0xe445f1841097cb 0x1744156890097c7 0x2f9e41e87951076 0xce45f4c9a308cd)) (q (w 0x20fa19cc76b122a 0x107454e863d17ce 0xc845f084510f72 0x193a3b5c8291066) (w 0xce441f4be19376 0x18f41e3883709ba 0x10f41d08af90c86 0x20ec26384c9083a)))) (q (q (q (w 0x20a441983210f2a 0x2a74333883d137a 0x2f7c57c43398ed6 0x3b420b4be7828a) (w 0x2f9e2628be717d7 0x1f645f6c2dd1749 0x107422887b902ba 0x20dc41f85d117ce)) (q (w 0xce40a286430c7a 0x20f454e86670ed6 0x20cc19087951076 0x164a19cc9bd1052) (w 0x157c2c9476b9232 0x113c4de84c697cf 0x20a441983210672 0x2b7656e865897df))) (q (q (w 0x26f42628b4917dd 0x20a44198321089e 0x17b432c4b498672 0x2fc62928b7c97df) (w 0x16625f9c5750b49 0xcac27a4bf58d22 0x20d45cc84cf105a 0xa8431a850f0a4a)) (q (w 0x1e1c368873105ee 0x2d24168814511fa 0x131c4158643106e 0xc842278667137a) (w 0x20ec19c88291066 0x2a7431e883f0f2a 0x18f441b883f17be 0x131c26281450c86)))))) (q (q (q (q (q (w 0xce422789bd153a 0x2a7641488330642 0x2be45a4c60117d5 0x20a44198321089e) (w 0x2f7e5fa82f89733 0x18f441b8b63107d 0x131c0a284650c86 0x113c4be8839098a)) (q (w 0x26f419c8a9d1732 0x26f641488330642 0x17da54ec2850cbd 0x3040664285850a) (w 0x197a5b1c12f0256 0x2ef2142c659050a 0x53c49f4b999066 0x8e011832c977b))) (q (q (w 0x147a196c3ab0f01 0x147e480861b0382 0x127624e849f0641 0x2bca24fc68b0e95) (w 0x1bac011478187ee 0x12bc351838f071a 0x55417b40238866 0x16640de861c8dd7)) (q (w 0x157c3264af38a3a 0x1fde3fb87b897eb 0x193432881fb0ad5 0x15ae3a3856a97ef) (w 0x186c326850f1525 0x1fde0aa87f69527 0x2fe61ac83550b45 0x2fee2d3835d0b49)))) (q (q (q (w 0x186c31082730bbd 0x2ffe2f585c697fb 0x672600c63d08c9 0xe4427c81b9003a) (w 0xc341d3851706a6 0x1cc441388310d5a 0x1b9c16d8180803b 0x193c0e0851704e2)) (q (w 0xf9c2e88b150c36 0x20fc23a801d0e06 0x209c418855d1802 0x26ec479846f0fea) (w 0xfb43c586fd16a2 0x1c2420684110172 0xe320dcc32b0f0e 0x1a221a9c37306de))) (q (q (w 0xe343cb804d00ee 0x168c1d083d70722 0x2ada03bc7f5104e 0x1ab627888330742) (w 0xe34026801f0d11 0x1dc356401f8722 0x104420680b9003e 0x1fd4416832b1422)) (q (w 0x143c28b86e9104e 0x300441f85d10c36 0xd4c00e870307ce 0x10441f680b90372) (w 0x1c2447986fd081a 0x20c419587870f16 0x20b4237883d104e 0x2e41f3401d9422))))) (q (q (q (q (w 0x300200fc40d0822 0x45c09d407788de 0x6e6566883a8173 0x18142f2852711ed) (w 0xf9c2a1883687cf 0x134c00f83230712 0x1b9c4e187290e02 0x20d44138831074e)) (q (w 0x11aa2f2c83b0aba 0x300e3ec86ad822e 0x11bc3564c0588f2 0x1e1c479851e980f) (w 0x51403880b88a3f 0x11bc0dc40b981a2 0x1a8c39c851e9813 0x104405c83908e73))) (q (q (w 0x1ce41d383250976 0x11e423a85d10fb2 0x20c46048c01107e 0x20b4237883d104e) (w 0x1c2400e85891422 0x1e2c4b486fd0f0e 0x2e6600883e803b 0x76237801d08e2)) (q (w 0x3026321857116d9 0xc3251fca3f003d 0x7c38185bf068e 0xc3641d88271062) (w 0x1b0a2dfc46f0171 0x7dc32747038c86 0x9ac0c085690b2e 0x1b9c39484d10b72)))) (q (q (q (w 0x2c54579861b0a36 0x1e1c479875f0ba2 0x19945078b511376 0x164c323861a9817) (w 0x181419188f68c8f 0x14ec605883b061a 0x1c243fa88271062 0x2c5247bc8350f0e)) (q (w 0x24ec0c042ef85de 0xbbc269854503e2 0x23dc41b855f0b2e 0x26ec3a087f51062) (w 0x20e43328a0f16a2 0x146c37385110e52 0x11c4323850f0a3a 0x23cc413883108ea))) (q (q (w 0x12ec3328a0f0f0e 0x20e41d5878b12d2 0x20b4508801d0b7e 0x1c4423f401d907a) (w 0x2f41f246478dc6 0x12ea388c5b90b6e 0x174439c83a70fee 0x1e2c4b488271062)) (q (w 0x20f40dc84f10b12 0x11c423a801d08de 0x193c0fc82f88fef 0x12c4152818105b6) (w 0xda216dc7f51062 0xda61c8838d009a 0xb6c38884f3099e 0x1b9c4e186f30e02))))))))) (q (q (q (q (q (q (q (q (w 0x186c28c85170dc6 0x209c4188b150ba2 0x23cc3af86e10db6 0x1bf45a889bb0f0e) (w 0xb6e23884750f16 0x1ce2279c46f1599 0x20c41d383ab05b6 0x17442388475104e)) (q (w 0x1fdc16d88348de7 0x13cc41d8403107a 0xbbc2cb42db803a 0x20e447d8c0b0abe) (w 0x174437984bb05b6 0x11d423884f31076 0x20f43fa88271062 0x1e1c479801d0806))) (q (q (w 0x1994507878b12d2 0x3bc19d42db8b7e 0xcee168864e85df 0x20dc26780230a7a) (w 0x209c41886c30c86 0x174423a842d0806 0x1d7c4dd86fd0e22 0x1c043c38b510f16)) (q (w 0x20c423a85d11386 0x10b42198403104e 0x7441e82db0b7e 0x16641bb8b94803b) (w 0x150a011c5110b26 0x20ea16dc37706de 0x762378acd003a 0x26ec4b48b2f0171)))) (q (q (q (w 0x1e1c5a8878b11e6 0x2e600e882d107a 0x1244279c14f0fb1 0x25a4597883f0a7b) (w 0x1e2c58b88f31376 0x20f405c878716a2 0x1cf205cc01d105a 0xd1c5eb45bf8d16)) (q (w 0x1c840fd82710382 0x1934328861b0c3e 0x20d441e87f51062 0x19041f38b6c8de7) (w 0xc8c2ec830c87cf 0x20f426b83e70de6 0x20d441d8605105a 0x9c4345430d9072))) (q (q (w 0x186c0e0873d0aca 0x240428f864d0ca2 0x2d444dd878711e6 0x143c155862087cf) (w 0x150c2b281810b46 0x1c04269801f0712 0x179437389c30e52 0x20dc1f385db0bb2)) (q (w 0x1fd44138831061a 0x20e4416883d070e 0x23cc38480b9065a 0x2d444dd87410f0e) (w 0x12d41d183a70742 0xc3600e878b12d2 0x26ec48082eb0ca1 0x176451f432d96a2))))) (q (q (q (q (w 0x20c4186832b065a 0x2e4416883d104e 0xe9c3c38709162e 0x1e2c4b484b50746) (w 0x14f40dc430d803a 0x2e458b830d107e 0x190c33440b9803a 0x19a2186c60b0373)) (q (w 0x134e30383e78c82 0x2c5c19685d11076 0x147e29e8c00865b 0x20fa29ec3330829) (w 0x20f458b832d0a3e 0x12da00ec0b9003a 0x12da05cc65112aa 0x24aa196c2f712d6))) (q (q (w 0x147e21b87b9083a 0x176e373874917ed 0x15422f2c6430aa1 0x183c28f46f38d8a) (w 0x7641e801d1422 0x141a390c5d117e9 0x2ef239cc50d06b2 0x1b4417d47f7859e)) (q (w 0x24ee064829a91ef 0x1de43284955818a 0x11bc24387d905ae 0x74417883d0ba2) (w 0x28fe41f883b08ca 0x2f6c597ca4d0991 0x20f441988290636 0x204a5cac01d105e)))) (q (q (q (w 0x2b4a409c46f090e 0xce41e984c506be 0x20fc00e882f172a 0xcea19cca3f0c86) (w 0x174419c88390abe 0x26ec41e883f1076 0x28fc321883716a2 0x20bc5a889bb1026)) (q (w 0x20fc41d85d1003a 0x2dcc51e4339907a 0xb4417b82f9055a 0x74417883d028a) (w 0x172408589aa8677 0x1dc2409c64108d2 0x2bc24d5c23f0556 0x2e4417b433b8676))) (q (q (w 0x514262845705a2 0x20cc4148b2f149a 0xc5c00e882f107a 0x1e5437086db0676) (w 0x19a219dc01d105e 0x2dce3208a3f8c0a 0x8b4265814505f1 0x15742d18bfb06be)) (q (w 0x2d4436d89bb0ca6 0x20a452682d70dc2 0x11bc3ca83171066 0xce419d84870fb2) (w 0x2e4641f801d105e 0x135451f87331069 0x159c2ec86e70e52 0x2d444dd86530ca2)))))) (q (q (q (q (q (w 0x2e4441c87770a76 0x11bc24387d905ae 0x209c41886410676 0x16b4416883f107a) (w 0x20bc19c8795068e 0xb444fb433b803a 0x135630b8650868f 0x17663ec88db13d1)) (q (w 0x2eba399c32b0821 0x2e463cb87d90296 0x2e56597843d098d 0x10525d7c643170d) (w 0xf344de4bbd86aa 0xce25edc4c507a6 0x181c5de4bf5959a 0x110c26587950886))) (q (q (w 0x20bc19d83390f2a 0x206458f4bf7803a 0x121c20b87d9173e 0x110c303883f107a) (w 0x51419d83390f2a 0x744178bf517ee 0xc542938ad28673 0x26ec4798a928677)) (q (w 0x121460083388f2b 0x7600e882f0672 0xbda19cc0d10e65 0x11a2399c9010ea6) (w 0x25a44f247538c86 0x190c0a78c0293cb 0x2e7e2ff86689527 0x268a5fac2a105ed)))) (q (q (q (w 0x34409e8141010e 0x57c5cb85af0826 0x1b9c2ed87970e76 0x12e43dc83a3075a) (w 0x25a4213841f0846 0x2c5c38487311376 0xcac3c38b510f16 0x20c42c48b9f106a)) (q (w 0x14ec00e8611104e 0x27943c545af8c86 0x16be2d788390756 0xc822edc643173d) (w 0x1042245c48f0916 0x1c406883910966 0x1f6408b813f027a 0x199438486fb029e))) (q (q (w 0x176c41a832b0f0e 0x11bc2d78145003a 0x2f32247c83b107e 0x16be2a8855b0702) (w 0x123e417848f0ed9 0x279635086af03c1 0x6e2481c9030971 0x123c416801d0c02)) (q (w 0x2040a98796891f 0x257409f8b830f72 0x25760a2882d027a 0x25745c1cb671345) (w 0x2fde2ed801c979b 0x270a601c64312a1 0xdbc1b4c3690d1e 0xeac46e84230656))))) (q (q (q (q (w 0x2e0c3a9468f87e2 0x1074347882d0c02 0x20e41d584b90976 0x1e2c37d89691806) (w 0x2fdc41a86c50cca 0x7429d88271062 0x14bc4a5468f9526 0x1d4e1d083ab1072)) (q (w 0x25a43a9814f0971 0x26e424887d90f16 0x20a4247868f08de 0x123e417801d1066) (w 0x11c423a8bd10a41 0x12e425d81bf06a2 0x283c4b485930b2e 0xeac2af86650f16))) (q (q (w 0x27fc5e5468f9072 0x1ab43a9c7d9107e 0x20e441f83a1180a 0x25a460284b90756) (w 0x2fa246ec83f0f16 0x14942838505006e 0x199c41484dd003a 0x209c41884f10d1e)) (q (w 0x20dc417801d0c22 0x394416468f907e 0xb4040832b140a 0x1cec09e813f172e) (w 0x11c43ec86e702b6 0xe9c413883108f2 0xeb43cb83a30756 0x20b421387b89527)))) (q (q (q (w 0x20450280e501aa 0x281609e813f005a 0x2c5c502815b0ea5 0x20fc00e86111526) (w 0x20e41d087870e62 0x1d4e1d687970756 0x1f6423c82d71795 0xeac41c8753022e)) (q (w 0x119a502c83f0742 0x11e43ec8a93822e 0x25a450284b91707 0x1a3c41a84cf0f16) (w 0x20dc417883b11ba 0x13ca347c83f091e 0x1c41c844f39526 0x45c191813f11bb))) (q (q (w 0x53c29287d90a0a 0x1c409f4a05828a 0xc8c01b83911346 0x164c28785070a0a) (w 0x283c50288390abe 0x1a3a502c1450df6 0x11a2279c82f09e6 0x9dc133468f8c7a)) (q (w 0x6bc549c29f053a 0xcac4164be981d2 0x65c01b84fb0832 0x96430180e9053e) (w 0x13ce60084f297ef 0xe841d58bc11071 0x281425c4c059066 0x20dc332878b12d2))))))) (q (q (q (q (q (q (w 0x74602801d0bfe 0x2daa502c83f08de 0x268c08b87d917ee 0x1d4c20e8b6b8216) (w 0x20fc00e84b9162e 0x2d444b987870e62 0x4f23a9c78b12d2 0x1f6408b895d0672)) (q (w 0xce60a284b3029e 0x257409f832b11b9 0x12d420e8b6b028a 0x1bec4b487530672) (w 0x1e2c384873112e6 0x133c3c38b510cca 0x7441f8a05106a 0x106219cc46f106e))) (q (q (w 0x18c2199c3330892 0x2c5c15084b3883a 0xa8417d475385ee 0x195c116863711bb) (w 0x20e429785a30b52 0x2c5c1d083ab083a 0x25a400e846f0972 0x53c37086db0f16)) (q (w 0xce44dc84910fb2 0x20a424784dd09e6 0xce6417883b1066 0x50c20c80711759) (w 0x13ce2978320891f 0x1126224843f0641 0x2df2502c52b0a09 0x23725b5c50506ae)))) (q (q (q (w 0x114c19048dd8db6 0x9f42fc445b88b6 0xff45634bad8536 0x14942ff8b7f17ef) (w 0xfdc1bd88e2980b 0xc5c2978ac691c7 0x30362b985a29817 0x18ba607c2d105f1)) (q (w 0x1ba2608c5ef056a 0x58c2ec4c1387da 0x2b1a2ecc14502ba 0x20fa60ac31706ba) (w 0x2f6c41c84c70bb2 0x176441c4bdb8672 0x20cc60a8c0b0996 0x120c4de8603107e))) (q (q (w 0x176600e833917b6 0x17625edc2d70eed 0x16da2ecc3391362 0x2d7260bc7870ebe) (w 0x2e1c5604b5d899e 0x17644148833170f 0x1a9260cc339003a 0x143c1d483250076)) (q (w 0x11ec49e868b0dd2 0x8b411c823d0546 0xb744f48b1f1796 0x58c3ec8797178a) (w 0x20c4264814502ba 0x1b441b587f5104e 0xee41f878b11fa 0x20d42c9850f0a09))))) (q (q (q (q (w 0x20e4191832b0abe 0xe842618a4d17c6 0x20cc560841d0076 0x11643dc844f1052) (w 0x1c3437e88fd0e9e 0x111441688370f16 0x3064333883f003a 0x2b045d784dd0906)) (q (w 0x742ec88291066 0x2b042418c010672 0x20cc41483390bb2 0xb8432f403b803a) (w 0x14b415c86348673 0x7f412845d98bfe 0xc5c18d89bc8d4b 0x2f161d085a893d3))) (q (q (w 0x19a25e5ca4d1819 0xe042324be38bfa 0x12362468b80981b 0x112260cc1550975) (w 0x3062606c641181a 0x306615d87b9084e 0x7460dc64117c5 0x3034246401d8076)) (q (w 0x15f432d403b8892 0x303624284c4891b 0x3076045815b027d 0xe6a2d7c5af08c9) (w 0xbb42ca4c1f9516 0x308641c87770abe 0x1412611c5730641 0x22c09f4c25866a)))) (q (q (q (w 0x54c3ec8797022e 0x20aa613c1450292 0xe8458b801d183e 0x307e47e8719096a) (w 0xd0a614c82f083a 0x2a0a615c39706ae 0x80c0f44a8396d2 0x20d426784f4985b)) (q (w 0x30be1cb89810646 0x30c629885250361 0x143c2928be71071 0x30ce60c863497cf) (w 0x30643184be797ce 0x20b260cc5b70b9e 0x30d600e882b14f6 0x18d261bc3fd0ed9))) (q (q (w 0x8fc3454c398576 0x1ba40fb85d71877 0x157c1d885950c9a 0x143c29288390eee) (w 0x107c21387b91872 0x1fd441388310846 0x1c643a78be70eea 0x30823bbc83711fa)) (q (w 0x1ee461c850f0a4a 0x20ac3bb8b17184e 0x20dc47e874f003a 0x30d40dc89db107e) (w 0x1dde614883b105e 0xc6c3268ad31785 0x20cc3168ac70b9e 0x10525e1c83f106e)))))) (q (q (q (q (q (w 0x143c5e1863d150e 0x20dc4198829185e 0x2f3425c4a879076 0xe845434bcd905a) (w 0x1c643ba8731179a 0x20b40dc88fd0f0e 0x13d2543c01d1056 0x20ac5e1850f0852)) (q (w 0x23f43ba84cf003a 0x20ec41b87870e62 0x26e45f783209787 0x276c5e14bcd8c7a) (w 0x2f9e2c882fa9787 0x2f0e41a81b91785 0x101c27a850f1865 0x2f0c1d084b51832))) (q (q (w 0x1e1c38c87310ebe 0x6e441b84cf11fa 0x20bc3bb8835150e 0x18ca203cc291076) (w 0x20aa3bbc5cf0542 0x2d5a541c01d1506 0x16c0f44a8793fe 0x156c2a882030736)) (q (w 0xe7c49389f083d3 0x1ee446d8a8b078a 0x12d425c8427028a 0x23f450787190b2e) (w 0x20b400e882b0cca 0x17fc41c83a10c02 0x136c2a8855d16af 0x2f1a5e1c6671066)))) (q (q (q (w 0x55c25c87250db6 0x20fc61b86370542 0x15c42cd87970642 0xdf45e183cb0786) (w 0x20a42a881e90742 0x136c333801d1056 0x20bc61484071066 0x136e24886ac83d3)) (q (w 0xf143ec814d0f2d 0x20fc23289b90922 0x20cc4148b570abe 0x12e4333801d1056) (w 0x20e447e87190742 0x55c3cb43c5906e 0xe8425c83c50796 0x7a447e87191506))) (q (q (w 0x7441584070cce 0x15dc14241e9905e 0x1c72142c63b0642 0xe5a1e2c71b0f2a) (w 0x26cc20c44078662 0x1e02356c41d086e 0x174453d883f0c7a 0xefc47983210c36)) (q (w 0x12d448a871d0b36 0x1ab44c083a106ba 0x20cc19a8c250a1e 0x20ec0f4883d105e) (w 0x20ac41481b909ba 0x276c41f4335803a 0x20e447e87750e42 0x2a2c25b459b906e))))) (q (q (q (q (w 0x18f441f85d1078a 0x20ac1cd859b0cd2 0x28445d5883b003a 0x7a441e882f066a) (w 0x268c4ae43358372 0x20ac58b8397066e 0x20f428f8403003a 0xe8428f84b4866f)) (q (w 0x20f447e8719066e 0x16540f88544866f 0x1b9c0db81810ac6 0x174c2ea862109ee) (w 0x2e6c28883b50762 0x1fd441388311072 0x23f43b3874f099e 0x2d443a087870e62))) (q (q (w 0x296425a43c5906a 0xdb402886de8a3f 0x168c2ae85430a8a 0xf8c012850f0a2e) (w 0x103420884f507c2 0xf1428f832309f6 0x20b450884b50742 0x1fd44138831066e)) (q (w 0x1c64267801d1056 0x1cc43c5870d11fa 0x20d45a887410f0e 0xcd441d8837107a) (w 0x1460f4882f0372 0x14219ac23b1875 0x284460f40518c1e 0x14641781e900a2)))) (q (q (q (w 0x17720f4c26b02e5 0x14219bc6e70ec2 0x18e433443c587ce 0x9d41f9833687c7) (w 0x166e07384168a3f 0x147e329851f0c99 0xd0a356c3bf14ed 0x23c439246df862a)) (q (w 0x1c761ab83968e37 0xe5a390c3c31561 0x18241e247818786 0x1b9c3b0405180a2) (w 0x1d863ab84ba878b 0x109425d47958b26 0x1442378b828feb 0xe62418c82f107e))) (q (q (w 0x182c53d43998646 0x14141af8914906f 0x25763b3861a91e3 0x20c24d1c3311409) (w 0x146028846f1802 0x2c92418c11d13c5 0x1a2a4d9c52d0572 0x2f9c3104a05854a)) (q (w 0x25a447986d10976 0x28463c5878711fa 0x166252cc4070641 0x29de1dd8b050eae) (w 0x4ea53dc3cb0735 0x17444d3413b8226 0x27a44ce8abc934f 0x20cc00e882b00a2)))))))) (q (q (q (q (q (q (q (w 0x38c09e4a839052 0x1442438a829517 0xe6c41884669507 0x27a44ce8ab90906) (w 0x20cc00e882b00a2 0x1c744de4b579052 0x27a44ce84830e3b 0x20cc00e882b00a2)) (q (w 0x58c5c84b839052 0x2a0c02886e10db6 0x26745c184c91072 0x74415805113d2) (w 0x1c725c1c8291066 0x20a441989e9133a 0x2940e182508e3b 0x168c2d485070afe))) (q (q (w 0xe6c24184c90a4a 0x119426e86671272 0x120c1a18baf0992 0x2d5c5c1871d062a) (w 0x20ac02889e9133a 0x16b44148833003a 0x27a44ce8ab08e3b 0x20a4419801d1056)) (q (w 0x24e60288483137a 0x2f6c2d7c6430b5d 0x16b454187d90d8a 0x27a44ce84c508de) (w 0x7441588291066 0x101c41f871d00a2 0x1c742628483137a 0x20a441989e9133a)))) (q (q (q (w 0x101e028801d1056 0x16a42ae822d150d 0x1f6641f852f0b46 0x58436d88f31769) (w 0x1574326877f0ef6 0x27a44ce839717f2 0x17440a288291066 0x24e441687d9107a)) (q (w 0x11bc24189bd080e 0x1c7426584c5028a 0x20ac02889e9133a 0x2a0c4148833003a) (w 0x20c42364407907e 0x20cc4f4899d0736 0x20ac02886411052 0x76203883b003a))) (q (q (w 0xa62142c4970509 0x26c400e440784b2 0x17bc318401d80a2 0x1c761fe832080a3) (w 0x1f6632c88e30c59 0x132c2648455092d 0x20c62f5865c9057 0x168a49cc6930589)) (q (w 0x724f4c3210702 0x14942824a838cfa 0x19c44d8883e950f 0x76541882f003a) (w 0x168a541c3bd1581 0x18962bd86590c4a 0x2045abc11f027d 0x2e461fc85f89707))))) (q (q (q (q (w 0xa6414e80e304cd 0x2eae06d81409737 0x5025dac63f147d 0x180c31a4bc38116) (w 0x2f9e08f846c97b7 0x12ea5f7c1e70aad 0x24fa60cc2ad0e36 0x105a60fc2dd08f2)) (q (w 0x1740bc4c21883a 0x309e26b855a984b 0x194a614c8190ee1 0x75c1134c2f85ae) (w 0x146c28e8be49867 0x30e63488aa4986b 0xcb621b82ad0659 0x30ee15282d905ed))) (q (q (w 0xb6417b82730ca1 0x8bc1188684987b 0xb444d08c0e987f 0x126424a83209883) (w 0x31161ba856e9887 0x311e16582a305ed 0x312611782310301 0xb12625c2ab0d15)) (q (w 0x89a626c4690216 0x3540a14c4f848a 0x9e432e4c51823a 0x2ab61fb8aac98a7) (w 0x2b0262ac11d08cd 0x29225e5c44f1796 0x15343344c578c76 0x18ec3344c598b4e)))) (q (q (q (w 0x31760ae813e98b7 0x2ff262fc09b0739 0xf2426443c5878a 0x3186046822897fb) (w 0x2eee11a85111775 0x2d40e983631669 0x74e31e8a90816b 0x18b2548c6410b99)) (q (w 0x28c42c94b3597ee 0x288651085b69463 0x2fde0c482451411 0x165427b82130a89) (w 0x198c507890d0e86 0x2a92631c77d0427 0x2a6c3be8a0f0482 0x1e844cb8663075e))) (q (q (w 0x190c57f846f0112 0x74c53a846d05ae 0x474233848b0fc6 0x39420b841b06ae) (w 0x2540478a8901f6 0x225404d82110eca 0x3f414e477d9096 0x168c5e0850108c2)) (q (w 0xc841c0877d1136 0x119c32186bf07ee 0x4740e9813d08da 0xd5c1a088951096) (w 0x3ec072841b082e 0x1d9404d808f1512 0x50a280c0950422 0x1d9607286bf823a)))))) (q (q (q (q (q (w 0x2a843bec1b90959 0x1d9408f8a8901f6 0x28da5e0c501146e 0x3ec3344c6581da) (w 0x2f04632814298cf 0x31c0bd4bc18a02 0x27c40d5822898cb 0x36c0b64c6986aa)) (q (w 0x3b46344c6b815a 0xd54233848b18d6 0x47c56c8aaf027e 0x1404425889512f2) (w 0xd456c4c699782 0x31ac0718c6898d7 0xdc56c4c699782 0x4744bc877d8efa))) (q (q (w 0x3ec6348143023e 0x193a280cbc10a02 0x47c5444bc18aca 0x1d940a0813f01d6) (w 0x3944f04765946e 0x23c04a8a8918d3 0xd02635ca370eca 0x106c20b8c6d86ae)) (q (w 0x171413e85cc98df 0x964150891698e3 0x1f7a48bc29f053a 0x4745444c73859e) (w 0x30e46074a89823e 0x12442354c398482 0x31de4ed887e98eb 0x118623083f708cd)))) (q (q (q (w 0x6ac14e85070c56 0x106c20b83570682 0x3b407d8143012a 0x140425184a510da) (w 0x319c321864109ba 0x6a42564a85950a 0x31ac08f81331512 0xa7263ccc670c86)) (q (w 0x3f41a08c7b8356 0x25420d841706ae 0x3b463c8143150a 0x128c07d886d18d6) (w 0x119a1a0c501094a 0x141c2d083df06f6 0x190411484dd015a 0x27c423681ab0c86))) (q (q (w 0x211c56c8aaf06aa 0x128c07d80ed01d2 0x26c0a1813f0a02 0x18f423645018682) (w 0x8aa635c891150b 0x2b6263cc17902ee 0x3ec3be4c7d860e 0x47c63e811d18f2)) (q (w 0xd061a0809b0a02 0x26a2280c2030b49 0x52c17c477d902a 0xf2c3d04815859e) (w 0x31fe11a82331136 0x2052535c11f14d5 0x1f8c1678c819342 0x320e331810b022e))))) (q (q (q (q (w 0xe1c545898f027d 0x2f7604b8bdc931f 0x29424c7c98f14d6 0x4dc5734a518c86) (w 0x321651b80fb1512 0x1d9464280ed0279 0x15423b2c98f146e 0x2a224c7c55b185a)) (q (w 0x128c07d886d15ce 0x30b609b8765094a 0x142a642c0e50279 0x3943db4c8786be) (w 0x2a2c4c840e58f82 0x1f8209bc13701da 0xa444b14c898922 0x4fc0a0811f023a))) (q (q (w 0x1f040a98a608523 0x264408e813d01aa 0x1c404580970f3e 0x222444881df0522) (w 0x128c1a08a37105a 0x319c31e86430eca 0x274c04b81368ecb 0x1d946348091012e)) (q (w 0xb409b4991985a 0x50209bc991027a 0x1d9409b899181da 0x1d9608e89d2826f) (w 0x99c14d4c2d823e 0x2a4c0d8818b038a 0xd0411a882e9917 0x66c0cc8a4e991b)))) (q (q (q (w 0x4dc0988c2c949f 0x323e26785b6985b 0x3ec0988abb1859 0x282c45a4c2d826e) (w 0x324e090816c9923 0x119a2acc6430ab1 0x294c2dd4c9588de 0x325e35d82168b77)) (q (w 0x1af2489c913042d 0x2a845494c2d985a 0x51407d89169933 0x1e410d4917826e) (w 0x245e55089169937 0x2a2408580fb0fc6 0x32766168143022e 0x2a2408580fb122d))) (q (q (w 0x45c64e84a50fbe 0x1f0a48bcc2d0286 0x21e2544c7bf094a 0x245a616c89b094a) (w 0xc4636491781da 0x2a4a636c41b082e 0x31b264ecc8b005e 0x3ec09b8917026a)) (q (w 0xbc018850c993f 0x328e2e8861c9943 0x32963d084a50f39 0x4dc0a28663181d) (w 0x2c040408ca50466 0x23e44964ca78682 0x32941198ca70da2 0xd0458080710102))))))) (q (q (q (q (q (q (w 0x3ec48b89db14ea 0xab44d34ca595fe 0x16a429282d114e6 0x105c20e8aa314ce) (w 0x29c0af80a51512 0xd046528ae7013a 0x29d409a8133028a 0x4dc48b8c9f13b6)) (q (w 0x190c53f40a781f6 0x29e09b8917014e 0x299e09b8a7f122d 0xb440ef823514bd) (w 0x190c31e8aff14ea 0x245c03881450cc6 0x30b41a08b01026e 0x245c099846d014e))) (q (q (w 0x298c45b40a7826e 0x122c41987a51152 0xcbc14e80fd02da 0x18f4233841b082e) (w 0x4cc03881450682 0x3ec09b813513ae 0x299c48b80a70116 0x29ce1fb84169067)) (q (w 0x20ca53ac233181d 0x233a419ca670c86 0x1eac41c88c314c6 0x1b444fa82f894c7) (w 0x122c51e866311f2 0x119c5398945065e 0x6340e4841b0386 0x11b431e8b370362)))) (q (q (q (w 0x4cc4eb80971066 0x29c04580fb026a 0xd0409b8145122e 0x1e5c1dd894094cf) (w 0x298c533821b105e 0x25142fc862f147a 0x6340e281c90386 0x29cc191877d04c2)) (q (w 0x2cdc233841b0362 0x11b432186410c7a 0x25c419819702ee 0x275c05380910116) (w 0x245c0388133026a 0x4dc0a2834101f6 0x29c1a0899a814f 0x1e5e2f185c48683))) (q (q (w 0x258a26dc63d09b5 0x165a417c0e901c6 0x2da42ae88338742 0x77c44486430aae) (w 0x242450782c503ae 0xb3c17c86d10dae 0x47c08e87e112c6 0x514331810b022e)) (q (w 0xd042518235146e 0x11b248bc0a7026e 0x20bc0a149418c86 0x266e48b846c928b) (w 0xb042a285b10c9d 0x1b4c4848a191376 0x157c60782d10da2 0x190431e888d1122))))) (q (q (q (q (w 0x44404f8c9294cf 0x36c34b869d00fe 0x2ec04fc683000a 0xb1416080210096) (w 0x1b4447c8909042e 0x4dc0a2866305f2 0x211440283411326 0x299c4cd4a73814e)) (q (w 0x245c4a0888903be 0x51433184a3046a 0x245e1a080a7026e 0xb443f184db1141) (w 0x50a4cdc917059e 0x8408580bb013e 0x85c16280710096 0x29c4c982190582))) (q (q (w 0x23e440488490682 0x323417c86d11212 0x266c09b8145122e 0x29fc1cd409f8cc6) (w 0x155c2ae85970742 0x27c0eb81df1132 0x198c17c86d7141e 0x29c51b8137028a)) (q (w 0x266c48b8c8d0682 0xb040cb84069327 0x1aec3498407842e 0xa640748c649337) (w 0x294404f4a67853a 0x27e48b83411326 0x29c44584a31135 0xb44450409f813e)))) (q (q (q (w 0x141a48bcc670c7a 0xfe422e49938a4a 0x14944d18b250c6a 0x27c0538a3701f6) (w 0x36c2298bac94ff 0x149453f8b250c6a 0x18f4320809f01f6 0x1c40a1445398ce)) (q (w 0x1e841198a611906 0x4dc0a2815f01b6 0x18f4450834114a2 0x31fc1cd4a7f98ce) (w 0x1b24038898b042e 0x9640cb82c10d1a 0x28dc07d829b053a 0x245c1a08a511102))) (q (q (w 0x22743218899099e 0x3ee0538c670c82 0xe7c1e1c3c313e1 0x3ec09a80e90736) (w 0x27c09b8453112e 0x190c42584dd146e 0x3ee0538c670c82 0x484002869d0221)) (q (w 0x5b4530807300ea 0x29fc40488490f42 0x97431e88a1145e 0xbdc36889090582) (w 0x245c3318137028a 0x190444e834114a2 0x22c53d400598ce 0x28dc04f800500eb)))))) (q (q (q (q (w 0x3ec44f4005814e 0x1f0c00282a1055a 0x29cc0a1400594fe 0x8cc168816d022e) (w 0x1d43cf8a6100e2 0x4dc0a28a37013e 0x22240ef863d1122 0x319c32180050946)) (q (w 0x50a07dc341014e 0x1c407d810b01b6 0x1e7c1198a611882 0x4dc0a2866300ea) (w 0x18f4448809f146e 0x14251888903be 0x29c63383410c86 0x1d61988c86800b))) (q (q (w 0x169c04fca0d1845 0x131c54184c8814f 0xd644f840fb800a 0x4de2af864e8223) (w 0x8aa1a0c35713e1 0x23d452144538356 0x198c156842b05f6 0x1a7626785b88d1b)) (q (w 0x1e5a364c6030cd1 0x8d451147978bfa 0xebc2cc49178cf6 0x19e41d5879493e3) (w 0x288e23c84b68f2b 0x2d2a517c67b119d 0x2a343704a378cf2 0x1c12528c2d11487)))) (q (q (w 0x29ce45880110016 0x36453dc0950281 0x2a2608e89c894ff 0x2c0bc81770449) (w 0x2f3a546c1950022 0x2b9e113822500b2 0xa7a546c0151519 0x290257fc1a901be)) (q (w 0x2c062d285a906fa 0x2cde0478095030d 0x8a40f1809502f1 0xcfa5a5c245044a) (w 0x3245454bad8e72 0x135c2864bcf853e 0x30b610485569847 0x319e0e581c50449))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1835103),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(14,11677712430),(15,846853145309238579751365017670),(17,33615965075103633936962293803352315611877976113218),(29,76473745663674070997852354),(40,9335174032858675609781),(58,9076838535089926774950),(59,2072669),(79,596758736461362113949749231792),(83,596758131740148347258279575728),(90,70427603630808318149271692),(92,2596457949339663019897467078934560),(95,66498742218954119836795020),(103,121508115734677),(114,5608490317826732245016),(125,75264044977214008176410719),(136,1049465171377447046),(146,927821796849270862),(155,114852675792886373922201660),(156,693638465322098827),(157,720662262109593742),(185,34458075442046894512341010),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(202,107214464712872),(206,1324083581899038726),(207,1324114368224616454),(216,1035923583082487942),(220,2015467),(233,1139536063473664154),(240,10994736874783114616842),(244,34458075464564892649193490),(245,128654404575370),(246,128654538793098),(265,8620303888645783627377463232553007),(297,131953275027600),(298,1802379),(303,74957828291418468139728920),(307,133052988022930),(321,1013430876397346961),(322,5132063721132041249219137427275970),(328,963884130449342550),(329,11806492698715896414225),(365,1630361895557636173),(375,135255434125447),(390,15772475607),(406,316949223642192432152898175001),(409,9187586561223712907414),(410,15089945614031377539106),(411,2434178864865468816033824912195636),(412,9335178530961013186717),(413,9298244509318174605513),(414,1035945575865450695),(415,963883583378350214),(416,1035947225669755014),(417,8486466158589753491650),(418,1035945575865442438),(419,576529478088785952),(425,12322848430735546228806),(436,454634856505791655805331191643960242651202),(460,114363101986887),(481,72846267097940547285344390),(482,4192714342501109059612010883309064809450373186),(497,16980558067),(498,1522263958689046546),(499,2015475),(511,8634085096041432768608),(515,777517627647226496724446339114),(528,122408203798455938494070850),(532,13960339527),(548,9187505488733838868674),(549,8412692696941886718105),(553,127005338452110),(557,9187505488733100589209),(560,9150593986186903240856),(580,1139544862452711637),(581,1026942224498704541),(582,9335178535360469106861),(583,6774933939408913381472115136004175),(587,9335079445721964413122),(590,9335079443521531822237),(591,13466573562360965169186),(596,1837521430901342286),(598,1053938531213361290),(601,1121531563521540185),(606,72846488503903778604712080),(616,194620672491619),(617,1990871),(618,940873120095347681622732800057),(620,15705358563),(621,2072733),(622,133056612294850),(633,75264524651118265860980930),(640,1085495065357689003),(655,4237315833064303522959802078134545244209348674),(656,13282196222757367775272),(657,13282196226605859799080),(666,1080992019110232232),(667,1117020816129196200),(668,1117024664621220008),(670,1108012516423426249),(684,129758144512170),(693,14610325769466728251436),(694,2515288693821595292415957181939756),(695,13429788193594314162220),(704,1135039063399416012),(705,1080994218401956012),(706,9298226494919463903404),(707,1135039063399170220),(717,135254427492499),(727,138554573152482),(733,1878064824006098994),(735,13318999609771288756258),(748,136904701575337),(749,16712032487),(750,13724918087124272185396),(751,13724936101522781667380),(752,13724936103172250435636),(754,15839617250),(762,1135043461982863540),(763,1117027414004367540),(764,1135041812513849524),(765,1135043461982617780),(786,626473226929692370600772370637),(803,307039356319737415769300418588),(818,28455207006),(831,14351864145614343323654),(832,1035945575932084358),(833,14499438098204019736582),(834,14315123789751604543522),(835,14942159955973048975366),(836,15089733908562725388294),(837,15089887040847405711394),(838,299615645461923308780518637593),(839,16980344986),(840,3023169),(841,3547451),(842,113810192121991),(844,3514641),(845,3547409),(846,13651113095330943262770),(847,14499591230488700059682),(848,14647165183078376472610),(849,14499591248083033849922),(850,797232803033186448),(851,2048243),(852,3186983),(854,8892357580805304344770),(856,16577757411),(859,20335034462),(861,3547439),(862,14429667470),(863,10067533966),(864,3350841),(865,2048093),(866,16242229475),(868,2048249),(869,13873000952519625441368),(870,114852675792889122835365948),(871,80273610948675),(877,3547457),(878,3187043),(879,8486466158589753532610),(880,28992077918),(881,14647165200672710262850),(882,3318099),(883,14942313105852063088706),(884,15052993570294320398402),(885,11806492721256757395481),(886,3318109),(887,1035908187906162790),(888,9298086821201158496334),(889,1126032963589202150),(890,3023183),(893,3481935),(894,3514703),(896,3187027),(897,1925213),(898,1089951383434608754),(899,316941969755201819257287737366),(900,3449175),(902,3514711),(904,111838108835827811588161620),(905,1080944184179867760),(906,702641815480746012),(907,1116972981198831736),(909,1589841040964452384),(910,9039931538342447481026),(912,132505581248713),(913,1053922586415644778),(915,125903880405126),(918,977373487780929670),(920,3449191),(921,53174251900062874074449953227469684768),(924,1108012517094400166),(927,2974017),(928,3416427),(929,3481963),(934,136355079839911),(937,53174170760528192708294816623531360288),(938,1053938531213467790),(939,3023201),(941,16778477661),(942,1116977929001156728),(943,3449203),(944,111528129662833257819537440),(946,968359142103269510),(948,14056963983500848717912),(949,4722875449008146071632),(950,1925340),(952,175930249510960),(953,5111781311226121239412233716990152),(955,9187586561773535141945),(956,25569525854),(958,74357424376945388735873158),(960,132505044328646),(961,3383667),(962,4722929496601989464156),(963,28186771550),(964,113643749955257345633656881),(965,28723642462),(966,316950433453554853060027416670),(970,279807093712985205293313548320),(971,1139548161390305506),(987,684627416971264024),(1003,68915929865480813025755282),(1004,42041906585667374903288646729167675586),(1018,871548477747684348347026112544),(1019,3579091739248066691101),(1022,1441222253261094941),(1023,16617155289764583561958767352223170594),(1025,137455464243429),(1027,1126029114626662539),(1029,8412728729037776216258),(1031,20106703344301110340738612848971055138),(1033,11585663297954659401788),(1034,1441222252724199441),(1036,21542994014),(1038,38690238422652149052342320),(1040,135252279476263),(1042,1135006073687965820),(1045,76473745596118426715701408),(1047,117657878741078),(1048,9335178534809304006837),(1049,13577744960948678787120),(1051,127008090284239),(1131,8264925050529462878257),(1132,13429788191944845393964),(1133,95667176218673),(1134,1950160352067321888),(1135,196819561537603),(1136,196819561537571),(1137,1026942225639678146),(1138,13893181582),(1139,3383655),(1140,9150621011627119288416),(1141,9150621011629736509529),(1142,16576823382),(1143,9150666047626010296409),(1144,614092617278932528298211352774),(1145,3449209),(1146,3088705),(1147,1855553418979311648),(1148,3383599),(1149,13872496542763753201752),(1150,27717009502),(1151,74357424381469331476250818),(1152,4722911482202540408888),(1153,4722803383716721328160),(1154,4722803383716452892704),(1155,36574286196931022469922886),(1156,3383611),(1157,8855473062466563088465),(1158,3481959),(1159,1914086473058533414),(1160,38690090862213657397018712),(1161,1445681871819456550),(1162,614092617278932528298211213510),(1163,4169450606595873783822),(1164,24764219486),(1165,1013423728699301983),(1166,2515288693821595256373964144181282),(1167,1661854653933240358),(1168,11806492730052581908512),(1169,131951865233469),(1170,135251876823079),(1171,113810192146567),(1172,113811266068646),(1173,135254427492505),(1174,1360145914559586318),(1175,911162559004888571988586995760),(1176,1020099166546597750554042433568),(1177,7637848342013284106256),(1178,123705125642382),(1179,626472622171585122908373622984),(1180,238048294289434),(1181,1107986673806000275),(1182,132506722082992),(1183,29319919527920163138961440),(1184,1925274),(1185,2023578),(1186,963854992183214166),(1187,1139548161054187691),(1188,2629947),(1189,1139543212648366288),(1190,1108013067185963183),(1191,9335178538109584171186),(1192,1139548160853369058),(1193,1013424278857842841),(1194,135252279517331),(1195,1085491219751624864),(1196,16779108567),(1197,118208238665881),(1198,15200693644017212915800),(1199,10738679961),(1200,113811198836890),(1201,963850593868234838),(1202,7895994673756424421462),(1203,9297816617319285096494),(1204,3514721),(1205,2892097),(1206,316941969976585266139268251680),(1207,1085491219751575712),(1208,3121473),(1209,3416379),(1210,138553498542176),(1211,1134987379708313724),(1212,1008886590141939808),(1213,2028448957264014187371642338213922),(1214,1085491220020134095),(1215,76472970819351584162988192),(1216,127008023118031),(1217,76472970819346635487969433),(1218,127005405601962),(1219,133605160050886),(1220,16980385946),(1221,3481903),(1222,38687840053155601924227086),(1223,1126029114626916490),(1224,14429716622),(1225,9187586566722344992934),(1226,2535581007247608269365023139553294),(1227,1008884938055467054),(1228,10738581531),(1229,130875296600063193267953706),(1230,8412728724089973891266),(1231,64080595611984007657504902),(1232,176475643133978),(1233,9187586561224451154121),(1234,963855541401804879),(1235,37783396492985339107278880),(1236,118209849475222),(1237,1441220608356393001),(1238,139105000005852),(1239,16980590817),(1240,2072801),(1241,136905574113449),(1242,2810191),(1243,1108012513872961686),(1244,1139536064882999490),(1245,3416445),(1246,8301953677456122576942),(1247,113810192154763),(1248,963869287847886934),(1249,14315123807345938333762),(1250,139105000005820),(1251,96218006110347),(1252,87971266240659),(1253,1139547611231617208),(1254,1126035163082170546),(1255,2892079),(1256,316941969755170293510409076768),(1257,968356393055764614),(1258,96217603424395),(1259,135254360219798),(1260,113811198787734),(1261,2072822),(1262,76473782584193713530749106),(1263,1094504467595583658),(1264,10738647187),(1265,113809252540462),(1266,2150183021712667094620374800023562),(1267,3383631),(1268,596757225045801650684908077250),(1269,1139547611231748312),(1270,9187528005075795230806),(1271,16644833409),(1272,111225898279992691517685777),(1273,114363102257291),(1274,16912711741),(1275,576512433376854048),(1276,616568497357435705712513777803),(1277,126454307012669),(1278,133051376877629),(1279,1135002774078464046),(1280,135255433961638),(1281,13208413754460270542886),(1282,123617129618052972596756514),(1283,9334975834338937225364),(1284,74962293209726508034556072),(1285,136905708314808),(1286,132505715417264),(1287,3481969),(1288,316949224232501754411876810784),(1289,1135039063399211180),(1290,113810661818503),(1291,10537320590),(1292,3383659),(1293,11585118287070046167066),(1294,135804719399008),(1295,9335178538107839094972),(1296,1616856045618741330),(1297,871548477895258300936769241117),(1298,1661887643309064234),(1299,614091105974093065720966881456),(1300,833263249520951440),(1301,86321998798998),(1302,38690238436154699315347488),(1303,138554572284028),(1304,13688060625574446301264),(1305,118211392954503),(1306,1135044560084959436),(1307,13577312604388730871887),(1308,2048147),(1309,15200693644016407478328),(1310,131953073455153),(1311,16779206887),(1312,1135037413930401964),(1313,576512433376870442),(1314,1855553419247812640),(1315,4722636726338299625498),(1316,9335178535360469491932),(1317,131951059410991),(1318,8892357587952331268290),(1319,17115838850114959986196219847254360074),(1320,576529478088802346),(1321,3416435),(1322,1360145914492403726),(1323,135797739929686),(1324,69823878752919930499858626),(1325,136905774481494),(1326,135797740027990),(1327,38687840053155602192662542),(1328,37782436956023440902594574),(1329,5111761502067658492340041916088334),(1330,135804049023115),(1331,1107992173310427274),(1332,14020628948305098670140),(1333,123155705282656),(1334,932341891634151559),(1335,128654740119690),(1336,2580783),(1337,8929034874177625145458),(1338,11806492736649047572497),(1339,2596428235151942711924780267995153),(1340,9335178533710799323306),(1341,96218006077575),(1342,1666466560019808306),(1343,96218006102151),(1344,1139548159443697773),(1345,75264044999737504878420162),(1346,2072730),(1347,9187586566722344992966),(1348,10738671763),(1349,10738679955),(1350,8412526042313250930856),(1351,1085497268072218825),(1352,135256239521970),(1353,1108018560381403282),(1354,9335178535909889581244),(1355,576512433376870426),(1356,247614002861624614445631684626),(1357,114852675792884724251983932),(1358,9335178535909889638581),(1359,15101239450),(1360,135254359990407),(1361,1990810),(1362,111225898334040836727767088),(1363,9076811515691722350742),(1364,1108009217820934294),(1365,127008023109774),(1366,8412728729038313029826),(1367,13960339631),(1368,118211460325577),(1369,123709555384528),(1370,1080963428250878096),(1371,74962293209726508034818248),(1372,8412728726839155589314),(1373,1108003719725891719),(1374,123709823778973),(1375,1085497267669557424),(1376,9187505493132019597506),(1377,1116994424494465176),(1378,2023644),(1379,623997044508990752148858536148),(1380,1026944424931295426),(1381,135254360268950),(1382,1990876),(1383,1121531561641943145),(1384,111225898279994891749154864),(1385,9298244509318241714380),(1386,129204361674891),(1387,114363102445713),(1388,13893157039),(1389,132506252337350),(1390,76473782561672416254984396),(1391,9076834010047607652486),(1392,9076834007847644848262),(1393,76171514222288910174322900),(1394,87971266175115),(1395,7158129430352400441490),(1396,123709555318944),(1397,9150598488137598763160),(1398,125908444364895),(1399,7896134285344537362527),(1400,123709823721632),(1401,931042135440921994812029796393),(1402,1053959974374162527),(1403,963883579619401744),(1404,963883581632667694),(1405,1080981572138434655),(1406,123705394077835),(1407,1107983376613318791),(1408,9298244509318241452204),(1409,977398780709625990),(1410,106389641527148872540094481),(1411,133605160050838),(1412,137454054252698),(1413,139104597319868),(1414,1121531563521802409),(1415,8154384215269987958920),(1416,1121528814205984976),(1417,1107986675550830739),(1418,38690238458685344117882936),(1419,4722803383716721393696),(1420,1108012515953549478),(1421,1121531562246725782),(1422,9335178535359059828909),(1423,1441220603993653277),(1424,13356005721448725102666),(1425,1121528813870252208),(1426,1121530463204991160),(1427,8412728726838417309849),(1428,132505110650929),(1429,7626978365443625776623451535310873),(1430,76171219020335037466517712),(1431,72846193360509895997669536),(1432,596757225045783636285458874541),(1433,42041906573287067668487169370536714444),(1434,623997044508990752148858577112),(1435,873797845257437327),(1436,13872528070709319761945),(1437,1139548160450642125),(1438,84122707042446),(1439,13960339601),(1440,111225898279994892151955529),(1441,10738704526),(1442,10537279630),(1443,1121520017039089872),(1444,16711876823),(1445,8892204438074592379026),(1446,1108018014988288169),(1447,871548476862227118711013711904),(1448,27918336094),(1449,38690238350587407785787421),(1450,15200693646216236204092),(1451,10738581643),(1452,75264709168105747360973009),(1453,123709823844505),(1454,13208918158718316372038),(1455,576512432705716250),(1456,10335928353),(1457,544757697290793403921059741836),(1458,13577744960948678787176),(1459,135254427492487),(1460,13960339591),(1461,609136625549358438623475253442),(1462,1126033513345016039),(1463,132506252337287),(1464,9076834013346411167912),(1465,1990887),(1466,13208413754460270772294),(1467,1108013067185963177),(1468,136904701657257),(1469,9224493568418230583477),(1470,609136625549358436973670891714),(1471,1121530463808970968),(1472,1139547611231781084),(1473,10738606219),(1474,1612380482799722594),(1475,9224493558521417900226),(1476,8855486620552901755047),(1477,14020628948305098539068),(1478,74962477623115802190872774),(1479,67299428646772135064771393113102581826),(1480,1135041812513890484),(1481,623997346814250652546813935828),(1482,72846193360509896198996128),(1483,7302553858654636807934968194465862),(1484,810743601982406702),(1485,1108018561589608614),(1486,123617277192007761833295906),(1487,16779256039),(1488,87971333324939),(1489,10738647179),(1490,4464634531777024884761),(1491,123709354016928),(1492,132506990280809),(1493,10738671758),(1494,609136323133382044985236701318),(1495,15772426445),(1496,990879889489035403),(1497,15234949258),(1498,16309379303),(1499,123708816728209),(1500,576512433108418592),(1501,316949224232528772708958593056),(1502,1108004270019059913),(1503,135256239177875),(1504,114852675792886373519163437),(1505,113810192122001),(1506,132506721845329),(1507,1441222257891803168),(1508,132505111232621),(1509,616566986015765833424005963970),(1510,76473745632148872733720770),(1511,1107976778536894611),(1512,13318999627365622546498),(1513,2048231),(1514,2271899778577775247328590166507564),(1515,2271889873848535090615370251567138),(1516,87970997739655),(1517,136904768684216),(1518,13892845703),(1519,38689795660247137687830560),(1520,15385161086953331720252),(1521,16779256051),(1522,20771479616325677961960456857401491490),(1523,2048139),(1524,1108018564743446663),(1525,16510550231),(1526,37783396497488936855379993),(1527,1126029664986718347),(1528,5050929130654898388132754884198594),(1529,1085496718383251629),(1530,1441253594174554144),(1531,74962293209726508034547885),(1532,132506990485703),(1533,132506990485680),(1534,1013430876330262673),(1535,76473782570681264239976626),(1536,2072796),(1537,139104396075234),(1538,623997044361412295409798979800),(1539,16778502237),(1540,1139544312562671847),(1541,623997044508990757096660861129),(1542,139103322177744),(1543,1441222257891737632),(1544,1139547611433074869),(1545,123314123368387317909225538),(1546,623997044508990749949029916873),(1547,4722888963654916227154),(1548,2596448040076840386193139530203161),(1549,2040051),(1550,113809990828177),(1551,37782510954694208068517917),(1552,135254359851097),(1553,9076892588182670459046),(1554,873792346357121158),(1555,1126033513277874346),(1556,576529478088851504),(1557,8486479672687237652674),(1558,1126029111338573994),(1559,14020102025498287898653),(1560,9187564044322335940742),(1561,96768768458795),(1562,20771641885508748347590385332159676450),(1563,16443597013),(1564,38690238422652148112424977),(1565,11806492736654013800480),(1566,114859759356126423664730144),(1567,14315123789751940145186),(1568,4722929459214164426778),(1569,8412728729037172129949),(1570,13429788193594314203180),(1571,1441222253059768345),(1572,14905419600110645796898),(1573,123617129618052973133660194),(1574,1414267736712249386),(1575,1085463729074946190),(1576,10268860558),(1577,9335178535359059763379),(1578,1802387),(1579,1139544862318485724),(1580,9076883580981872033963),(1581,16980558059),(1582,123705595478158),(1583,114363102445743),(1584,932341891634348177),(1585,7727877866085110128723784175968303),(1586,873796744135131270),(1587,101716571013289),(1588,14429716627),(1589,117658079952982),(1590,9076834030390720249999),(1591,9076834030390720249990),(1592,1126035163082145973),(1593,113260167282749),(1594,139104999415962),(1595,135253755658318),(1596,7158124910807975280774),(1597,1108012514275614870),(1598,13893132463),(1599,8265082711149895884847),(1600,38687840053152852541128721),(1602,118208238665875),(1604,1139532216121606172),(1605,74357867166354951541768326),(1607,13651113095330943262802),(1608,135255299653752),(1610,1261661),(1611,1950085030084952102),(1612,9076888073582490566791),(1613,11142189231282564939793),(1614,74357867166354951541768335),(1616,1108012517093924999),(1617,113643749973274493660758072)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17da641c15f17b1 0x7942564a95952a 0x15f45fb4c878456 0x324e04a8142991b) (w 0x21e22faca950be9 0x50254ac3ad0776 0xbbc6364c9f82c2 0x1d960768764994b)) (q (w 0x183c63681ab0139 0x1fc421b87b2994f 0x1d9608f87649953 0x105a655ca4d0b51) (w 0xd5c2304cad8c1e 0x183c17744618836 0x105c31485c485df 0x32be2b885a48c53))) (q (q (w 0x4ba642c1131909 0x32c624c84c906fe 0x254044808f0031 0x324e0758c929967) (w 0xa7a65ac0ed13a5 0x274a65bc60f0352 0x32e60768081010e 0x1eba65dc09d0285)) (q (w 0x21ea65ec87d075a 0x178c32d46f18de2 0x11bc20e84c6997f 0x32840d682289983) (w 0xf3c1ea8320835b 0xb401982289987 0x155431f86c4998b 0xd7c5c445558aae)))) (q (q (q (w 0x18d2663c62f0c62 0x17e41fc83171712 0xdcc3ff4b89998e 0x164c0fb81bd04e2) (w 0x19b42ca864f0c9a 0x332608d846a8fff 0xabc153843917c9 0xabe18d83da854f)) (q (w 0x7aa21cc3ab0971 0x319c665c22900b6 0x7160e581c50312 0x8d4666c5110b29) (w 0x10344da838c999f 0xc3c526833a936b 0x2a74524433b862e 0x26e432f4a498ae2))) (q (q (w 0x334629285a4953b 0x2f6a669ca4d0989 0x1d042a24cd58572 0x13d266bc1df16a2) (w 0x157c3b54a219442 0xd7c29c476b8cda 0x336e31581d119b3 0x141a66ec1df0a89)) (q (w 0x11bc32f4cdf8a5a 0x338e046839a99c3 0x63c1734ce58792 0x19f44ba42e585ca) (w 0x1274170866085cf 0x277631c89dc92eb 0x243e267890f0cc9 0x14e2673c60f0f81))))) (q (q (q (q (w 0x10ac38b4ce986ba 0x4745454ceb8f6e 0x33be0bb8a6699db 0x33c6212842b0f85) (w 0x33c43e88427113d 0x220421b87c099e7 0x2f3e0718bce99eb 0x2ba4263835d0e39)) (q (w 0x47c0a1471d8996 0x33de2978ac895d3 0xf7267cc13308cd 0x5da67dc3170636) (w 0x50c67ec11d023e 0x33cc67a888e99ff 0x1efc213886c9a03 0x341613e82989a07))) (q (q (w 0x2c2683c9d312c5 0x120c23340b186c6 0x10541ac88fe9a13 0x226421387ca9a17) (w 0x1f3c213889c9a1b 0x8a402d82249a1f 0xc54593896e80b7 0x18bc1fc809e9a23)) (q (w 0x8a204fc6351602 0x17320e4c1cf0392 0x14c45804d138bfa 0x32fe31c8cbe9a2b) (w 0x345e0bb8c7d0249 0x1d3c2378a810b2d 0x155e0eb85569503 0x25b6167814f12d9)))) (q (q (q (w 0x42268cc4431559 0x42629b835f06c6 0x117268dc09116ad 0x137268ec3150636) (w 0x13a435844dd8612 0x246e48d80048d63 0x2db22c2c4ed0b09 0x180c6084b6d8c7e)) (q (w 0x268e2ff89a29823 0x33d2417c0ed105d 0x17f44ee4cf199e2 0x12262f4848893bb) (w 0x166a607c671181d 0x190c59d4cf58c1e 0x2a963368aa49677 0x1f5a638c60718e1))) (q (q (w 0x18e43cb47d7802a 0x1b3633586cc9a3f 0x320a54dc66d1535 0x6446464c8381b2) (w 0x292631d8a48991b 0x302a65bc0ef196d 0x19ac61d4c0b8632 0x1e5625287949877)) (q (w 0x10e24a2c6bd1289 0x19cc66744398cf2 0x1bae33e86ea999f 0x2fa25c9c8031725) (w 0x139c19b4be98012 0x1df6307877c866f 0x1c7261cc67b1871 0x282c663471d89d6)))))) (q (q (q (q (q (w 0x307e0a78c1e998f 0x32924bac19112e9 0x62468a4ca5805a 0x244633989109a2b) (w 0x2e3258ac66b1629 0x6445984b8d8c1e 0x2bce3398af29663 0x2f92516c6711459)) (q (w 0x19d41964be589ca 0x30d62718c34865b 0x293a61ec6711879 0x138c4074a4f82de) (w 0x18a63038628901f 0x2cca4dac4a71369 0xbc6534b338c72 0x1e36335878c994f))) (q (q (w 0x2efa595c6771655 0x19046384bbf8c12 0x1f5e0ca87d698e3 0x10e25a0c6791681) (w 0x18345f44439894a 0x31063388c4097d3 0x2fda53ac67114e9 0x183c6524bf78322)) (q (w 0xcb60aa832c994b 0x29421a3c671068d 0x19ec5dd4a518ce2 0x8e33980229777) (w 0xe42690c2cf13ed 0x128c19583ad00f2 0x34960d48a929a47 0x89a693c1fb12f5)))) (q (q (q (w 0x133c27b4d298266 0x9e013819c9a57 0x34b643f83ad0f61 0x34be3c883ad0fbd) (w 0x89402d820303d5 0x290618a8a409a63 0x2fca589c0e31625 0x9945484bf38a1e)) (q (w 0x2abc1e18ad89523 0x34ce14a81428787 0x99a69ac60f18dd 0x240d84d378192) (w 0x13b42d241b184ce 0x199c2ad4d3989d6 0x21fc19588c09a77 0x7fc4c28bf69a7b))) (q (q (w 0x68450449858416 0x290429b4bf78356 0x34fe31c86c89483 0x331a6a0c1131515) (w 0xa7a6a1c6030356 0x1b226a2c0e304ca 0x18f43644d478c86 0xa6c13e8d369a93)) (q (w 0x3b469a4d378286 0x2b9e02e8ae69a97 0x14e22a7c54f09b9 0x5e229cc5070e72) (w 0x38c14f4d4d81c6 0x2c4e58980149a9f 0x3546460851111a9 0x24ee071893b1515))))) (q (q (q (q (w 0x23c6a9c115027d 0x34d60718d349aab 0x74a6abc0ed18dd 0x16fc2904d598026) (w 0x16fe31e865e8a43 0x2e6a6adc4dd0a09 0x6a40bb41c38386 0x3a463c4d5d94ce)) (q (w 0x2c4c6ae4d5f81c6 0x2d5e0478b569ac3 0x358e3d083af10dd 0xa6a49ac0891269) (w 0x3596301862f04fa 0xa6263dc60d18f5 0x179e13185e71a86 0x350e45e851111a1))) (q (q (w 0x31e26b3c6670aa1 0x2eb42864d69802a 0x35ae0038680975b 0x35746af895513b1) (w 0x11b26b6cc7d0136 0x50a6b7c4dd0b86 0x20bc4eb4d7181c6 0x22426b9c00d12c6)) (q (w 0x2aba6bac88d0ba2 0x35de2838bad0b42 0xf9a5ffc63917fd 0x3a43404d798c12) (w 0x35f608e87129af7 0x26a26bfc1e50449 0x17d42464d8181c2 0x126455c45f58afa)))) (q (q (q (w 0x361628889f09b07 0x22da153c431054d 0x361e45a88b10ba2 0x1c5c4bb85d114e5) (w 0x361c0058011002a 0x1604036820e9b0f 0x4400a817c80db 0x5da107c4e90016)) (q (w 0xebc43d4581802a 0x17444654d898f5a 0x2645364d8b919e 0x3636183839694db) (w 0x144430e4c2b9856 0x364630385c49b1f 0x89a5b3c60716cd 0xcd43744d938496))) (q (q (w 0xbc016829c9b2b 0xd741ad86349b2f 0x29342bf85a69b33 0x14e26cdcac1089e) (w 0x29045804d9d839e 0x367e07389a89483 0x1b326d0c1ab0531 0x193a3bcc66b0ef2)) (q (w 0x19b42e8851118c6 0x3b463d4c638abe 0x26c6bb82289b47 0x199c5f481ab175a) (w 0x199c5434d7789ba 0xad415c820e950f 0x129c61587be9b4b 0x1f1c4054da78f82))))))) (q (q (q (q (q (q (w 0x29626d4c0050f7a 0x1f1c6d484810906 0x1f2a52cc0050f7a 0x168c2aa87cd0abe) (w 0x1b4c4dd86530aba 0x8cc52f82f903ae 0x1e3c265814505ba 0x1ee41ac80710116)) (q (w 0x11bc55783970736 0x121c3d98a590cc6 0x1ef43e384810642 0x1424287d30906) (w 0xc845588a591b4e 0x120c3de87c70902 0x9045ef4a59800a 0x2ac6331814b05ba))) (q (q (w 0x1ef43e3880b14b1 0x339c5f5480b800a 0x129c24187c11572 0x1f1c002880b0f7e) (w 0x3ac072480b8f7a 0x3a43db40e58806 0x18fc3534a5981c6 0x369e31e865c97bf)) (q (w 0x36a631e8b1d963a 0x54008800b0e45 0x2c0bc4dab9152 0x2c0924dad802a) (w 0x36be43980150022 0x29e26d8c2610531 0x178c3174a798c76 0x2f442914db38bfa)))) (q (q (q (w 0x36d61e8832097a3 0x21ea6dbc497098d 0x19d44814db980f2 0x19d421b8b169b77) (w 0x36f6002889d0f9e 0x5260a681490f1d 0x4bc094805500dd 0x53633a890480df)) (q (w 0x1c01781eb044d 0x370600880189b7f 0x4400a800b0ddd 0x5453948a5914a) (w 0x325e64b86e094e7 0x261a6e1c3cb0b51 0x19924c3c35906be 0xb409e4dc58cda))) (q (q (w 0x8d417c4dc7827e 0x18c438e86349b93 0x199c0b08dcb88b2 0x12ce2e784b29b9b) (w 0x373e27784eb0c59 0x30a26e8c7711191 0x157c66e4c298ce2 0x375614582249ba7)) (q (w 0x2e4e18483131725 0x299a6ebc1610009 0x2246c94dd980b6 0x376e19583909b27) (w 0x2b0a4a9c16112a5 0x11e46354ac3831e 0x19f409587e112da 0x31ae1d084ab000a))))) (q (q (q (q (w 0x144478d011831 0x30663e088810cfa 0x1b6c24e8c0f1121 0x12e44b687250fc2) (w 0x19f4423888508de 0x377e33886529bbb 0x377c3bf86db181d 0x157424387e105ae)) (q (w 0x334c237822d17f2 0x16a41ab84cb028a 0x293456d832106b2 0xe6a1acc885108e) (w 0x20bc09e4ddf810a 0x378e23886e69bc3 0x2e72375c2ad0dd5 0x4544b142d985b2))) (q (q (w 0xec46934b9d827e 0x12e26f2c5990b2a 0x10cc37483b10046 0x10cc3734023885a) (w 0x2241134de7885a 0xcd43b14de983ae 0x10b413a85df1bd7 0x37b617b86210c3a)) (q (w 0x164c0a685611bcd 0x2a6a2c9c665141e 0x1b441688c0f0962 0x12c63a78aa50eea) (w 0x379e12182471381 0x37be23a84710dd1 0x37ae1398deb0bb9 0x378a5a7c433169d)))) (q (q (q (w 0x16b45cd4de388ea 0x25340d58d9c9be3 0x864010819e9b3b 0xe6c436419f842e) (w 0x10b42e9861a9be7 0xb2c6254df59bca 0x8d417c8921059a 0x165430a864e9897)) (q (w 0x37e639c83209bef 0x67a4e4c1131391 0x23ea6fdc6850d52 0x1aa458b819f07ea) (w 0x1ba434286bb085a 0x77c62582cd0dc2 0x248415582a505f2 0x37f63618b16833f))) (q (q (w 0xe841d5839710d9 0x2a661f68a989bff 0x4fa700c0db18f5 0x9c27b4e038112) (w 0x8a2013c51116ea 0x15b2702c1970112 0x79c113456d86ee 0x239c35480269c0f)) (q (w 0x1d0c2a24e098d0a 0x38366508bac9c17 0x1f82707c9c90fc1 0x2f843694e1188f2) (w 0x384e641896297c3 0x23f43ba84d5162d 0x385608a8ae489ab 0x135647e84d51489)))))) (q (q (q (q (q (w 0x12b270bc55d16d9 0x24246264e19812a 0x386e557886c989b 0x18c2592c5251649) (w 0x68c66f4e1d88b2 0x1a842b54cdf89ae 0x157c7058dc48ad7 0x1e7c1ec85a69b8b)) (q (w 0x24e43704e1f8aba 0x92412289c09273 0xd0c18b83589c43 0xf1c36f83c7108e) (w 0x12546614359908e 0x2c9c711c4cb098e 0x11bc4be4e25976e 0x35d44d38a2d083a))) (q (q (w 0x1dc2713c88d0c8a 0x9044f84e298da2 0x52c70787c09c57 0x23c3cf896302a2) (w 0x383e0a28089012a 0x4ea716c05d12c5 0xeb4481413b81aa 0x56444087e108f2)) (q (w 0x258c5448dd702c2 0x22404a808f0f3e 0x33147164e2f90da 0x1b7a716c0c5044e) (w 0x38bc09f46df877a 0x38be53f8387134a 0x386e1d083ad1c35 0x2d0a718c22d05f1)))) (q (q (q (w 0xb844e04e338112 0x14a465742df85be 0x197c5fd849c9c6b 0x15746704e378afa) (w 0x283c4b485970972 0x3652670c6d70db2 0x10b43744d958762 0x38ee5fd89b89c73)) (q (w 0x18e416f88311381 0xfbe1f785e085bf 0x27022f0c6a90d09 0x14bc65548318afa) (w 0x90c12382de9957 0x4fc06a896485bf 0x113c2634965827a 0x29fc5ce4e3d965e))) (q (q (w 0x44c4b1413b8276 0x29fc09d8965011e 0x38b409f413b82b2 0x18e451f49658282) (w 0x1b4400288fc947f 0x13242288cc2973b 0x206417b4e2d898e 0x18e42f1865c9c7f)) (q (w 0x390e6f4879e9c83 0x39160e88caf0389 0x17bc6d348319062 0x2cc61fc8b309c8f) (w 0x3344592809f0c6a 0x211c442888b13da 0x27e3088a57110e 0x263a4f6c55d14d1))))) (q (q (q (q (w 0x1c45a14a5797ce 0x1b8436d875294d3 0x13ec1a585228ea7 0x29c265452389ee) (w 0x1e7c0b183d9174e 0x8b411a82331116 0xc82053c847110a 0x28362d38a0d0702)) (q (w 0x2214724c4811499 0x58426384cb108e 0xe0c05a85aa9c97 0x132456084590702) (w 0x1e7c0b183d90996 0x8b411a82331116 0x309a05ac847110a 0x107436543838c7e))) (q (q (w 0x11bc2ae897d0b46 0x23cc3ba86cd0c9e 0xf1c16086c71212 0x157c55f888a8d8f) (w 0x120c56046cb8aba 0x309e08b87e0957f 0x86a521c1df1485 0x2b044b74e4d80e2)) (q (w 0x132c24c8ac09c9f 0x1b941f244998992 0xf6426543e587da 0x394612c8a428dcb) (w 0x16f2729c5ed0d59 0x13441f7c5b907de 0x1a1434586dd0ec6 0x395e2488e409cab)))) (q (q (q (w 0x60426885d50b71 0x12246da45d58e52 0x39662b885a69b6b 0x396e0b183d90991) (w 0x181426b85e91bf1 0x39761fb8a0c9bf3 0x29f272fc41d0989 0x15c453c865b099a)) (q (w 0x75c0ef88890c76 0xb1e4b98a53058e 0x2eaa53ec3c70b51 0x383e3e081451c1e) (w 0x1f8408a81131a0d 0x53c64180db12be 0xbdc3cf87c1028a 0x30a436882330dd6))) (q (q (w 0x220433e800511fa 0x383c5164c2985a2 0xb444408005065a 0x34040aa89a6865b) (w 0x28b644788810f82 0x2204196813b1c21 0xcb4614882c865b 0x35e44468d75145a)) (q (w 0xcb6447889105a2 0x3122516c4d71759 0x5644af4c299bc6 0x1f84708c1171c1f) (w 0x1646834e6188f2 0x257c0a0879f010e 0x398426a814502ae 0xb44440867d000a)))))))) (q (q (q (q (q (q (q (w 0xa844488bbf01b6 0x223c19682ad0f82 0x2234730877889ab 0xcb415687c109aa) (w 0xb444408005111e 0xae44e0432d9122 0x180c5bd44d5856a 0x1a8c387843a96f7)) (q (w 0x1a8e0fe8c2c8877 0x169c2d4857f09e5 0x18bc4f685aa89e7 0x27b60ef82c08e1f) (w 0xcb2616c26316e1 0x9344e04e619836 0x297c03c879f049e 0x141a3424d845a))) (q (q (w 0xb0405d81e89cc7 0x8d41a340bb858a 0x19f45c5875283d3 0xd2c6f1873a8ea7) (w 0x133c48784f70a46 0x1411689f68697 0x224416888810cfa 0x15d466885548e77)) (q (w 0x381c6ae457583ca 0x6844e08b13166e 0x1cec2ba84d51bb2 0xcb43018847110a) (w 0x141508e3e966f 0x224416888810cfa 0x1d4c0de834a9717 0x1b443ba873105ee)))) (q (q (q (w 0x65c1a388fd0f0e 0x1cec5c58dd9013e 0x21142c48b371112 0x19f400288471106) (w 0x184444882d11102 0x3984446832d0c06 0x351c196434b905a 0x1d4e287894c8e77)) (q (w 0x19f400288fd0961 0x224439d88891102 0x3192258c34b1116 0x31ec14c805b198a) (w 0x133c6e24b378356 0x89c0d581d7110e 0x9043cf80890452 0x1cec44484b1045a))) (q (q (w 0x14416834b1116 0xd2e730888d1122 0x27c2788e5116e1 0x2e2c731822d1a2a) (w 0x180c168867d1116 0x224410880051102 0xd2c39d8889065a 0x2244002834b03d2)) (q (w 0x331c13e8b888697 0x2e8c49d8e128963 0x1f043cf82bb01b6 0xd2c0a2815502ae) (w 0xcb6440832d0c06 0x27042fa82451309 0x196a1a5c2b3056e 0x2e2e2f5873b84fe))))) (q (q (q (q (w 0x89268ac2491c89 0x371612281e517ee 0x270439dc2810e75 0x221431d85711b8a) (w 0x2cac1d089049b8b 0x1b4444787c11a02 0x220433e88fd0ece 0x386c60c4e13800a)) (q (w 0x92c710879f0566 0x136260cc881045a 0x2e2c5ff8d310356 0x2a725c5c63904ee) (w 0x2704418898517f6 0x211c44286391716 0x27024c2cd151b8a 0xd2c1598d77191a))) (q (q (w 0x371460c89851c26 0xd2c70949859a2a 0xd2e4c286670c12 0xbec482822d1789) (w 0x16e428786150c26 0x65c44384cf09ee 0xa6c14e8c7b04b2 0x1b44529873101b6)) (q (w 0x23f45a887871c26 0x316c44483e3111a 0x223c440867d000a 0x199c4a8434b8696) (w 0xe2448243e38d62 0x13dc1e1861910da 0x150c0cb81a9121e 0x1d04267855d1a62)))) (q (q (q (w 0x22243c3873116a2 0xb8c54e4543910e 0x150c5048bfb0316 0xb3c69082f7045a) (w 0x384c368813b0fc2 0x23b464683e311fa 0x223c1a586670c1a 0x19f40028847110a)) (q (w 0x4ee445832d1102 0x25a425c846f1b51 0x1f8416782f70db2 0x2fec31383a112ea) (w 0x388441885a50b4e 0x211c15082b509aa 0x1fdc3f0434b8cfa 0x18c4237849d083a))) (q (q (w 0x30442f78a490a5e 0x211c442822d1c42 0xb244fb43e38c06 0x11bc16486608a87) (w 0x18c420e8b1713ee 0x388460885ef0b3a 0x180c445867d045a 0x13dc0cb8d308fef)) (q (w 0x1e1c23787310cb2 0x223420e84cf162e 0x17bc5bd850f0c62 0x2cdc44384d91822) (w 0x196644488470c06 0x270427b857d1751 0x1e1c0cb81a10e62 0x1e5c4468b9b099e)))))) (q (q (q (q (q (w 0x2cdc44384d90cb2 0x196644488470c06 0x2fbc2ba85311ac1 0x18ec2b883e30b4a) (w 0x22040028847110a 0x2cc44e043e38c06 0x143c6088bdb0c5e 0x133c3c3873109ee)) (q (w 0x18e40cb81a1111a 0x2cdc32c8dd9110e 0xd2c1f188890fee 0x211c445813b0c06) (w 0xcb4440867d000a 0x1d9c6f682fa8277 0x8a1a5c67d0da2 0x8fc11d82cb0d16))) (q (q (w 0x1d9c17d82f70c42 0x23f436887190e9e 0x316c30688870a22 0x201444188450a76) (w 0x1914440867d000a 0x2ee2011c2a1111e 0x19f400283e3845a 0x258a2bac2a11102)) (q (w 0xa7c57f865981ae 0x7fc31c865b0b82 0x14e40f584dd1586 0x6ac02d82251a62) (w 0x17840134797838a 0x133c11f823b0596 0xd2c39882fb05ee 0x144447e87870da2)))) (q (q (q (w 0x19f44028883110e 0x15d43cb434b911e 0x8c444834b0c1a 0x191444080050542) (w 0x20b409d8589065a 0xec4155891c8047 0xb3416582fb199a 0x27dc368874f1262)) (q (w 0x220c2bac67d11fa 0x2ce22f0c53b100a 0x25940af87c11a02 0x9043b3879f0112) (w 0x14442f088fd045a 0x18ec334860d110e 0x1914440867d000a 0x2c5a2f0c88f105a))) (q (q (w 0x223421682df08de 0xeec6fa8de50f3e 0x27dc49887e1076a 0x220c422822d1a42) (w 0x23f43b3874f100a 0x173c48842df8cfa 0x15746f2865b085a 0x24c466682c9076a)) (q (w 0x23f43a7851113ee 0x30cc05d47978cfa 0x9c43684cf011a 0x1e7c2c986ab0756) (w 0x90417481810d3e 0x201444188450476 0xa941558511105a 0x1e1c39886e10d26))))) (q (q (q (q (w 0x9e440867d000a 0xed431c8df51119 0x9c4fb89310f2e 0xa943a7876705be) (w 0xd2c28888fd0556 0x20144418845110e 0x1914440867d000a 0x1372013c88f105a)) (q (w 0x211c59b8d9d147e 0x2224013860d0b12 0x4ec19680230bc2 0xd7c24e4023905a) (w 0x9e4e58db31c82 0x375216fc60318b5 0xd2e2f189dd128e 0x163c32f846f1205))) (q (q (w 0xfbc15f85450aba 0x311c19a82c90ec6 0x1d0452982fb05ee 0x133c47e8b510da2) (w 0x2014441834b111a 0xaec3e086110c8a 0x19f415084d507c6 0x222444384d90c7a)) (q (w 0x283c3a985988697 0x32fc36b83bb09ba 0x82410282fb0f3e 0x180c33e822d1bce) (w 0x9041dd8ddc8b27 0x2eb4330808d0f3e 0x253439c8ca10c4e 0x34c40ff8cbf09ba)))) (q (q (q (w 0x6ac2c98229044a 0xa8415a84d50696 0xd7c318434b8c06 0x180c60885ef0a6a) (w 0x164e2878bda8a6b 0x241458b83b11825 0x2f6c12d841d0d16 0x14540f785b9182e)) (q (w 0x27042e7850f0a26 0x65c0d08cc709ee 0x201444188451736 0x294c44686030b12) (w 0x221c3c3873116a2 0x17840c585348bc3 0x221c69f888d099e 0x17862c48881000a))) (q (q (w 0x10742878a770f3d 0x179c4e58db31bce 0x179e11686030b12 0x27cc05688e318d5) (w 0x234229805d00ae 0xcfc12b863118ca 0x63c2f78279006a 0x2e6c5bc87390a1a)) (q (w 0xa6411685e709ba 0x17840d58c7b166e 0x180c16f88890696 0x20b409d85890046) (w 0x19f40028847110a 0xf8a011c32d1102 0x32ba02bc2a10cfa 0x15c44428057144e))))))) (q (q (q (q (q (q (w 0x270410285f480af 0x1cec0e58b6d0277 0x315a1a5c63b0ae2 0x187425c85cf08de) (w 0x1b5436c88f312d2 0x143c54e82c905ee 0x39646578bfb0742 0x22142b880570696)) (q (w 0x18ec447867d108e 0x7445bb40578542 0x206449041d18c1a 0x1415080571116) (w 0x30b202bc8810cfa 0x844379818b0c12 0xcb42b880570c76 0x1e41c7434b8046))) (q (q (w 0x1ab4323886d06de 0x12ec2448433085a 0x1b644f389690972 0xb8c17c81210da2) (w 0x221444188450592 0x220433e8005108e 0xf8e1d0832d0c8a 0x197c237896d1911)) (q (w 0x1e7c4a583a107c6 0x144e0824f039e 0x15c431d88810cfa 0x18ec351822d065a) (w 0xf8a127c023065a 0xc841e8879f0466 0xb8c24e8c570bd2 0x28245fd8189153a)))) (q (q (q (w 0x211c442824f1cb2 0xcb42b8863b111e 0x18ec379834b0046 0x2ffa127c32d0ae2) (w 0x183426b834b84c6 0x211c44289b887c7 0x12241eb8a8e8913 0x292471d857104a2)) (q (w 0x211c442818b031e 0xcb42b880230422 0x183402b81c28bc3 0x302431d813b1812) (w 0x29e427e8b9a8277 0x2fec4e08a9d03fe 0x302409d8caf1c6a 0x15c4127860d0bc2))) (q (q (w 0x15c31d8847110a 0x172202bc32d0046 0x15d209dc2630bd6 0x2014322853b046a) (w 0x222c44788871106 0x8c0028881065a 0x385c2ca41c380ae 0x37e2127c6d7141e)) (q (w 0x127432f865d0aee 0xbe416482cf0fc2 0x141c39c850f049e 0x211c44289c1034e) (w 0x183411a863b0cfa 0x38e2127c3e309ae 0x12dc62583b1076a 0x11bc4b486d11262))))) (q (q (q (q (w 0x85c32f86b911f2 0x277c0cb81d703fe 0x93c0c485790a72 0x2014441884509ae) (w 0x8d431d888f0cfa 0x12da0ffc60d1116 0x174c2168c1707da 0xed439586e909a2)) (q (w 0x1c644988c4b0762 0x7fc44688fd0da2 0x222c11a81c309e2 0x220c422853b00ae) (w 0x220433e8005100a 0x15e4478023065a 0x1041d0841d06c9 0x36ec25b8bf90a66))) (q (q (w 0x17ac237849d1382 0x211c442865b0cbe 0x10631c88fd0e32 0x5020e1c6090695) (w 0x1f8403880db02b2 0x1aec0ffcd21125a 0xbda127c67d0dc2 0xfcc2ef434b8176)) (q (w 0x11fa1f1c61d0c42 0x36ec0a68367085a 0x16a46e183a110da 0x15742a383e30a1e) (w 0x1a2c02086ed0ec6 0xb2c17487e11892 0x1e7c1a582c9059e 0x93c1168233045e)))) (q (q (q (w 0x201444189c10366 0x1d9c36881df0c8a 0x1d04370869311fa 0x1062d6867d16a2) (w 0x15f4504822d03fd 0x1b8435d88850312 0x1060e180408313 0xaac0d9c49f0add)) (q (w 0x27dc17d82cd0596 0x1b8a0ffc8fd0da2 0x13d443683e9064e 0xf2c1e883210e8e) (w 0x2fec3cf856f0a1e 0x8cc11785a50b4e 0x15741b881ff045a 0x22342678cdd0a92))) (q (q (w 0x162470981890082 0x20144428883108a 0x77c4478645108e 0x1cc45a88741110e) (w 0x220433e80050f0e 0xec41da819e8083 0x222c11a81899262 0x23f436887670082)) (q (w 0x2014441884509b2 0x223c440867d000a 0xdc42b740419112 0x1d0466e8549033f) (w 0xbec1558dfa83ff 0x1b4435d82cd0596 0x220c47e86e113ee 0x220433e8005100a)))))) (q (q (q (q (q (w 0x93e27881df111e 0x1d140ea86db17e9 0xcfc2668cdd007a 0x141c285855d1632) (w 0x69c2d285a91b86 0x16a201ec60d0a52 0x27020eac52707ae 0x18e4306803d0276)) (q (w 0x15ec2f483208277 0x1f8424e865f0cba 0x211c44282c9059e 0x36d42d3434b8c72) (w 0x22141a5813b0afa 0x257a09dc1d5108e 0xd2e162810b02be 0x17cc14443d783be))) (q (q (w 0x19c163832104b2 0x32c094812f0216 0x2214423849d0566 0x18345a6406782ca) (w 0xb1e164834a8253 0x25d409784010bed 0x19c4e0857d00ca 0xb3c3f0849d02ca)) (q (w 0x1a4c09482c707ae 0x13743708b511c26 0x1e7c0ea813b111a 0x2214127822d0466) (w 0x220433e8005108e 0x106020888903be 0x622033c23513ed 0x19f447e86d10ece)))) (q (q (q (w 0x2224020888b046a 0x220c422888f00ae 0xcb44408005100a 0x81472c40418046) (w 0x272c25c84d50742 0x24fc36c841d12d2 0x2e04164846f05f2 0x1bcc2b8867d197e)) (q (w 0x2f3202bc5710c76 0x39645fd879f07a2 0x15c402b822d0466 0x135202bc847110a) (w 0x18e42f18027091a 0x6ca097c847110a 0x152410b83710332 0x19943a0898b19ba))) (q (q (w 0x4bc44684cf16a2 0xb3416782cb0fc2 0x201444189f70592 0x4ee0ef85890c8a) (w 0x1a2c1b8874b0add 0x96c0b2ccdd0a92 0x133c5a88a430e82 0x20144418d1f111a)) (q (w 0x8c40ef85890c8a 0x2d420c4c13b045e 0x1d2c44684cf03fe 0xb2c3f0868b025e) (w 0x8bc0c482c9059e 0x13640ef813b0462 0x220c44380571112 0x1624322867d100a))))) (q (q (q (q (w 0xb242ab824c80af 0x221442386ad10da 0x12e4150871a825f 0x197c54e846f1b32) (w 0x1f6411685ed025e 0x15c44a58caf0742 0x19f442388850c76 0x15c2928c110c06)) (q (w 0x15f401e89c0825f 0x8b41198cd10f3e 0x22242928c1113ee 0x2df47298974807b) (w 0x27042be8b1117f2 0x395c26e8b790a0a 0xf416482cf0fc2 0x15c2928c11025e))) (q (q (w 0x19f40028847110a 0xbe201ec6031102 0x220433e82c9173a 0x8c01e888b046a) (w 0x27da02bc041065a 0xd5c6ff412f8cfa 0x2f6c2f6845b08ba 0x16542cb850f0c5e)) (q (w 0x1d3c2a8855d0aee 0x1f8401386c511fa 0x221426a812f059e 0x220433e8005108e) (w 0x2f6a09dc63b0c06 0x1e7c15080710162 0xeec20e82fb0432 0x7f4100898b0742)))) (q (q (q (w 0x240c58b86d103ae 0x122447e85530cca 0x32fc32f86c508de 0x19f4002813b0af2) (w 0xf444582351102 0x10742ec40b18c76 0x17bc23789c1096e 0x117209dc65b0cbe)) (q (w 0x17b422d81a700ea 0x30443178bdb1382 0x15742bb85950a1e 0x25a41d5886d0276) (w 0x1b5c36c8ce1141e 0x22040028847110a 0x1d626a863b0c06 0x176409dc3570a15))) (q (q (w 0x12244e0852b034e 0x180c32d865f0bde 0x4ec22e41898c76 0x27042f6845b034e) (w 0x2214608862f17b6 0x4ee26a8603108e 0x14ac190849d143d 0x1f840c485770276)) (q (w 0x221403a82f9059e 0x18ec440867d108e 0x21b41988dfe80eb 0x19f417c8ce10756) (w 0x322209dc63b046a 0x197c244813b059e 0x15c05880750af2 0x8d444080050c76))))))))) (q (q (q (q (q (q (q (q (w 0xcb4020803d1116 0x19f42a140578046 0x1d8c1f74075846a 0x134527868b04ba) (w 0x15244968217036e 0x1d04529898b05f6 0x23f45a886650da2 0x220c422888d099e)) (q (w 0x1f8472b81df100a 0x27dc16682cf0596 0x8d43088645110e 0x101a026c8891116) (w 0xbe436888f91212 0x77c11a86030cfa 0x37ca058c4d51112 0x245c3ca837d00e2))) (q (q (w 0x1074330855d0b06 0x143c2958631093a 0x2de44e08c110bde 0xb3c3f08e5709ba) (w 0x211c44284d50162 0x1d4026888903be 0x19f4301803d1116 0x4ba058c0051102)) (q (w 0xe841c2412f846a 0xc8425d849d00d2 0x2f6c2f6841d06ae 0x1b4417d82a10c5e) (w 0x85c35c88f912d2 0x22142838505032e 0x220433e8005108e 0xf444582350c06)))) (q (q (q (w 0x14ac24e85be80d3 0x1a6423888500d2 0x2e6a09dc67d0d6d 0x143c2ca875911ba) (w 0x4ec10b81970a0e 0x395c26e80690aba 0x63c09782cf0fc2 0x77c03a804d0162)) (q (w 0x222c11a80571112 0x8c0208603007a 0xcb4440867d000a 0x24b403881408047) (w 0x320c02c8962807b 0x36c6a0895f0282 0xf635d803c8083 0x133c5a887410a91))) (q (q (w 0x1f04020879e809b 0x53c0aa81570fc2 0x8e4408023028a 0x5a41568e250f81) (w 0x904368879f05ee 0x211c442834711fa 0x10616886710046 0x15e13c827f0531)) (q (w 0x193c1bb81f90ad5 0x2f7c4468d750ef2 0x1dd461d82f70556 0x16241a388fd0da2) (w 0xb4433888051106 0x2442034c53b1122 0x35d40b587791982 0xab45ef87c1111a))))) (q (q (q (q (w 0x9043688b1f0f3e 0x1041a388fd0fc2 0x19c401180691116 0x106443889105a2) (w 0x21b40c0880f171d 0x16dc365856507da 0x1de4267864f05b6 0xaac6bc888d1aea)) (q (w 0x294c3988c3b05ee 0x8b436887750e82 0xd1c47e8b510f0e 0x211444380411112) (w 0x19c401188051106 0x106447889105a2 0xbdc11682a1166d 0x18341688671181e))) (q (q (w 0x211c020881900d3 0x1792020c8910ce2 0x193c2ae8bdf0d8a 0xb4433886d31376) (w 0x2ebc5938e4a80eb 0x1d417b82ad0f82 0x19c40118847110a 0x1f0203ac88f05a2)) (q (w 0x107415384c702c2 0x193c47d861d08de 0x1b544dd88f30d9a 0x201444188450da6) (w 0x36c49a40b18a22 0x904156879f0f82 0x222c0588c0f05ee 0x2f7c4468d7500ea)))) (q (q (q (w 0x224416886710046 0x186a03ac887111e 0x203c54c84f50692 0x2f412d82db0aca) (w 0x1a74366864f07da 0x1e0c4dd88f3191e 0x1b4c36a88e71432 0x38ba058c4cf0da2)) (q (w 0x1f041ac886d1bae 0x35d405882f7055a 0x220c4228d79111a 0xb443388023100a) (w 0x221c020888f1122 0x3822020c0751112 0x303c4d587750476 0x133c058864f1876))) (q (q (w 0x157c6bc888d1aea 0x1d444480411116 0x20144418845110e 0x223c44882d10ce2) (w 0x18340dc4041905a 0x157c6bb888a80eb 0x22246bc8d750c9e 0x19a436989bb00ea)) (q (w 0x20b4020860d00d2 0x22441688671108e 0x387c3274041911e 0xd1c3ba822d0466) (w 0x35d40f4888b11fa 0xb4433880231af2 0x2f6020888f1122 0x303a097c4870505)))))) (q (q (q (q (q (w 0x193c3bf86db014e 0x8c32185510aba 0x224436282d10ce2 0x223c6bc8d750082) (w 0x2834265407580ea 0x1f040b584c9174e 0x8b43cf82ad07b2 0x303c53a82f71116)) (q (w 0x211426780b118c6 0x211c40288851106 0x1e7a053c2d10ce2 0xe6c038808514c2) (w 0x1f040d780d712c6 0xab412c82990536 0xf1c71386c70542 0x223416886710046))) (q (q (w 0x244c60740b18c1a 0x2bf40b18de081af 0x65c06b82330f3e 0x21b45f489a5175a) (w 0x18340ef84dd0162 0x1d444480a7110e 0x2f46bc888d1aea 0x8c448888f0082)) (q (w 0x157c5f08c0e814f 0x2224053888b046a 0x1046bc8d7500ea 0x22441688671111e) (w 0x193a03acd470083 0x157c44540a7959e 0x34c42878b848163 0x206205ec5a70e1e)))) (q (q (q (w 0x626448813b8ce2 0x173c49e80b10c9d 0x143c5ed862f1582 0x1e1c3ba873109ee) (w 0x376426788fd032e 0x1a411682a1110e 0x22340c48c0f05ee 0x211c442882d1af2)) (q (w 0x224416886710046 0x1d444480410c06 0x133c2ae8cd680d3 0x222c1ec809f0b4e) (w 0x8b411a879f0542 0x4ec6078a7505ee 0xb443388023111a 0x1d444480411122))) (q (q (w 0x2762034c0691af2 0x194204fc09b1af6 0x18c426285cf08de 0x22146848ac08163) (w 0x1684058413b908e 0x91426a813b17b6 0xe2c55240b18c06 0x283c3688a191642)) (q (w 0x2acc27941898dae 0x2a7c52641d59b36 0x211c44284d503aa 0x13dc227859283ab) (w 0x376405e8197149a 0x222c05880bd83aa 0x221404f886d0312 0x239c3018891108e))))) (q (q (q (q (w 0x133c36989bb0da2 0x35e44468889110e 0x20bc6928962813f 0x2f2058c11d023e) (w 0x2c44488847110a 0x26ec36888e70c06 0x222444384cf0da6 0x151205ecd79111a)) (q (w 0x222c2af82411c86 0x27c267822d017a 0xb443388023110e 0x2c444688891122) (w 0x1b4450c86031af2 0x58c09d89f8813f 0x2eb404d8291128a 0x8c0d58be91aee))) (q (q (w 0x35e405884dd0cd2 0x9741f240bd8c06 0x1a7464786510302 0x1e7c52989bb0472) (w 0x1c7427b81630e5e 0x2f6c318850f0b9e 0x8c42388051106 0x133c30182d10ce2)) (q (w 0x65c3e08c470276 0xa840de8dd91b9a 0x27c60782f7045a 0x223405880bd110e) (w 0x8c42386691af2 0x180c44882d10ce2 0x1a403a88890082 0x1a2403c84a8813f)))) (q (q (q (w 0xb0457e825d0f3e 0x12c0108909128a 0x2234368810b00e2 0x303c6208a5f01ae) (w 0x20b40ef80b507ce 0x1d44448069013e 0x19c416880410c06 0x12ac40288451122)) (q (w 0x18e435340418046 0x1a606d8c9e8097 0x10602089b10045 0x19dc28887891999) (w 0x27e0d08b9a80eb 0x131a058c5ef1735 0x2f61e780b59582 0x132206bca191ba5))) (q (q (w 0x5ac71640bd817a 0x6260a887c08277 0x77c4968a710589 0x11640c4879e83ab) (w 0x131c4238885017a 0x330c4a940bd828a 0x51c0a587c10f3e 0x120424187e10642)) (q (w 0x6264238885090e 0x309a0ffc3d512a5 0x4ec4af879f0296 0x8060a28847110a) (w 0x2ec441781170279 0x117c0a383fb0fc2 0x131c05e82010f82 0x8c0c4814515e2))))))) (q (q (q (q (q (q (w 0x17443f940238082 0x91446540418fde 0x10941d6887c817b 0x104a0c4c4b70972) (w 0x72100c2ff0606 0x1c40cb82150452 0x8f417d4215845a 0x82c1028cd0849b)) (q (w 0x108c1d38706840b 0x10943d7424f864a 0x1fd20c4c189096e 0x1fd213cc7f11a5e) (w 0x9e423c88d51a5a 0xeac3d541898312 0x142a13cca950f3a 0xd7c22e42838a5a))) (q (q (w 0xa46318862f07ee 0x8a2121c243044d 0x36b2123c2470342 0x1662153c1950022) (w 0x200c45842c79232 0xcb64588a72864b 0xd2e119807914bd 0x10e21acc23515a1)) (q (w 0xf6a1c5c3590eae 0x11cc374437b86f6 0x69c5cd43d188ee 0x139c271861a87af) (w 0xf4450282f687b7 0x65c150829c87a3 0x18d21f1c21b05f6 0xc1c28243e58a4a)))) (q (q (q (w 0x546e044078612 0x17b4318445b8016 0x12260e3829c88ff 0x1e42033c67b00cd) (w 0x13ea246c14f02ae 0x157c43c449f8656 0x5438a44a990ee 0x1c4a26ac0110016)) (q (w 0x4e2279ca3d0272 0x543894139822a 0x348227ec0110016 0x25ea285c67d029e) (w 0x149e40b88ab10ba 0x14a62d2820b1601 0xa9a244c489020d 0x77c46341fd83fa))) (q (q (w 0x14ce49688768a5b 0x2a6a2a1c1df1185 0x133c66e45538eea 0xa46148865c8aaf) (w 0x13f22b7c1550f99 0xcac45d44fd915a 0x1efc21b887c8aeb 0x1ebc21b878e8aef)) (q (w 0x12dc25c8577075a 0x160e15a80508af3 0x1e4222dc7a508b5 0x5260a487b302a6) (w 0x164e3e9843711a9 0x21fa2d2c4790fe1 0x22422dfc7df08f2 0x23522efc7d3084e))))) (q (q (q (q (w 0x109c3e445a58b4a 0x15e02b8b9a8bc3 0xf122f3c7d713b9 0xdc63743c587ea) (w 0x24122f5c29d0836 0x46c23345f38756 0x17e61fe85f88beb 0x189e43d83ad0f59)) (q (w 0x1a264678b151195 0x10602088fb0fd1 0xf5e0c5860d07ad 0x14122abc55f0aad) (w 0x1a24466469d89d6 0x65400585808d13 0x23f451d45818022 0x99a353c5110d47))) (q (q (w 0xed41e246b784fa 0x2c5c48887670762 0xf1628888fd029a 0x1ae611b891913e1) (w 0x180c5058b891735 0xb1e28882c68d8f 0x6c65b881b11735 0x22f445c85d1026d)) (q (w 0x1e1209bc8bb1182 0x5e42ad46cb8abe 0x13563f384d48dc7 0x1bb669684791a5d) (w 0x1bce3e684271115 0x1c3e1d0839d04f1 0x26fa38dcd0d1111 0x109c3f0471d822a)))) (q (q (q (w 0x365c677473b8f66 0x1d1609e8141022a 0x18243a280e919dd 0x6bc5334745977e) (w 0x3a45ec474799de 0x1d5e2e889108ea7 0x1123c1ccb91321 0x2f9a083c1070912)) (q (w 0x1a9c38944898c82 0x21f23c4c6ef0e2e 0x1eb23cac7af00f2 0x2440a147979b72) (w 0x1fd63208d908fb3 0x2962072c0dd01c9 0x5644e447f781b6 0xcee18c833a9007))) (q (q (w 0x376a402c0131ae5 0x19ec715482d894e 0x211e2ff8cde9063 0x3592440c15b1c29) (w 0xc3c6884883856a 0x237633d89209113 0x3332252c4a5169d 0xc4436f49178ce6)) (q (w 0x246669c8a088dbf 0x3052249c4931665 0x138c29049218632 0x25162728bd48a43) (w 0x32aa2b5c4e50ad5 0x13942b64947862e 0x6ce27281b28adb 0x24aa2f5c60f0bd5)))))) (q (q (q (q (q (w 0x282c258492b8c1e 0x252e0c88e368963 0x20120c4c4a30311 0x18344a644a3802e) (w 0x222618c8888900b 0x2cda252c6750949 0x17a4249494d8c1a 0x17a61ad89208927)) (q (w 0xd62490c30f128d 0x19b440e43598cf6 0x251e69c8e5c903b 0x252a1c5c67b0715) (w 0xeb441642e185c2 0xabe18b82ae9297 0x23ea4a8c0e91a99 0x254e43c88750de2))) (q (q (w 0x1a3a4b2c203054d 0x276a4b6cb1708de 0x65c14b49758c1a 0x22ec6918878930b) (w 0x24ec6cb89d29323 0x4f40a080590c1e 0x157c44c49a581da 0x2c2c61b85f69357)) (q (w 0x150c11b87a88bef 0x24ec3a349bf83be 0x2e9c22f49dd8c1a 0x2bac1ee89e78996) (w 0x2816675878893f3 0x117c1898255030d 0x2c546a84a09898e 0x11445974a0d8d46)))) (q (q (q (w 0xe844164a1f898e 0x28ee1d7882c944f 0x1ebc45f879510fa 0x806100884494b3) (w 0x4400a81771759 0x1322530c1950016 0x12144d64a71890a 0x18340d5853894e7)) (q (w 0x157c512891694ef 0x1f3c3e98a25899e 0x28944434a798f92 0x29e42158891111a) (w 0x29e621587cc944b 0x28363518a0d1a85 0x4de46082d7026d 0x2a3e0d58a011299))) (q (q (w 0x35aa48cca411231 0x28343444a418126 0x283607685ea8d13 0x28430e80f70c35) (w 0x1d643a8869b11e6 0x2e32050c3af13e2 0x1fa234dc3070626 0x175c4bd4137826e)) (q (w 0x30bc32782db07ea 0x173c3fa45d785ae 0x1d660ef899a8ea3 0x27a4bdcca90fc5) (w 0x2f943ff409f8316 0x14f629e832093e3 0xc8254ac10b08cd 0x190c24084830676))))) (q (q (q (q (w 0x2a7e08f8d5c9533 0x226a559cccb0449 0x2b0e466888b084a 0x2692567c1971a55) (w 0xc3c34d49a58542 0x2b4667e813e8d37 0x328a575c0831c0d 0x23bc3b387cf0a22)) (q (w 0x23f421b88eb0b26 0xab45dd4aff8d12 0x1bbc38987b71617 0x2cc615687b69633) (w 0x23ea599c1571965 0x1f4c3e487cf0ba2 0x23f415687670f9a 0x12ac6808b3795fe))) (q (q (w 0x28165988a049673 0x2ce25a6c15b1515 0x12ac59b4b399af2 0x1f2c2af87fe966f) (w 0x23bc46f88e10f8a 0x10dc21688eb0b26 0x1dd439886190c2e 0x1e1c57f8b370e9e)) (q (w 0x183c0dc84ab11fa 0x5023ffcb391af2 0x2bfe0a280db1666 0x1c14377875712ed) (w 0xb6462489f68eaf 0x2cde58b8def1bc6 0x1b9a59cc0e11a0d 0xb340c089110ba6)))) (q (q (q (w 0x230446983b1076a 0x534033882310d2 0x1643ab482383d2 0x36c6a0813d0282) (w 0x142c0208823028a 0x42c4af4757846a 0x764411c145058a 0x11c428b880f166e)) (q (w 0xb44328861b08ea 0x217446788bb1b16 0xaac1528757102e 0x743ff868907b6) (w 0x1a4c47e87750ece 0x24ac01147578dc2 0x2d3e20e84251257 0x2cf23abc7ff0eae))) (q (q (w 0x163c3274b3d8112 0x22f416883470ba2 0xb344fb4b6d9182 0x1b9c3748181066a) (w 0x237c470891107ea 0xed41ed8b6d0a22 0x1cc415582a50762 0x53458b87670eea)) (q (w 0x2db647e87870d12 0x1045bbcd4115fd 0x2db43b38145029e 0x1063ff875711fa) (w 0x7e40fa882313ed 0x11c430d864f101e 0x1dd434982a508ea 0x1b8434487790ece)))))))) (q (q (q (q (q (q (q (w 0x22ec42e881711fa 0x233c16888cb1b16 0x1ffc5a787ff0082 0x1a260458baa8083) (w 0x1c4a020cd790081 0x1c46b847579102 0x196607086588fff 0x1f3a411c91305f1)) (q (w 0x1d842cc4913855a 0xa942728d268ec3 0xec446f88e10556 0x24c439888dd199e) (w 0x1e1c03386d10e9e 0x24c6288823511fa 0x11bc24889fb127d 0x2db65428040969f))) (q (q (w 0x10b41e285d31221 0x333c46f893109ca 0xb1c3a78731076a 0x144411a88fd0f0e) (w 0x20bc67a89d2878b 0x24c620e84250046 0x11925c2c95f0f6d 0xf1411a863d169e)) (q (w 0x2d3e0208645003a 0x1074212892b11d5 0x12ac1e28b4f1257 0xf16020801d0c8a) (w 0x10742128cad0045 0x47441789d2969f 0x31432c87b693a7 0x45406d87b28cb3)))) (q (q (q (w 0x2e2e02c81411713 0x2e2c08b811d0e29 0xf140a2814f02aa 0x142c3f643c596da) (w 0x257c06d84f302b2 0x3c4b684ab11de 0x13ce08f83c50082 0x1eac3e682ad0525)) (q (w 0x2db65458b4d02b2 0x292c5c5c15f0f99 0x1fb4167850b0dd6 0x23f43688a8b16da) (w 0x13cc389811d0e26 0x1d5a279c3c5003a 0x55c3f687ab1a82 0xf142798145029e))) (q (q (w 0x36c680896c878b 0x12ac04781430d7a 0x245a020c3c50082 0xcd434589f703f6) (w 0xaac15283f50dd2 0x237c47086a71222 0x1e1c398874f0a22 0xed447e876707b6)) (q (w 0x13ce0a68b170762 0xf42020c11f0081 0x2c5c368823b076a 0xf4647e89f7029a) (w 0x13ca3abcb390f6d 0x3444ec48e19262 0x2341ce83230822 0x1c341d0890b10ea))))) (q (q (q (q (w 0x8c3c5814d0be6 0x17cc4ec88749217 0x1bbc495890b01ce 0x1041e284ab11c2) (w 0x24ae07189d89217 0x60c0c380f10579 0x183c34d875719de 0x1964683469b8806)) (q (w 0x1bbc2798425086e 0x142c11f83d089e7 0x2d3c08c87e913f6 0x204448584f3018a) (w 0x10447088a310aa 0x4660a289c68083 0x4641e8c1551709 0x5141e28a8b028a))) (q (q (w 0x5543d941198082 0x3c57f8115029e 0xf1457f8a0489e7 0x40c39680fe8cb3) (w 0x5040d080890292 0x3140608d41052e 0x1a9c15086590192 0x4642798145084a)) (q (w 0x8a060c3c50082 0x35043f440ff93a6 0x3fc06086ef029e 0x10408c84f3028a) (w 0x317c43c4041878a 0x534191832b0742 0x3444458ac30822 0x1e2c0a186bd0e1a)))) (q (q (q (w 0x30645d84ab011e 0x1074561860f091d 0x9e43c5814d0dfa 0x50c4ec808910f2) (w 0x12ac060871301c6 0x35f2060c041078a 0x30602080c1023e 0x15bc0a78b770fd9)) (q (w 0xf1402080c1028a 0x30631e8c748083 0x7a43f884db11a9 0x233441e82350a16) (w 0x325448140ff8082 0x3fc049839b0742 0x11bc34785a48233 0xddc28986468293))) (q (q (w 0xf161a385970b32 0xf1412088810f5d 0x10e41f881490242 0x46443e83ab0be6) (w 0x219447e87190e9e 0x10446688bf1166 0x52604786bc8233 0x3fa1e2c6091521)) (q (w 0x10408c87171256 0x34040388c50891f 0x21f41d585f3105a 0x223c3c586fd091e) (w 0x1c5c46688bf0956 0x31ba247c0410232 0x123c30780e71256 0x10407f81190e2e)))))) (q (q (q (q (q (w 0x1043ae811f01cf 0x220438b40e781ce 0x55c3f887af1a82 0x1040738145029e) (w 0x39e40c82928083 0x186c1558517166d 0x23cc2e88b151876 0x3fe47e86d10f0e)) (q (w 0x24b208cc2ab0499 0x24dc190424d8466 0x1f2c126878e891f 0xc6c1df848e849b) (w 0x9240d08224891f 0x1de42198c288343 0xb4407f83471876 0x1cca07fc8fd0da2))) (q (q (w 0x357a279c8fd0da2 0x174405c4135826a 0x33d40a4869a8173 0x1eec3da80fe8293) (w 0x325458b40ff8f9e 0x164c3e280fe8cb3 0x33d464580e111d6 0x107421284370046)) (q (w 0x7423686670cb2 0x52401140ff8956 0x12ac32c841d084a 0x9f462940ff81fe) (w 0x3fe54280fe8293 0x3fa32cc2cf0589 0x2d4c38a40ff9546 0x47c08e811712ee)))) (q (q (q (w 0x8c08f89d28d1f 0x3fc347869b884a 0x1cb60f881728d1f 0x1a3e347863d1bf9) (w 0x1a3a399c0590d01 0x173207fc0ff0d36 0x5543c7468f8192 0x36c572869b82ae)) (q (w 0x2a2c09e83d1028a 0x5545c443d1828a 0x51402c8141029e 0x20660a787148eaf) (w 0x33b41e88757022e 0x261207fc0ff028a 0xf2c6ef43d18542 0x2386321898e8eaf))) (q (q (w 0x190c549802d0959 0x19a400480071af2 0x180c1f38be8805b 0xb60d4802c91d7) (w 0x2a4a036c2e500d9 0x180c172c009142a 0x291a485c0e9012e 0xf9c48549318cc6)) (q (w 0x6e457a490b8c06 0xb3c119882303be 0x5140b187df0f3a 0x8c0cb8141094e) (w 0x143318a93193a 0x3a447586030012 0x23ae4858af9022e 0x24de00281630ea5))))) (q (q (q (q (w 0xb430183e711d5 0x29c109402d8c06 0xbe436986d71376 0x8d433182dd0abe) (w 0xb40778b1a814f 0x2a4a016c0050c06 0x3a40a1802f07ce 0xb601686030012)) (q (w 0xa7c484825913d9 0x208c17c81970da2 0xb3c109c1df0cc6 0x57411984a70fbe) (w 0x2be40a08023028a 0x2a4c57a81a9005e 0x1433486410c86 0x24dc57b80e90012))) (q (q (w 0x188420484f891d7 0x293c0c085190556 0xb140ee81d90d0e 0x97448488e711e6) (w 0x24c436886d504b6 0xb3c3318233102a 0x75c64045198296 0x254114822b045a)) (q (w 0xb3c28c8af90352 0x200443d88750fbe 0x129c43e88711082 0xb400d86630046) (w 0x42c08b893715ee 0x11b4475860d0c12 0x230a343c8eb0cce 0x231c45c87cb0d1a)))) (q (q (q (w 0x1fb434687b28dab 0x84c4fd82cf0fe2 0x20e634688388427 0x1a1c04b83e705c9) (w 0x1a343e942e581d2 0x313436848e791aa 0x1ebc3f882cf102a 0x14643e748eb8cc6)) (q (w 0x1ed43e2878f0f66 0x1214475868d0f76 0x77c620800511ce 0x1eac28c88ca91cf) (w 0x217445588cd0fda 0x320228cc8e7102e 0x1e9c3f489fb03be 0x1ee228cc6630a32))) (q (q (w 0x146441e88351072 0x23845b78a3d0daa 0x24dc016801b000e 0x1a540ae8145193e) (w 0x25c0a180230216 0x199c30686b101d2 0x1a1c00282e50c12 0x62c17185f68037)) (q (w 0x12b45b785af04ae 0x6c0d48229190e 0x57417286b10c12 0x24dc34380970d2a) (w 0xb4003800501d2 0x10142048a208037 0x10f44d885fa85cb 0x145b38c710fea))))))) (q (q (q (q (w 0x12b2016c01b005a 0x2aea04cc1a90132 0x3492202c0ef0c1e 0x2464c44098012) (w 0x20fc4ff89a68a33 0x3bc28c45f79076 0x6c30784d9005a 0x183c0dc801b05de)) (q (w 0x27d44f6401b8036 0x146608f87d8805b 0x6c41784a70249 0x303c4b88c2e8bf7) (w 0x1ac65f38aee8d0f 0x4b23ecc4970989 0x283c5b247f5819a 0x107447d876f1856))) (q (q (w 0x1dbe288855f0cc6 0x20be00980170e25 0x6241ac3070829 0x28c464748399872) (w 0x1241fc6630abe 0x1a343df48e79362 0x23ae25387be8d1b 0x223c498c4a710f9)) (q (w 0x1c142e8876e926f 0x1c4c38b87230dde 0x77c52f476f92ee 0xa7c06d82bc92db) (w 0x60c0bb817b19de 0x102c41f4971830e 0x131417289070742 0x1dbc2e88511099e)))) (q (q (w 0x1c5c39186ef0e0a 0x144bb871312c6 0x1dbe04886808817 0x16bc00d8c550816) (w 0x102e6bc86c511ce 0x144426782e50ed1 0x1c142e8855f0c9a 0x258c38b87230dde)) (w 0xb9633189770e26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1835103),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1106015),(14,11677712430),(15,846853145309238579751365017670),(17,1753174),(19,626472924476817976968210743453),(22,11585690271164783804463),(29,76473745663674070997852354),(30,15975601026243404103727),(32,74962256289163979581562974),(37,2072819),(38,38689869460746878073782314),(40,9335174032858675609781),(43,1108018561925185702),(45,96768768655499),(51,508958438966288416),(52,15100747918),(54,41875550224947326493763114630095437962),(55,544755279439118145865691332752),(58,931042135182645058132356423741),(59,2072669),(76,1053956124003352711),(79,1108018561589567657),(80,174244678789996060053283845941241044934670),(83,2776777650957804251769221357405535536626794525),(88,76473745677194217406267558),(90,75264044999739153810210976),(92,21270183533375360128731592733323919392),(93,777460802746696891626716217384),(94,8929021365028345757808),(95,66498742218954119836795020),(96,16979828890),(103,121508115734677),(107,15237573616967099367471),(114,118207634554904),(115,4722789852024097996817),(125,75264044977214008176410719),(127,74961886921933642158317662),(131,4990007613048362311780427174641798),(132,614088687900872197106937569428),(136,1049465171377447046),(140,11806492734449621663761),(146,927821796849270862),(148,132506655146153),(151,123709018054801),(154,873794545783070858),(155,63143441566239147381290741053162201190),(156,707149264204210315),(157,8412728728487013326993),(164,1139548159443640499),(166,4464548966684519170080),(178,4036603679599397980529884248872991224387403810),(185,34458075442046894512341010),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(196,58491143595836943550005854831098126368),(202,107214464712872),(206,1324083581899038726),(207,13429788193594314154028),(208,132502896591017),(214,9076838540035648512135),(216,74357867166360451113402536),(217,307042983687456028022492430370),(220,2015467),(225,139104530219189),(226,128655277023401),(228,128104850071694),(232,127008761127081),(233,1139536063473664154),(234,3947873474142919671822),(240,10994736874783114616842),(244,563012082136899616),(245,128654404575370),(246,128654538793098),(254,1026919682966642856),(255,123708548259985),(256,1540348726613663766),(258,1121528813870096557),(263,124806650757288),(265,22656018696997705212215542336905138550117740437536),(266,51680335159311),(289,788225053955334286),(291,96218610016398),(294,91282533141757310112301070),(295,38689205287875036433350678),(297,131953275027600),(298,1802379),(303,74957828291418468139728920),(307,133052988022930),(316,1080977169931051089),(321,9187586561222571794598),(322,5132063721132041249219137427275970),(328,42041906585667374903234593635350020248),(329,11806492698715896414225),(339,1026919682631098536),(343,1008923428546789520),(355,38690090848697360352673840),(364,15089999657227509891106),(365,1630361895557636173),(367,16980582635),(368,76473782548136324712734877),(370,2810231495336859317013297242256051576523972700),(371,16913268865),(375,15503908999),(390,15772475607),(402,137455464128626),(406,1089970077414260850),(409,9187586561223712907414),(410,15089945614031377539106),(411,297140974714950986839901093940),(412,9335178530961013186717),(413,9298244509318174744777),(414,1035945575865450695),(415,963883583378350214),(416,1035947225669755014),(417,8486466158589753491650),(418,1035945575865442438),(419,68725785362464),(421,38688541083473598684069905),(425,12322848430735546228806),(428,13577312604388260962351),(436,454634856505791655805331191643960242651202),(445,8265136755452319170704),(449,133606435250346),(453,34156139337732942140399648),(460,114363101986887),(481,8892366589103936233606),(482,16309305491),(488,97866601668647),(491,133056410615977),(493,1693423836756484184),(497,6491118863306735411358110329339918),(498,9187586566722344911032),(499,2015475),(503,921139219441970303187357696050),(511,8634085096041432768608),(514,14430101639),(515,135255501365443),(516,1108018560985383047),(517,74962256289211264353820767),(528,122408203798455938494070850),(532,13960339527),(540,12987016787981905813536),(541,2434136767347830231678982132613144),(548,9187505488733838868674),(549,8412692696941886718105),(553,127005338452110),(557,810742502202146832),(560,614092616688573660393064562838),(575,9335174032858675847352),(580,1990795),(581,1026942224498704541),(582,85771571437601),(583,5132063720829625326864846963671234),(585,76473524289237686672859340),(587,9335079445721964413122),(588,75264044999732556069077149),(590,9335079443521531822237),(591,13208332681419566997542),(593,16510378070),(594,12987052816778052313120),(596,8855491110951476633678),(598,1053938531213361290),(600,5111783788617652277633343510962343),(601,1121531559494459481),(606,72846488503903778604712080),(616,194620672491619),(617,1990871),(618,810742502202245148),(620,15705358563),(621,2072733),(622,16242262243),(633,5132068666239158297670816255901728),(638,1080962878159519856),(640,1085495065357689003),(645,53332622573597),(652,13892763787),(655,4237315833064303522959802078134545244209348674),(656,297137347494716228791800496162),(657,891425031574052344718489354278),(659,594245071879327059109264850984),(660,9298244509318241558704),(662,1117021358501781547),(665,91282533384915406173888526),(666,76473745650164369412497576),(667,1117020816129196200),(668,74962477695182193261084838),(670,609136323207178033428004700354),(673,1080992560945946667),(679,138004951490731),(681,15200680128819680215100),(682,129758144544938),(683,109412398879118454434881583),(684,129758144512170),(693,277331515939561726010775109666),(694,307042076882487431396084695084),(695,1080947480969617441),(698,8855473044873370263623),(699,9150512885652569923662),(700,58491062362195244701993486051009331232),(704,1026919682631073959),(705,1139547611432943797),(706,1135037413930541228),(707,1135039063399170220),(713,9298275989428407902297),(717,135254427492499),(722,9298275991627162722397),(727,138554573152482),(733,1878064824006098994),(735,9298086840441269624910),(746,549957784193497929607120731413282958934050),(747,2329664114369027575345126066646164347344324452781081772061),(748,136904701575337),(749,16712032487),(750,13724918087124272185396),(751,9298122867041077305433),(752,8486186877131357364311),(754,15839617250),(755,626472924476817994559859818664),(756,9298280544713001541833),(757,1035946125621133462),(761,38689795628729638756933664),(762,14765236363),(763,5111766435693264153259062161948704),(764,1135041812513923252),(765,927824546165243999),(786,626473226929692370600772370637),(787,8929151952371149709393),(788,75567051298961999470731414),(803,307039356319737415769300418588),(812,172626144370714),(818,28455207006),(831,14351864145614343323654),(832,1035945575932084358),(833,14499438098204019736582),(834,14315123789751604543522),(835,38690238400125901490880541),(836,113810192146577),(837,15089887040847405711394),(838,34230704117336984243100780566946381856),(839,9224480055968939597971),(840,3023169),(841,3547451),(842,113810192121991),(844,3514641),(845,83572548182049),(846,1108012517295931590),(847,14499591230488700059682),(848,14647165183078376472610),(849,4722911475605470642232),(850,797232803033186448),(851,38690090848697360352739384),(852,3186983),(854,8892357580805304344770),(856,9224335920434529747039),(859,134706416214162),(860,38689795660254835544285201),(861,3547439),(862,14429667470),(863,10067533966),(864,3350841),(865,2048093),(866,16242229475),(867,76171514204273412018733236),(868,2048249),(869,38690238436166247341867100),(870,14020088512500852293692),(871,80273610948675),(874,41210936227062725689393208240181215264),(877,3547457),(878,3187043),(879,1035951623716331725),(880,28992077918),(881,75566534713549145121046662),(882,1085491219751239825),(883,14942313105852063088706),(884,15052993570294320398402),(885,1441218407722090521),(886,76169927396920719559073873),(887,1035908187906162790),(888,9298248997517256466510),(889,8855401009271242760281),(890,3023183),(893,3481935),(894,3514703),(896,3187027),(897,1925213),(898,1089951383434608754),(899,316941969755201819257287737366),(900,3449175),(902,3514711),(903,8855328947281171587153),(904,111838108835827811588161620),(905,1080944184179867760),(906,702641815480746012),(907,1116972981198831736),(909,8634085150470546735193),(910,113810192179339),(912,132505581248713),(913,1053922586415644778),(915,125903880405126),(918,282280554021248162594078130194),(920,3449191),(921,8486466158036507517062),(924,1108012517094400166),(925,7895909108658951888924),(927,2974017),(928,3416427),(929,3481963),(930,8965991419316360421514),(931,9076838522443999101066),(934,136355079839911),(936,133605831139445),(937,10738606215),(938,1053938531213467790),(939,132505043869835),(940,130875296600089032596521007),(941,16778477661),(942,1116977929001156728),(943,3449203),(944,2596428235151942711924782415609888),(946,14429675654),(949,4612194984016132948048),(950,1925340),(951,1035945575932059782),(952,175930249510960),(953,5111781311226121239412233716990152),(955,9187586561773535141945),(956,4612231017210527318076),(958,8486470645694491443334),(960,132505044328646),(961,118208238600337),(962,4722929496601989464156),(963,28186771550),(964,41210936217133817416515543696430268472),(965,28723642462),(966,37783396497502685851615326),(970,9150512881256066572303),(971,8929151952371149299727),(987,684627416971264024),(1003,1026919683100868776),(1004,76472970819351584230146242),(1018,4462655056206179551408873255616652),(1019,10134568984),(1022,1441222253261094941),(1023,10335969295),(1025,10537345171),(1026,127558852821167),(1027,1126029114626662539),(1029,121506236194840),(1031,2454431560583041301546289728946210),(1033,11585663297954659401788),(1034,1441222252724199441),(1036,5756041752418271895585),(1038,4612194984015461744688),(1040,135252279476263),(1041,38687840053155602192711712),(1042,1135006073687965820),(1045,76473745596118426715701408),(1046,12322888959833724805134),(1047,131954482659440),(1048,1657386792259280913),(1049,13577744960948678787120),(1050,135254427492547),(1051,127008090284239),(1052,2961588370577343138544013332316192),(1059,9187573052624927580329),(1088,10537279627),(1089,136904768397462),(1092,1085491218744606873),(1106,1035926881885814886),(1131,8264925050529462878257),(1132,13429788191944845393964),(1133,95667176218673),(1134,1441214006924009504),(1135,196819561537603),(1136,129207784292490),(1137,1026942225639678146),(1138,13893181582),(1139,2072671),(1140,9150621011627119288416),(1141,927825092498087960),(1142,16576823382),(1143,9150666047626010296409),(1144,614092617278932528298211352774),(1145,3449209),(1146,3088705),(1147,1855553418979311648),(1148,3383599),(1149,13872496542763753201752),(1150,27717009502),(1151,74357424381469331476250818),(1152,4722911482202540408888),(1153,4722803383716721328160),(1154,4722803383716452892704),(1156,3383611),(1157,16711803015),(1158,3481959),(1159,38689869460746878073749542),(1160,4464634545523806421080),(1161,1089954680828477497),(1162,614092617278932528298211213510),(1163,13577348635934797389872),(1164,623996742093032377854448730280),(1165,113812540940383),(1166,2515288693821595256373964144181282),(1167,1661854653933240358),(1168,9187564041576979701936),(1169,131951865233469),(1170,135251876823079),(1171,113810192146567),(1172,113811266068646),(1173,113811198787731),(1174,1360145914559586318),(1175,911162559004888571988586995760),(1176,1117005965339385943),(1177,7637848342013284106256),(1178,123706803404945),(1179,1117010369157464159),(1180,576512433376804890),(1181,135252279558291),(1182,132506722082992),(1183,29319919527920163138961440),(1184,1925274),(1185,2023578),(1186,277331515939597768003812868140),(1187,8892326058356624605360),(1188,2629947),(1189,100949106403997718168084494),(1190,1040438178899951791),(1191,9335178538109584171186),(1192,106664104747146),(1193,7626810005901695470844333410418766),(1194,135252279517331),(1195,1085491219751624864),(1196,16779108567),(1197,118208238665881),(1198,15200693644017212915800),(1199,10738679961),(1200,113811198836890),(1201,963850593868234838),(1202,1067478468093370536),(1203,9297816617319285096494),(1204,3514721),(1205,2892097),(1206,38689574101142276510318606),(1207,1085491219751575712),(1208,9150693052730697662598),(1209,3416379),(1210,2072807),(1211,1134987379708313724),(1212,1008886590141939808),(1213,9150593952648576835612),(1214,1085491220020134095),(1215,76472970819351584162988192),(1216,127008023118031),(1217,76472970819346635487969433),(1219,133606300901577),(1220,16980385946),(1221,3481903),(1222,38687840053155601924227086),(1223,1126029114626916490),(1224,6774919088359350094986369808326673),(1225,9187586566722344992934),(1226,2535581007247608269365023139553294),(1227,1008884938055467054),(1228,10738581531),(1229,130875296600063193267953706),(1230,8412728724089973891266),(1231,64080595611984007657504902),(1232,176475643133978),(1233,1121523315976560841),(1234,14429716537),(1236,118209849475222),(1237,8634085101539662078048),(1238,139105000005852),(1239,16980590817),(1240,2072801),(1241,136905574113449),(1242,26599578134329822517215302),(1243,1108012513872961686),(1244,1139536064882999490),(1245,3416445),(1246,8301953677456122576942),(1247,8855491076861515391019),(1248,963869287847886934),(1249,14315123807345938333762),(1250,139105000005820),(1252,87971467567251),(1253,1139547611231617208),(1254,1126035163082170546),(1255,2892079),(1256,316941969755170293510409076768),(1258,96217603424395),(1259,135254360219798),(1260,113811198787734),(1261,2072822),(1262,1040438178899820682),(1263,1094504467595583658),(1264,10738647187),(1265,113809252540462),(1266,2150183021712667094620374800023562),(1267,74961702814824861019668632),(1268,596757225045801650684908077250),(1269,1139547611231748312),(1270,1414189110893363247),(1271,16644833409),(1272,2329668603827925542803029412029136331589442111276283396130),(1273,114363102257291),(1274,16912711741),(1275,576512433376854048),(1276,5030631860934444735308793803636880),(1277,126454307012669),(1278,133051376877629),(1280,135255433961638),(1281,13208413754460270542886),(1283,9334975834338937225364),(1284,41210631956251515882292979604198146182),(1285,136905708314808),(1286,126458267287736),(1287,3481969),(1288,316949224232501754411876810784),(1289,1135039063399211180),(1291,10537320590),(1292,3383659),(1293,11585118287070046167066),(1294,135804719399008),(1295,72846193360509894789431449),(1297,871548477895258300936769241117),(1298,343044839668662557996581051107654546882602),(1299,12323366350190788861966),(1300,833263249520951440),(1301,86321998798998),(1302,609139950242958847791714320518),(1303,138554572284028),(1305,118211392954503),(1306,1135044560084959436),(1307,13577312604388730871887),(1308,2048147),(1309,100949475365900790123339790),(1310,131953073455153),(1311,16980533479),(1312,1035945575932354699),(1313,4722848419710847303727),(1314,1855553419247812640),(1316,1139543212648267957),(1317,131951059410991),(1318,8892357587952331268290),(1319,2089335797133173826439968242941962),(1320,68725785378858),(1321,3416435),(1322,1360145914492403726),(1323,137454725906606),(1324,6774938895399978805198602399047727),(1325,136905774481494),(1326,135797740027990),(1328,4990044759713571380216788923285672),(1329,5111761502067658492340041916088334),(1330,135804049023115),(1331,1107992173310427274),(1332,10738704399),(1333,123155705282656),(1334,113811266068615),(1335,128654740119690),(1336,139103322112160),(1337,139105000005857),(1338,1441220603389673489),(1339,9150666051479267565736),(1340,8855121769051915493463),(1341,96218006077575),(1342,1085495068646301872),(1343,96218006102151),(1344,8356979229929166895294285649412144),(1345,75264044999737504878420162),(1346,2072730),(1347,9261387053816065310918),(1348,10738671763),(1350,8412526042313250930856),(1351,1108012514275623087),(1353,1108018560381403282),(1354,1802267),(1355,576512433376870426),(1356,623997648787383576931224756418),(1357,14020088508102268911676),(1358,76473782525637019884339388),(1359,9076671883759624347794),(1360,135254359990407),(1361,1990810),(1362,13577366650333239574576),(1363,9076811515691722350742),(1364,1108009217820934294),(1365,127008023109774),(1366,8412728729038313029826),(1367,13960339631),(1368,37783101295544413486030865),(1369,1053939081573400742),(1370,1080963428250878096),(1371,74962293209726508034818248),(1372,8412728726839155589314),(1374,123709823778973),(1375,9187505493132288139458),(1376,9187505493132019597506),(1378,2023644),(1379,623997044508990752148858536148),(1380,1026944424931295426),(1381,135254360268950),(1382,1990876),(1383,13208620921142909927527),(1384,873790147669377158),(1385,9298244509318241714380),(1386,129204361674891),(1387,114363102445713),(1388,13893157039),(1389,132506252337350),(1390,76473782561672416254984396),(1391,9076834010047607652486),(1392,9076834007847644848262),(1393,76171514222288910174322900),(1395,7158129430351393734795),(1396,10067493003),(1397,1058442681200550027),(1398,125908444364895),(1399,7896134285344537362527),(1400,123709823721632),(1401,113652604392412726822567977),(1402,1053959974374162527),(1403,963883579619401744),(1404,963883581632667694),(1405,1080981572138434655),(1406,123705394077835),(1408,9298244509318241452204),(1409,977398780709625990),(1410,106389641527148872540094481),(1411,133605160050838),(1412,137454054252698),(1413,36574175471422334178689049),(1414,1121531563521802409),(1415,8154384215269987958920),(1416,1121528814205984976),(1417,9076825006146753724563),(1418,4612231017210527285304),(1419,4722803383716721393696),(1420,39881505204134218898388170430679998496),(1421,1121531562246725782),(1422,1139548161054572717),(1423,1441220603993653277),(1424,13356005721448725102666),(1425,1121528813870252208),(1426,1121530463808970936),(1427,8412728726838417309849),(1428,132505110650929),(1429,931027632500442595834974175257),(1430,76171219020335037466517712),(1431,72846193360509895997669536),(1432,5608467799828595679289),(1433,788210208736026657),(1434,623997044508990752148858577112),(1437,139103993348301),(1438,96217536315537),(1439,13960339601),(1440,13577312604388663763017),(1441,10738704526),(1442,10537279630),(1443,1121520017039089872),(1444,16711876823),(1445,8892204438074592379026),(1446,86321998749841),(1447,82471493050457),(1448,27918336094),(1449,38690238350587407785787421),(1450,15200693646216236204092),(1451,11745362059),(1452,75264709168105747360973009),(1453,123709823844505),(1454,13208918158718316372038),(1455,576512432705716250),(1456,10335928353),(1457,544757697290793403921059741836),(1460,13960339591),(1461,609136625549358438623475253442),(1463,132506252337287),(1464,9076834013346411167912),(1465,1990887),(1466,13208413754460270772294),(1468,136904701657257),(1469,1126036812349587637),(1470,609136625549358436973670891714),(1471,1121530463808970968),(1472,1139547611231781084),(1473,10738606219),(1475,9224493558521417900226),(1476,698140964698685464),(1477,1080952430986657816),(1480,1135041812513890484),(1481,9298285049412409254083),(1482,72846193360509896198996128),(1483,7302553858654636807934968194465862),(1484,810743601982406702),(1485,1108018561589608614),(1487,16779256039),(1488,87971333324939),(1489,10738647179),(1490,4464634531777024884761),(1493,10738671758),(1494,74357461319992925412966534),(1495,15772426445),(1497,15234949258),(1498,16309379303),(1499,123708816728209),(1501,36574175471422334782791712),(1502,1108004270019059913),(1503,16308961427),(1504,114852675792886373519163437),(1505,113810192122001),(1507,1441222257891803168),(1508,132505111232621),(1509,616566986015765833424005963970),(1510,76473745632148872733720770),(1511,135251071598739),(1512,2434166482744992868098160277864488),(1513,2048231),(1515,2271889873848535090615370251567138),(1517,136904768684216),(1518,13892845703),(1519,1990891),(1521,16779256051),(1523,2048139),(1524,16242237575),(1525,16510550231),(1526,37783396497488936855379993),(1528,5050929130654898388132754884198594),(1529,1085496714625130601),(1531,74962293209725405033259175),(1533,132506990485680),(1534,1013430876330262673),(1536,2072796),(1537,139104396075234),(1538,623997044361412295409798979800),(1539,16778502237),(1541,76171514222288910778302665),(1542,139103322177744),(1543,175930249445408),(1544,139104932921525),(1547,4722888963654916227154),(1549,2040051),(1550,113809990828177),(1551,4612122919274195320861),(1552,135254359851097),(1553,9076892588182670459046),(1554,873792346357121158),(1557,1035947225669828815),(1559,14020102025498287898653),(1560,9187564044322335940742),(1562,2535600816102142132265419658395682),(1564,4612194984014521827345),(1565,1441220608355901472),(1566,14020966716625668972576),(1567,14315123789751940145186),(1569,8412728729037172129949),(1570,13429788193594314203180),(1571,1441222253059768345),(1572,14905419600110645796898),(1575,1085463729074946190),(1576,10268860558),(1578,1802387),(1579,1139544862318485724),(1580,9076883580981872033963),(1581,16980558059),(1582,123705595478158),(1584,932341891634348177),(1586,873796744135131270),(1587,101716571013289),(1588,14429716627),(1590,9076834030390720249999),(1591,9076834030390720249990),(1593,113260167282749),(1595,135253755658318),(1596,7158124910807975280774),(1597,127005942472854),(1598,13893132463),(1599,8265082711149895884847),(1601,10268844167),(1602,118208238690451),(1603,788225053686874250),(1605,74357867166354951541768326),(1606,9335169526511208620205),(1608,135255299653752),(1609,118209245298823),(1611,4722789847626051567654),(1613,11142189231282564939793),(1614,74357867166354951541768335),(1615,123705327009934),(1616,1108012517093924999),(1618,118211325583495),(1619,64987363615028297283526794),(1622,14497276054),(1623,1139543212648366256),(1624,8301958174457740894356),(1625,96217066496016),(1626,118207299010694),(1627,118209446797447),(1628,118207299068047),(1629,62266099870727869073277062),(1630,9150512881256066981969),(1631,1139547611231781052),(1633,8412728724089973784721),(1634,96768768532615),(1635,75264709168105197135134887),(1636,137453718708363),(1639,13577348635934797389871),(1640,1121528814205984944),(1641,72846193360509896266252482),(1642,136904768684201),(1644,1117024664621359272),(1645,131957033476281),(1646,1630362445917470767),(1649,114363102257297),(1650,123708951093393),(1651,135799887282200),(1652,1117024664621293736),(1653,74959009283906837427200087),(1654,1310867),(1655,9076671883757678051462),(1656,1008923974476701785),(1657,1117015863091470423),(1658,14497276051),(1659,75264524651118266733535426),(1660,14765269135),(1661,1080981022584717456),(1662,106663836344454),(1663,873790146998288518),(1664,1117015867252736089),(1665,7896134288640320413774),(1666,1108020210857058470),(1667,675620217716523094),(1668,15101173914),(1669,74357535124984718876590274),(1671,8929233021562488823895),(1673,1126036812349587634),(1675,6457112607209724887118),(1676,8412728729038313152706),(1677,13892845707),(1678,1008925627905581208),(1679,139104933011682),(1680,576512432571416605),(1681,100949106403997718168330257),(1684,792729753094463643),(1685,13208386729564038815782),(1686,9298086833846011830353),(1688,1067481766359851174),(1689,135800894472334),(1690,1035946125620830342),(1691,9076901599227061387406),(1692,16175112368),(1693,135805458464938),(1694,9298194954321929101383),(1696,10738704531),(1697,9150675058121249792105),(1698,135256239030419),(1699,2040043),(1700,2072825),(1701,126458267287686),(1703,135251876954259),(1704,9298276032309361516649),(1705,87971467477131),(1706,96218006134923),(1707,1108011966600429702),(1708,1139536063473336459),(1709,9076888084033354653894),(1710,9076671883759624274058),(1711,873794545111908490),(1713,8265069165717538734161),(1715,135805525647586),(1716,4624869764775942602002249773301894),(1717,1035945575932084363),(1718,1107999320136081546),(1719,128658095628442),(1720,10335969422),(1722,9298249001915302977622),(1723,75869024490445824696434863),(1724,243),(1727,1058442681200779430),(1728,118209849475225),(1729,68917073748281861346967709),(1730,911162559004888579685101207569),(1731,76171477310752275358351477),(1732,8929151952371149840465),(1734,13960339651),(1735,113643749955257346237980728),(1737,132502896590993),(1738,18777373921608059924081185396179214370),(1739,135252279419015),(1740,1121531561172869304),(1743,118209849475219),(1744,1108012514275639471),(1745,127008022921391),(1746,136904432885932),(1747,139104597278908),(1749,1053941280395296874),(1751,927840490828922958),(1752,1107986675550961811),(1755,76472970819351583693226144),(1758,73148276912643758413807648),(1759,8633868956249298886791),(1763,10738679943),(1764,11806492730052850343968),(1765,75264709082511512360452249),(1766,9261387045017488916633),(1767,136905708314840),(1768,11807051242930184847408),(1772,9076671883759691620518),(1777,122408351372412926619615298),(1780,96768768483371),(1781,2434178864865948503441732438204450),(1783,123315045737123898500644930),(1784,1107986675483852915),(1787,63145794043468081231188187460934246448),(1789,50180425894263872336332128754988285986),(1792,127005942472857),(1793,96218006110353),(1794,96768768483367),(1797,1914089222441812010),(1798,74357461319992925412966543),(1799,10537353369),(1800,1286297),(1804,1053938531213328519),(1806,9187586568371209437337),(1809,68917073725751215135105169),(1812,226507784388656),(1816,1441249196128043040),(1817,96218006134929),(1822,75264524628598618993475744),(1824,1139547611231649980),(1827,1139547609687883957),(1828,8892357587952935248066),(1830,1360165705768886310),(1831,616566985757479877998930313376),(1834,4125806661722910743014263376384913609589063714),(1836,1139543212648169648),(1837,132506252443793),(1839,123709823778905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab42fb89f512d9 0xb922fbc6630856 0x16bc00d8a3917ce 0x11bc6bc86c511ce) (w 0x17dc41e464d8816 0x202c51e86d50426 0x33b40a281610046 0x22c04d82e501c6)) (q (w 0x199c34080710122 0x102c23784870c9a 0x1b1400d80050b5e 0x119a109c8e71af2) (w 0x341c09e8cf5097e 0x100c07687650a32 0x84e00d80050426 0x6c172c25515dd))) (q (q (w 0x1a3443e440b8426 0x2822fbc4a710ea 0x21b43e085111aea 0x9042fb8887111e) (w 0x5840b1807115ee 0x4746768143028a 0x35e4002866301c6 0x2861098afb11ce)) (q (w 0x51412085f70045 0x2bec0a1813f01b6 0x1408f8afd15ee 0x84c00d80a115de) (w 0x4dc6c289528bef 0x2bd457d8663144a 0x26ec479874f126e 0x24b435986b511f2)))) (q (q (q (w 0x322c57a80db03be 0x2be43338643046e 0x17dc038808f08da 0x47c57e848715ee) (w 0x2bec0508aef0816 0x239c6bc801b000a 0x6c1098d4b0426 0x13540538b988143)) (q (w 0x2b040a2815d026a 0x3ec0c281870306 0x1c9c00286031236 0x345c54940a78036) (w 0x133c36f80a71916 0x1c4c39186ef0e0a 0x239c6bc801b12ee 0x28430181b9070e))) (q (q (w 0x29e00d876f000a 0x30bc4f180d70ee9 0x1c542af84cf0d02 0x1c4c39186ef0e0a) (w 0x11bc0dc866312ee 0x29c3b78005090e 0x180c4738d790036 0x28642ab40a78142)) (q (w 0xcb44528b991b56 0xbec03686d1104a 0x28f415082b90dbe 0x98403886c714c6) (w 0x5740b181ed04a6 0x24ac56f8143028a 0x3c071811d19da 0x35e400d8663014e))))) (q (q (q (q (w 0x28430181b911ce 0x33d4683406d800a 0x100c07684450a32 0x28400d800500da) (w 0x29e2f483dc80db 0x21fc3ef84a90d0d 0x5140118241094e 0x1314265846f090e)) (q (w 0x2b045f38643014e 0x47c57e8af71a12 0x143318aef0026 0x175a053cafb15da) (w 0x15142ca81db0a2a 0xee450c89bb141e 0x30e436886d30dae 0x1f7c26784a9181e))) (q (q (w 0x200443a887b10fe 0x2bd425388711082 0x90433186430046 0x58c57b846d15f6) (w 0x474676814502ba 0x239c6bc801b014e 0x1b400280a10c06 0x284301806d1aae)) (q (w 0x13ac3b9406d8036 0x4cc23440a195a6 0x25f42648341073a 0xf1c00d863d090a) (w 0x1e02053c06d000a 0x6c59680a10222 0x1b24615897d0dbe 0x1b400283c7014e)))) (q (q (q (w 0x1b141e1898e81af 0x2b4c27580d681f7 0x6c3348a6501f6 0x146bc86df078e) (w 0xe5a06bc0a700da 0x35c3218ad30222 0xf1c00d86df014e 0x2aa2053c06d000a)) (q (w 0x3b4002801b0eca 0x29e05380d78c1e 0x3ee27584ed0b45 0x119425f8ced0d61) (w 0x44605380050036 0x1efc3ef85d117d9 0x129c43d887f10fa 0x5140b0815d0046))) (q (q (w 0xd7c0504137800a 0x4dc2648483165a 0x28620e8aed000a 0x6c109cc5515dd) (w 0x47c6844253814e 0x129c421832104a6 0x113c22a8aed0046 0x35e408886430142)) (q (w 0x1403680a711ce 0x33b400985fa84a7 0x118c25f8aad027a 0x190c050845504a6) (w 0x1b44738d790222 0x2860538aed000a 0x4dc011842b1261 0xd9466a80428223)))))) (q (q (q (q (q (w 0x5c57740438a5e 0x35e408841378026 0x58c40583210086 0x1214241848102c2) (w 0x1b405084c50996 0x4dc5768345000a 0xb92021c01b014e 0x23aa050c4c319da)) (q (w 0x140b080230222 0x94e2408c008223 0x95400284810425 0x4dc0218a4d0902) (w 0x14036801b15da 0x6c6ab4043814e 0x10e05380430c1e 0xe6a036c69d11e1))) (q (q (w 0x29e00284c919f2 0x1f9c46d82d71329 0x26f445688b71152 0x22c18383310642) (w 0x2abc1cd839700e2 0x18344ed86630372 0x1204241846f0086 0x2452109c005090e)) (q (w 0x18344b8830f060e 0x2b6a130c17d0e4e 0x2f4c07d8a99060e 0x144ed80a70426) (w 0xe6a053c0430c1a 0xb3c41142138122 0x6ac3ef8af903be 0x2bd45d684a7032e)))) (q (q (q (w 0xf9c32184dd0046 0x58c57b82410cd2 0x198c264814502ba 0x6c021860d000a) (w 0x1b2172c0a715f6 0x137408884cb1606 0x183433483e70c86 0x6c05384850086)) (q (w 0x2b1a036c2e5000a 0x1b422a852b1af2 0x121424184810642 0x10c306800505ca) (w 0x6c053813715da 0x2dac618811080db 0x35dc26284c9175a 0xf9c3218a9909ba))) (q (q (w 0x4dc0368bd313b6 0x6c00280a715da 0x119a036c0430c1a 0x2a9c00d806d0eca) (w 0x140768765027a 0x1b4021860d0036 0x29e48f8aa480db 0x1b400d80a10009)) (q (w 0x2ac443f40a181ae 0x14942538afb0fbe 0x2df457b80230a1e 0x13740ae81630bd2) (w 0x18f432184c70222 0xe84021860d000a 0x35c00d813700da 0x356a050c4650142))))) (q (q (q (q (w 0xd5408f846d0c86 0x33b41908aef06ba 0x28426084830902 0x6c0028aed026e) (w 0x35c03680430c1a 0x44612a899e8143 0x2b4414c8cdb0a0d 0x2454504839504ce)) (q (w 0x44418f8451089e 0xf1c06b860d0036 0x2841de83c10086 0x130c676864309ba) (w 0x29a06bc00500da 0x640cb823703be 0x21ac417882910b6 0x35c0098a0118fa))) (q (q (w 0xe8400d84c319da 0x1b400283c9078e 0x10c050860d13b6 0x7441eb40a78c86) (w 0x1c8c41c897681af 0xe8400d82550e26 0x276c03683c9078e 0x190c02180a10c1a)) (q (w 0x1405384c7028a 0x10c306866918aa 0x246c048899e814f 0x2f4c231813d027e) (w 0x29c260848119da 0xef41e080430036 0x35e4002806d0142 0x6e0628466800b)))) (q (q (q (w 0x2672021cbaf1571 0x1b61e383bd0926 0x1aa050c13108cd 0x52c3c7406b80aa) (w 0x44606e8b3c814f 0x4de0a381510f21 0x1f32053c0a70f65 0x14e20e8c7ab02a2)) (q (w 0x1b8a11bc1770306 0x14945b5425582fa 0xd066c6834285cb 0x4fa1a2c1171611) (w 0x190c5f3435d900e 0xd9631d89ae86bf 0x169a053c137014d 0x55c3ce41379a62))) (q (q (w 0x55c3d4439590de 0xef60aa87ca8773 0xf06621815d12dd 0x1e821dcc3b91131) (w 0xf5e34d87c302a2 0x226a205c53119a9 0x144441844699356 0x129e1168d388927)) (q (w 0x1a121dec3bd1131 0x8d417a4507854a 0x17de22184968aaf 0x23522b7c3ab0add) (w 0x1eda2fdc6710cee 0x68c141464d9102 0xa0e23488a08347 0x132a234c671145d))))))) (q (q (q (q (q (q (w 0x179a331c3d502c6 0x1bc443e45e7841e 0x1036002840c8d0f 0x12da25dc0050975) (w 0x1425c44b7800a 0x12d600284b48973 0x104a208c0050821 0x142074413800a)) (q (w 0xe3e002838e881f 0xe321c8c0050721 0x141c9438d800a 0x1a360028b168727) (w 0x2c1234dc005127d 0x1458a469d800a 0x1ace00288fc8d63 0x1e3235ac0051201))) (q (q (w 0x1437046d3800a 0x1b5e00287868dab 0x1e2a36fc00516a1 0x1433246e1800a) (w 0x1b8e0028b5e8ccb 0xd4a00fc005003d 0x141b44353800a 0x76002801c86d3)) (q (w 0x24121a3c005068d 0x1452846f1800a 0x1da60028c1e8e4f 0x243a3b5c0050ed5) (w 0x1460b4773800a 0x1e1e0028d208f03 0x24423c5c0051205 0x143c2478d800a)))) (q (q (q (w 0x1de600287788f0b 0x5323e0c005152d 0x14521414d800a 0x202e002881c900f) (w 0x27da0f4c00503d1 0x14026481d800a 0x208e0028c96809b 0x24e210ac0050429)) (q (w 0x142bc4829800a 0x142e002850a8af3 0x1a9a033c00500cd 0x1436546a7800a) (w 0x1ae600286b88d97 0x288a3c4c0050f11 0x14351482f800a 0x20e60028b528d47))) (q (q (w 0x1d82100c0050401 0x1405c4761800a 0x3fe00280fe8173 0x102073c00501cd) (w 0x142f94041800a 0x20f60028a108be7 0x13ca163c005058d 0x19c44694005800a)) (q (w 0xe04588834289e7 0x21b622a8c0c907f 0x1f6645888630fb1 0x1f64560863d0c49) (w 0x218c458886d092e 0x89c00e462589e6 0x21b603880790fb3 0x17b45628b591799))))) (q (q (q (q (w 0x113c1e683d3092e 0x189443188b1149a 0xc242e244f389e6 0x223e38684108c4b) (w 0x30aa473c6711121 0x1aa475c445078e 0xe1405582070246 0x19c43e9406b8b4e)) (q (w 0x48e33888c08157 0x21aa1c2c671116d 0x1e43d848f18ce2 0x21fa47ec67110fe) (w 0x306c27949018ce2 0xbce4fa82f289e7 0x1ec2481c6711191 0x2b2426249058ce2))) (q (q (w 0x243e2618630920f 0x1ba231bcbcb0c6d 0x2562488c42f086a 0x2b24263491b8c7a) (w 0x8b44a6801c923f 0xbe46e482f70542 0x31ec01a833e9263 0x176415c81a308aa)) (q (w 0xcfe02c89dc806b 0x234a2ecc9470995 0xddc2cb4937981e 0xec438c874f0972) (w 0x24fe0f7832c9273 0x1fba4a6c7650d79 0x105a4a9c8d305ba 0x9043d649598c56)))) (q (q (q (w 0x2616106812c92db 0x265615a8d051649 0x2c8a4d3c1b7042d 0x2362104cb110412) (w 0x148246cc1df181e 0x269c6fd45218382 0x27745d0895e934f 0x1aec1f149ab82be)) (q (w 0x113420b43e38db6 0x26f60898704889b 0x4e464189c7827a 0x53c3f781570f5a) (w 0x4e60a281550f9e 0x35406c88810e09 0x1f3c3f787ad0272 0x4e60aa814f02ae))) (q (q (w 0x1c124e9c46f0be9 0x21ea06cc0d901aa 0x23c62749e3872e 0x131c067810093ef) (w 0x40624387ee819f 0x1eb409c889d0296 0x28160a28b8313ff 0x278606c89e10e09)) (q (w 0x5144ff8c83140a 0x218c458813b13ff 0x1b7a502c139113a 0x3c5734a099376) (w 0x49c07c813c9423 0x1eb40a587ef06fe 0x218c4588b27140a 0x22744ff8145098e)))))) (q (q (q (q (q (w 0x22740a284c90272 0x1fbc08b89ff0272 0x3e650287ad0296 0xcc11181d71051) (w 0x380c062810b0e0a 0x22740a28089126a 0x1f3c0a887ad0272 0xbb4178822d01f2)) (q (w 0x396c4a383c08067 0x20ec11a88cb07b2 0x218c458822d0066 0x5443d68139113a) (w 0x3e43e781470fde 0x19c43598e288067 0x1264111c8d1055a 0x218c45884951986))) (q (q (w 0x1eb409c889d028a 0x1f3c0a387ef02a2 0x2b0411142f181f2 0x218c45882f1098e) (w 0x4e444e8bb7028a 0x51c3f781510f5a 0x1982111c0f90f9e 0xbd42cb82c90aba)) (q (w 0x1acc15686d10e9e 0xfe4560867b11a2 0x131c46583a11986 0x234c24d8e5b0992) (w 0x51443188b10446 0x1eb409c889d176e 0x1f3c0a387ef02a2 0x402019c03301f2)))) (q (q (q (w 0x227407c87cf028e 0x45409341018272 0x330c1fd803300c2 0x1fbc71181010992) (w 0x1f3c0a881470f5a 0x51409c889d01f2 0x1b8a019c8631162 0x7dc345406183be)) (q (w 0x406306850c81f3 0xf1c10441278356 0x2f2c26e8b6a8273 0x57424c42238bfe) (w 0x17ec4788ac1079a 0xbc61738469070a 0x944317818b1721 0x4e459185ff1452))) (q (q (w 0x396c1a18aaf0a4a 0x111427985ad097e 0x23c456083cd08aa 0x11a417383850bf6) (w 0x4e441f8b2e8273 0xf342278455088a 0xe142fd88f11582 0x2afa09cc2e708d2)) (q (w 0xb9c1c285fb11e2 0x132403584668687 0x17ec4788ac1079a 0x1ae1738469070a) (w 0x33740eb8d290039 0x1a4c3a0810b058a 0x13d439b872f08ce 0xf34264850f0b3a))))) (q (q (q (q (w 0x15cc46482cf099e 0x13cc1c288f11582 0x34f4035855d08d2 0xb9c2fd844511ce) (w 0x1fcc09c83431182 0x357400e43c185e2 0xbcc66e82a107f3 0x1cdc39786db0e82)) (q (w 0xe40e6825085e7 0xbcc27d81970456 0x4c408e81eb12ee 0x23c40b1811f0266) (w 0x2ac17887f3028e 0x13cc46484cf08b2 0x8b417385fb08d2 0x199c1e0893d08ce))) (q (q (w 0x15742b9857f170e 0x230469e833d00d6 0x4e422288e708aa 0x2b041e683430992) (w 0x11a41c285fb11e2 0x1494111406b85ce 0x16b41c288f100d6 0x17ec222846909e6)) (q (w 0x1ae338813905ce 0x62c0e585f90c6d 0x29410f86a48157 0x199c055839b0ab6) (w 0x23c453e8b35165a 0x301436283c712ae 0x16b4035838512fa 0xb9c2fd846909e6)))) (q (q (q (w 0xe14478897d19ee 0x1ac17385fb08d2 0x2b243018c0a814b 0x16b4262838511e2) (w 0x11a403582e709e6 0x23c456440ab8bf6 0x11a417383d3070a 0x87e10d801c8273)) (q (w 0x88e05581390ed9 0x23c42348e490155 0xbc623282e7070a 0xbce008800b1ad1) (w 0xc8c1958a870245 0x240447385fb08d2 0x28414f433d814a 0x131c2e785b904b2))) (q (q (w 0x143c0cb81390c5a 0x1ac26784f509f6 0x1bdc52986671206 0xcf41c886f90e62) (w 0x13cc2d6822309ba 0xf6447e89010bf6 0xe8405282e708d2 0x4409a40a18156)) (q (w 0x65c14f801b1696 0x1cc42dc84fb04b2 0xcf437b86f914a6 0x2cd42638903099e) (w 0x1ac31685f10b9e 0x740e28385149a 0x199c5f881230142 0x13cc2d6822309ba)))))))) (q (q (q (q (q (q (q (w 0x29417380ab07a6 0x4623485fb11e2 0xbcc1228501189d 0x714008839100e2) (w 0x7419e83a11202 0x13745f881230142 0xf4c27985ad0446 0x199c31685f1014a)) (q (w 0x2ac52685fb00d6 0xb9c1c288f108d2 0x6a41478cfe8023 0x1bf41c880710452) (w 0x143c2d084f50e6a 0x2404050801d0022 0x48c267833d0742 0x16b426e866717e2))) (q (q (w 0x23c405280ab07a6 0x11a427982231206 0x3572008c2e70bf6 0xa9c23381e3023a) (w 0xe4447e886d003a 0x17c427a87350dfa 0x143c29885a107fa 0x133c00886350c62)) (q (w 0x199c19e8bf10246 0xe84052890100d6 0xe144788a4d07a6 0x137405583d9120a) (w 0x17ec23484f30b5a 0xbc4111890305ce 0x462fd806b1692 0x4200dc5fd0c59)))) (q (q (q (w 0x180c4f7406b93b6 0x18f4008406b80d6 0x2962ff82e48143 0x2ae2ff8525080d) (w 0x28403589af0021 0x1ae11987ae8023 0x22ec63d862b1009 0x58c66184c88143)) (q (w 0x126c0b484c68247 0x126c0ae84c68273 0x88e4b78db6838b 0x2df2147c48519a5) (w 0x17fc29282a7880e 0x4c00b801885cb 0xbc629785a885cf 0x23da19cc57d0671))) (q (q (w 0x1ff43f1433d8d66 0x1acc52243438022 0x1c621e0c011070b 0x443c543fb8d66) (w 0x240748a9287fb 0x11a6301858288cb 0x141225fc2ad0f7d 0x19921aacb7d06aa)) (q (w 0xca427a4501941e 0x143612085968653 0x199419e8a0f125d 0x7960f282428aff) (w 0x1b7a121c70d0825 0xf2c2d344138b76 0x22246218a1e8b07 0x17c63a186648b77))))) (q (q (q (q (w 0x157c33686b316a9 0x17ee0b089828bf3 0x18ae09d81ff092d 0x20c231bc3ab0975) (w 0x126c26346a58a1e 0x1be60df8bd68def 0x1b822ddc1670b75 0x8cc40e472f8dfa)) (q (w 0x1cde50486528e6b 0x20fe10d89bf0439 0x239e20f84230dd1 0x23c636887671655) (w 0x23de33784790f15 0x23f600882411039 0x4440e4901859e 0x52c482c2cf1207))) (q (q (w 0xcac44786e0925f 0x260e3338b08927b 0x1bc24dfc241068d 0xb4439b49ef8022) (w 0x1e162e887848e6f 0xbdc11c823d0a0d 0x18344db450785f2 0x8ac0418256936f)) (q (w 0x17c42a4408380b6 0x27fe35d86d48be3 0xf921bbc3770ad5 0xb3c4d043e58bfe) (w 0x8d410b49a18686 0x28162d0839a842f 0x22721adc35b07bd 0x1a441ac49af935e)))) (q (q (q (w 0x23140ef88228d23 0x232c27988d09413 0x3722279c66d0cd6 0xfc08246918d22) (w 0x20ce1208832807f 0xa1250ac15d15e1 0x251a142c45108ae 0xeac405445191c6)) (q (w 0xffe1ff88969017 0x1a324a3c4270f1d 0x5a405a475b8eb6 0x20aa05acc43176e) (w 0x1e7a4bfc97f1506 0x1b823cfc7a7127a 0x1bcc44d4a198022 0x223e4478a188de7))) (q (q (w 0xcc46580671075 0x11fe227847e9443 0x9e613c8d631135 0x168a511cd8d1085) (w 0x32846434a25949a 0x28be0d58bad000e 0x114a518c60d151d 0x3b46af8a4103ce)) (q (w 0x1cca520c09b18fa 0x114c3994a43800e 0xf1c1cd473380ba 0x13ce27988d2948b) (w 0x29c24abcc2b12ad 0x109444e4a47878e 0x294e21288fa94a3 0x12ea52fc425096d)))))) (q (q (q (q (q (w 0x25c0a14a63884a 0x29c629885a894cb 0x28524b2c4ed12c9 0x8d42a14a838936) (w 0x320c5c18722950f 0x17fc0d14a8b9512 0x2a3e3068da08347 0x20ba490c3191241)) (q (w 0x44c5a6482f8cde 0x2a5e5c487f69523 0x2f1a553c0091a69 0x19ec6e44aa98ce2) (w 0x2ac63218cc8955b 0x2af2508c0131421 0x78c4fb4abb8936 0x18de33c863693ef))) (q (q (w 0x24e207fc67501fd 0x180c4ca46758cf2 0x46633b81189273 0x2ada228cd3908a1) (w 0x20d447f499581f6 0x2ade6e78b3491ff 0x2a7255fc8351a15 0x19e43b049c5938a)) (q (w 0x2a662428a988ec3 0xd5254ec00915c1 0x6541794355880e 0xbce0b889e4832b) (w 0x1a4237cc4e30df1 0x116414246918cfa 0x27963068a2e850b 0x1b2a399c0590e65)))) (q (q (q (w 0x19bc41c466d8cda 0x2e633580b88cdf 0x24c2163c673058d 0x56c711467b8cf6) (w 0x19f633e883c8d97 0x2362226c60f0899 0x20d456441f583ea 0x20e62fe894e906b)) (q (w 0x2cfa002c6770009 0x4417c43c98792 0x3fe30880fe8cef 0x1d1a353c6730d4d) (w 0x19ac3c247478c1a 0x19c633887368f0b 0x14d2399c0070e65 0x19e42f94535856a))) (q (q (w 0x123e188848e8be7 0x1132052c0ab0149 0x45c515444d81c2 0x1cde11786f88cf3) (w 0x1eaa16ac2d51781 0x235c64d483d80f2 0x23dc39d48d78f42 0x28ea39dc6f10bbe)) (q (w 0x20bc38a472f8e5e 0x8cc3d048d992ee 0x1bc4376868c9263 0xa3614685c88ddb) (w 0x2e020a4c1490fad 0x2c2a105ce410416 0x21e43df887d0aee 0x23c446747d790ea))))) (q (q (q (q (w 0x203c37c494f8fa6 0x28be195840c9457 0xbea51dc15b0ea5 0x60419a8ac38552) (w 0x10ee21d86e70dd2 0x2b1e2a889650ab5 0x1312569c15d0e39 0x21e2570c9950886)) (q (w 0x238c4f445758aea 0x15bc25a43f787ee 0x1244171456f896e 0x1f8c0a587a085c7) (w 0x2245a249e9891a 0x29c61248a7095cb 0xda21b1c3630209 0xda61c6836f0602))) (q (q (w 0x2072041c1e70105 0xe9c6f7436f947a 0xbca1c6c4b70976 0xb0c160804f03e2) (w 0x12641ea80b4809f 0x7c64758906816b 0x3012161c82109f1 0x3872179c52507ee)) (q (w 0x16621eac6030576 0xfde288882d0dea 0x1bd619584cf16e9 0x126c3f387dd092d) (w 0x23ae2f18b0c9043 0x23c2483c1df10ed 0x77c4144ae78856 0x232c41887ac95db)))) (q (q (q (w 0x1fc43c687e895df 0xebc2864af58fda 0x336467484ca8a1b 0x227c0ab87ae95ef) (w 0x1fc40ad87ae95f3 0x2bf615687b295f7 0x13da57fc5ad1815 0x2c8a0dbc1c1036e)) (q (w 0xbc21beccd106fa 0x179a178c3210d5a 0x272c4758dcf04fe 0x53c3e1427f9c82) (w 0x51c3f145e78f66 0x272e21286f091d7 0x309255ecc431579 0x380c6c98a7f01aa))) (q (q (w 0x4744a040d5967a 0x2c263028c22960b 0x9fa586c1ff1591 0x2d0c4f4420b8416) (w 0x45c6e3427f828a 0x2c5e5fb8228962b 0x54e1d681530de1 0x1662592c10b1281)) (q (w 0xab435345018a02 0x2cb6116833c9657 0x221c45f8a63112d 0x298e51e833c910f) (w 0x2282585cb0b0f85 0x1e82597c89b03d2 0x441fd4b3581ce 0xa5c304826687f7))))))) (q (q (q (q (q (q (w 0x1c04c4b37853a 0x1d8611a87608133 0x35aa59cccf11749 0x7fc48f4b3f8122) (w 0x1e2c2c7867083ff 0x55454b458f868e 0x2d2611a833c923f 0x2ad25a5c3890a8d)) (q (w 0x15fc0a64ab58316 0x27d41c2457f846a 0xaac30c89f0969b 0x25ac31b49f1854a) (w 0x37c20448dd91ba 0x12d42c5878492d7 0x193a25ac6b30e32 0x1f543f2858b05b2))) (q (q (w 0x9c407c458b8382 0x175207cc64f0b2e 0x157c2b48c3504d6 0x37bc6f1858b01f2) (w 0x1e3430d81c10a36 0x17443ed87d50fca 0x1dd43b3874f08e2 0x19cc36b875f0d66)) (q (w 0x3e421989f081f3 0x1f94359874f0eea 0x174433987db0faa 0x1ac43f840f988e2) (w 0x134416c85f884d7 0x147436b875f0e22 0x1acc3b3861d1b1e 0x378c4e187290e02)))) (q (q (q (w 0x9ac21284331bde 0x1f94238847501f2 0x174433987db0faa 0x175207cc7e30fe2) (w 0x363c28e8c3504da 0x15a42e886730c3a 0x1d7c2b386e713e2 0x1de43c2874f0eea)) (q (w 0x1f543f286b30dae 0x174433686730fb6 0x10cc359876704d7 0x1f8c3f88673085a) (w 0x12d44ae443381f2 0x1f8c07c84330d66 0x3e63f885d10ce6 0x2ebc225860b0a79))) (q (q (w 0x13443c083e10fc2 0x30d434583e90e56 0x1de43c282710ad2 0x1f543f287dd0fce) (w 0x19b43f586730fb6 0x186c0e08afd0ba2 0x17443c686730c3e 0x10cc35987668867)) (q (w 0x3e4339858915ea 0x1662219c7f10ba2 0x146c1a6861d05d2 0x124c268434d8ce6) (w 0x2bcc3ef86850dba 0x7fc1d0899d0f22 0x1f943ee87e70996 0x1e0413681610faa))))) (q (q (q (q (w 0x10c41f587b30826 0x15a41a6826b07d2 0x1de43c2874f0ece 0x19b4219841d0d66) (w 0x3e43f885d10ce6 0x1324419879083ff 0x192c3ee87e70276 0x19cc359874f08de)) (q (w 0x2ebc593426b82c2 0x9ac2fc87eb098e 0x58423787dd0fce 0x1fc42e880f903fe) (w 0x131c0a28b4c84d7 0x9ac57e86b1083a 0x3e43f886450ce6 0x1c5a07cc1ff08de))) (q (q (w 0x1ea20ffc1150226 0x83c4c9426b8482 0x10fc47f426d8b02 0x2ef447f4317862e) (w 0x25dc0f48712869b 0xa36146863287d3 0x2eb21f5c5e1112d 0x104e30681ab17d2)) (q (w 0x3502218ce1902f9 0x58c701443382ba 0x112e0b0895e887f 0x862249c6030e2d) (w 0x25b225ac79713fe 0x14fc291451b82d2 0x22f432781970176 0x1d8c51885dd1bb2)))) (q (q (q (w 0x8cc345883b0e7a 0x180c72d87ad0472 0xaa415682a311a2 0x11ec16e8b1f0542) (w 0x206c237815d0fde 0x5144658863115e 0x1b5434986db045a 0x1b7c4dd8665121a)) (q (w 0x11ee3e784f311a6 0x23442d38603121d 0xa84156855d0b9e 0xe144dd86530ca2) (w 0x51427986df08f6 0x1fbc16e87cf045a 0x90446588d302ba 0x782279c1630f5a))) (q (q (w 0x2ec0b986af0006 0x1a4c151804f0d42 0x206c36a8385103a 0x440198211115e) (w 0xe3e788d305ba 0x1a346de8d0f14b9 0x287a0b9c89d0022 0x2b220f0c8891592)) (q (w 0x147671e84831c9e 0x1c12291c64314ad 0x14f64938a891a36 0x5540088b491075) (w 0xd3c5154567855a 0x1a8c13a81f707ea 0xdcc1c2833d0d6a 0x206c1fd84b70976)))))) (q (q (q (q (q (w 0xab40aa801110c2 0x9d63e78567086e 0x1b4433a82cd0875 0xa8c2178d0f086a) (w 0x2d24033868d0d66 0x22bc430881b046a 0x55425580111076 0x2b0c34543fb8f9e)) (q (w 0x147c61e85651892 0x20ec45788611036 0x14c449f443b8022 0xa8c31a80510d16) (w 0x22bc40d82a10552 0x312421d82fb11a6 0x218440d89110dce 0x554008883b115e))) (q (q (w 0x10d4217841d11a2 0xdb41ba8546885f 0x6e446281df085e 0x1d0c4dd86d1188e) (w 0x1b7c35981730f16 0xfec465868d0cca 0x55425580111076 0x2ea0b9c2750f9e)) (q (w 0xce4196436d85d2 0x27f4469863d08d2 0x102c1b683851552 0x369a19cc011115e) (w 0xa840cb88d30162 0xbec5048c0f0592 0x1b5436d815505f2 0x2aa2058c83b0022)))) (q (q (q (w 0x300446982d10176 0x77c058822f0462 0x23140aa88d1115e 0x4436a86930db6) (w 0x1f3c0b9846f1076 0x9d4468860304ea 0x6e430188d08163 0x2072058c2750162)) (q (w 0x4441d822f059a 0x8c4154833c82e7 0x24441bc80a284eb 0x1a643c586f101ee) (w 0x4407340a38dc2 0x20ec3e7815101cf 0x29d446940f78f5a 0x180c3598c5b0da2))) (q (q (w 0x20ec07b82ad11a2 0x1f3c3d681510022 0xde6368893681ef 0x232a1fdc0110679) (w 0xcc1fd442f9692 0x10ee2ec84c8886b 0x58c058889d10c6 0x22741ec8435045a)) (q (w 0x20ec21780f70162 0x1c12217c0110066 0x58c49d87531706 0xa8415688d10c06) (w 0x2c444e80f7085e 0x58c05a40f78f9e 0x2ec1b684b513fa 0x218c45888af03be))))) (q (q (q (q (w 0x4413a86d50d26 0x231415688d102e6 0x2274019883b01ee 0x1eb207bc7cf0162) (w 0x227401982930792 0x4436a86db0162 0x2b4c3f741739076 0x24ec469870505ba)) (q (w 0x242c43188b112fe 0x8cc3c3442f8c06 0x58c0ae87ad0fde 0x2c444e80330022) (w 0x147451044359076 0xab44688435085e 0x218c45881730542 0x5ce058889d0f9e))) (q (q (w 0x232c72d848713f9 0xa4c5a483850f5a 0x2274019817301ee 0x4436a86db0162) (w 0x5ac0f040b19076 0x2d2407bc7ad1196 0x20ec43188b10526 0x4435986d10162)) (q (w 0x8cc07b41738066 0x20ec43188b1046a 0x16ec4fe40f78162 0xa4e05888631162) (w 0x16457789dd1a85 0x5844af8bab10f6 0x218c458862b0bf6 0xa4c49b88cb0162)))) (q (q (q (w 0x199450780f7103a 0xa8400886b30da2 0x24da07bc03302e6 0x58426389fd0936) (w 0x4435986d1103a 0x2c407b84590066 0x1eb40b586e482e7 0x5cc11a82331196)) (q (w 0x2c407b84591076 0x36606c89c681ef 0x57c6418b8313c1 0x8cc497416b8162) (w 0x5ac39a87ac82e7 0xa4e01980111076 0x18645e8442f85a2 0x1e2a21ac1c106a2))) (q (q (w 0x3dc44e803300ee 0x1de21788d30022 0x189c29e815913f9 0x3dc44e816b00ee) (w 0x2a0203bc2930162 0xeec008878b0d66 0xdd448e40b18482 0x5ae572807681ef)) (q (w 0x24ec051815d1139 0x21846b68d5d1b12 0xcc03b8863115e 0x195405840a38f5a) (w 0x33462e812d113a 0x3c047811500c6 0x2e6c66385ed0146 0x180c04f8535065a))))))))) (q (q (q (q (q (q (q (q (w 0x206c3e782a90d16 0xbec2c48077115e 0x1acc36887ad0482 0x355406c40638066) (w 0x28e03b815914fe 0x2c615680df0f9d 0xe1411682a11461 0xb440088077068e)) (q (w 0x23dc44e40cd91a6 0x1da06cc3a1078e 0x51446580d9155e 0xd1a06cc8d30fde) (w 0xa4e469822d028a 0x1eb4154c241125d 0x1acc2a9442f82c6 0x11e44148b25118a))) (q (q (w 0x89c0eb842f113a 0x1dc04d80d90526 0x234c3f782d70022 0x58c28687ac81b3) (w 0x157c54d8479113a 0xbe2149c01111a6 0x440a2816109e6 0x157412585a685f3)) (q (w 0x23dc32983a10c4e 0x232c17c889d08f2 0x1b6c3a787750526 0x1dc46286d50d66) (w 0x21ec00888d3028a 0x25140bf83368527 0xe9c1d183f3086e 0x12e441786510ca6)))) (q (q (q (w 0x1acc23c87190eea 0x227443d814510c2 0x23da0bfc7cf0fde 0x189c47b42f98756) (w 0x227417c817f02be 0x21ec3f782d7028a 0x8e411e800282ff 0x58c3d6881d00ee)) (q (w 0x14ec008814502c2 0x234c16b80d90526 0xa4c29d817f0fde 0x234c3f782d701b2) (w 0x4544de40038022 0x44168882881b3 0x195c0ac806e82ff 0xab43e780cb0512))) (q (q (w 0xa8412c8c1111a2 0xcb4125859d0af6 0x1be03b8249048a 0x42430d816714a1) (w 0x22342e785ef11a2 0x2a3c0658d810512 0x1982065c50f00ee 0x23442f7852f093a)) (q (w 0x22c406587cf055a 0x1f3a065c2a110c6 0x234415681098146 0x1bc0658c110513) (w 0x92419689fd067a 0xb2403b822d048a 0x1be12c86d711e6 0x218c5fd863d1389))))) (q (q (q (q (w 0x124406c846a8197 0x15c42be8d311b7e 0x27f4065863d00ee 0x1b8c41482c900de) (w 0x1be008817f11a6 0x32e15d86030535 0x5fe104852506a9 0x1e2a13bc277136d)) (q (w 0x18f401980110d86 0x296c0518d0e8527 0x9cc1c242f98956 0xb6619a82d90bf2) (w 0x1e2c37883511bde 0x2a943b581bf10c2 0xa4c46986b30e9e 0x22bc0198011118a))) (q (q (w 0x10dc08443359036 0x1c0c3c5410991a2 0xcd619a80330022 0x32bc62b862318b5) (w 0x23dc05187ee866f 0x1094468833711a6 0x11bc37884ab1a1e 0x232c00880330f16)) (q (w 0x23b43344337866a 0x1ba19bc3370c86 0x232c23781d7152a 0x44019878b066a) (w 0x193c29f833880df 0x18c427b85cf05aa 0xd1c1508435037a 0x8940cb82d11552)))) (q (q (q (w 0x22bc43088bd00de 0x1acc3ba86d10e62 0x11bc20e86df12e6 0x1fbc19b82f9118a) (w 0x1bc41f8847511ee 0xcd446580770dae 0xcc3c5829311a6 0x10044c2406f8022)) (q (w 0xc8406c85291602 0x6b42928cd116fe 0xbe4605806f06fa 0x11bc20e88631162) (w 0x1dc19a88cb0de2 0x23dc3f7833709ba 0xcc3c5829311a6 0x23dc3f781090022))) (q (q (w 0xcc378829311a6 0xdc07f406f8022 0x38420c8c7b053a 0x1dc19e88ed0542) (w 0x2234037822d083a 0x1bc421b87cf084a 0x36646880330022 0x73c2cc80bd0659)) (q (w 0x1dc02886350a1e 0xa843018937045a 0x1bc11680d9067a 0x1b4401986f1083a) (w 0x14600886b30e9e 0xcc00886b306f1 0x1a7417888ca80df 0x19843d686270bda)))))) (q (q (q (q (q (w 0x4b4103820d00ca 0x99c06480c3140e 0xcc43188b1031e 0x19431e814880cb) (w 0x180c04f88b10536 0x391c19640bd80ee 0x27dc46540d988de 0x5ac071806319de)) (q (w 0x2e6c0d488630146 0x18e03b8603031e 0x2f406c8065151e 0x1c6403b8603013e) (w 0x9c416480510d66 0x1a34237833d0542 0x4440e82cd13fa 0x522032c06f0066))) (q (q (w 0xa5c333818b031e 0x37c4b581a9166e 0x19414440a38012 0x4419e881d13fa) (w 0x38444640658066 0x12ac0198dbd084a 0x18a05ec051095e 0x27c5cd832d0356)) (q (w 0x2f446884690c06 0xa8413882c900ee 0x19420e806f067a 0x4440e82cd13fa) (w 0x32406040638066 0x180c318829b0d6e 0x23b44b540d9883a 0x23446de842501fe)))) (q (q (q (w 0x1dc0318c7b01b2 0x1bc19e82a10956 0x27f40288065095e 0x18e0198011103a) (w 0x28c414e81a901fd 0x19f41a786f880cb 0x3fc2788b4f0c42 0x16a446540d98812)) (q (w 0x2f4310867d0a1e 0xbdc0fb82cb01b2 0x23cc01980771036 0x4435986d10dae) (w 0x18c11680510742 0x19405880fe817b 0x1dc05e82a11462 0x1964688063045a))) (q (q (w 0xc8c2818a031179 0x234630839d032e 0xeac1dd887b0f5a 0x3fa058c3a100ee) (w 0x2d2c43d402f805e 0xbc113839d03ae 0x13fc3a688bd09f2 0x1574332874300ee)) (q (w 0x232c2d4850f0b4e 0x1b5c39888d10162 0xbe02883a10022 0xe84191838913c5) (w 0x1dc0178136817b 0x2c44658e59118a 0x4436b873111a2 0x18c11680510742))))) (q (q (q (q (w 0x65c09b402f80ca 0x2c44658e59005e 0x1cc403b88d100ca 0x1441d080110dae) (w 0x1eb2017c063045a 0xeac1dd887b19c6 0x352401740659196 0x378c28f868c805f)) (q (w 0x8e41db83b30302 0x259404682690f5a 0x65c0da82250452 0xcc45788611036) (w 0x234c00886b30eea 0x15745388611005e 0x18c11680770b4e 0x13e2046c0510742))) (q (q (w 0x1b5c398808d0852 0x143c59188bd0022 0x8b402883a10b52 0x22403b408d80c6) (w 0x31642a388c48163 0x296c058822703ae 0x19943a180bd0656 0x157459188bd0022)) (q (w 0x18c11680770b4e 0x234313887b0742 0x381427c40bd80a2 0x143c0468627017a) (w 0x1cc459185a9117a 0x1441d080110dae 0x23603b8063045a 0x378c373842d0d19)))) (q (q (q (w 0x8e41db83b30302 0x1acc3688c3b0232 0x6a40d580fe817b 0x8b4058822901b3) (w 0x234405e87ad00ee 0x18c01788d3011a 0x22bc019801100a2 0x1dc032881b10c2)) (q (w 0x2232017c0510742 0xcc06640519236 0xd1a028c05100c7 0x18a032c0030a36) (w 0x18e017889d06ca 0x104a046c4851491 0x100c03b81ab1252 0x2c603184dd00a2))) (q (q (w 0x104c4ee873312c1 0x100c03b88630542 0xcf403184dd00a2 0x44058822d0066) (w 0x5744fe881c80a3 0xbc44e803300a2 0x14600880b1045a 0x22c424b8c4312a5)) (q (w 0x18e017889d10c6 0x2c63298e311791 0x11bc24b806311a6 0x227401988631162) (w 0x234a05ec011005e 0xbc44e803300ca 0x23c43e740659196 0x218c458841d164e))))))) (q (q (q (q (q (q (w 0x336017889d0066 0x2c9c4688b2b0f9d 0x227443188b11582 0x107402888bd005e) (w 0x199c01789ae81bf 0x15ec4ca410993b6 0x4240324119862a 0xcc168838480cb)) (q (w 0x4b608488d30022 0x15cc2d3822d068d 0x4de08488d30066 0x169c2ae847b0ca5) (w 0x424469822d05d2 0x1dd409684590b12 0x4dc46280110d66 0x19443188b11582))) (q (q (w 0xd1c017889d0992 0x4b608488d30066 0x23c43e781670005 0x19420e81090066) (w 0x2344017889d0992 0x19600886b3025a 0x2074066831500c5 0x4401988d10d66)) (q (w 0x218c0328451045a 0x1154031881c819b 0x218c228822d019a 0x227403280110066) (w 0x120c06f4063805e 0x227403280631196 0x26fc3d64063805e 0xcc46580df079e)))) (q (q (q (w 0x424469802f113a 0x1b44554406580c6 0x23443e786b3055a 0x1941e68e3d164e) (w 0x22c403184c311c6 0xbc44e803310c6 0x18e08488d30022 0x20b444688ed11fd)) (q (w 0x8e41b681d710da 0xd1c5548e31037a 0xf6443d87ad05a2 0x22bc1d083d3078e) (w 0x22f4017889d0066 0x18c08488d300a2 0x1b5434986b30da2 0x14600886e10dfa))) (q (q (w 0xc55485bb1225 0x234c01988631162 0x4435986d10212 0x227403180510996) (w 0x183c60588d1005e 0x1dd436880bd0212 0x14426280110d66 0xe017889d00c6)) (q (w 0x42446980330161 0x4435987750da2 0x18c02884c508de 0x2ada032c02f113a) (w 0x2b9c468852f0c06 0xb743f785bb0f9e 0x2f4001888d00ca 0x1b443ba8051098a))))) (q (q (q (q (w 0xcc43188b10d66 0x18c08488d30022 0x1ba001c02f113a 0x37a41b6402f8212) (w 0x8ec11f87ad1552 0x22bc017822d0482 0x424469803300ee 0x1b5434986b30da2)) (q (w 0xe00880031196 0x24b2017c42b111d 0x1ef402140339496 0xe0456640438f8e) (w 0x267455c8443132a 0x10f43e387bd0f7e 0x1d443c64051888a 0x107402887cd00c7))) (q (q (w 0x11143e887c909b2 0x24342148b7480a3 0x1efc4ce86730cca 0x1f4421e87c70f7a) (w 0x7cc4074065888a 0x186c327854504e2 0xfb43b387750e86 0x1e143c086b30cca)) (q (w 0x15742e8866b0d62 0x1ed424789950fa6 0x1f441b587c70f76 0x1f32037c7c9099e) (w 0xc267806f00ca 0x110c20e87c900a2 0x1efc4ce8ab9088a 0x1f2c21e87c70f7a)))) (q (q (q (w 0x1ef43df899d1302 0x146021843d0f8e 0x143c3e6855d1449 0x1f1c30d85f90c9e) (w 0x204c00140658f7a 0x107403285cf0ba2 0x182c22287d1087a 0x110c3e387bd1592)) (q (w 0x1dd43b386d50d26 0xb4402187cb0d66 0x19448d87d280cb 0x19ac4ed87d280cb) (w 0x182c22287d100ca 0x1be16b877880cb 0x18a03bc5d10bf1 0x1f4402184d9083a))) (q (q (w 0x1f3403287c9088a 0x158c0ed854480c7 0x2dd419386e90d16 0x9cc0db85d30e86) (w 0x1a8c3c686650e62 0x18c00184cf0dae 0x1ed43e686730a22 0xdac20e87c50f76)) (q (w 0x1f2c3e387bd1572 0x1943e480510086 0x1942028c4450fa2 0x96c40782d107da) (w 0x1d7c30d82d50b72 0x1b5c3c087670eea 0x1f4c33585d10d66 0x1ed400184cf0232)))))) (q (q (q (q (q (w 0x1f443e4836b0f76 0x15742378ae080c7 0x19ac168864f0ca2 0x1ef4028843d149a) (w 0x19ac35987750f8e 0x1d4422287d100ca 0x293403184d90fa6 0x1f2c0328051087a)) (q (w 0x1f1c3de8ab90086 0x2ae408c841d088a 0x144526844500ca 0x10e3e387bd087a) (w 0x1312028c2330f1d 0xa031c97d069a 0x261c2d5406589a6 0x1574001881d045a))) (q (q (w 0xf4c3388779028a 0x1f1c237883512de 0x183c3e8866b0086 0x183c03187d305a2) (w 0xd345a340638086 0x2c603186010086 0x302c32086010cd1 0x10c3e380b1106a)) (q (w 0x7c2058c0630c02 0x18c05883c70e42 0x2faa031c7bd0f8e 0x18e02180630c16) (w 0x10c3de87c7051e 0x105a031c06304a6 0x2a8c00140b199ce 0x7143c387b2817b)))) (q (q (q (w 0x10c0f482350fa6 0x33600880630f9a 0x31743c782a90f65 0x1f34066801d087e) (w 0x33608f8b6100c6 0x1ecc12684871561 0x1e3c332892f1316 0x23c3dc8a3d0022)) (q (w 0x18c06680710102 0x10c20180b080c7 0x1e3a021c06301ca 0x2c2400140638482) (w 0x20a417688228163 0x37e54e8782819b 0x4263a98d410c99 0xf5a08ccd1f0005))) (q (q (w 0x4262f381450212 0x1c1a096c6ff0721 0x126209bc32b075a 0x2e520a4c495149a) (w 0x2c6a0b5c2230bee 0x190400141ad8c02 0x73e2e68002838b 0x7c61838adb1085)) (q (w 0xa0f9ca3f0005 0x7de26685b51a26 0x83600186391071 0xc3c300844511fd) (w 0x8965da80028447 0xa129c3e70005 0x2240a1426997c6 0xa26008855684e7))))) (q (q (q (q (w 0x15aa147c0110a01 0x9146bf429383f2 0xbc624585f48553 0xa17cc83d10f1) (w 0x16b4133432793be 0xcb6304800284cf 0xa19ac6070005 0x98c00143378bfa)) (q (w 0xce62e3800284c7 0xa19ec5c50005 0x172c001434d8b92 0xde631f800286db) (w 0x13721c0c4d70005 0x170400143858b5a 0xe462e180028713 0xbd217dc01105f5))) (q (q (w 0x4425d42f58022 0xf3631c80028767 0x18821e7c5e30005 0x4430d43d38022) (w 0xfc6008861c87cf 0x16521f9c0110b2d 0x4432744018022 0x10b600884b88853)) (q (w 0xa217c0110ca1 0x99400144378c0a 0xbde00882f684cb 0x1b1221ec0110b31) (w 0x16b457144438b5a 0x11ae008868c88a3 0xa23dc01113a1 0x4435944839702)))) (q (q (q (w 0x123e00886b48917 0x1b5a24ac0110da9 0x4436f449d8022 0x12d60088664895f) (w 0x2fa225bcbbf0005 0xec00144b98b5a 0x12ee2d685e88077 0x322a261c011188d)) (q (w 0x16b454944c58b5a 0x135e008881489a7 0xa26ec5ad1939 0x443b944f38c52) (w 0x13fe008878089ef 0xa280c5ad1b0d 0x16b42a74503997e 0x147e2d68d368a37))) (q (q (w 0xa294cb930005 0x443e0452f97be 0x14f600888068a63 0xa025c04b0005) (w 0x9c001453f9c82 0x70e0e18002804f 0x12c22a3cb7b0005 0xe0c00144b18b5a)) (q (w 0x136008804c8707 0x208a2a7c8470005 0x441ed45538022 0x155e008882887b7) (w 0x93a1a5c0110695 0x440c4424f8022 0x158e00885788313 0x175a2b3c0111319)))))))) (q (q (q (q (q (q (q (w 0x16b436345698022 0x6c62d681b08ae3 0xa2b9c0110d71 0x443c445798e8a) (w 0x15e2d680568af7 0xa2bec0110d45 0x16b404f44898912 0x1060088040813f)) (q (w 0x35a1e2c3c50005 0x1a3c00140d78b5a 0x162e2d686868b03 0xf8a232c5ad08c9) (w 0x189400143e38022 0x165e4f580028b2b 0x141a2ccc0110ff9 0x4449e45078022))) (q (q (w 0x16d600885f08b3b 0x1d6a2e0c01114bd 0x443cf45c38022 0x171e5b980028b8b) (w 0xa122e4c0110e75 0x4437642858b5a 0x1736008872e8b97 0xb522e9c9cd0005)) (q (w 0x442b742d58022 0xdbe008836e8adf 0x14321fbc01107ed 0x44030450d8022) (w 0xe36008838c80c3 0x9d22eac0111659 0x16b417942758022 0x175e0088aec85e7)))) (q (q (q (w 0x221a2ecc0111669 0x445a445dd8022 0x178e0088a628bc3 0x15fa2c7c0110b1d) (w 0x16b4204457f8022 0xa3614680028813 0x25aa209c5ad0825 0x82c00145e78b5a)) (q (w 0x17a658380028417 0x54a036c06d0005 0x351400141538022 0xb6600882d88bdb) (w 0xa051c5ad0145 0x444e5401b8036 0xe51680028b5b 0x3322f8c0111bed))) (q (q (w 0x4409b40cd8022 0x4de46d821e8023 0x11209dcb0d0275 0x40c08281c702be) (w 0xa2c06380c30012 0x1140618362808b 0x180c234863504ce 0x23a441840458576)) (q (w 0x13e45f988988187 0xcac486889b09ee 0x329c01184b50b9a 0x225c0cb82211626) (w 0x31ec25b829d013e 0x26c03887a1112a 0x25e40718211132e 0x31e3018095011e))))) (q (q (q (q (w 0x38c0a0814507f5 0x38c0a189550542 0x26843f141038c06 0x255408981d70542) (w 0x50c11381450216 0x38c081822d0282 0x122c36841038c06 0x71e16783c0820b)) (q (w 0x226c450863d05c1 0x8b412082d10686 0x12541fd83c10db6 0xf5c00a82a10f42) (w 0x31c15d82b9056a 0x225400b81030112 0x22c08989e8802b 0x31e0a28141027a))) (q (q (w 0x5da081c11513a9 0x87e64989d713aa 0x88625a84cf1c15 0x7ac2c2805d08cd) (w 0x176101854d0c7a 0x80e3f584f70fd1 0x36520c5c18b0a69 0x11e40374227876a)) (q (w 0xc841bf80be84cf 0xa2e0e28a38817f 0x1982170c90d0969 0x51c3de43639042) (w 0x71c3ef44b78fba 0x4240aa88ea89f3 0x1f1c0a387e68a6b 0x124424285348a9b)))) (q (q (q (w 0x116c0a584d48b0b 0x121624289e889ab 0x17d63d7814b0fe1 0x17de1f083f509fd) (w 0x652194c34f0651 0x2ccc4bc41c98392 0xa9a1a7c08f012a 0x12722fdc31909d6)) (q (w 0x34420845fd8ebe 0x640ab89788823 0x17ee27485fa8c03 0x1e82302cd0310dd) (w 0xab40734607928e 0x2dfc140826c8c13 0x916124824507ca 0xae415a8da514c1))) (q (q (w 0x1b6c17a42498bf6 0x29457f4281892a 0x12ba15ac5ff05ca 0x1f9a172ca9b1376) (w 0x22d43bc848705ba 0x634412846f0c06 0x2b1419681930322 0xb8a16ec66714e6)) (q (w 0x13bc32d81910326 0x882171c9ad09da 0xd0443942f58abe 0x225418c88ad0756) (w 0x22121a0c3a105ba 0xb7444a85ad0c1e 0xd022fdc603116a 0x183c1d080fb0c1a)))))) (q (q (q (q (q (w 0x22044cf40fb8bf6 0x17ee5c1899e8683 0x1f1c22d8c8301fd 0x6340c9815502ae) (w 0x3ec16e88950322 0x3ee301860d116a 0xa2416ec1451349 0x116a30dc2351206)) (q (w 0x15340a88d410682 0x63418c8193028a 0x214c18f831d0322 0xd8c45b43418f8e) (w 0xc6416482d1059e 0x186a1b1c4ed09de 0x40c6ae4105820a 0x1f9c15081451a82))) (q (q (w 0x90449782811206 0x41400e89350f4a 0x3b41b180fb10a6 0x15361508280820b) (w 0x34e41e3822d0bd6 0x13ac27488050b46 0x116a30dc36309da 0x8b411985ab07b2)) (q (w 0x13ac0c8818d0326 0xb7448145ab89da 0x7216ec5ab0502 0x41445682dd0c36) (w 0x22b2082c0ed06c6 0x324216ec2350b56 0x339443945ab81f6 0x116c2d58a030656)))) (q (q (q (w 0x37c445681970482 0x240c1508731094e 0x201445283c1093a 0xd8c07d84eb09d2) (w 0x64c0c881051382 0xb744814105831a 0x4161b18105003a 0x10fa2d5c3631205)) (q (w 0x90422d85310216 0xb74253801d115a 0x7142e982590b56 0x63407d8363020a) (w 0xc92082c1910326 0x17ea16ec0fb038a 0x64c26a8ced0ea6 0xc740c8818d0632))) (q (q (w 0x4140a28853063e 0x33b458a899e864b 0x214c18f831d0632 0xc661928105028a) (w 0x1c08d895f0681 0xc641928105028a 0x1e940ab8346820b 0x225469c822d0496)) (q (w 0x6440c68825020a 0x2d0c3f343198326 0x41444a88b504ce 0x64c0c8818d104a) (w 0xc742a68a0a863b 0x63441282d101f6 0x71418ec1930322 0x1f9c6a98578863f))))) (q (q (q (q (w 0x1dc460782a1029e 0x9644f689090da2 0x225407d88530ba6 0xc7400e82d1020a) (w 0x2a418f85511152 0x34e41168251015a 0x13b427584e90b46 0x64c0c8818d104a)) (q (w 0x383c3e340a98632 0x240c3f3810b02aa 0x41444a850b0bae 0x34e41168251803a) (w 0x2a42748c031152 0x1e940ab89028633 0xc6469c822d0496 0x1f9a18cc105112a))) (q (q (w 0xb2416786610922 0x2a427684ef0632 0x1f9c719845a8153 0xc660a2814f02ae) (w 0x22540c88193031a 0x3bc204431d820a 0x13a44028041063f 0x41444a80fb09d6)) (q (w 0x11bc21c43258152 0xb8e31e82e28683 0x7415085710649 0xb8c41281e91552) (w 0x2a4456848b0da2 0xc960c9818d0322 0x55c18e80df08b5 0x63407d8325028a)))) (q (q (q (w 0x41444a81910326 0xb645a08dee81bf 0x213c40684df0abe 0x22b411f8105112a) (w 0x190c563431d8152 0x163c607831d1152 0x22b4082889509d2 0x63417188250152)) (q (w 0x1d3c18c81930322 0x2254452848b0da2 0x64c0c8818d020a 0x32442808a528633) (w 0x7414482a11416 0x1d9c06f89c10632 0x3ec452848b0da2 0x2a44568105112a))) (q (q (w 0x634171882505a2 0x179206fc1910326 0x201207dc4e909da 0x37e06f84eb09d2) (w 0x37c00e823504a1 0x2a445680fb1152 0x634171882505a2 0x2a616e81910326)) (q (w 0x37e1dd824107e5 0x82a07dc2431431 0x124c14c4105866e 0x35520c6c2a1055a) (w 0x13641b6419182b2 0x1aec24a419386f2 0x90e05483208417 0x26e2128c0a9092d))))))) (q (q (q (q (w 0x2a455c42dd8152 0xc66054891485c7 0x2a18ec0a9164d 0x2a4224400b8152) (w 0xc960548b948643 0x238a01dc0a90075 0x2a441543638152 0x74e05481d286db)) (q (w 0x1ab21ddc0a91985 0x2a454644498152 0x12460548d5888b7 0x1262013c0a9004d) (w 0x2a454c44938152 0x12660548ac8892f 0x310a253c0a91b05 0x2a40ca44d58152))) (q (q (w 0x137e05486ca832b 0x16ea091c0a90245 0x2a431544e98152 0x7f605481fc89d7) (w 0xa12276c0a91c91 0x2a405a42858152 0xbce05482f2816b 0x2c5a136c0a904d9)) (q (w 0x2a455e44ef8152 0x78605481e08a03 0x1472036c0a900d9 0x2a471e451d8152) (w 0x5ae054816a8a9b 0x28a09dc0a90275 0x2a40a440a38152 0xbc605482f08293)))) (q (w 0x346205fc0a9017d 0x2a40e4455f8152 0x2a605482448393 0xf0448183f51bd5) (w 0xd32122c5f905ca 0x5840f041938326 0xc0c17f80fa83c3 0xd363868a1885cb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,609137532243669100349292068978),(2,76473782453520594457002016),(5,98967590600839),(8,255044967790932804960025493521),(10,1121519464262819936),(12,657604719695413264),(13,1121530463204868210),(14,1425454),(15,103375628089503363965288518),(17,1753174),(19,76473745442975696809074802),(22,11585690271164783804463),(23,544983388365463574),(25,11142914363603156328462),(26,616568497025434866225549533353),(29,9335174016915689980018),(30,15975601026243404103727),(31,65289410679054060817121415),(32,1117024664419352673),(33,123709487775768),(34,626472923480473105760397738099),(37,2072690),(38,517972787932512298),(39,6368939089060312347606961734664232),(40,684626311486234648),(43,1107989424531357811),(45,96768768655499),(46,16846266539),(48,58827227914266),(49,684626315781218328),(50,1761394),(51,62126433886240),(52,15100747918),(53,1116971880478548015),(54,76473192180276620386910322),(55,563016481593065501),(58,931042135182645058132356423741),(59,4612231017211802509372),(65,72544219934816898037104779),(70,1139543212648308917),(76,128656753418375),(79,1107986675148333171),(80,616566683452201953303437639782),(81,76472675486776276475240563),(82,75264524642109967430238414),(83,85772108693537),(84,75264709154589449511116975),(85,136905372786883),(88,1058472919313989746),(90,9187491965286881665169),(92,309521584070576447957808676896),(93,777460802746696891626716217384),(94,1261682),(95,4462655062553778140785109888090264),(96,16979828890),(97,911198830801367131686362013713),(99,1008920126051999777),(101,136901144289430),(102,211692274781003802),(103,557138306314228841378277933192),(106,8892204438073719857297),(107,127008760995955),(108,96218475602017),(111,1657386792527863825),(114,118207634554904),(115,30789479956497),(123,2515288693821595278891962281033762),(124,9150287690829002579996),(125,47834259308566),(127,126452830773345),(128,127008761233574),(129,96217804750987),(130,1139547609688113266),(131,4990007613048362311780427174641798),(132,123155503128600),(136,118209245290641),(140,139104932872306),(145,1013430876666085521),(146,927821796849270862),(147,127008761233583),(148,132506655146153),(150,1945599024791339022),(151,123709018054801),(154,873794545783070858),(155,11142617126028152455182),(156,1139534415279661201),(157,123708078497937),(164,75264524615085619342999709),(166,544988887132012576),(169,436897547668365329),(178,4036603679599397980529884248872991224387403810),(181,9335137992516717527200),(185,3154354193),(187,873790146729820294),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,616568497394396775895111680173),(192,14905419600110310195234),(193,873791246241448070),(194,873793445264703622),(195,873797843311214726),(196,7140032177226189398194071995605024),(197,1139547611030405301),(198,53803323949484890737025049),(200,96217804775563),(201,1108019664188227698),(202,810744151738220686),(206,1324083581899038726),(207,13429788193594314154028),(208,132502896591017),(209,1121523314097250473),(214,136904298913942),(216,74357424237334899799162995),(217,307042983687456028022492430370),(219,1612345298024603689),(220,2015467),(225,139103388999794),(226,2056306),(227,3758358557),(228,1049437680969285774),(231,1126035161940902002),(232,1080947483117223969),(233,139101644275866),(234,3947873474142919671822),(240,132506252230809),(242,1058442131310518414),(244,68727060422688),(245,128654404575370),(246,128654538793098),(248,132506252238926),(249,16980435058),(250,901317066687058518492334874656),(251,9224493531025170391091),(254,98967926169768),(255,1116979029653635192),(256,188030850195478),(257,70730646652354481600380956),(258,1121528813870096557),(260,1121528813870252205),(261,303),(262,139104932479090),(263,124806650757288),(265,13960339595),(266,3288653839),(267,1360149213027319846),(271,74356870794473143698374802),(272,517973337956999210),(273,9187514500331140137155),(274,15772475506),(275,2292159902540046377448017102250018),(283,5030646720749015262794151195918470),(289,116561924391106),(290,2535598340524442599377111775199264),(291,96218610016398),(292,75264709109544106717552812),(294,91282533141757310112301070),(295,3579060206902842753046),(296,1139534415615557826),(297,2015346),(298,9224430489429634793606),(303,74957828291418468139728920),(304,9150666051473898553478),(305,12148170866),(306,12013690994),(307,563016481593106461),(308,16779255922),(309,1053921485226065969),(310,75264709154589447095156904),(313,96217603424401),(314,25841274978329),(315,1040433230896291990),(316,1080987069696835665),(319,123154967150625),(320,4026990640),(321,9298240005718076661856),(322,76473229073769164979773555),(324,1441214007192518703),(325,1204338),(326,619045284351858238247710941298),(327,62129386946608),(328,42041906585667374903234593635350020248),(329,277331515939561726011110653986),(339,74357498236005668575887560),(340,1085496714558021798),(343,1008923428546789520),(346,623997044324473768516387455091),(353,108207937482338378024017990),(355,544997684231667760),(362,1711436585663029293),(364,8295815047059457006195102043095072),(365,1630361895557636173),(366,139103053611202),(367,16980582635),(368,359),(369,1013429227600052418),(370,5839020054),(371,107212048482320),(375,15503908999),(376,109964183183499),(377,623997044324473765766668763251),(378,4612203994514123972650),(379,175925887434784),(380,8855364976076176875535),(381,175925618933792),(390,15772475607),(395,9187586560673957191886),(396,74962477695182193261347014),(398,1013429226861772953),(399,1108003717578285171),(400,1121515618656944322),(402,8892344074404871291040),(403,1062978720179241074),(404,13208332681419567013961),(406,2023538),(409,9187586561223712907414),(410,16577650802),(411,16712130674),(412,9224480056518695600242),(413,9298244509318174744777),(414,1126035163149254770),(415,8523269561547331166351),(416,12987503185538090393632),(417,11806925099258993901600),(418,16779059357),(419,8389001248),(421,2914855805465093472273),(422,343),(423,1008902533597487137),(425,1504253408134668358),(426,74357498236005668575912142),(428,13577312604388260962351),(429,8855446081008154804368),(430,9224430507022760493195),(431,1925259),(433,121510599205058),(434,16980467937),(436,6774587281134563385326454354542662),(438,9335174021313266729120),(439,1080959577744703520),(443,277331515939638287204440408098),(444,16846250098),(445,8265136755452319170704),(446,1121528813870227632),(448,129208120270962),(449,129208119804018),(450,15705333875),(452,134705409581170),(453,34156139337732942140399648),(454,8276094665860160089353458796740640),(455,1504246261309063182),(456,138003944464498),(457,1504245711217672206),(458,1008919575892967457),(460,114363101986887),(473,1585320401054597152),(476,1053965467771551777),(477,1013426478418247825),(478,1053965468308422689),(480,4026990624),(481,8892366589103936233606),(482,15167807602),(484,15101190289),(486,16980598898),(487,139104933027954),(488,97866601668647),(489,1693419987324829752),(490,136905574064281),(491,123155504037921),(493,206716307021912),(497,130875296446934208800358414),(498,1121528813870317752),(499,1693419988130267224),(500,76171181730478439482646560),(501,8486511163792654278743),(503,921139219441970303187357696050),(504,1693419988130267192),(505,1657386792527724592),(507,299615645461887276137289482254),(508,9076671883757678051374),(509,3758489632),(510,53332488618016),(511,8634112177563386011744),(512,1657386792527921200),(514,14430101639),(515,135255501365443),(516,1107981725668008051),(517,136905372663977),(518,1540279456911474758),(519,1540279456911474710),(520,1540314091594899526),(521,8523413693231168610419),(528,122408203798455938494070850),(532,1711436585663037500),(534,1585320401323032608),(535,1711436585662906428),(536,8634098639829891956874),(537,15100780691),(538,277330306792439746886575341625),(539,16577781874),(540,12987016787981905813536),(541,8892344067806392090784),(542,1657386792259289136),(543,123706803437713),(545,15436898419),(548,1085484072456282306),(549,15100756121),(550,16711868569),(552,76171514222283411542409331),(553,127005338452110),(557,810744701695393960),(560,614092616688573660393064562838),(562,135251071393907),(564,139104932790453),(565,53332488683552),(573,29319698112943136233275424),(575,9335174032859279827128),(577,1139547610761887858),(578,1139532212229767201),(580,1138802),(581,413),(582,85771571437601),(583,66528238829624),(584,139101643948171),(585,9187491972985744785565),(586,432),(587,9261351019521085513922),(588,123709890822338),(590,420),(591,13208332681419566997542),(593,16510378070),(594,12987052816778052313120),(595,8302030247998388715677),(596,8855491110951476633678),(598,1053938531213361290),(599,416),(600,5111783788617578445595763295969395),(601,1121531559494459481),(602,424),(603,107212853936161),(604,15503253619),(605,9298280544710786883699),(606,72846488503903778604712080),(607,927825094242844729),(609,175925417476121),(610,74357424192282408971714675),(616,194620672491619),(617,1107976777865773171),(618,1013431425616593053),(619,175925081907217),(620,15705358563),(621,2072733),(622,74357424192282408971788403),(623,1013428676434567313),(628,1085491218274820249),(629,1139534413803233425),(630,1085491220087185602),(631,9150670557824318562446),(633,75567051222394756477927538),(635,517972787932479526),(636,927827290380238880),(638,1080962878159519856),(639,63779392733266),(640,1013424278791012509),(641,1139547610761625714),(643,960738189015586722443776229393),(645,6509953053),(646,1657386792527716369),(652,13892763787),(653,138003944398963),(654,1121528813467484320),(655,9076901567338942414963),(656,297137347494716231541116469282),(657,15772434606),(659,594245071879327059109264850984),(660,9298285049412408860786),(662,1117021358501781547),(663,1925234),(664,4026941466),(665,91282533384915406173888526),(666,123155772538913),(667,1117020816129196200),(668,74962477695182193261084838),(670,58827899027503),(671,1139547609687883890),(673,1080992560945946667),(675,1126036811208368242),(678,9187564039927376658592),(679,9187537021625127215218),(681,26391433527334),(682,129758144544938),(683,4026875930),(684,129758144512170),(687,1013431426757615810),(689,871584748658467005220858331168),(691,2213825487468333629454),(692,284382826427598206187929266003379983789298604335972381),(693,277331515939561726010775109666),(694,307042076882487431396084695084),(695,106394327247843223807918159),(697,508963937799495697),(698,8855473096552094556231),(699,9150512885652569923662),(700,7158165450902209642610),(701,614090803520885369427733446712),(702,66527433523256),(703,4464621025927287398432),(704,9224480046618325966962),(705,1085497266461343889),(706,139103053217825),(707,1135039063399170220),(709,9298276019114752237646),(711,563012082338594848),(713,9298275989428407902297),(714,1126035163149000818),(715,1139547610493419634),(716,175925618802717),(717,135254427492499),(718,463919145969901590),(722,9298275991627162722397),(726,544988887064903712),(727,138554573152482),(730,58830449360938),(735,9298086840441269624910),(736,12987052816778924843040),(737,1125984575748243488),(738,69521130482871455388450832),(739,1892466),(740,76170222544830296958304288),(741,76169927396920719559032864),(742,4169428079254035374094),(746,11878727712),(747,58827899002906),(748,8264789916148537090080),(749,16712032487),(750,871584749544235018415329902624),(751,9298122867041077305433),(752,62126165450784),(753,1080959577744670752),(755,1107981725869334643),(756,118761685434482),(757,1035946125621133462),(758,135251071492210),(760,7708226811039945284971416212938800),(761,508960090113040416),(762,1116978479159509025),(763,517967839459205205),(764,563013732679901244),(766,371),(768,8264798949741574537249),(770,8265105228602035347534),(771,8264825971336050040848),(772,544961395582771217),(795,12987016787981637378080),(803,307039356319737415769300418588),(812,172626144370714),(817,123709555286161),(823,563003285641101341),(826,15200626076826045120544),(827,175925887369248),(828,10537345174),(829,11806956645348247306272),(830,4464621025927824343072),(831,14351864145614343323654),(832,1035945575932084358),(833,14499438098204019736582),(834,14315123789751604543522),(836,113810192146577),(837,15089887040847405711394),(840,34156139337725794039750688),(841,3547451),(842,113810192121991),(845,3579082729847909646368),(847,14499591230488700059682),(850,1657452763560927249),(851,544997684231733304),(852,3186983),(861,3547439),(862,14429667470),(863,10067533966),(864,3350841),(865,2048093),(868,2048249),(870,14020088512500852293692),(871,80273610948675),(873,4612231017761558331496),(877,3547457),(883,14942313105852063088706),(885,1441218407722090521),(887,1035908187906162790),(889,8855446079355061403737),(890,886401642377635721902182555727),(891,1139534415279685789),(893,3481935),(894,3514703),(896,3187027),(900,3449175),(902,3514711),(903,8855328947281171587153),(905,1080944184179867760),(906,702641815480746012),(907,1116972981198831736),(909,8634085150470546735193),(910,113810192179339),(912,132505581248713),(913,1053922586415644778),(915,8389017642),(918,282280554021248162594078130194),(920,3449191),(923,277330306866150144393750110242),(924,1108012517094400166),(927,2974017),(928,3416427),(929,3481963),(931,1040438178899705994),(934,136355079839911),(937,10738606215),(938,1053938531213467790),(939,132505043869835),(940,130875296600089032596521007),(942,1116977929001156728),(943,3449203),(944,34155991763778153507840032),(946,14429675654),(948,563003285641232413),(949,563012083009781840),(950,1925340),(951,1035945575932059782),(952,175930249510960),(955,9187586561773535141945),(956,563016481593065532),(958,8486470645694491443334),(961,118208238600337),(966,544999334170386520),(970,9150512881256066572303),(987,684627416971264024),(1003,5030631862445306618670890688569376),(1004,96768432914478),(1018,4462655056206179551408873255616652),(1019,10134568984),(1023,10335969295),(1025,10537345171),(1026,127558852821167),(1029,4612194984015663063088),(1031,2454431560583041301546289728946210),(1036,5756041752418271895585),(1046,12322888959833724805134),(1047,12987070831177165439005),(1048,1657386792259280913),(1051,127008090284239),(1055,91282754871981364071415822),(1078,792726998207307791),(1088,10537279627),(1089,136904768397462),(1095,48384350666774),(1131,6125842350033990642884361899597862),(1132,7140032149418681856698464980369440),(1134,34155733468823775514845216),(1135,196819561537603),(1136,129207784292490),(1138,13893181582),(1139,123314123386405015691821122),(1140,9150621011627119288416),(1143,9150666047626010296409),(1145,3449209),(1146,3088705),(1147,563003285104230429),(1148,3383599),(1149,13872496542763753201752),(1150,62126433763345),(1152,62124554690577),(1153,4026925088),(1154,3221487645),(1155,1053955567737233451),(1156,3383611),(1157,16711803015),(1158,3481959),(1160,123314123386405014953541657),(1163,13577348635934797389872),(1164,623996742093032377854448730280),(1167,698140961880154140),(1168,1121528813467541680),(1169,131951865233469),(1170,135251876823079),(1173,113811198787731),(1174,1360145914559586318),(1175,3221463057),(1176,1008885487811043375),(1177,7637848342013284106256),(1178,123706803404945),(1180,1121528813870031014),(1181,135252279558291),(1184,1925274),(1185,2023578),(1188,2629947),(1189,100949106403997718168084494),(1190,14429569158),(1191,8356976741354039034996823241195552),(1192,106664104747146),(1194,135252279517331),(1195,72846267147482892032663712),(1196,9187586562323224404118),(1197,118208238665881),(1199,10738679961),(1201,963850593868234838),(1203,9297816617319285096494),(1204,3514721),(1207,1085491219751575712),(1208,9150693052730697662598),(1210,2072807),(1211,1134987379708313724),(1212,1008886590141939808),(1213,9150593952648576835612),(1214,1085491220020134095),(1217,135804786811034),(1220,16980385946),(1221,3481903),(1223,1126029114626916490),(1224,6774919088359350094986369808326673),(1225,9187586566722344992934),(1228,10738581531),(1229,130875296600063193267953706),(1233,1121523315976560841),(1235,50180425894265383641185104880162127906),(1236,118209849475222),(1237,8523269561546861363345),(1240,2072801),(1241,136905574113449),(1242,26599578134329822517215302),(1243,127005539819670),(1245,3416445),(1247,68727060299793),(1249,14315123807345938333762),(1252,87971467567251),(1255,2892079),(1257,10537230429),(1258,96217603424395),(1259,135254360219798),(1260,113811198787734),(1261,2072822),(1262,1040438178899820682),(1266,8523413693231168610477),(1267,74961702814824861019668632),(1268,123155772473377),(1270,1414189110893363247),(1271,53332220182560),(1273,114363102257291),(1274,16912711741),(1275,132502896615563),(1276,5030631860934444735308793803636880),(1277,126454307012669),(1280,135255433961638),(1282,1085495617193910414),(1286,126458267287736),(1287,3481969),(1288,96768768565387),(1289,1135039063399211180),(1290,123709823721629),(1291,10537320590),(1292,428),(1293,11585118287070046167066),(1294,135804719399008),(1297,13960241230),(1299,12323366350190788861966),(1300,833263249520951440),(1303,12618036865563303231567),(1304,127005942481071),(1305,118211392954503),(1306,1135044560084959436),(1307,13577312604388730871887),(1308,2048147),(1309,10537279623),(1312,129206509232279),(1313,1035945575932190859),(1314,132506252337294),(1315,1139543211977072800),(1317,131951059410991),(1319,2089335797133173826439968242941962),(1322,1360145914492403726),(1324,6774938895399978805198602399047727),(1330,113809789468807),(1331,1107992173310427274),(1332,10738704399),(1333,123155705282656),(1334,113811266068615),(1335,128654740119690),(1338,1441220603389673489),(1339,9150666051479267565736),(1340,8855121769051915493463),(1341,96218006077575),(1342,1085495068646301872),(1343,96218006102151),(1345,139103322054813),(1346,2072730),(1347,1080992556718088235),(1348,10738671763),(1349,1053930284003762282),(1351,127005942497455),(1352,10537296017),(1355,85222284820504),(1358,1108011963848589459),(1359,9076671883759624347794),(1360,135254359990407),(1363,126458267287699),(1364,175930249510944),(1365,127008023109774),(1366,1441214007192444960),(1367,13960339631),(1368,129207381500043),(1369,1053939081573400742),(1370,131953543487632),(1373,139103322112157),(1375,9076847549436611190990),(1378,2023644),(1379,1126029114626965672),(1381,135254360268950),(1383,13208620921142909927527),(1384,873790147669377158),(1386,129204361674891),(1387,114363102445713),(1388,13893157039),(1390,76473782561672416254984396),(1391,9076834010047607652486),(1395,124528251687765581783891993),(1396,10067493003),(1397,1058442681200550027),(1400,123709823721632),(1403,9150666052578712027296),(1404,1117015862554853409),(1405,1116981226327212048),(1406,702645112874147868),(1409,977398780709625990),(1410,1925267),(1413,4543636121564092401994488598618144),(1415,8154384215269987958920),(1416,1121528814205984976),(1418,10738704519),(1420,39881505204134218898388170430679998496),(1422,1139548161054572717),(1424,13356005721448725102666),(1425,1121528813870252208),(1428,132505110650929),(1431,9298240000211928080416),(1432,5608467799828595679289),(1435,828761298623971474),(1436,554661820739554943553971159065),(1437,139103993348301),(1438,96217536315537),(1439,126458200187019),(1442,10537279630),(1447,82471493050457),(1451,11745362059),(1453,123709823844505),(1454,13208918158718316372038),(1456,10335928353),(1457,544757697290793403921059741836),(1460,13960339591),(1463,132506252337287),(1464,9076834013346411167912),(1466,13208413754460270772294),(1468,136904701657257),(1471,1121530463808970968),(1473,10738606219),(1477,1080952430986657816),(1483,7302553858654636807934968194465862),(1487,16779256039),(1489,10738647179),(1493,10738671758),(1494,74357461319992925412966534),(1495,15772426445),(1497,15234949258),(1501,36574175471422334782791712),(1505,113810192122001),(1511,135251071598739),(1513,2048231),(1517,136904768684216),(1518,13892845703),(1523,2048139),(1525,16510550231),(1534,1013430876330262673),(1536,2072796),(1537,139104396075234),(1539,16778502237),(1543,175930249445408),(1544,139104932921525),(1550,113809990828177),(1552,135254359851097),(1565,1441220608355901472),(1567,14315123789751940145186),(1570,13429788193594314203180),(1572,14905419600110645796898),(1576,10268860558),(1581,16980558059),(1582,123705595478158),(1586,873796744135131270),(1587,101716571013289),(1588,14429716627),(1590,9076834030390720249999),(1591,9076834030390720249990),(1593,113260167282749),(1595,135253755658318),(1596,7158124910807975280774),(1597,127005942472854),(1598,13893132463),(1599,8265082711149895884847),(1601,10268844167),(1602,118208238690451),(1603,788225053686874250),(1606,9335169526511208620205),(1615,123705327009934),(1618,118211325583495),(1622,14497276054),(1624,8301958174457740894356),(1625,96217066496016),(1626,118207299010694),(1627,118209446797447),(1628,118207299068047),(1629,62266099870727869073277062),(1630,9150512881256066981969),(1634,96768768532615),(1635,75264709168105197135134887),(1639,13577348635934797389871),(1646,1630362445917470767),(1652,1117024664621293736),(1653,74959009283906837427200087),(1654,1310867),(1655,9076671883757678051462),(1657,1117015863091470423),(1658,14497276051),(1661,1080981022584717456),(1662,106663836344454),(1664,1117015867252736089),(1665,7896134288640320413774),(1668,15101173914),(1678,1008925627905581208),(1681,100949106403997718168330257),(1685,13208386729564038815782),(1686,9298086833846011830353),(1689,135800894472334),(1693,135805458464938),(1694,9298194954321929101383),(1696,10738704531),(1699,2040043),(1700,2072825),(1703,135251876954259),(1704,9298276032309361516649),(1705,87971467477131),(1706,96218006134923),(1707,1108011966600429702),(1711,873794545111908490),(1715,135805525647586),(1717,1035945575932084363),(1719,128658095628442),(1720,10335969422),(1734,13960339651),(1737,132502896590993),(1739,135252279419015),(1740,1121531561172869304),(1743,118209849475219),(1745,127008022921391),(1746,136904432885932),(1751,927840490828922958),(1752,1107986675550961811),(1765,75264709082511512360452249),(1766,9261387045017488916633),(1768,11807051242930184847408),(1772,9076671883759691620518),(1777,122408351372412926619615298),(1783,123315045737123898500644930),(1784,1107986675483852915),(1789,50180425894263872336332128754988285986),(1792,127005942472857),(1793,96218006110353),(1798,74357461319992925412966543),(1799,10537353369),(1800,1286297),(1830,1360165705768886310),(1834,4125806661722910743014263376384913609589063714),(1837,132506252443793),(1839,123709823778905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4c1fac6fb0969 0xc142e884fe8ae3 0x3cc3dd45ab8606 0x16ee2fe85bc81e7) (w 0xc0c17f834d0819 0x16f61968252869b 0xe045bc8547158d 0x38443dd45d3838a)) (q (w 0x17ee0a283c08bcb 0x1e641d68c2108f5 0xbfc09e814502b6 0x45c076860f0602) (w 0x17f61f1849488f7 0x210404d88270466 0x1af4038860f08f6 0x4f40ad8799028a))) (q (q (w 0x1b3a23dc0ed022e 0x186e6a0871d17ba 0x1eec38684270819 0xbfc30d81591432) (w 0x186e23d88450606 0x1bec0ad8a690725 0x10341d6870b0f32 0xc0c18082ff136a)) (q (w 0x186c420847b108a 0xe4c21385e48727 0x380a1c9c47b108a 0xe4c424447b82b6) (w 0xc0c18285ba8727 0x179612c85bb8b7a 0x21943dd80db0196 0xd361a68425084e)))) (q (q (q (w 0x17944d482a1038d 0x53c1a6884501da 0xd3642483930fb6 0xe4e18082ff0ae1) (w 0x1d4c0628b830d9d 0x1e640b1813f0282 0xd341c9807100f2 0x1f6c26f87988727)) (q (w 0xd3417e81c701ce 0x2864386840d083a 0x1eea0e3c2ff0606 0x185c07a886507aa) (w 0x1c342e7840d038e 0xbfc1728a1909fe 0xd342de8303060a 0x15f4137873681eb))) (q (q (w 0x16ec27f83fb0bc2 0x111c43287bb055a 0x211441b841d088a 0xc141c9884101ea) (w 0x16f418583030ff2 0x393207ac4f1069a 0x8d414f8141032e 0xbf40b5885d01da)) (q (w 0xa3a0e3c34d028a 0x217428783a1046a 0x11145bf862d0996 0x71c43485ab10ca) (w 0x125412c85cf0d76 0xc0c18285bb09fe 0x3d40a2860d0b7a 0x276c43441c7869a))))) (q (q (q (q (w 0xc2e2de860d0b56 0x173c20683d501e5 0x286427f82e50e1a 0xc1417f830b10ca) (w 0x211407a834d0606 0x3ce2de8827038e 0x1cc427d80ed1249 0xbfc2dd849d04b2)) (q (w 0x183c0798855060a 0x143c316886481eb 0x103446f841d0c26 0x127438685cf0e62) (w 0xc1417f8a1909fe 0x3cc42a85bd0606 0xd32079c0f5108a 0x21942d588691362))) (q (q (w 0x3ce2de80f30c06 0x211416685fb02d5 0x2174355840d0d3e 0x6ec0ce86150c26) (w 0x21a427d88df16ea 0x16ac386826f0e62 0x28642dd84ff093a 0x213418282fd05fe)) (q (w 0xd3418180010ff2 0x21542de80f30422 0x6432830b10ca 0x21745908741095d) (w 0xc0442c83851326 0x6ac30185bd060a 0x352443485db01e6 0x111410040f38002)))) (q (q (q (w 0x143c14f862d01a2 0x1cc427d88df032e 0x127438682590b9e 0x215450c85bb09fe) (w 0xc0c18282ff01e6 0x4301834d0b7a 0x21e04381428003 0x3ce0ad8c850f05)) (q (w 0x3d642581570f35 0x7e411a82310365 0x245488cba82d7 0x6ce0718113001e) (w 0x19fa0ddc1470b31 0x1ee000807d00f6 0x145c27a834907cd 0x71e321834480fb))) (q (q (w 0x7e6490849908cd 0x2042100c0e30a3d 0x5d60b78175093e 0x17242e583ad0c0d) (w 0xb962d6887c84df 0xd0a17ec4270765 0xb5c05c42ff855a 0x36c46f840b988f2)) (q (w 0x214171835a8603 0x2161cf8397082a 0x2ea181c9230781 0x1a4c33b82f7037a) (w 0x2a1446740bb8db6 0x1fb444d827911ee 0x383c225814502be 0x15ba182c11d19da)))))) (q (q (q (q (q (w 0x29da185c89b0de6 0x1c9c2a1801d0142 0x18f41c288cf01ae 0x33d4278846d0c86) (w 0x319412c828b154e 0x474004800f002e 0xd26105892c8143 0x250446187ff14a9)) (q (w 0xd3608e84b51316 0x9641a681971a9d 0x199c31e88cf0e4e 0x250400e85431472) (w 0x474495834d823a 0xe4e26788c286b7 0xc0a182c35b0609 0x367c4db82a10366))) (q (q (w 0x38c1ad80a1154e 0x12c2050cced028a 0xa6c533846d0c7a 0x8b451888cd0c06) (w 0xc0c26b82a1055a 0x1b4400780170fda 0xc143e6828b0916 0x9cc3d58ced028a)) (q (w 0x3e071811d069a 0x57444d827905f9 0x222c1a68273001e 0x38c67681450142) (w 0x122c38c835b023a 0x17b2007c3050f9a 0x421040a18356 0xc1600086468517)))) (q (q (q (w 0x270a1a6c0010dcd 0x433f435b8002 0x1036000868287ab 0x203a20ac001149d) (w 0x46f144218002 0x111e0008dee888b 0x15a2258c0010ad9 0x448844d78002)) (q (w 0x13fe00088e689bf 0xe32113c001044d 0x421a438d8002 0x10d62ff89928003) (w 0x9b228bc4051949 0x138c000426d8bfe 0xc5e19a83168003 0xcca054c5ff0151))) (q (q (w 0x10dc00143338c16 0x5260a4854c8007 0xd2050c32d0141 0x180c12440358c06) (w 0xa3619b828c8493 0x13040a282fd1135 0xe84233813f0f9a 0x84c08f809101b6)) (q (w 0x222c24587190a32 0x10de11983468427 0x16a260cafd0fe1 0x6ac0498805140a) (w 0x291413f84368127 0x8cc10c45198eae 0x77c28c80710a3f 0x24c24a86bb003a))))) (q (q (q (q (w 0x65c39c82f08a33 0x8cc49785530fe6 0x183400981df0a32 0xf9228cc093003a) (w 0x109438d88c70576 0x1b644b483b3083a 0x22641d0802314ea 0x29141cd8aab0772)) (q (w 0x1d5c28c88c90122 0x12241c28093003a 0x312421184448a33 0x9fc33b83fd13de) (w 0xe6c49987a10742 0x96c048839f148a 0xb44245853d0da2 0x1ec43c987a30f52))) (q (q (w 0x7427887570a32 0x24e24483850126 0x9fe00384030edd 0xecc44f82ff0f85) (w 0x2fac20e83210882 0x286424a89690db6 0xbc44f4860f0026 0xe6c1d08449077e)) (q (w 0x1c843ab8013148a 0x244049827f0046 0x2445b0409386be 0x2aac033821284ff) (w 0x24c00e89f504fe 0x35aa109c11f0122 0x24410982ff8d7a 0x8b44814213823e)))) (q (q (q (w 0x84c17f81ab00b6 0x27d408f827f0122 0xc5419780848427 0x2cfc307801305e2) (w 0xe5c6748504810b 0x35c17883311346 0x4c2368643070a 0x214306811b0912)) (q (w 0x2f9a042c0930426 0x17a042c0850c7a 0x119a02fc1e3040e 0x143c567409386c6) (w 0x46e30186350602 0x81e11980790431 0x34aa109c1ab1271 0x177c008427f85c2))) (q (q (w 0x314454f40119122 0x177c0a186030576 0x21ac2d689ef11aa 0x20b400e80711122) (w 0x344170c3f51a46 0xb82178c891075a 0x2244178801101b6 0x2544b34011875a)) (q (w 0x4544fa42e1803a 0xbfe116821a85e3 0x8a459b81cb0329 0x8a449a8ab4865f) (w 0x2540038c87065e 0xe21b1c0090352 0x132c4f3836106ae 0x2456284d28073))))))) (q (q (q (q (q (q (w 0xfa1abc52f0352 0xacc18e829704f6 0x240a01fc1a9001a 0x27d401f8039028a) (w 0xd5c2768499090e 0x180c3078baf011a 0xcbc1b1852f09a6 0x1c643800d0012)) (q (w 0x6a404a8229045a 0x173c19e403981d2 0xf54342403f91f6 0x22404d879c811b) (w 0x49c47081ec84f7 0xc760bc830702fa 0xcbe0be898f03d9 0x7b6197864303d9))) (q (q (w 0x7b40bc8c7d1085 0xcf60ae8140865f 0x45c38a82cf0aad 0x75c1abc46d0216) (w 0x65c24f84a286c3 0x1c8c256890d099e 0x199c0e28643096a 0x7b403886ef065e)) (q (w 0xd861b08179063a 0x45c2ab82d70e29 0x20b44b143638216 0x219c2d382230742) (w 0x1c5417a806f10be 0x11bc243872314de 0x119c0e2805d0c86 0x286437e836308da)))) (q (q (q (w 0xe1c0eb89b112ee 0xc741b086ef065e 0x11ec250422382f2 0xd8c42f8467097a) (w 0x1c8c537897705ea 0x71402e86430c7a 0xe1c188831303ae 0xc740f686ef065e)) (q (w 0x75c1ab822302f2 0x14820f6c01702f3 0xbec31b827106a2 0x88e36887190cee) (w 0x1213bc27718f5 0x7ec111400588de 0x7217ac43d07e6 0x8b4624831d9462))) (q (q (w 0x7960f2801c86a3 0x3e63f980f90fd9 0x22621abc4450301 0x5ec0e743498692) (w 0x55c44b41cf82fa 0x145c0a041578f4e 0x72075c0eb028a 0x72c0fe4361895a)) (q (w 0x119a0e5c2290456 0xeec053422b890e 0x51426384cb0902 0x34241714397896e) (w 0x37411584b7072e 0x3ac3b28145027a 0x554072813c81bb 0x51463480eb12f2))))) (q (q (q (q (w 0x5144ad40e581ba 0x5145c183d6827b 0x39606e80e5027a 0x47c08b881914d5) (w 0x51463480dd01ca 0x73402340dd81d6 0x90a023c0af0166 0x72057c9d71596)) (q (w 0x3c38940b39b26 0x3ae125801c81cb 0x12ac1de8a8b0771 0x1ec61f413d828a) (w 0x165c29582dc80f7 0xa841a14105820a 0x92e1a68350839b 0x7da0d1c1a30039))) (q (q (w 0x1423541f784b2 0xb7616689a6800b 0xf02171c2cd0ced 0xab4235848f0c92) (w 0xe5e168867a86a3 0xd6a1cfc9e50039 0x11c41d3801f0e02 0x27bc38486fb06a6)) (q (w 0x7e24e84b508d6 0x29da148c5ef0521 0x5e42ad435381ae 0x72c63d435b802e) (w 0x91616882448773 0x21f21dec2bb1c01 0x2ea1dfc4390b82 0x2a1c10d43d5845e)))) (q (q (q (w 0xb442eb421d843a 0xf6e1ed88b287e7 0xee60d582770771 0x2d3a0ddc2ad0375) (w 0x38643e857701c2 0x143c60788f507cd 0x17442d385a3045a 0x303c59483e687eb)) (q (w 0x1dfc3bd86db11e6 0xb441fa855d0852 0x20dc01143e78ba2 0x10f21fac41d084a) (w 0x1002111c3ab0446 0x269a220c4e309ca 0x126c5fe444583be 0xe8c23a842c8893))) (q (q (w 0x1a2c26f838c885b 0x10a21c6c42d0546 0x1d3c111437786ee 0x33bc2f387be8447) (w 0x11c615082ad0602 0x21f421280e10045 0x27c0c7808281c3 0x19f415084711be2)) (q (w 0x21f443c81ab01c2 0xd4c00e40838c1a 0x1b44171822281c3 0x49e093801c831f) (w 0x88e2e083bf1199 0xb8e27184e5146d 0x18340d5830119dd 0x8b4150831c8603)))))) (q (q (q (q (q (w 0x5bc10b8816863b 0xd4e277801c82df 0xf52238c1e910fd 0x233c2a1834705a2) (w 0x7223ac4951156 0x85427d44098812 0xc7e307831e88f7 0x97420a44818082)) (q (w 0x228c40884448913 0x127c01144459172 0xa5e14b89a9032e 0x13c2d882930851) (w 0x76c2b285448527 0x15140cf85b483b7 0x1d2c3b183ef057e 0x1d7c16582cd0d16))) (q (q (w 0x6d413f419f893a 0xf041fd819f037e 0x942ce41b5899e 0x13dc27a819d0c32) (w 0x592012c4cf0656 0x1f543f284cf03be 0x3da0b2c7eb0fd2 0xba448b843d03f6)) (q (w 0x3de28882a50556 0x1f343e287b50f92 0x59c37b419d855a 0x215c3f481bf850a) (w 0x1f543f280f684ff 0x1d442f42e99246 0x197c14285cf0aba 0x126c0b386f70cba)))) (q (q (q (w 0x14ec0ce827f05d2 0x1e3203ac2c90c76 0x1584330828b0b9e 0x8c0c0849b0aba) (w 0x1ed43e48afd122e 0x1f2c3e680430f8a 0x59e72f83e68087 0x17820cec34d0e91)) (q (w 0x1f8a13fc06701ee 0x72a145c9890182 0x6a465b829d04c6 0x72077c0ef065a) (w 0x29b400e40998132 0xf940548a2887df 0xd540bf80a51646 0x159a052c5250bfe))) (q (q (w 0xe1440240a985a2 0x143c3bb417f98b6 0xb443b585f91552 0xdf4190841686ab) (w 0x76c0de838c86fb 0xf9626783471552 0x27e30182b9013d 0xae608c82df09b1)) (q (w 0xf3c01d8abf0035 0xb240138c728037 0xee2f080670542 0x122c3a782f51205) (w 0xc3c183831885eb 0x2bc41ee43198612 0x4f444c43dd8992 0x96c169853c827b))))) (q (q (q (q (w 0x105e221852285a7 0xd6e006801306b5 0x1fe03f840d0d2d 0x10e419582e306d1) (w 0xda6211841f0756 0x170a1aec11f06b9 0x2e0c389440d822e 0x7141b1846c887b)) (q (w 0x123e0e28a3486c7 0x26c55788e507bd 0x1286361846a87bf 0xb5c33784b3085d) (w 0xb5e245877508f2 0x34ec519811d065d 0x2140dc89430a46 0x9bc302432f870e))) (q (q (w 0x54c3ef44ad8b96 0x12ce3d9879112f6 0x12cc2c984790ac5 0x29fc12a44798b96) (w 0x12ce5ab86431512 0x1352115c1170455 0xc9619284a712de 0x7211bc17d046d)) (q (w 0x6a400e41e783ce 0x25604a801c8353 0x7204ec2110139 0x6ac00e42298452) (w 0x23e047801c8357 0x72044c0890039 0x78c00e409b8136 0x129e4f9801c83c7)))) (q (q (q (w 0x7225ec7550039 0x2b5400e44df95b2 0x13b6108898e89cb 0x1df2262c2110989) (w 0x31e400e44ef8422 0x137610884dc8a0b 0x7228bcc7d0039 0x323400e451994fe)) (q (w 0x1536633801c8a43 0x7222dc45b0039 0x16c00e455b9966 0x15864ec801c80b7) (w 0x722b2cd5f0039 0xf0c00e4567998a 0x114e229801c8787 0x722b4c9350039))) (q (q (w 0x368c00e456d900a 0x15c66ec801c8adf 0x722bbc21116e1 0x91c00e454f8a9e) (w 0x6c610881b0848f 0x2a722c9c21115bd 0x84429145978422 0x6860d0801c8a47)) (q (w 0x722d1c9d50039 0x2bac00e4135826a 0xd601a801c8b57 0x722d8ce030039) (w 0x284400e4195832a 0x16ee4fb801c8b6b 0x722e1c9b70039 0x2a3c00e41118222)))))))) (q (q (q (q (q (q (q (w 0x179e10888d68bcb 0x722f6cb3d0039 0x8441b745ef9482 0x178e10885e286df) (w 0x72209c4130039 0x10c400e40d581aa 0x17ee6aa801c8863 0x7221fc43f0039)) (q (w 0x9cc00e40a38146 0xaa6154801c84e7 0x7209bc211026d 0x64400e40d981b2) (w 0x87e10f801c8323 0x720e4c1c90039 0x40c00e4015802a 0xd3e1a7801c8207))) (q (q (w 0x6ca305cab30039 0x28400e41b38422 0x84e109801c8143 0x7202fc05f0039) (w 0x72c00e43bd877a 0x184e53d801c8397 0x7213bc2770039 0x9ec00e40398072)) (q (w 0x1206240801c84f7 0x105a0bfc17f0039 0x27c00e42118422 0xee61dc801c813f) (w 0x72180c3010039 0xc7c00e40838106 0x105e5ab801c863f 0x721efc3df0039)))) (q (q (q (w 0x12cc00e40ef81de 0x3400981ec803b 0x12ce06e802283db 0xeca1adc30906b5) (w 0x5640ad870f11de 0x159c1148141006e 0x1b4438c82fb045a 0x25444d848b0606)) (q (w 0xece1a7850485f7 0xeca0fdc1fb0961 0x35428c848d1392 0x12360a281550212) (w 0x12340f680b301e9 0x12364e489e881eb 0x11ac11c83b706ad 0x721abc34713de))) (q (q (w 0x854416401d82c2 0x3142b387168963 0x9043d78569087e 0x13842dc40c5845a) (w 0x5a405a44e189ce 0x15442cf83ee816b 0x190c197839b0786 0x57c06a432f8136)) (q (w 0x14644e486ee81ab 0x9041fd43c382b2 0x12145ad44e78f42 0x25da142c28509d6) (w 0x5640c885191392 0x1fcc0a587b0890b 0x6fe0df82848aa3 0x21e2142c2350801))))) (q (q (q (q (w 0x4742b0440188e2 0xc240f6855888e3 0x158608585308ab3 0x1e9a1c9c3931175) (w 0x11222b3c8c1137e 0x17343d4416982d2 0xf5a224c8771172 0x2240a2834f091a)) (q (w 0x5be0b8816e869f 0x15744b483410905 0x5c655686910db2 0x140c237855d0715) (w 0x5c60b882c90a7e 0x1e41d78541071d 0x1f8a1a0c2070a1a 0xb241678171004e))) (q (q (w 0x1784033803b0542 0x230c0f488c8804f 0x23241a087b08077 0x1ea40a587ea82e3) (w 0x29c54189f88683 0x1f4a1c5c0dd028a 0x15421c7c7b102a2 0x10940024483890a)) (q (w 0x6460c883c2800b 0xe3a0a4c15d0291 0x7843e843c38906 0x12360b1878e890b) (w 0x140e1ec80eb0875 0x14363d481510f95 0x14fe0be81770869 0xe6c34080ad07dd)))) (q (q (q (w 0x26c2f7814107be 0x110c59d8c5b0c1e 0x137a056c4430b5e 0xffc47484f50646) (w 0x264020889b112e 0x16f4056849d0e62 0x26c2f783b8815b 0x3821cdc0ad0647)) (q (w 0x2b41cd83df870a 0xd1a056c0ad0b8e 0x1412135c8c904d6 0x26c042856508e2) (w 0x2b4485839b8a2e 0x2b401c839a815b 0x26604c839a815b 0x110c19780ad815a))) (q (q (w 0x14bc04c432f8132 0xc8e1918099865e 0xcbe02d85a1094d 0x15b4197809b06c1) (w 0x6ac0568323070a 0x26604c85c70132 0x26204dc1e904fd 0x32426240ad8422)) (q (w 0x183c07686bd0b26 0x214582817c8193 0x164a108c0990a46 0x14ba13fc0e304ca) (w 0xe841cc4323815a 0xffc11a82c716ea 0xc8c44d889f112e 0xcbe04c849d0e62)))))) (q (q (q (q (q (w 0x229c461809b1171 0x1aec0b7848b0e9e 0x241457e409b892a 0x327c0b18a4b0bc6) (w 0x2c6219ec141067a 0x10c3e9439999d6 0xb2c16682ab055a 0x17840f489050592)) (q (w 0x122c3a7823500ce 0x36c04283988087 0xcbc011833d01c6 0x32604c80c90082) (w 0x24143f881ff18b9 0xcbc06488cd046a 0x26a064c0410132 0x292c10c852d125a))) (q (q (w 0xc8c06480710116 0x32604c84950d76 0xe6e2f083d1042d 0x17dc194819d1889) (w 0xe6c45d83930442 0x18416882cd04b2 0xf6c1b981df058a 0xcbc21285c10b5a)) (q (w 0x26c19e84050046 0x1d9c50c89690646 0x125434986bb0916 0x25c04c849d0e62) (w 0x3240748a650216 0x18412c839a833b 0x674466852d118e 0x3240748a650216)))) (q (q (q (w 0xc8c04c84950d76 0x42c12c80608193 0x3b435e84ef033b 0x50c0ce85928653) (w 0x1c40458032833b 0x26e04d88c68067 0x226c44b8d011615 0xab455d8302865f)) (q (w 0x10c23a87cd00da 0x8c1cc8013065e 0x67406d80e30652 0xcb4191809b0082) (w 0x1fc2021c0990192 0x2354482806d1576 0x219c122889f046a 0x32402188b3119a))) (q (q (w 0x5bc02083230136 0xcc04c84950d76 0xc8c04d84950d76 0x70c15e40438132) (w 0x1fb423a81a502b2 0xb3c1cd829f0536 0x77c03085d704b2 0xcb426c84950d76)) (q (w 0x1a5408580e90136 0x32402180e914ca 0x1432021c3230132 0x1b60a28bab0792) (w 0x2441a08d410e45 0x51444c806d0116 0x25e444087e280db 0x10ac2bd409b87ae))))) (q (q (q (q (w 0x32609f81ff1aa6 0x26c06483c9014d 0x175c17582cf152e 0x2eac09f80e30216) (w 0x1b425981450282 0xc8c02180990082 0x1aec020806d0066 0x2641918043092a)) (q (w 0x10e021814517ba 0x35040118ae70f6d 0x326274815d064a 0x1c4045806b1259) (w 0x2143ae87171ae2 0x125435d80ff118e 0x2264194868080d7 0x8440358043148a))) (q (q (w 0x24c41a441c38132 0x6ec07387908537 0x39e24586d1055a 0xc96296851f0f5d) (w 0x32407381e10499 0xa6c1e381f1064a 0x70c038808b0122 0x122c24a86bb00d6)) (q (w 0x2641088043070e 0x24bc0ac87f080d7 0xbf43d787d10466 0x25a41d083cb0b5a) (w 0x1a540118b691432 0x10c20280e90132 0x12242a940c980d6 0x18403982a5059a)))) (q (q (q (w 0xa6c2ec890303be 0x177444c88930f42 0xe841e383cb18fe 0x10140748a650216) (w 0x28644b4806b0086 0x2da406480990646 0x2262039c06b0096 0x39e52288a107e6)) (q (w 0x39c0398b6f113d 0x3a4532810b0192 0x10c04b80990646 0x2a443f8406b80d6) (w 0x3fc0a78af90e2e 0x38c06340738956 0x25e0a28bdd12f2 0x1cc04b83c712ad))) (q (q (w 0x244521813e818f 0x51406e8bdd018e 0x7d2021c04300d6 0x1854142828f06ea) (w 0x1cac3a584d10b72 0x1d7c6fd868b057e 0xaac368874f0d76 0x125424e82cb059a)) (q (w 0x8d403385e10916 0x1aec16582dc80d7 0x8d424a80670bc2 0x31e2e380428123) (w 0x1c92064c2750fa1 0x2c144b840bb8176 0x26429180850612 0x31c02184b90c1a))))))) (q (q (q (q (q (q (w 0x1c4045883e818f 0x65c67e8d710d76 0xc6429c8237092a 0x35c25c860d0132) (w 0x35e0428043070a 0xd443c888030499 0xf8c11987b10172 0x4746b880710116)) (q (w 0xe846c6897101c6 0x276c24a89ef0d76 0x31c306809907ea 0x2e604280430972) (w 0x1c404586bb0649 0x1d7438b8d71092a 0x31c04c80850172 0x1e8205cc0430972))) (q (q (w 0x22846b88a750116 0x21453589db12f2 0x26405c84950db6 0x94c02184b90c1a) (w 0x24205cc0430c1a 0x202444c889b03be 0xf5439240e79126 0x35e06380d6829f)) (q (w 0x59c20e848b129d 0x7844ed849712fa 0xe1c0f883c70b12 0x35c021860d0cd2) (w 0x58424641678172 0x2b9c11682330876 0x171a0e1c48b1206 0x299a0b3c04302ce)))) (q (q (q (w 0xa8453e80850e9a 0x1fc44828599045a 0x183443383310a02 0x7d61e3848b0da2) (w 0xe7456b80710649 0x1aec46683c703ea 0x31c29684950122 0x2640b388b3103e)) (q (w 0x2e605c804309e2 0x8da0b3cbab0a69 0x18345ee8d410e3a 0x27a4344853483eb) (w 0xf2c5114211828a 0x1c74300826112e2 0x2f741c382111a82 0x175a126c60d028a))) (q (q (w 0x27d403680331332 0x125435d80d70096 0x26412684ab17ba 0x183418c81f5018e) (w 0x35e02180b9028a 0x291c19d84990991 0x31c06b83c703e2 0x10c05c8145049a)) (q (w 0x9941064043870e 0x5f40bd83388173 0x165448580850172 0x2e630183cf079a) (w 0x31e4bb8a750031 0x884116855d0b05 0x25dc37780c7068e 0x35e0ef848b0da2))))) (q (q (q (q (w 0x77c03882010e45 0x65c6638217043a 0x3942f082a11be2 0x62c301890b010a) (w 0x10c04c84950d76 0x2141f440e5815a 0xcc0ce80e303eb 0x26424a86bb0076)) (q (w 0x10c05686031216 0x2e4021403b81ca 0x242c0fa8098815b 0x9fc01d80ad0086) (w 0x26401d83371216 0x25546b8403b8086 0x17841f182a100e2 0x2e66a48042815b))) (q (q (w 0x10c485809903ea 0x38c056849481cb 0x3c04c85ff046a 0xee021803b01ca) (w 0x1c8a056cd470085 0x264042890b01ae 0x35e01d80ad0086 0x1ec43d482d113d9)) (q (w 0x1c404583e30466 0x4742c98d7104b2 0x125434980d701c6 0x10c301890b0132) (w 0x119a045c0ad0172 0x10d44d18cfd05e6 0x242c1c2808b0156 0x2e405680430076)))) (q (q (q (w 0x22e055853e8077 0x10c301803b04a5 0x2b607681ac8077 0x307205cc1e910d5) (w 0x180404b8bc3123e 0x8440908d410e3a 0x372a04bc14517ba 0x5a400c40d78576)) (q (w 0x1fc02489770e2a 0x24b454b802102a2 0xbb416882cf04ba 0x42c2eb8061019a) (w 0xcc0a0813f01c6 0x1aec036816f03be 0x5145ee8387092a 0xec04b8d470956))) (q (q (w 0x73a00cc0990086 0x2f7404281c519da 0x41a010c603028a 0x1edc3fb84590576) (w 0x5c1e482e702a2 0x64010830f0026 0x25c301814517ba 0x147200cc03b0086)) (q (w 0x51404b801903e2 0x661c380430076 0x8600c831f1aad 0xce240830d07bd) (w 0x9e43538c83097d 0xb9421288750082 0x6443e88430106 0x240a01dc0330046)))))) (q (q (q (q (q (w 0x90406f834703f6 0x108c06d85ed0f5e 0x17cc2d68d01083e 0x1d3c1df803b0756) (w 0x8c00c848b0e32 0xd8201dc53b0066 0x10400381a9012a 0x10e00c83850826)) (q (w 0x9e41568c830f99 0x139438985ad05f6 0xec466800f01b2 0x6401980230086) (w 0x180c00c8c6e8067 0xee076831f0066 0xec0d58b0509a5 0x10e07680330c06))) (q (q (w 0x1266818e110b7d 0x4406d85ed0f61 0xfaa008c8c10fa6 0x23dc1b487e90322) (w 0xff417e80490022 0x122c3a7871913de 0x16fa036ca190dfa 0x21fc2c78089168a)) (q (w 0x1fe00c83ab04f2 0xef450083970bbd 0x1fc4f7806d0356 0x180c00c848b0da2) (w 0x14ec16f80430046 0x1d9410f40438066 0x15b2041c0ed154e 0x3b401d856f12b2)))) (q (q (q (w 0x10c1c280330c06 0x32c0228df08077 0x12423482bb01b6 0x27bc1fe841d1a06) (w 0x17b2022c6030032 0x6dc0c0408581b6 0x17dc113834d07f6 0x18143df846b0986)) (q (w 0x62c6d781ef010a 0x9e41da83b100fe 0x21c443a84cf008a 0x104c04f88771002) (w 0x1cc424586d1070a 0x10c01d8023093a 0xb62022c0330032 0x444058447047e))) (q (q (w 0x108c2378c0100da 0x17cc21c82e305fa 0x1cc402283ab02ea 0x122c24e87190e9e) (w 0xe1401d80230826 0x20a01dc0190086 0xc7c07684d30356 0x79c3ec40438032)) (q (w 0x8b415083f9011e 0xb7c46783471552 0x116007885f0c06 0x34406d86f30b39) (w 0x13dc0cb84d30107 0x122c36880451186 0x6443c88bb0aea 0xec00780430046))))) (q (q (q (q (w 0xe1204bc0330c06 0x12e4209871309ca 0x3c02180970356 0x6401986030076) (w 0xee00c8aa68067 0xee4150808909cd 0x3b4021803b0ade 0xab41e9403b8c1e)) (q (w 0x1e840428cf30f86 0x25e44f80c311d2 0x1f8c4bc81130515 0xb4416784e51142) (w 0x6ac25c867b07be 0x1b44437884b012e 0x8c24587670e9e 0xcc00c889b0076))) (q (q (w 0x1e842d583f88133 0x2aa411682410542 0x212c16f88a1068e 0x2f6a066c603002a) (w 0xd5206cc0c1039a 0x36445083470b22 0x3442ce841d14d6 0x65c28784d308ca)) (q (w 0xcac1ff84f709ea 0x1b4400c886f112e 0x180c24e87310916 0xe1420940d99132) (w 0x26400a80cd01b2 0xec011848b0da2 0xce00c80331136 0x3b42f082a10bd5)))) (q (q (q (w 0xec25c87648077 0x12541f180710d7a 0x8d430780ed0032 0x64483403b8066) (w 0x3661f1812c8133 0xb943eb8c8304f1 0xec01180190066 0xb3412f40df8082)) (q (w 0xa3c0e08271084e 0x178403385f30afe 0xec01180df0756 0x1aa06fc033046a) (w 0x2004438809103be 0xbd2072c01910fa 0xeac11a857f103e 0x37c27880e5020f))) (q (q (w 0x45406040df8066 0x6c46f881a502ee 0x1004639818b0366 0xa8400c86031086) (w 0x30601980670bc2 0x13fc28a86c10561 0x17cc14782fd05ea 0x19c13886750756)) (q (w 0x122c3a784410bc2 0x2644d340e5846a 0x30416684f10bb6 0x9c4220816f01ca) (w 0x19c4b4874f0d76 0x286424584950bc2 0x8c11a80df0c22 0x2e2a01dc0330076))))))))) (q (q (q (q (q (q (q (q (w 0x53449182790dd6 0x50420c841d022e 0x10426e80370d7a 0xcc24586d1119a) (w 0x3c30784d30032 0xf8a060c0ed0076 0x183c0388cb91496 0x30425c894d01da)) (q (w 0xcc01d8495001e 0x248c37587cc8183 0x92a06fca3b1906 0x240c23982a1054a) (w 0x220449187ed0606 0xe8c06f87130082 0x8c2d6822304f2 0x1b4438c84a50182))) (q (q (w 0x22ac40b88cd0916 0xec00c8879001e 0x11cc11785268183 0x248c3f683a71206) (w 0x45c4f7846b06d6 0x130c20c841d0642 0xdc35e86d104ea 0x131426e848b0f9a)) (q (w 0x21e442f8033089a 0x3c07684d30032 0xde06086030076 0x74c52580a9119d) (w 0x1d9435e80711972 0x12e4199800f10be 0x3b42698197006e 0x180c01d800f0066)))) (q (q (q (w 0x190c0fb40378182 0x42c4618a2f0a62 0x13dc27d86f31246 0x65c6418a3b010e) (w 0x1eac04184d3098a 0x3c45d85751322 0x1c3437e860310f2 0x8c24e87311432)) (q (w 0x11cc29340a98032 0x93c117825b08ee 0x240c29e81bd0616 0x1fb4181815f01a2) (w 0x22045c181431246 0x150c10387ab0102 0x21e41af811f1186 0x125435d848b0e32))) (q (q (w 0x12e438980190046 0xcc06080370152 0x36201bc03b001e 0x21bc13c87a100f2) (w 0x1aa01dc89b046a 0x36c0ac803d01ee 0x202444982ad0f86 0x178424a81e9046a)) (q (w 0xb3c3f1848b0e9e 0x22042f340a980ce 0x37c40d28183032e 0x226c425818b0362) (w 0x30600c81b310de 0x30427885db01cd 0x1f8c054889f143a 0x19c35d82a1059e))))) (q (q (q (q (w 0x226c59784950bc2 0x194019c033006e 0x31bc63680ee806f 0x252417b40a9866a) (w 0xa7c13181ca8183 0x6a4074809507f2 0x1040038009001a 0xcc2e38033065a)) (q (w 0x1241aa801081df 0xff403682fd083a 0x1fc368871913de 0x6419680230916) (w 0xcc01b80ef0572 0x151c70681948093 0xe042a78379073e 0x1b60d5832d0032))) (q (q (w 0x170c04a808f02f5 0x2c0c0d1407f8772 0xe440fe81c9051a 0x36942f282630712) (w 0x23c02d845303c6 0x1fc0748bad0862 0x6ac0508a0100da 0xdc19680ef0092)) (q (w 0x1a6a024c0330032 0x13643b689f508de 0x17ac279841d022e 0x71400d85e9017a) (w 0x100c19a84a301da 0x9e43b0401b8032 0x21d421285111906 0x1e52036c87d0fae)))) (q (q (q (w 0x27bc2128d011906 0x3a4196832b01b2 0x1b408383ab046a 0x6402480330082) (w 0x1002036c0370046 0xcc00c8843004e 0x1aec0b780e481b3 0x36450c849512d2)) (q (w 0x8c03680d98c22 0x1d92036c049006e 0x24205ec0bd05de 0x6443888010132) (w 0x3962788033044a 0x50c57d810b0cb1 0x24b410380710282 0x231c0c788f91212))) (q (q (w 0x8d42d6881f0a5a 0xcc27882250756 0x1b401b80e50046 0x16b446340f78092) (w 0x269c0eb81df064e 0xd6413882cd0aba 0x1aec5078aad02de 0x1c9438f84e30db6)) (q (w 0x33cc46e86370ec2 0x3941d580f701b6 0x8c03684f10066 0x3640248235006e) (w 0xde02480370046 0x112024c0ed0151 0x3bc01b84950db6 0xaec00082c280db)))))) (q (q (q (q (q (w 0x1bcc20f8aa9085a 0x7c48686db0e32 0x12d424a848b119e 0x8c15c85750106) (w 0x21e445588bb0092 0x640778033065a 0x35bc2f24001806e 0x114c25e81e30492)) (q (w 0x3b43898bad011e 0x40d5807f01d2 0x217c00c80ef00da 0xcc01b832d001e) (w 0x292c17c83e28003 0x3a400c86db01be 0xcb40208495003f 0xdc46680010066))) (q (q (w 0x1b60408ae88093 0x9e400f80a98e26 0xcb400785ad092a 0x2f401188cd0032) (w 0xdc01980010092 0xc0c4408278803f 0x1c4c3e682ad0b5a 0x8c00f80e901b6)) (q (w 0xcc4668049017a 0x7e00c8037001e 0x292c0158b0f0ed9 0x31bc63680af045a) (w 0x4196801b0836 0x7c019831701da 0x1364279401b8032 0x3b40e2801b0bd6)))) (q (q (q (w 0x6e00f80330032 0x14c448180d30e59 0x9d4261859d0aae 0x1f34379810b1246) (w 0xcc64180871476 0x21e445d80831156 0x26443d584950db6 0x8c00084b50df6)) (q (w 0x2a401b80190036 0x12d437d89910f56 0x22ec00d80230106 0x401b8879001e) (w 0xbe42fe401b8032 0x400c832d1496 0xb12015c033006e 0xa8408589230182))) (q (q (w 0x1c4c3a380871476 0xcc2e9854300da 0x401b800f10be 0xae015801b003e) (w 0x13f418581ef0175 0x14ac56e8c1108de 0x41424889b31a3a 0x36c43c88ab079e)) (q (w 0x6c05e85d30a86 0x400c885f003e 0x1c4c08f8033038a 0xdc007802b01d2) (w 0x1da40a7882e8093 0x248c3f68049119e 0x150c06d86f31156 0x6c05e802b0ba6))))) (q (q (q (q (w 0x401b8033003e 0xbf44e782068093 0x20e43c82790f56 0x150c04188810091) (w 0x36c38987cd0ba6 0x2f4011802b01d2 0x3c000801f0036 0x60198019006e)) (q (w 0x4443f181bb0f85 0x25c3d0802301e6 0x283c36d87670186 0x227c25a84950916) (w 0x226200dc01910de 0x125412286db019a 0x202444982b91142 0x226c019801b0c22))) (q (q (w 0xa845dd401b8002 0x7e2f485eb083a 0x320c0af8a6b12bd 0x8c197832b0076) (w 0x64437889b003e 0x6c44b8033065a 0xcba00fc001113e 0x227c00f80ed01b6)) (q (w 0x2cba00fc01b0002 0x212c0198019004e 0x7c00d80011136 0x303c39f85448037) (w 0x75c02588a10506 0x22642668453045a 0xc5d6808f00b6 0x1fc07480ed12f2)))) (q (q (q (w 0x6442580a10356 0x6c0198001065a 0x13c400080e68007 0x6c11280030036) (w 0x183c02140018066 0x6e00c8aa70007 0x1ebc00fc92f0fe1 0x6ec0314027818a)) (q (w 0x744fa80f91206 0xd6c24586d10002 0x71c01389b10c86 0x1b4a013c00106be) (w 0x1bd42c5887f0952 0xae25a890d0a22 0xac3d789bf11a9 0x9c4d8856704d6))) (q (q (w 0x6c01180190002 0x494675859c804f 0x3a4071811f0dde 0x15a421f808501a2) (w 0x6400d8023004e 0xe438940278002 0x1c4a015c00f06be 0x3c02d8229012a)) (q (w 0xfec1508b368067 0x15a4019822d156a 0x167201bc00f0002 0xdc06880db14f2) (w 0xac46184f7032e 0x400d80230aea 0x233445d801910f2 0x16cc07d4027804e))))))) (q (q (q (q (q (q (w 0x25dc19585310bf2 0x26c4092872313ea 0x38c0858117023e 0x15a421f80d101d2) (w 0x26c443f402b8032 0x643ce8241068e 0xc6c18880be8077 0xf7450a84c90896)) (q (w 0x10e0ae8487022e 0x1ec4289858d09ad 0x90427a87a30f22 0x240c267823f0476) (w 0x10c4d889f504d6 0xac01d81750656 0x8c00086030372 0x1dd425a8743121a))) (q (q (w 0x64013801b0916 0x38c08f86ee8057 0x1262b4843f01d2 0x16e12089fb1205) (w 0xac02487a70086 0x1022015c0010032 0x31cc47e404981d2 0xc0a031c0190f3a)) (q (w 0x2f6c08f82a118ba 0xdc068888f083a 0x13dc27a81970a1e 0x15d404788c30726) (w 0x8c4868713008a 0xc25a80490da2 0x3c45d86030916 0x6400080270056)))) (q (q (q (w 0x3a408f8970804f 0x1fc2015c569087e 0x1e3a01bc7af1202 0x20c4215855b00d2) (w 0x1d9c01b8511007e 0x12d42458063141e 0x25c201bc4d9065a 0x57401fc417162a)) (q (w 0x8c0e28036808b 0x13641e280450056 0x9c032832d0a5e 0x16c3d340378002) (w 0xcb40158045006e 0x429784d9078a 0x26c4294402b804e 0x9c0e2832d0056))) (q (q (w 0x36c2d1402b8002 0xab41fc87cd023e 0xcb402283030542 0xac42f800f119a) (w 0x71413480270002 0x3a43094027804e 0x574219803e8057 0xfa42758398806f)) (q (w 0x1e0c3a987170046 0x9c0b18ced1706 0x64506403f8002 0xec00040458542) (w 0x1fc437a82e88077 0x111202dc0190086 0x16c45f856700ea 0x1d3c1a380010076))))) (q (q (q (q (w 0x24344c5848b0ece 0x8c1668271096a 0xfec1b782cf008a 0x248a01dc0271496) (w 0xfc1b7803b0086 0xee00080270032 0x33b45c1875312e1 0x12c200403f82c6)) (q (w 0x116013803b0032 0x1fc43c883af058d 0x41b782cf0086 0x16e0138a4b0032) (w 0x11402d804b0acd 0x401d832d007e 0xd2c1b28542808b 0x21e43d58923119e))) (q (q (w 0x292c1a38345008a 0xec19681c5007e 0xee01380190002 0x5ec389818d0bc1) (w 0x2e0c3a987b702ee 0x1160b1813b19da 0xdbc0218d4913e9 0x64000803b008a)) (q (w 0xb3c260403b804e 0xeea02dc0670bc2 0x27d4150836d08fe 0x19605a80670bc2) (w 0xdfc5b182870c5d 0x90c26a850f1962 0xe8467d8d99051e 0x1a60ae84931b96)))) (q (q (q (w 0x217c0f489b110d5 0x9e00080270076 0xaf42a6851b08d9 0xee413b81610266) (w 0x8dc1808bb3179e 0x119407083df09ca 0x4013860d0356 0x122c368867a8077)) (q (w 0xdc01d81f313ea 0xee00080270c1a 0x36c3e682ad0605 0xec00788cd00fe) (w 0x9c000860d006e 0x2d431e89f48077 0x1d60138001173e 0xc282817d1c19))) (q (q (w 0x640ae84330bf6 0x5fa041c1ab08ca 0x18c4fa87910d4a 0xb3c25a8a0f0106) (w 0x18e24586d10cf6 0x27d417084bd18b9 0x18c0f9852f0142 0x1b4433d807505a2)) (q (w 0x401d85ff0916 0x95a031c0270356 0x139425e805f087e 0x3b43898035011e) (w 0x3c019807f01d2 0x6401d81ab00c6 0x2eaa019c0270002 0xd60b0844b067e)))))) (q (q (q (q (q (w 0x9c403580c91ca9 0x7a424e875f0bc2 0x24415f81df059a 0x8d425a8a0f0882) (w 0x126c0b8403b80ce 0x1c41c1812b0a66 0x354c02c80531102 0x6cc0ae803b0e8e)) (q (w 0x7a4048805b03ae 0x262c220816f006a 0x1bf416482a1141e 0x286403385e1096a) (w 0x9c00c84f10002 0x1f3201dc033046a 0x2043f68bab0376 0x233a02dc1631102))) (q (q (w 0x9c525834712ea 0x1d4c02d871280bf 0x122c368805f02c6 0xec466800f0002) (w 0x58c032403b8066 0x1a44ed89f480b7 0x178416482a100b6 0x9c306823500ce)) (q (w 0x64019803b0002 0xec022805e8077 0x131a000c0010066 0xce0b186630932) (w 0x113c22a84990245 0x25d405c40338066 0x217c1848307024e 0x16c2000c0270002)))) (q (q (q (w 0xd7c4b8402794d6 0x15746b381450b2e 0x110c245874f199e 0x59a01dc897113e) (w 0x165c4b880811102 0x104013803b065a 0xee00081450ea6 0x1c41a7823507ed)) (q (w 0x2be40ab82791756 0x51400c839507ae 0x422022c0010966 0xf406880db005e) (w 0x9c24a832b046a 0x4f4437889f112e 0x1143a9803b0082 0x400c84b3028a))) (q (q (w 0x284c18a8046804f 0xa542aa8c5b0b0e 0x159427281e700aa 0x10fc2b4875303ca) (w 0x12f2017c089010a 0x224017803f052a 0x5140138569087e 0xd74276402f8002)) (q (w 0xfc00081450cce 0xee01780270886 0x9c01d832d007d 0x77405b808c8077) (w 0x6640cd82a503b2 0x374410e82190e46 0x1c402c88b9118e 0x36c2258bab007a))))) (q (q (q (q (w 0x1060b78001028a 0x231c3e582ad1ba1 0xb441788976808b 0x1c409f810b0bae) (w 0x11401e892d01c6 0x1b4422089b10082 0x122c24a8a0f1316 0x40a28753096a)) (q (w 0xec0178027046a 0xee0df838a805f 0xdc2fd866704a9 0x9c00e80a70866) (w 0x40a2802b005e 0x1dc0ff85f4803b 0x112c5d580710892 0x1c5a020c4b3028a))) (q (q (w 0x29c03b84330bf6 0xf0c16880410a1a 0x51401580191362 0x16044b840418002) (w 0x11e19683cd1746 0x17e413285cf0325 0x120c04789f512e2 0x36c2258bab008e)) (q (w 0xcb401b80a70682 0xac00e84d90082 0xbc0138001028a 0x119433384ec803b) (w 0x16409b809d032e 0x642258bab00e2 0x15ca020c001028a 0x1f243c787bf0a22)))) (q (q (q (w 0x1041c78771055a 0x262c37d86d114b2 0x110c01d84b50916 0x292c00080190966) (w 0xee013801d005e 0x354443f85730f61 0x6424586d10ee2 0x73c6cb82a10083)) (q (w 0x165c2258bab00b2 0x29a023c145065a 0xde41b28047068a 0xbc52580010076) (w 0x112201dc027003a 0x36c5d5803d00e2 0xe3c1688076807b 0x296401e850d0716))) (q (q (w 0x51425a84950df6 0x292c00080190966 0x266c0ef850c808f 0x125415082eb007a) (w 0x11c196804b0082 0xbc00e8a4b0076 0x12cc0a28019004e 0x22044b8401d8002)) (q (w 0x33b44b840279522 0x257c5d58059005f 0x5143a980270a6a 0xee000801d0c1a) (w 0x1b4415087590089 0xf624584950502 0x74306803f0075 0x27a470883d68077)))))))) (q (q (q (q (q (q (w 0x1fa01fc03b0002 0xdc5e780a701b6 0x10630681450356 0x142412883891639) (w 0xf340678af708ae 0xb4403088c8808f 0x2c412c80470502 0xc4014800b053e)) (q (w 0xadc15984b9035e 0x42c02c809d0542 0x36c2258bab006a 0x292c00c860d028a) (w 0x400e803f0082 0x77c022400b8076 0x354c038821906be 0x29c1c5843312e2))) (q (q (w 0x12d4245898b0da2 0x6430681450972 0x7401f80411496 0xa6005803b0002) (w 0xf2018c3790689 0xe2c1c7803105a2 0x292c0058029014e 0x183401d803f0082)) (q (w 0x2e0008019003a 0x3c0a287530879 0x19e43f6400f8002 0x7443d580db0296) (w 0x2e0058001001e 0x2eac49d805919dd 0x3e30182bb12be 0x2a4400ec1550135)))) (q (q (q (w 0x3c08485350242 0x1372014c1450ea6 0x2eac1fc857913ba 0x383c08a82bb01b6) (w 0xa44f483d71a82 0xcc014c603028a 0x35a018c0010016 0x6402140358c06)) (q (w 0x4018800b0052 0xa40188035014e 0x2e00081450016 0x206408487f70cf1) (w 0x4c006884b02aa 0xa240934031802e 0x122c2bd82d10da2 0x33ac598813910d6))) (q (q (w 0xc2406e8e1108be 0x217c1898307061e 0x219c00680170026 0x400580310966) (w 0x26ec2ae85f0806b 0x12bc1408559141e 0x754435885b096a 0xb3c08580711362)) (q (w 0x2144af8bab046a 0x51401a84b70fba 0x2c018886710be 0x19e43ee40318002) (w 0x5440a587bd0fee 0xd6009800d05ce 0x1c40cb820b0435 0x2145d58235053a))))) (q (q (q (q (w 0xee30182bb01b6 0x1ef40aa822b1095 0x217c01a80310076 0x12dc0058001028a) (w 0x217c01a80310076 0x600081450016 0x2e1e0831d1205 0xd1c554822f0719)) (q (w 0xe14154820e8063 0x15b410981ab013e 0x5e201ac0010a4a 0x2cc2d589510d7e) (w 0x3ac04482290352 0x34cc334403b8002 0xd4c0f5805d0b6a 0xf600082290a42))) (q (q (w 0x9cc09a85bb1231 0x6a41238cfd15a2 0x224075803d0452 0xee01d80010166) (w 0x10a201ecc030001 0x30ec15582390ad6 0x19dc037847d0ba2 0x1f8c45083430f42)) (q (w 0x1dd40c48809113e 0x6424586d10e32 0xfe4fa80010b12 0x36c00d86790046) (w 0x7fc07f89788083 0x56470785191a82 0x2ce2021c0db0206 0x22843e182d10ba2)))) (q (q (q (w 0x10342564045913e 0x6c0118d01008a 0x14ec02080190c86 0xf601d8443007a) (w 0x21dc3d483ad0b59 0x11bc0514041918e 0x142e080ff0542 0x13da002c48b0e32)) (q (w 0xcac28583ad0962 0x21f445f87f10f5e 0x12d437d8041000a 0x1aa401240058032) (w 0x1e8416782ab0a0e 0x1f8c44b83431132 0x224c404886f113e 0x18f400d8023000a))) (q (q (w 0x12d4486848b0da2 0xa5a002c0430032 0x3fc38b404184b2 0xac20b8ced008f) (w 0x1f8a025c40d02da 0x227c3e184db0376 0x18f400d8d010096 0xf4002848b0da2)) (q (w 0xf9c65e40058076 0x34044f783a11a5a 0x1c6400081890086 0x6c01180190916) (w 0x17dc21084f48087 0xcac36681db05b6 0xffc44c82d11876 0x21bc44f88971142)))))) (q (w 0x6c01180431012 0x243424587750da2 0x1400c84b50e86 0x5aa002c03b007a) (w 0x2a24023403b854a 0x36c0af8c8300da 0x3fc00384ec807b 0x3c4430c86)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,240),(1,118207298822190),(2,74961887327293892102307872),(3,8671005609085956268079),(5,126997619916832),(7,1121502970581819526),(8,5111736737220398800566699388305432),(10,1121519462383353902),(12,207),(13,126458266542126),(14,67705454366216856577212441),(15,1116978477548306449),(16,1108011966599684142),(17,1753174),(18,487333201014085295931335507339718292783144),(19,9150693052731435917446),(20,136904231632929),(21,10738524206),(22,11585690271164783804463),(23,9150693052731637186694),(24,479170744280061570975029401504305687822361),(25,136904298741905),(26,136904700747822),(27,9150693069776349274158),(28,129207716864046),(29,307045703770550163687250190370),(30,1117019161693921377),(31,5111781306085308426602863827542048),(32,108205649932925011782918195),(34,623996741465752964470728818720),(36,135248990855214),(38,517972787932512298),(39,6368939089060312347606961734664232),(40,684626311486234648),(43,1107989424531357811),(46,16846266539),(48,58827227914266),(54,10067517579),(55,563016481593065501),(57,9150620964349528514593),(61,247611886060695529794364915727),(62,113652235457531251960594505),(67,84672462856327),(69,9187564043220945027206),(71,9597706286),(73,119311038955674),(76,128648095326251),(78,7600707155339020124207),(79,136900539998254),(82,75264524642109967228846224),(83,85772108693537),(85,136905372786883),(86,16711950551),(89,132502560841774),(99,792357792856376961318271705120),(101,136901144289430),(106,1085474173093027886),(117,132503030603822),(121,14429692049),(122,8892339525717347123233),(127,126452830773345),(128,127008761233574),(132,123155503128600),(140,139104932872306),(141,886440331730425470489683910759),(146,927821796849270862),(147,127008761233454),(148,132506655146153),(151,123709018054801),(154,873786848530481198),(164,1121528813467484317),(169,436897547668365329),(178,4036753423447950028778158224945612618683711516),(181,37480722140563735369343010),(185,3154354193),(186,1612415116274950179),(187,873790146729820294),(189,873796743799586950),(194,873793445264703622),(195,873797843311214726),(198,53803323949484890737025049),(207,492749472769627473792103531762765305020450),(208,132502561038382),(213,15503515694),(216,74357424237334899396075567),(217,113260234956847),(218,492749472769627473792103545274663363166240),(220,2015467),(221,175929980854297),(225,4888617850369031494939696251133984),(237,1630371791766306861),(240,132506252230809),(243,129204093018158),(246,1597611),(252,9187564039925631680666),(257,70730646652354481600380956),(258,1121528813870096557),(259,1360130521329647633),(260,1121528813870252205),(266,3288653839),(272,517973337956999210),(277,1843357),(297,2015346),(307,563016481593106461),(310,9187564043223227007144),(311,343041848581133682446881382027504432832544),(314,25841274978329),(315,127005740941358),(317,78620316254224),(328,42041906585667374165319780396774629528),(329,2329628196230645466265750490579259381543389325587950927906),(331,108205650059051640208244815),(333,8634085111983881183246),(339,74357498236005668575887560),(343,1008923428546789520),(346,623997044324473768516387455091),(361,563013182520991791),(362,1711436585663029293),(363,75264708897825988647583773),(371,107212048482320),(382,12986944724889504055321),(383,1360184397399375886),(386,37480390175749196260900892),(402,91283050019886548323262478),(409,1121523315238314134),(417,11806925099258993901600),(419,8389001248),(422,1824012830304206920),(424,4612231007314519523353),(427,2535548817784013865869289741090833),(431,1925259),(433,5387070839947434803242),(443,517249969260297448407202804071014118785058),(445,8265136755452319170704),(446,616568497394396769846455304342),(450,15705333875),(454,479138343840596640478122039811007288967193),(473,67707003892721253980946465),(478,136904701059118),(480,4026990624),(497,130875296446934208800358414),(498,33070399911348821093008706892134319846123033067545),(504,1693419988130267192),(511,8634112177563386011744),(515,135255501365443),(517,136905372663977),(519,1540279456911474710),(520,1540314091594899526),(521,8523413693231168118830),(522,255045873156951779398740230154),(523,10738556974),(532,1711436585663037500),(535,1711436585662906428),(538,1121528813870399654),(539,68722631114769),(545,15436898419),(549,15100756121),(550,16711868569),(552,76171514222283411542409331),(557,810744701494034478),(560,614092616688573660393064562838),(565,53332488683552),(572,58491143595842385560922584426161643552),(573,13208332681418425901071),(578,9150670551778212118552),(581,413),(583,1135030265628426354),(586,432),(590,420),(591,13208332681419566997542),(592,137445463752736),(593,16510378070),(602,424),(604,15503253619),(605,9298280544710786883699),(609,175925417476121),(610,74357424084193818086105135),(617,1107976777865773171),(621,2072733),(622,74357424084193818690084911),(624,203417369485362),(626,129203757473838),(628,1085491218274820249),(630,1126029114626621487),(635,517972787932479526),(636,927827290380238880),(641,8892344060107528740910),(642,7157994304219489812526),(643,960738189015586722443776229393),(645,6509953053),(654,1121528813467484320),(662,1117021358501781547),(666,123155772538913),(667,1117020816129196200),(670,58827899027503),(685,80273945772048),(687,1013431426757615810),(688,10402365490),(689,871584748658467005220858331168),(693,277331515939561726010775109666),(695,127008022921262),(696,9076671883759691546670),(699,9076834013346411118639),(702,66527433523256),(706,139103053217825),(716,175925618802717),(717,135254427492499),(718,463919145969901590),(721,84672462807086),(722,9298275991627162722397),(726,544988887064903712),(733,132502762119214),(734,114),(738,69521130482871455388450832),(740,76170222544830296958304288),(741,76169927396920719559032864),(746,11878727712),(747,58827899002906),(765,87971467452462),(770,8265105228602035347534),(771,8264825971336050040848),(772,544961395582771217),(773,1053939081372024878),(823,563003285641101341),(827,175925887369248),(828,10537345174),(837,15089887040847405711394),(841,3547451),(852,3186983),(861,3547439),(862,14429667470),(868,2048249),(870,14020088512500852293692),(887,1035908187906162790),(893,3481935),(902,3514711),(906,702641815480746012),(907,1116972981198831736),(929,3481963),(937,10738606215),(942,1116977929001156728),(943,3449203),(946,14429675654),(956,563016481593065532),(970,9150512881256066572303),(987,684627416971264024),(1004,96768432914478),(1018,4462655056206179551408873255616652),(1019,10134568984),(1036,5756041752418271895585),(1046,12322888959833724805134),(1078,792726998207307791),(1088,10537279627),(1089,136904768397462),(1132,7140032149418681856698464980369440),(1153,4026925088),(1154,3221487645),(1158,3481959),(1175,3221463057),(1185,2023578),(1189,100949106403997718168084494),(1199,10738679961),(1204,3514721),(1208,9150693052730697662598),(1210,2072807),(1211,1134987379708313724),(1212,1008886590141939808),(1217,135804786811034),(1235,50180425894265383641185104880162127906),(1237,8523269561546861363345),(1240,2072801),(1257,10537230429),(1261,2072822),(1268,123155772473377),(1271,53332220182560),(1274,16912711741),(1291,10537320590),(1292,428),(1293,11585118287070046167066),(1299,12323366350190788861966),(1308,2048147),(1309,10537279623),(1322,1360145914492403726),(1333,123155705282656),(1338,1441220603389673489),(1360,135254359990407),(1363,126458267287699),(1364,175930249510944),(1368,129207381500043),(1406,702645112874147868),(1416,1121528814205984976),(1418,10738704519),(1432,5608467799828595679289),(1447,82471493050457),(1454,13208918158718316372038),(1473,10738606219),(1483,7302553858654636807934968194465862),(1493,10738671758),(1511,135251071598739),(1513,2048231),(1537,139104396075234),(1539,16778502237),(1565,1441220608355901472),(1572,14905419600110645796898),(1593,113260167282749),(1595,135253755658318),(1615,123705327009934),(1622,14497276054),(1626,118207299010694),(1646,1630362445917470767),(1654,1310867),(1662,106663836344454),(1664,1117015867252736089),(1686,9298086833846011830353),(1694,9298194954321929101383),(1696,10738704531),(1699,2040043),(1700,2072825),(1766,9261387045017488916633),(1784,1107986675483852915),(1799,10537353369),(1837,132506252443793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f4446a82750061 0xc6459881f10fa 0x28644b4803d000e 0x4601848b0da2) (w 0x1b32003c0190886 0x30ec118822f06ee 0x22841a382d10ba2 0x42c48809113e)) (q (w 0x10e24587750da2 0x172c011841d1959 0x1c06d8679007e 0x110c0008c030086) (w 0xfe00280190a76 0xfc23c8c070ac5 0x28644b48043000e 0x429d8c030c86))) (q (q (w 0x1e00280190886 0xfe3f581bb0f95 0xb3c3d9827502c9 0x1842eb825b059a) (w 0x28ec043810b007e 0x42c480ff01d2 0x12d43a1848b0da2 0x5ac33b40438c8a)) (q (w 0x130c2a4819f06ce 0x14b4267822104ea 0x21f445f87d1118e 0x191402188b3103e) (w 0x122c36880010b12 0xf400c84b50e86 0x42c2eb803e8087 0x3a451d808713ea)))) (q (q (q (w 0xc424586d101fe 0x28644b4803d0086 0xc600c848b0da2 0x1f8c1a1803b1209) (w 0xee404864509b6 0x1f462483ed0699 0xd1c168842f0b6e 0xec45082d30ba2)) (q (w 0x33740ef854906ce 0x227c44b83ff1132 0x1b44449880910de 0x243424587750ece) (w 0x12743af84b50e86 0x5cc3f5403b8032 0x5cc3ef403d8f52 0xa84020403f8f3a))) (q (q (w 0x133c16785990582 0xfc10387a70f22 0x122c368803d03be 0x243424a86930d76) (w 0xc9201ec019096a 0x137201fc0190f2a 0xf408b81431286 0xfc07f800901d2)) (q (w 0x125435d803b0062 0x1e72002c005000e 0x25c2003c7bf0c12 0x183432184e51472) (w 0xaf2004c1ab0972 0x9dc5e7859b01fa 0x104c07680030ade 0x6ac00483850252))))) (q (q (q (q (w 0x400280190c1a 0x1f4c06d89aa8007 0xf0413382a1055a 0x57c036802e8013) (w 0x2bf41e0402f81b6 0x11842cd40098012 0x3b43b2806d12e2 0x1692018c60d005e)) (q (w 0x3404022846b0012 0x9c4fa802f0062 0x1430684b913b6 0x19e45a785ca8013) (w 0x1ea2013c01901b6 0x65c1f18a550466 0x3b435e84d300e2 0xd443c740318d76))) (q (q (w 0x34042d683ad1a5a 0x31c55880310046 0x11e423781170366 0x1c640138563000e) (w 0x6424584950da2 0x235421b87ae800f 0x12e430689db000e 0x1e00280030012)) (q (w 0x1c3d084371141 0x14004860d13b6 0x70c01140038006 0x2e0c2af89f50e2e) (w 0x396c4d8812f19da 0x41ec84cb0a06 0x1600181630ea6 0x45c2648093098d)))) (q (q (q (w 0x131455084d2800f 0x260c01b400981da 0x26c40014027822e 0x11f4012856a8063) (w 0x174403786a90852 0x1f4c01185070472 0x1f243da87bf0f1e 0xab457e801b0f8a)) (q (w 0x240c00582a50556 0x243401889f50782 0x122c25a86d10eea 0x9c00285890032) (w 0x96001800103c2 0x1e0ae8487000d 0xf0448182ad00a1 0x1c002803113ea))) (q (q (w 0xc00081e1004a 0xa4c1d2882c804b 0x38c0a1829700e2 0x13c38b875d04b2) (w 0x162429d803906be 0x21f440f88b30002 0x1a4c24587750032 0x12d448686fb092a)) (q (w 0xea441640318046 0x133c27b8b97042a 0x26c446a8031118e 0x1a2c011832b0e7a) (w 0xa84151801b117e 0x1bec486823d0472 0x12d449783c10016 0x21f440f88b30b12)))))) (q (q (q (q (q (w 0x1f4400287af0032 0x78401387f1059e 0x2e01280030002 0x2c0038233003d) (w 0xc00280250f5e 0x13a40a887b68007 0x17ec28283b30ab6 0x51401580011a82)) (q (w 0x14140a5855a800b 0xac20b8ced0e2a 0x160018005028a 0x45c707801d0211) (w 0x6cc0908145162a 0x1c00180050032 0x1d4c07f8a6a800b 0x51429a895f13d2))) (q (q (w 0x1d4c306802e800f 0xc0a2853513d2 0x1c44f400b800a 0x2eac02c800b00e6) (w 0x27a429a875312be 0x1e0028003028a 0x2e00381e10001 0x1de46768b8312ed)) (q (w 0x396c237858513ea 0x2c0538001028a 0x2e00380050006 0x43a981e1014d) (w 0x51c242401d828a 0x1c00e800b0fe2 0xe0008003000a 0x1752002c159001d)))) (q (q (q (w 0x61c3db845b031a 0x17ec0c2817702f6 0x124002809f1a82 0x40a480290c06) (w 0x5dc26940078006 0x1f22005c0030c06 0x3e3df878f1296 0xd1c55481bd06ad)) (q (w 0x2004438827b0986 0x7624586d10032 0x1e8c3d383e50f51 0x34b400e817502a6) (w 0x54007842705fa 0x4d40a180710016 0x180c02480350032 0x1d0c48686fb0da2))) (q (q (w 0xa42458719096a 0x133c23d400b8006 0x4400783470656 0x1f0c3df87c90f96) (w 0x11aa00ec0230032 0x182a00fc42713a6 0xcac11684fb032e 0x225c1ff88a1068e)) (q (w 0x16ec00e801f10de 0x12d437d890d0016 0x45c4ed801b0046 0x1401a80190372) (w 0x52401486030092 0x1c0ad80030002 0xabc1bd87f4800f 0x14c1368209040a))))) (q (q (q (q (w 0xccc0d381431106 0x131426981150a4a 0x407980ed196a 0x2e00c81b30c06) (w 0x1edc37784270b39 0xf84182401b824a 0x103c1db8a7506e6 0x18143ce846b13de)) (q (w 0x286438686d110e2 0x7601180190916 0x3a00fc6070b89 0x7c03c83ad05fa) (w 0x48400d8881003a 0x12d437d848b0e32 0xa6a007c0230032 0x220430380790372))) (q (q (w 0x21bc44b89790b3a 0x180c26280d1001e 0x2c01180190366 0xabc22e8450801f) (w 0x152c4ba8b110976 0x22c44080a5070a 0x2c007852517a6 0x40a48029000a)) (q (w 0x640d980030c06 0x137450b4005800e 0x6cc00284b901d2 0xc00c80070c06) (w 0x180c16b8c76800b 0x21bc3ef80078032 0x46c3f5400b8032 0xb5c20e817b0fd2)))) (q (q (q (w 0x33f400885cb0b46 0x12400c89db0372 0x180c14e80d501e2 0xa406d80cb0016) (w 0x12d448682bb1b9a 0xef400086c9089a 0x168a005c003000a 0x1f8c4bc82cf0ac2)) (q (w 0x32c12c800b002a 0x1b2406d82bb1b9a 0xc00286030092 0x13e415080068017) (w 0x134a003c0190fbe 0x180c0248cfd023a 0x1742d3400f8006 0x9bc1d080b301d6))) (q (q (w 0x180c00c89db0b92 0x8c25580010d92 0x12ac0148021000e 0x2c00180050c06) (w 0x79c1ff84fa800f 0xa842b887d9032e 0x240c1e0890d045a 0xb3c19584b5011e)) (q (w 0x1f8c44b802312f2 0xa4010801510de 0x1430180490032 0x7e2003c0070006) (w 0x3c008c903045a 0x180c4ed89f5000e 0x3e00280030002 0x27d400781310021))))))) (q (q (q (q (q (w 0x430189db0a3a 0x3e0038003000a 0x29a008c1b50fd5 0x1c00781450a06) (w 0xd400580050002 0x9f40d840078006 0x420586310aee 0x2a9c004400b8c06)) (q (w 0x6400380030c06 0xdc412d816a8013 0x133c66e853d009a 0x31cc43b80990a16) (w 0x21bc40088750fbe 0x3e00c84b50e86 0x37c402b80db0521 0x1fa200ac603053a))) (q (q (w 0x1b442cc87e50022 0x4625a87430916 0x127a00ec41d0941 0x7400fc89707fe) (w 0xa840058015032e 0x18f400781750022 0x243430885890c8a 0x8c0008d47096a)) (q (w 0x1f7c337887e801f 0xe3444b401190de 0x16743e484e11182 0xa6406880db04b2) (w 0x13da00ac2a1053a 0x7646088c91a7a 0x863f4832b0405 0x74010866f003d)))) (q (q (q (w 0x440ba8015032e 0x8bc150800b083a 0x27d448183c10462 0x1c640048023001e) (w 0x1d7c25a890d0916 0x180c6a38019093a 0x260018005000e 0xa007c0ad0005)) (q (w 0x107420840119a92 0x1e74005832b007a 0xf0411982a10f4e 0x8c00889f51206) (w 0x1401981b9001e 0x286438680090c06 0x1600c80070006 0x140a2851d0051))) (q (q (w 0xbfa002c0010006 0x1aec35e837d00e2 0x12540cb8cfd01da 0x276c1c28435056a) (w 0x17fc00380190372 0x400280030972 0x21b441640038b7a 0x240c173822d075a)) (q (w 0xb4407a80b30946 0x12d44ed86fb10d6 0x215c07f88670c06 0x341848001024e) (w 0x210c0f68013060e 0x16001884b0032 0x6406880db0035 0x4c00b8cb50046))))) (q (q (q (q (w 0x123a003c003001a 0x180c00384c50232 0x3418480ff10ce 0x212c18880170626) (w 0x2362002c003000a 0x1c643fb86791032 0x15f424582ad1662 0x276c433850f084a)) (q (w 0x14055860d054e 0xc240008cb50046 0x5c009830f001a 0x16001884b0032) (w 0x8b42d4886d144d 0x1f7425a892f0df6 0x1400081ed0456 0x8c00c884310ae))) (q (q (w 0x4c00b800d196a 0x14dc17380078006 0xc3c00081a10166 0x26001800d03da) (w 0x396c42d846309d9 0x327c085809d0bae 0x6ec3de87f70896 0x1f744fa848b0da2)) (q (w 0xc2400089b10456 0x64009800d000a 0x26004800310ce 0x94c0038b5d10b5) (w 0x32d4011832b0372 0x2425a890d0c06 0x210c42b8013002e 0x7b405982e70032)))) (q (q (q (w 0x1e001800d0002 0x133c27b81db0829 0x43c086836304b6 0x1f7450d81df005a) (w 0x6e4115886b10b6 0x8c19588511362 0x12543498603196a 0x1400484b50e86)) (q (w 0x215c009800d002e 0x1c00c80031086 0x269c086807a800f 0x77c52a82d507e2) (w 0x216c2e882d31436 0x190c129886b0fba 0x21443fd89b10456 0x143c080819709e2))) (q (w 0x122c3ba8767080e 0x19a424a86930d76 0xc1c1848127000a 0x219c30680191086) (w 0xc00080070156 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  intro h29 h32 h55 h59 h61 h79 h91 h95 h96 h101 h105 h109 h119 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3993,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1108 82),(R u98 Z2163 98),(R u127 Z3050 127)⟩,⟨⟨(R u79 Z328 79),Z4115,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u82 Z1329 82),(R u109 Z2356 109),Z3318⟩,⟨Z613,(R u34 (R u1 Z1666 1) 34),Z2630,Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1948 98),Z2800,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4014,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1161,Z2226,(R Z3096 u59 59)⟩,⟨⟨Z378,Z4140,Z378,Z378⟩,Z1394,Z2381,Z3489⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),Z2671,Z3762⟩,⟨(R u91 Z948 91),Z2011,Z2904,Z3909⟩⟩,⟨⟨⟨Z187,Z4079,Z187,Z187⟩,(R u32 Z1202 32),Z2253,(R u127 (R u109 Z3162 109) 127)⟩,⟨⟨(R u65 Z437 65),Z4157,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2476,Z3587⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1795,Z2710,Z3803⟩,⟨(R u18 Z985 18),Z2042,Z2947,Z3929⟩⟩,⟨⟨⟨Z275,Z4097,Z275,Z275⟩,(R u91 Z1264 91),Z2275,(R Z3229 u128 128)⟩,⟨(R u91 Z548 91),Z1546,(R u34 (R u18 Z2551 18) 34),Z3633⟩,⟨(R u79 Z810 79),(R u98 Z1840 98),Z2756,Z3848⟩,⟨Z1046,Z2067,Z2991,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1115 82),Z2175,(R u127 (R u91 Z3057 91) 127)⟩,⟨⟨(R u79 Z334 79),Z4119,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1337,(R u109 Z2361 109),Z3327⟩,⟨Z617,(R u98 (R u65 Z1695 65) 98),Z2644,Z3719⟩,⟨(R u82 Z906 82),Z1959,Z2859,Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4021,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),Z2231,Z3113⟩,⟨⟨Z389,Z4144,Z389,Z389⟩,(R u32 Z1411 32),(R (R Z2404 u15 15) u45 45),Z3498⟩,⟨Z720,Z1754,Z2680,Z3773⟩,⟨(R u91 Z960 91),Z2018,(R (R Z2910 u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨Z194,Z4085,Z194,Z194⟩,Z1215,Z2257,Z3196⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1500,(R (R Z2485 u111 111) u128 128),Z3594⟩,⟨Z790,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),Z3816⟩,⟨(R u82 Z1000 82),Z2046,(R Z2961 u105 105),Z3934⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,Z1288,(R (R u109 (R Z2325 u105 105) 109) u111 111),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u32 Z1617 32),(R u98 (R u82 Z2577 82) 98),Z3641⟩,⟨Z818,(R Z1877 u45 45),Z2768,Z3859⟩,⟨(R Z1070 u93 93),Z2117,Z2997,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4005,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R Z2195 u59 59),Z3071⟩,⟨⟨(R u79 Z341 79),Z4123,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u91 Z1376 91),(R u109 Z2365 109),Z3335⟩,⟨(R (R Z640 u15 15) u45 45),(R u98 Z1731 98),Z2652,Z3745⟩,⟨(R u82 Z912 82),(R Z1983 u55 55),Z2878,Z3896⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1187 32),Z2239,(R Z3120 u128 128)⟩,⟨⟨Z402,Z4148,Z402,Z402⟩,(R Z1418 u27 27),Z2450,Z3536⟩,⟨(R u79 Z751 79),Z1778,Z2691,Z3787⟩,⟨Z966,Z2025,Z2921,Z3917⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4089,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1229 u96 96),Z2262,(R Z3200 u61 61)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u32 (R u29 Z1504 29) 32),Z2511,Z3614⟩,⟨(R u32 Z794 32),(R u34 Z1813 34),(R (R Z2747 u101 101) u119 119),Z3828⟩,⟨(R u82 Z1011 82),Z2053,Z2966,Z3938⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,(R u18 Z1299 18),Z2341,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z565,(R u32 Z1626 32),Z2594,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z2781,Z3866⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3007,Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4010,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R Z2221 u111 111),Z3091⟩,⟨⟨Z345,Z4136,Z345,Z345⟩,(R (R u91 Z1389 91) u95 95),Z2370,Z3397⟩,⟨(R u109 Z651 109),(R u98 Z1737 98),Z2656,Z3758⟩,⟨Z924,(R (R Z2006 u101 101) u111 111),(R Z2884 u55 55),Z3904⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,(R u32 Z1196 32),Z2243,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z421 1),Z4153,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1429 91),Z2459,Z3542⟩,⟨(R (R u79 Z771 79) u95 95),Z1791,Z2699,Z3794⟩,⟨(R u18 Z973 18),Z2030,(R (R Z2934 u59 59) u61 61),Z3922⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4093,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1235,Z2268,(R Z3224 u128 128)⟩,⟨(R u79 Z543 79),(R u32 Z1513 32),Z2537,Z3618⟩,⟨(R u79 Z804 79),(R u98 Z1828 98),(R Z2751 u101 101),Z3832⟩,⟨(R u29 Z1025 29),Z2057,Z2977,Z3943⟩⟩,⟨⟨⟨Z310,Z4110,Z310,Z310⟩,(R u82 Z1319 82),Z2345,(R u63 Z3272 63)⟩,⟨Z595,(R u32 (R Z1630 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3683⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1923 34),Z2788,Z3875⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3016,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3994,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1109 82),Z2170,(R u127 (R u91 Z3051 91) 127)⟩,⟨⟨Z329,Z4116,Z329,Z329⟩,(R u82 Z1331 82),(R u109 Z2357 109),Z3319⟩,⟨Z614,(R u34 (R u1 Z1668 1) 34),Z2640,Z3703⟩,⟨(R u82 Z901 82),(R u98 Z1949 98),Z2802,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4015,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1176 u95 95),Z2228,Z3099⟩,⟨⟨Z379,Z4141,Z379,Z379⟩,(R u32 Z1406 32),(R u63 Z2388 63),Z3491⟩,⟨Z699,Z1746,Z2673,Z3763⟩,⟨Z950,Z2013,(R (R Z2906 u119 119) u128 128),Z3910⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4080,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1211,Z2254,(R u127 (R u109 Z3164 109) 127)⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2479,Z3589⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1796,(R (R Z2721 u55 55) u61 61),Z3806⟩,⟨(R u82 Z997 82),Z2043,Z2956,Z3931⟩⟩,⟨⟨⟨Z281,Z4098,Z281,Z281⟩,(R u91 Z1265 91),(R u109 Z2312 109),(R u63 Z3235 63)⟩,⟨(R u91 (R u79 Z550 79) 91),(R (R Z1547 u93 93) u96 96),(R u34 (R u18 Z2557 18) 34),Z3635⟩,⟨(R u79 Z812 79),(R u98 Z1841 98),Z2757,Z3849⟩,⟨Z1052,Z2080,Z2992,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1120 82),Z2181,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u91 Z1369 91),(R u109 Z2362 109),Z3328⟩,⟨Z618,(R u34 Z1714 34),(R Z2645 u119 119),Z3721⟩,⟨(R u82 Z907 82),Z1960,Z2871,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1181 u95 95) u119 119),Z2233,Z3117⟩,⟨⟨Z393,Z4145,Z393,Z393⟩,(R u32 Z1412 32),Z2435,Z3500⟩,⟨Z721,Z1763,Z2681,Z3774⟩,⟨(R u91 Z961 91),Z2019,(R Z2911 u128 128),Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4086,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1218,Z2258,Z3197⟩,⟨⟨Z497,Z4162,Z497,Z497⟩,(R u32 (R u29 Z1501 29) 32),(R (R Z2486 u111 111) u128 128),Z3595⟩,⟨(R u32 Z791 32),(R u34 Z1802 34),Z2731,Z3817⟩,⟨(R u82 Z1007 82),Z2047,(R Z2962 u105 105),Z3935⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4102,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1290 18),(R (R u109 (R Z2326 u101 101) 109) u111 111),(R u63 Z3265 63)⟩,⟨(R u79 Z556 79),(R u32 Z1618 32),(R u98 (R u82 Z2583 82) 98),Z3644⟩,⟨Z821,Z1905,Z2776,Z3860⟩,⟨(R Z1074 u93 93),(R u34 Z2119 34),Z2998,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4006,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1130,(R Z2196 u59 59),Z3085⟩,⟨⟨Z342,Z4133,Z342,Z342⟩,(R u91 Z1377 91),Z2367,Z3339⟩,⟨(R u79 Z645 79),(R u98 Z1732 98),Z2653,Z3747⟩,⟨(R u82 Z914 82),(R Z1984 u55 55),(R Z2880 u55 55),Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1190 32),Z2240,Z3121⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,(R u91 Z1423 91),Z2453,Z3538⟩,⟨(R u79 Z752 79),Z1780,Z2692,Z3789⟩,⟨Z970,Z2026,Z2922,Z3918⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4090,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1232 u96 96),Z2265,(R Z3201 u61 61)⟩,⟨⟨Z516,Z4166,Z516,Z516⟩,(R u29 Z1507 29),Z2512,Z3615⟩,⟨Z795,Z1824,(R Z2748 u119 119),Z3829⟩,⟨(R u82 Z1012 82),Z2054,Z2968,Z3939⟩⟩,⟨⟨⟨Z303,Z4107,Z303,Z303⟩,(R u18 Z1303 18),Z2342,(R u63 Z3269 63)⟩,⟨Z572,(R u32 (R Z1627 u31 31) 32),Z2597,Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z2782,Z3868⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3010,Z3960⟩⟩⟩,⟨⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2222 u105 105) u111 111),(R Z3092 u59 59)⟩,⟨⟨(R u79 Z346 79),Z4137,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R u91 Z1390 91) u95 95),Z2371,Z3399⟩,⟨(R u109 Z653 109),(R u98 Z1739 98),Z2664,Z3759⟩,⟨Z936,(R (R (R Z2008 u101 101) u111 111) u119 119),Z2897,Z3905⟩⟩,⟨⟨⟨Z159,Z4031,Z159,Z159⟩,(R u32 Z1197 32),Z2247,(R u127 Z3152 127)⟩,⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1430 91),Z2460,Z3543⟩,⟨(R (R u79 Z772 79) u111 111),Z1792,Z2700,Z3799⟩,⟨(R u18 Z974 18),Z2031,(R (R Z2935 u59 59) u61 61),Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4094,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1242 29),Z2269,(R Z3225 u128 128)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u32 Z1515 32),Z2538,Z3619⟩,⟨(R u79 Z805 79),(R u98 Z1836 98),(R (R Z2752 u101 101) u119 119),Z3833⟩,⟨(R u29 Z1032 29),Z2059,Z2978,Z3947⟩⟩,⟨⟨⟨Z316,Z4111,Z316,Z316⟩,(R u82 Z1322 82),Z2348,(R u63 (R u32 Z3273 32) 63)⟩,⟨Z597,(R u32 (R Z1631 u31 31) 32),(R (R Z2620 u55 55) u59 59),Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1942 98),Z2793,Z3876⟩,⟨(R u18 Z1094 18),(R u98 Z2158 98),Z3017,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),Z2171,(R u127 Z3055 127)⟩,⟨⟨Z330,Z4117,Z330,Z330⟩,(R u82 Z1332 82),(R u109 Z2358 109),Z3323⟩,⟨Z615,(R u34 (R u1 Z1669 1) 34),(R Z2641 u119 119),Z3704⟩,⟨(R u82 Z902 82),(R Z1955 u101 101),Z2804,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4016,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),Z2229,Z3111⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,(R u32 Z1407 32),(R u63 Z2390 63),Z3495⟩,⟨Z704,Z1751,Z2678,Z3764⟩,⟨(R u91 Z951 91),Z2015,(R (R Z2907 u119 119) u128 128),Z3911⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4081,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1212,Z2255,Z3177⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3591⟩,⟨Z777,Z1798,(R (R Z2722 u55 55) u61 61),Z3809⟩,⟨(R u82 Z998 82),Z2044,(R Z2959 u105 105),Z3932⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,(R u91 Z1277 91),(R (R u109 (R (R Z2323 u101 101) u105 105) 109) u111 111),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u79 Z551 79),(R (R Z1549 u93 93) u96 96),(R u34 (R u18 Z2560 18) 34),Z3637⟩,⟨Z814,Z1850,Z2762,Z3854⟩,⟨Z1053,(R Z2086 u45 45),Z2994,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1121 82),(R Z2191 u59 59),(R u127 (R u91 Z3062 91) 127)⟩,⟨⟨Z336,Z4121,Z336,Z336⟩,(R u91 Z1370 91),(R u109 Z2363 109),Z3331⟩,⟨(R u29 Z624 29),(R u34 (R Z1729 u2 2) 34),(R Z2646 u119 119),Z3722⟩,⟨(R u82 Z909 82),(R Z1979 u55 55),Z2872,Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,Z2235,(R Z3118 u128 128)⟩,⟨⟨Z399,Z4146,Z399,Z399⟩,(R u32 Z1413 32),Z2436,Z3503⟩,⟨Z722,Z1770,Z2682,Z3784⟩,⟨Z962,Z2020,Z2912,Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4087,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1224,Z2259,(R Z3198 u61 61)⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 (R u29 Z1502 29) 32),Z2488,Z3596⟩,⟨Z792,(R u34 Z1810 34),Z2735,Z3823⟩,⟨(R u82 Z1008 82),Z2051,(R Z2964 u105 105),Z3936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4103,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1293 18),(R (R u109 (R (R Z2328 u101 101) u105 105) 109) u111 111),(R u63 Z3266 63)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u32 Z1620 32),(R u98 (R u82 Z2586 82) 98),Z3654⟩,⟨(R Z829 u96 96),(R u34 Z1906 34),Z2778,Z3861⟩,⟨(R Z1075 u93 93),(R u34 Z2122 34),Z3003,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1135,(R (R Z2217 u105 105) u111 111),Z3086⟩,⟨⟨(R u79 Z343 79),Z4134,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u91 Z1387 91),Z2368,Z3341⟩,⟨(R u79 Z646 79),(R u98 Z1735 98),Z2654,Z3756⟩,⟨(R u82 (R Z916 u66 66) 82),Z1991,(R Z2881 u55 55),Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1191 32),Z2241,(R Z3122 u128 128)⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,(R u91 Z1424 91),Z2456,Z3539⟩,⟨(R u79 Z755 79),Z1789,Z2696,Z3791⟩,⟨(R u18 Z971 18),Z2028,Z2932,Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4091,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1233 u96 96),Z2266,Z3209⟩,⟨⟨(R u79 Z539 79),Z4167,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u29 Z1509 29),Z2513,Z3616⟩,⟨(R u32 Z796 32),(R u98 Z1826 98),(R (R Z2749 u101 101) u119 119),Z3830⟩,⟨Z1021,Z2055,Z2969,Z3941⟩⟩,⟨⟨⟨Z306,Z4108,Z306,Z306⟩,(R u18 Z1306 18),Z2343,(R u63 Z3270 63)⟩,⟨Z575,(R u32 (R Z1628 u31 31) 32),(R (R Z2615 u55 55) u59 59),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z2783,Z3873⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3013,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4012,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1155 u31 31) u55 55),Z2223,(R Z3093 u59 59)⟩,⟨⟨Z349,Z4138,Z349,Z349⟩,(R (R u91 Z1392 91) u95 95),Z2374,Z3446⟩,⟨(R u109 (R u79 Z657 79) 109),(R u98 Z1740 98),Z2665,Z3760⟩,⟨(R Z938 u27 27),(R (R Z2009 u111 111) u119 119),Z2898,Z3906⟩⟩,⟨⟨⟨Z173,Z4032,Z173,Z173⟩,(R u32 Z1199 32),Z2250,(R u127 (R u109 Z3153 109) 127)⟩,⟨⟨(R u1 Z426 1),Z4155,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1446 u96 96),Z2461,Z3553⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1793,Z2706,Z3800⟩,⟨(R u18 Z981 18),Z2039,(R (R Z2938 u59 59) u61 61),Z3927⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4095,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u29 Z1254 29),Z2271,(R Z3226 u128 128)⟩,⟨(R u79 Z545 79),(R u32 Z1516 32),Z2539,Z3620⟩,⟨(R u79 Z807 79),(R u98 Z1837 98),Z2753,Z3835⟩,⟨(R u29 Z1037 29),Z2060,Z2989,Z3948⟩⟩,⟨⟨⟨Z319,Z4112,Z319,Z319⟩,(R u82 Z1323 82),Z2349,(R u63 (R u32 Z3274 32) 63)⟩,⟨Z610,Z1659,Z2624,Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1943 98),Z2794,Z3877⟩,⟨(R u82 Z1103 82),(R u98 Z2160 98),(R u127 Z3045 127),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1114 82),Z2172,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z331 79),Z4118,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u82 Z1334 82),(R u109 Z2359 109),Z3325⟩,⟨Z616,(R u98 (R u65 Z1689 65) 98),(R Z2642 u119 119),Z3716⟩,⟨(R u82 Z903 82),Z1958,Z2805,Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1179 u95 95) u119 119),Z2230,Z3112⟩,⟨⟨Z388,Z4143,Z388,Z388⟩,Z1410,(R u63 Z2399 63),Z3496⟩,⟨Z719,Z1752,Z2679,Z3765⟩,⟨(R u91 Z952 91),Z2016,(R (R Z2909 u119 119) u128 128),Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4082,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1214,Z2256,Z3194⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3593⟩,⟨(R u32 Z789 32),Z1799,(R (R Z2724 u55 55) u61 61),Z3813⟩,⟨(R u82 Z999 82),Z2045,Z2960,Z3933⟩⟩,⟨⟨⟨Z288,Z4100,Z288,Z288⟩,(R Z1286 u93 93),(R (R u109 (R (R Z2324 u101 101) u105 105) 109) u111 111),(R u127 Z3253 127)⟩,⟨(R u91 Z554 91),(R (R Z1550 u93 93) u96 96),(R u34 (R u18 Z2561 18) 34),Z3639⟩,⟨Z816,Z1855,Z2767,Z3858⟩,⟨Z1065,(R Z2089 u45 45),Z2995,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4004,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,(R Z2193 u59 59),(R u127 (R u91 Z3063 91) 127)⟩,⟨⟨(R u79 Z340 79),Z4122,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u91 Z1375 91),(R u109 Z2364 109),Z3333⟩,⟨(R u29 Z626 29),(R u98 Z1730 98),Z2647,Z3726⟩,⟨(R u82 Z910 82),(R Z1982 u55 55),Z2875,Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1184 32),Z2236,(R Z3119 u128 128)⟩,⟨⟨Z401,Z4147,Z401,Z401⟩,Z1414,Z2446,Z3521⟩,⟨Z723,Z1777,Z2690,Z3786⟩,⟨(R u91 Z963 91),Z2021,Z2920,Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4088,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1227,Z2261,(R Z3199 u61 61)⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 (R u29 Z1503 29) 32),Z2499,Z3613⟩,⟨(R u32 Z793 32),(R u34 Z1811 34),Z2744,Z3826⟩,⟨(R u82 Z1009 82),Z2052,Z2965,Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4105,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1297 18),Z2329,(R u63 Z3267 63)⟩,⟨(R u91 Z558 91),(R u32 Z1623 32),(R u98 (R u82 Z2587 82) 98),Z3658⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),Z2779,Z3862⟩,⟨Z1076,(R u34 Z2125 34),Z3004,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4009,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2219 u105 105) u111 111),Z3087⟩,⟨⟨(R u79 Z344 79),Z4135,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R u91 Z1388 91) u95 95),Z2369,Z3384⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1736 98),Z2655,Z3757⟩,⟨Z917,(R (R (R Z2005 u101 101) u111 111) u119 119),(R Z2883 u55 55),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,Z2242,(R Z3123 u128 128)⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R u91 Z1428 91),Z2458,Z3540⟩,⟨(R u79 Z761 79),Z1790,Z2697,Z3792⟩,⟨(R u18 Z972 18),Z2029,(R (R Z2933 u59 59) u61 61),Z3921⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4092,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1234 u96 96),Z2267,Z3220⟩,⟨(R u91 Z541 91),(R u29 Z1510 29),Z2525,Z3617⟩,⟨(R u32 Z797 32),(R u98 Z1827 98),(R (R Z2750 u101 101) u119 119),Z3831⟩,⟨Z1023,Z2056,Z2972,Z3942⟩⟩,⟨⟨⟨Z307,Z4109,Z307,Z307⟩,(R u82 Z1316 82),Z2344,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z585,(R u32 (R Z1629 u31 31) 32),(R (R Z2616 u55 55) u59 59),Z3682⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z2787,Z3874⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),Z3015,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4013,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1158,Z2224,(R Z3094 u59 59)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R (R u91 Z1393 91) u95 95),Z2375,Z3488⟩,⟨(R u109 (R u79 Z659 79) 109),(R u98 Z1742 98),Z2670,Z3761⟩,⟨(R Z941 u27 27),(R (R (R Z2010 u101 101) u111 111) u119 119),Z2901,Z3907⟩⟩,⟨⟨⟨Z176,Z4033,Z176,Z176⟩,(R u32 Z1200 32),Z2252,(R u127 Z3161 127)⟩,⟨⟨(R u65 Z434 65),Z4156,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1452 29),Z2474,Z3582⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1794,Z2707,Z3801⟩,⟨(R u18 Z983 18),Z2040,Z2940,Z3928⟩⟩,⟨⟨⟨(R Z244 u101 101),Z4096,(R Z244 u101 101),(R Z244 u101 101)⟩,(R Z1259 u27 27),Z2273,(R Z3227 u128 128)⟩,⟨(R u91 Z546 91),Z1545,Z2541,Z3632⟩,⟨(R u79 Z808 79),(R u98 Z1839 98),Z2755,Z3837⟩,⟨(R u29 Z1038 29),Z2063,Z2990,Z3949⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4113,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u82 Z1325 82),(R Z2354 u45 45),Z3317⟩,⟨Z612,(R u34 (R u1 Z1663 1) 34),Z2629,Z3688⟩,⟨(R u18 Z894 18),(R u98 Z1944 98),Z2795,Z3879⟩,⟨(R u82 Z1107 82),(R u98 Z2161 98),(R u127 Z3049 127),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
