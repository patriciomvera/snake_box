import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2457769 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136351656640566) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 35737416605713) (lf 16443416725) (lf 1121531562716496056)) (node (node (lf 114908697059465) (lf 133055537627226) (lf 114908697059465) (lf 114908697059465)) (lf 66524816023577) (lf 68725718605853) (lf 3506487)) (node (lf 972878684850667668) (lf 9298023808194401697948) (lf 1108013067185963206) (lf 3342709)) (node (lf 1482915) (lf 1679437) (lf 132506990739664) (lf 15369207836))) (node (node (node (lf 11208417415) (lf 12885540928) (lf 11208417415) (lf 11208417415)) (lf 133602945163411) (lf 53332287348821) (lf 1711436585663037500)) (node (node (lf 10403111059) (lf 16108003440) (lf 10403111059) (lf 10403111059)) (lf 136902151184537) (lf 123709890863261) (lf 3227973)) (node (lf 14698111123) (lf 581699) (lf 9150634525732254580904) (lf 3539325)) (node (lf 127005338427527) (lf 1712209) (lf 9224480056519836844210) (lf 1335374))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 12416622741) (lf 136904298930391) (lf 1139544861982818492)) (node (node (lf 30238247673863) (lf 133057014022256) (lf 30238247673863) (lf 30238247673863)) (lf 1126003273486450858) (lf 15101296856) (lf 3359067)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 1126029664987136170) (lf 131951059927056)) (node (lf 1400875) (lf 1080978823225868432) (lf 139104933028053) (lf 16644333688))) (node (node (node (lf 95118293082253) (lf 16912449614) (lf 95118293082253) (lf 95118293082253)) (lf 1107986675685277862) (lf 51133398278171) (lf 3522845)) (node (lf 118209782145171) (lf 106115557187741) (lf 1941733) (lf 3342691)) (node (lf 53330676293657) (lf 13490512009) (lf 8855504637150434525356) (lf 126454038577176)) (node (lf 7315234859) (lf 981902380739747986) (lf 16577781975) (lf 16241770610)))) (node (node (node (node (lf 1204363) (lf 12482887738) (lf 1204363) (lf 1204363)) (lf 62126769446929) (lf 1540279456911474710) (lf 16980599003)) (node (node (lf 114358941237384) (lf 15369764960) (lf 114358941237384) (lf 114358941237384)) (lf 136901614297269) (lf 68725987057693) (lf 3440955)) (node (lf 50031738724379) (lf 1581121) (lf 1108012517094375590) (lf 3424633)) (node (lf 1482925) (lf 14027432139) (lf 1990771) (lf 133051376877596))) (node (node (node (lf 13745036271623) (lf 12885729344) (lf 13745036271623) (lf 13745036271623)) (lf 8929043885775664726162) (lf 53332287348761) (lf 139105067245789)) (node (node (lf 14161240211) (lf 16644874360) (lf 14161240211) (lf 14161240211)) (lf 9150418326558640242840) (lf 9298167940976811344076) (lf 3342663)) (node (lf 120409073868947) (lf 630857) (lf 7315742795) (lf 10939924496)) (node (lf 8486285992611741450374) (lf 62128917192783) (lf 2007157) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 16643981379) (lf 10403045515) (lf 10403045515)) (lf 16443154581) (lf 136903762043033) (lf 3187075)) (node (node (lf 47832446984199) (lf 138554706460786) (lf 47832446984199) (lf 47832446984199)) (lf 1548349) (lf 1859683) (lf 3539291)) (node (lf 1261718) (lf 117661167575174) (lf 1941613) (lf 85772107743256)) (node (lf 96218878664843) (lf 63228026200147) (lf 9298276040563618513108) (lf 12483674170))) (node (node (node (lf 918828892453707914) (lf 15369683030) (lf 918828892453707914) (lf 918828892453707914)) (lf 1515577) (lf 1558295504352788506) (lf 3227941)) (node (lf 118209782145159) (lf 103916399599773) (lf 57731273482279) (lf 3309929)) (node (lf 352291) (lf 15638143177) (lf 925799) (lf 136349643374616)) (node (lf 7315234829) (lf 6241820755) (lf 2039929) (lf 105565330604086)))) (node (node (node (node (lf 2617434119) (lf 15369453626) (lf 2617434119) (lf 2617434119)) (lf 63225878470707) (lf 119311441748119) (lf 16846315707)) (node (node (lf 3422740499) (lf 133055940280416) (lf 3422740499) (lf 3422740499)) (lf 101717107875993) (lf 139103322218715) (lf 3375425)) (node (lf 10537361547) (lf 1441187618913452064) (lf 136905372803303) (lf 3539321)) (node (lf 1368103) (lf 15906513101) (lf 1666395641519685682) (lf 1425571))) (node (node (node (lf 110511187370119) (lf 131954281152576) (lf 110511187370119) (lf 110511187370119)) (lf 3825639475) (lf 53332287332377) (lf 139104664527069)) (node (node (lf 10182981059645553156114) (lf 131956831289446) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3342667)) (node (lf 85837127663781805736280076) (lf 1876169) (lf 7181459499) (lf 105562780467216)) (node (lf 3825606697) (lf 132506252353741) (lf 68727597867061) (lf 15436374118))) (node (node (node (lf 13624369291) (lf 15033172046) (lf 13624369291) (lf 13624369291)) (lf 1396146674501828630) (lf 136904298930377) (lf 3449251)) (node (lf 10268893319) (lf 68723839311931) (lf 1089997568963535010) (lf 3408225)) (node (lf 18143888220177) (lf 5973352521) (lf 139104396091627) (lf 102264782405656)) (node (lf 129204361715851) (lf 120410953392339) (lf 9298276040562678857908) (lf 14362722390))) (node (node (node (lf 9731956871) (lf 133055269191766) (lf 9731956871) (lf 9731956871)) (lf 35737953558569) (lf 1126020867820241098) (lf 3244331)) (node (lf 84628054252200188107210772) (lf 139101174472885) (lf 128108608643271) (lf 3342701)) (node (lf 1400995) (lf 58829979639883) (lf 843855) (lf 100066027552796)) (node (lf 12684992653) (lf 14832804051) (lf 1693419987324829752) (lf 119858981978166)))) (node (node (node (node (lf 11208302727) (lf 133053390143546) (lf 11208302727) (lf 11208302727)) (lf 133602945179827) (lf 9076770979996205891734) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 136902151184565) (lf 139103053766813) (lf 3522881)) (node (lf 120407060603027) (lf 12953551032) (lf 136904835915945) (lf 3391869)) (node (lf 100616656707719) (lf 5436465227) (lf 134706483716307) (lf 12885426211))) (node (node (node (lf 900812294115631238) (lf 639043) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416622771) (lf 123709622509781) (lf 1139548161054703836)) (node (node (lf 954862087519248530) (lf 131957099724906) (lf 954862087519248530) (lf 954862087519248530)) (lf 103916399583387) (lf 1585320401323032608) (lf 3408215)) (node (lf 121508719730837) (lf 125358554317000) (lf 130307900137643) (lf 123154966773776)) (node (lf 11342766217) (lf 123709085524113) (lf 136905641320661) (lf 16107462768))) (node (node (node (lf 42333143965709) (lf 15704342606) (lf 42333143965709) (lf 42333143965709)) (lf 100617327796375) (lf 9150593986187843240136) (lf 3195157)) (node (lf 118207768879239) (lf 68723839311925) (lf 893029) (lf 3539297)) (node (lf 53328528777233) (lf 99135754527527676485877768) (lf 139104127639725) (lf 117657945423896)) (node (lf 8633913990596238000266) (lf 120410953375891) (lf 16712130743) (lf 1876142))) (node (node (node (lf 11745222791) (lf 15369715802) (lf 11745222791) (lf 11745222791)) (lf 66524279136281) (lf 1126020317460381850) (lf 3391797)) (node (lf 119309428007061) (lf 139100905971869) (lf 128108608413863) (lf 3424627)) (node (lf 434221) (lf 120410282221707) (lf 7584161841) (lf 10469621788)) (node (lf 11745444006) (lf 16443449557) (lf 136904835801273) (lf 126456051843126))))) (node (node (node (node (node (lf 1138823) (lf 138550679928886) (lf 1138823) (lf 1138823)) (lf 62126769446957) (lf 1761367) (lf 1121530463204868280)) (node (node (lf 79724123619464) (lf 136354072559706) (lf 79724123619464) (lf 79724123619464)) (lf 66524279021593) (lf 68725987057749) (lf 3522871)) (node (lf 972878684850667656) (lf 9298023808194401632412) (lf 1108013067185963174) (lf 3252619)) (node (lf 1417385) (lf 7315529805) (lf 16175169744) (lf 126454307012636))) (node (node (node (lf 13355901063) (lf 117660629778496) (lf 13355901063) (lf 13355901063)) (lf 133603213598867) (lf 66526426882133) (lf 1711436585662906428)) (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 136901614182553) (lf 139103322218653) (lf 3293509)) (node (lf 12550627467) (lf 614467) (lf 9150666052578913616040) (lf 3383707)) (node (lf 127005875298439) (lf 53331750412365) (lf 9224480056519836713138) (lf 14362001443))) (node (node (node (lf 5033385995) (lf 15704342595) (lf 5033385995) (lf 5033385995)) (lf 16443187381) (lf 123709622509721) (lf 2056439)) (node (node (lf 47830433718279) (lf 136355548954736) (lf 47830433718279) (lf 47830433718279)) (lf 1126003273486450842) (lf 15101296848) (lf 3391835)) (node (lf 990895282651824268) (lf 98531217785703672605851654) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 58827831861259) (lf 1728595) (lf 139104933028021) (lf 16912449571))) (node (node (node (lf 112711552868493) (lf 119861129461846) (lf 112711552868493) (lf 112711552868493)) (lf 1107986675685277846) (lf 1558296054712647754) (lf 3244321)) (node (lf 12282159239) (lf 139101174472891) (lf 2007269) (lf 3178857)) (node (lf 53330676293649) (lf 14564335817) (lf 9298226494919463764140) (lf 128653061865496)) (node (lf 4094042157) (lf 1089988771796639890) (lf 16577781943) (lf 16644423800)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 1540279456911376406) (lf 16980598971)) (node (node (lf 114358941221000) (lf 126458870415456) (lf 114358941221000) (lf 114358941221000)) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3506491)) (node (lf 50031738707987) (lf 35738222010417) (lf 1908841) (lf 3449251)) (node (lf 1876141) (lf 14832738507) (lf 64329148424243) (lf 136349911810076))) (node (node (node (lf 22541666230281) (lf 15369502784) (lf 22541666230281) (lf 22541666230281)) (lf 8929061900174174208146) (lf 66526426882121) (lf 139105067180253)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 9150449853405299277976) (lf 8265136760400524181660) (lf 3424585)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 7315742763) (lf 11678122000)) (node (lf 8486322021408760414342) (lf 53331750412305) (lf 68727597867123) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (lf 9002857885867424759956) (lf 136904298930389) (lf 3293443)) (node (node (lf 10268893331) (lf 138555109113976) (lf 10268893331) (lf 10268893331)) (lf 35738222026805) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 1261710) (lf 126457260597382) (lf 68727060930667) (lf 10939990040)) (node (lf 129204361732267) (lf 63228026216531) (lf 9298276040563618513076) (lf 12886327360))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 35737953558581) (lf 121510733439179) (lf 3326245)) (node (lf 7896026202252887867526) (lf 139100906021037) (lf 7047274567) (lf 3342697)) (node (lf 417827) (lf 14564270217) (lf 925775) (lf 138548666662936)) (node (lf 12684992683) (lf 7852433491) (lf 1693419988130267224) (lf 12214362166)))) (node (node (node (node (lf 4764917767) (lf 126456320278586) (lf 4764917767) (lf 4764917767)) (lf 92487031301390908245950482) (lf 1108004270019068102) (lf 16846250203)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 136901614297257) (lf 123709890977949) (lf 3408193)) (node (lf 12550643867) (lf 1441187618913386528) (lf 132506789404873) (lf 3187075)) (node (lf 10847144904496058220550) (lf 14027432077) (lf 1666395090623021106) (lf 12214255651))) (node (node (node (lf 110511187435657) (lf 133053792796736) (lf 110511187435657) (lf 110511187435657)) (lf 4094107701) (lf 66526963769417) (lf 139104664527037)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 1414163272302936090) (lf 1843297) (lf 3440975)) (node (lf 121506572230805) (lf 1745101) (lf 138004616012003) (lf 9664315408)) (node (lf 7046832169) (lf 123709085556881) (lf 112434528969722038816768052) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 827470) (lf 13624500363) (lf 13624500363)) (lf 1396146674501730326) (lf 123709622395033) (lf 3514795)) (node (lf 12282175639) (lf 33539064504349) (lf 1089999767986790562) (lf 3440993)) (node (lf 35736342732825) (lf 7047094345) (lf 132507057873101) (lf 105563317338136)) (node (lf 129205167022219) (lf 118211795902611) (lf 16712130803) (lf 14631157850))) (node (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 35737953558553) (lf 990912328639266970) (lf 3309867)) (node (lf 84628054252200188107210760) (lf 106115557073053) (lf 128108608643239) (lf 3482023)) (node (lf 1466531) (lf 50033081278475) (lf 1974385) (lf 102265050841116)) (node (lf 15906349229) (lf 16443416787) (lf 136905775456473) (lf 123157516910646)))) (node (node (node (node (lf 10134610055) (lf 136351925076026) (lf 10134610055) (lf 10134610055)) (lf 102816485367955) (lf 1108004270018969750) (lf 2072701)) (node (node (lf 10134659219) (lf 15704342629) (lf 10134659219) (lf 10134659219)) (lf 136901614280857) (lf 139103322218709) (lf 3547567)) (node (lf 120407060603019) (lf 12953551032) (lf 136905372803273) (lf 3416479)) (node (lf 127005875314855) (lf 5436465223) (lf 138005018599635) (lf 12886237248))) (node (node (node (lf 900812294652502150) (lf 14362001475) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685058227) (lf 136903762043093) (lf 1139548161054703804)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 138001394393259) (lf 1585320401054597152) (lf 3424599)) (node (lf 990878240020267148) (lf 1630279) (lf 138004481728683) (lf 15369109520)) (node (lf 15637749927) (lf 132505178546321) (lf 136905641320629) (lf 16241279011))) (node (node (node (lf 86321394720907) (lf 16107044942) (lf 86321394720907) (lf 86321394720907)) (lf 135801968418983) (lf 9150562459341049888920) (lf 3424537)) (node (lf 118209782161559) (lf 68723839311901) (lf 958565) (lf 3162467)) (node (lf 53330676293661) (lf 14027399367) (lf 139104396091597) (lf 119856968712216)) (node (lf 1417261) (lf 133605092909203) (lf 16577880295) (lf 15436464230))) (node (node (node (lf 783705509597364358) (lf 126458467762266) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737953542169) (lf 1810525) (lf 3359031)) (node (lf 119309428007049) (lf 139100905906333) (lf 135805190037671) (lf 3506547)) (node (lf 10773348927599370633250) (lf 129207314768011) (lf 7583965233) (lf 117658213859356)) (node (lf 11745443982) (lf 14564368533) (lf 1121531563521933528) (lf 128655075131446))))) (node (node (node (node (node (lf 1204359) (lf 105565599039546) (lf 1204359) (lf 1204359)) (lf 35737416572945) (lf 48934106587159) (lf 16980599027)) (node (node (lf 936828446616682632) (lf 138553095848026) (lf 936828446616682632) (lf 936828446616682632)) (lf 106115288719541) (lf 68725987057741) (lf 3359035)) (node (lf 972878684850651272) (lf 9298010295745849426076) (lf 1044962122311188646) (lf 3375481)) (node (lf 1482921) (lf 7315628109) (lf 16175136976) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 119859653066816) (lf 13356032135) (lf 13356032135)) (lf 6863008549520194945170) (lf 53332287348809) (lf 1711436585126035516)) (node (node (lf 14161207443) (lf 16242221170) (lf 14161207443) (lf 14161207443)) (lf 7084382990303170461848) (lf 139103053717661) (lf 3342661)) (node (lf 14698111115) (lf 680003) (lf 1925227) (lf 83572547584016)) (node (lf 6715398561535624495238) (lf 53331750412361) (lf 9076897096180008894642) (lf 14362632278))) (node (node (node (lf 9597722763) (lf 16107044931) (lf 9597722763) (lf 9597722763)) (lf 12685058197) (lf 136903762043081) (lf 2048246)) (node (node (lf 47832447000599) (lf 138554572243056) (lf 47832447000599) (lf 47832447000599)) (lf 1126003273486385306) (lf 15101264080) (lf 3440987)) (node (lf 10335993998) (lf 127008023060679) (lf 1126029664986939562) (lf 136349106503696)) (node (lf 10994736873683535806474) (lf 50033618231379) (lf 136905641074869) (lf 16912769148))) (node (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 1107986675685179542) (lf 1558296054712647706) (lf 3178789)) (node (lf 14429642887) (lf 103916399665309) (lf 1892455) (lf 3211625)) (node (lf 10625612834976674545680) (lf 15638077641) (lf 9298240007367613317292) (lf 131951596797976)) (node (lf 7315267629) (lf 1089990970819895442) (lf 16577650871) (lf 16912859260)))) (node (node (node (node (lf 1335443) (lf 119859250413626) (lf 1335443) (lf 1335443)) (lf 32439284441139) (lf 1540278906820018198) (lf 16846315755)) (node (node (lf 1204243) (lf 128657893703776) (lf 1204243) (lf 1204243)) (lf 106115288719513) (lf 123709890978005) (lf 3522875)) (node (lf 50031738707979) (lf 35738222010401) (lf 66527500509225) (lf 3473785)) (node (lf 1876149) (lf 15906480331) (lf 1666395641519816786) (lf 138548935098396))) (node (node (node (lf 40134926016521) (lf 126456722931776) (lf 40134926016521) (lf 40134926016521)) (lf 8929061901273685835922) (lf 66526426882073) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 16913309820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 9298167940976811344028) (lf 3457353)) (node (lf 8043618171440365453450) (lf 1679561) (lf 59930565173323) (lf 100065222246416)) (node (lf 3288670247) (lf 62127843434513) (lf 66528306159669) (lf 1876131))) (node (node (node (lf 13624270987) (lf 14362001486) (lf 13624270987) (lf 13624270987)) (lf 1499191) (lf 123709622493337) (lf 3326211)) (node (lf 100615582834835) (lf 35738222026797) (lf 133606435250403) (lf 3318163)) (node (lf 1228942) (lf 1646665) (lf 68726792478765) (lf 11678187544)) (node (lf 102816082649227) (lf 102157552558725185994768402) (lf 9150688575524852891828) (lf 1425475))) (node (node (node (lf 9731956875) (lf 128657222615126) (lf 9731956875) (lf 9731956875)) (lf 31339772813337) (lf 121510733439131) (lf 3162407)) (node (lf 1253401) (lf 139100906021021) (lf 6913024071) (lf 3244397)) (node (lf 811043) (lf 1663051) (lf 876647) (lf 10940022812)) (node (lf 11611234445) (lf 7852466261) (lf 1693419988130267192) (lf 12214452278)))) (node (node (node (node (lf 9597689991) (lf 128655343566906) (lf 9597689991) (lf 9597689991)) (lf 102816619602099) (lf 972895731106496662) (lf 16846250171)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 136901614297241) (lf 139103053766869) (lf 3440961)) (node (lf 14698127515) (lf 1441187618644951072) (lf 132506789404841) (lf 3219847)) (node (lf 100617059377319) (lf 15906611405) (lf 135806129692899) (lf 12215148598))) (node (node (node (lf 110512261177481) (lf 136352327729216) (lf 110512261177481) (lf 110512261177481)) (lf 7852204085) (lf 66526963769369) (lf 139104664395965)) (node (node (lf 99516339626131) (lf 136354877866086) (lf 99516339626131) (lf 99516339626131)) (lf 1414162721943142426) (lf 1585320401323098192) (lf 3162451)) (node (lf 103914386186381) (lf 1876173) (lf 130307900334251) (lf 117657408552976)) (node (lf 7046897705) (lf 132505178579089) (lf 112434676557187076642734132) (lf 15704809578))) (node (node (node (lf 7453250302387237781643) (lf 1876046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146124410372118) (lf 136904298930329) (lf 3547567)) (node (lf 14429659287) (lf 68723570860077) (lf 827491) (lf 3490145)) (node (lf 53328528777241) (lf 7047159881) (lf 132507057873069) (lf 10201096216)) (node (lf 6862972516324592599178) (lf 120410819158163) (lf 16712130791) (lf 15033811040))) (node (node (node (lf 11745239183) (lf 138552827412566) (lf 11745239183) (lf 11745239183)) (lf 66524816023607) (lf 1126020867820241050) (lf 3326251)) (node (lf 119307280507029) (lf 139101174472877) (lf 135805324288199) (lf 3359091)) (node (lf 1859747) (lf 99740291179273090748661770) (lf 7584194609) (lf 105563585773596)) (node (lf 1062952877763674252) (lf 14295916693) (lf 136905641238745) (lf 12214640694)))) (node (node (node (node (lf 11208351879) (lf 138550948364346) (lf 11208351879) (lf 11208351879)) (lf 102816619585683) (lf 1108003719927611542) (lf 68727329235005)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 106115288604825) (lf 123709890928797) (lf 3178821)) (node (lf 120409073885339) (lf 1581244) (lf 136905372803241) (lf 3441021)) (node (lf 100617059360903) (lf 5302214727) (lf 138005018468531) (lf 1335363))) (node (node (node (lf 1138699) (lf 14630469699) (lf 1138699) (lf 1138699)) (lf 16443154611) (lf 119311441764505) (lf 1139548161054572732)) (node (node (lf 30238247673875) (lf 136355146301546) (lf 30238247673875) (lf 30238247673875)) (lf 138001260044443) (lf 123709890961617) (lf 3490135)) (node (lf 990895282651873428) (lf 47834058006599) (lf 129207851638955) (lf 126453501706256)) (node (lf 12416524425) (lf 132506252353681) (lf 139104664576213) (lf 16241680498))) (node (node (node (lf 95117487743115) (lf 16241279054) (lf 95117487743115) (lf 95117487743115)) (lf 135801968320663) (lf 9150593986187708924056) (lf 3391773)) (node (lf 12282159251) (lf 106115557187765) (lf 1876195) (lf 3228003)) (node (lf 35736342700049) (lf 14564270279) (lf 139104396091565) (lf 123155503644696)) (node (lf 3288703019) (lf 133605361344659) (lf 16577880279) (lf 15704899690))) (node (node (node (lf 1187857) (lf 128657491050586) (lf 1187857) (lf 1187857)) (lf 66524816023605) (lf 68725987057755) (lf 3408183)) (node (lf 828746454143238280) (lf 7084401006900703232156) (lf 127008828350631) (lf 3539315)) (node (lf 1384611) (lf 119860459298954) (lf 132506990739664) (lf 119857237147676)) (node (lf 11745411214) (lf 16443482325) (lf 1121531563521933496) (lf 131953610063926))))) (node (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 1540279456911474758) (lf 16980599019)) (node (node (lf 114358941237388) (lf 15033213024) (lf 114358941237388) (lf 114358941237388)) (lf 101717107974297) (lf 53332555702301) (lf 3391803)) (node (lf 1269787) (lf 9298023808193998979228) (lf 1108013067185733798) (lf 3408249)) (node (lf 1876137) (lf 7315496973) (lf 132506990739664) (lf 131951865233436))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 8929061901273753084066) (lf 66526963769431) (lf 139105067245805)) (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 9150449853405433594024) (lf 139103053652125) (lf 3162439)) (node (lf 14698373275) (lf 811075) (lf 7315742819) (lf 85771570872336)) (node (lf 8486322024707362447522) (lf 44535523123217) (lf 9224480055968940048562) (lf 14631067738))) (node (node (node (lf 10403029131) (lf 16241279043) (lf 10403029131) (lf 10403029131)) (lf 16443220149) (lf 119311441666201) (lf 3162371)) (node (node (lf 47832446984211) (lf 136355683172466) (lf 47832446984211) (lf 47832446984211)) (lf 1126002723126591642) (lf 123709823844560) (lf 3490139)) (node (lf 10335993998) (lf 127008023044231) (lf 1126029114627145898) (lf 138548129792016)) (node (lf 102816082665643) (lf 63227757764691) (lf 139104664330421) (lf 12215238710))) (node (node (node (lf 918828891648401546) (lf 14362124374) (lf 918828891648401546) (lf 918828891648401546)) (lf 1107986125593821334) (lf 1558296054712582170) (lf 3195173)) (node (lf 14429905047) (lf 139100906021045) (lf 7047274595) (lf 3228009)) (node (lf 319523) (lf 14027399305) (lf 925803) (lf 133051108442136)) (node (lf 7315365933) (lf 1744981) (lf 9150697582724241866934) (lf 102266795671606)))) (node (node (node (node (lf 89070240874630) (lf 123157785346106) (lf 89070240874630) (lf 89070240874630)) (lf 32439284424723) (lf 135804250415315) (lf 16846315739)) (node (node (lf 1812127763) (lf 131956428636256) (lf 1812127763) (lf 1812127763)) (lf 136902151184567) (lf 123709890977997) (lf 3350935)) (node (lf 10537361555) (lf 1441187618913452080) (lf 108807456308923179341512744) (lf 3506553)) (node (lf 1026919682631073954) (lf 14832771277) (lf 1666395641519816754) (lf 1425443))) (node (node (node (lf 84122371432583) (lf 128655746220096) (lf 84122371432583) (lf 84122371432583)) (lf 1482805) (lf 66526963769429) (lf 139105067049149)) (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3162443)) (node (lf 1286173) (lf 1745097) (lf 59930564976683) (lf 102264245534736)) (node (lf 7046766631) (lf 62128917192721) (lf 68727597867093) (lf 15435874339))) (node (node (node (lf 11476885643) (lf 14630469710) (lf 11476885643) (lf 11476885643)) (lf 1396146674501828646) (lf 136903762026649) (lf 3350935)) (node (lf 118207768879251) (lf 35738222026781) (lf 1053968771944571042) (lf 3375457)) (node (lf 10335993998) (lf 5436416071) (lf 110016382146554406048989228) (lf 100065759117336)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 9298262528114529304756) (lf 1425486))) (node (node (node (lf 96216999387275) (lf 131955757547606) (lf 96216999387275) (lf 96216999387275)) (lf 66524279136309) (lf 121510733373595) (lf 3309863)) (node (lf 48932092911641) (lf 106115557138589) (lf 6913024039) (lf 3309933)) (node (lf 1368227) (lf 50033081294923) (lf 876623) (lf 11678220316)) (node (lf 15906218155) (lf 14564368595) (lf 1693419988130136120) (lf 117659958689846)))) (node (node (node (node (lf 10134560903) (lf 131953878499386) (lf 10134560903) (lf 10134560903)) (lf 100617462112403) (lf 1108004270019068054) (lf 16846119099)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 106115288703129) (lf 139103053766861) (lf 3506497)) (node (lf 102814874558611) (lf 12953551032) (lf 136904835915977) (lf 3375485)) (node (lf 127005338443943) (lf 14832738445) (lf 135806129692883) (lf 12483584058))) (node (node (node (lf 110512261243017) (lf 138551351017536) (lf 110512261243017) (lf 110512261243017)) (lf 93091568025198314593337364) (lf 66526426767385) (lf 139104127525053)) (node (node (lf 954862087250813074) (lf 138553901154406) (lf 954862087250813074) (lf 954862087250813074)) (lf 138001394393267) (lf 1585320401323098144) (lf 3359063)) (node (lf 121506572230797) (lf 1876181) (lf 138004616011947) (lf 119856431841296)) (node (lf 12416524455) (lf 132506252353737) (lf 139104933028083) (lf 16107044899))) (node (node (node (lf 15944059559947) (lf 15435874382) (lf 15944059559947) (lf 15944059559947)) (lf 101717107957927) (lf 136903761928345) (lf 3383707)) (node (lf 100615582834823) (lf 68723570860061) (lf 860261) (lf 3514795)) (node (lf 35736342732817) (lf 7047028745) (lf 139104127639757) (lf 10201186328)) (node (lf 8633859947400709554314) (lf 133605361377491) (lf 16712130775) (lf 1425509))) (node (node (node (lf 11745222795) (lf 123159932829786) (lf 11745222795) (lf 11745222795)) (lf 66524279136297) (lf 1126020867820175514) (lf 3162419)) (node (lf 101715094462601) (lf 139101174472861) (lf 135805324288167) (lf 3391859)) (node (lf 368681) (lf 129207314784459) (lf 7584161873) (lf 10469531676)) (node (lf 96218744414351) (lf 14832836821) (lf 136905641238713) (lf 15369420854)))) (node (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 133603213631667) (lf 1777753) (lf 1711436585663037532)) (node (node (lf 14161191059) (lf 16107044965) (lf 14161191059) (lf 14161191059)) (lf 136902151184553) (lf 139103322218701) (lf 3195205)) (node (lf 12550627475) (lf 1581240) (lf 8855486620552901755048) (lf 3506557)) (node (lf 127005875364007) (lf 12322785372643846045710) (lf 9224480056519836844242) (lf 639011))) (node (node (node (lf 2885787659) (lf 15033172035) (lf 2885787659) (lf 2885787659)) (lf 12685090997) (lf 123709622509769) (lf 1139548160517701820)) (node (node (lf 47830433718291) (lf 138554169589866) (lf 47830433718291) (lf 47830433718291)) (lf 846779546229620890) (lf 123709823844560) (lf 3539287)) (node (lf 990895282651873420) (lf 56630687948871) (lf 1126029664987136202) (lf 128652524994576)) (node (lf 15637881001) (lf 1008921229187940496) (lf 139104664576181) (lf 16643981347))) (node (node (node (lf 112710479093899) (lf 16643981390) (lf 112710479093899) (lf 112710479093899)) (lf 828762948696850582) (lf 1794139) (lf 3490077)) (node (lf 14429642899) (lf 106115557187757) (lf 1908965) (lf 3309923)) (node (lf 53328528744465) (lf 15638012103) (lf 132507057627309) (lf 15369175064)) (node (lf 3020251149) (lf 1089990970954121427) (lf 16577880247) (lf 16107552880))) (node (node (node (lf 114908697059469) (lf 131956025983066) (lf 114908697059469) (lf 114908697059469)) (lf 66524816023593) (lf 53332555816989) (lf 3424567)) (node (lf 972861642219094152) (lf 9298023808194401697964) (lf 135805189808295) (lf 3309941)) (node (lf 1417379) (lf 128656552321162) (lf 16175169768) (lf 123155772080156)) (node (lf 96218677297294) (lf 14832803989) (lf 1121531563521802424) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23362b4856b10ad 0x1f7a467c3630671 0x1d82468c7db0ad2 0x10d43b248d3886a) (w 0x1a6246ac8c3111e 0x234c44546998caa 0x1c2c38448d3916a 0x140246cc69511af)) (q (w 0x111c19c48db899a 0x237638586d2888f 0x17bc25d88df8e12 0x238e391870491c3) (w 0x1a12472c7230d9d 0x239e36786858e46 0x98a471c8e30cf5 0xe2446748e984d2))) (q (q (w 0x23b60e781fe91d7 0x23be43f847f0f0d 0x52a478c2cf0f0d 0x22c2479c14d0142) (w 0x3a47ac5670ada 0x19da47bc1730446 0x5ec10986650e26 0x19de073814e8427)) (q (w 0x148247cc275049d 0xc3a47dc35f09f2 0x90c2e848fd85a2 0x16141c8857e91ff) (w 0x240e00c803a9203 0x24161ad83630835 0x1512483c35b0695 0x892484c1fb009a)))) (q (q (q (w 0x7bc31d490b8472 0x1a14348490d83d6 0x209c2488836921f 0x15442be4911904a) (w 0x2456288857e9227 0x130426183ef11d5 0x140a475c47708ea 0x17943224917833e)) (q (w 0x20dc170881c9233 0x247614b818e9237 0x201248fc4530989 0x246e48d82f705da) (w 0x248638c871b0da1 0x532491c5e10c89 0x3540a4492581aa 0x1fba494c7d1124f))) (q (q (w 0x24ae0a480d301aa 0x1dc496c7a5001d 0x110c06a80fe925f 0x1e5403b800e9263) (w 0x195c38b49338f8e 0x24d636b86d48caf 0x24e625c89378d2e 0x19fa49dc3b70989)) (q (w 0x1c6c349467f8ca2 0x1c8c360493d8e32 0x1a2a49fc6cf0d83 0x1c6c34349418ca6) (w 0x25064a086c68d0f 0x1c5a3d3c7a7001d 0x24e418949438d82 0x251e3e2800e928b))))) (q (q (q (q (w 0x3a4a4c79b001d 0x1e5c007494b8f56 0x253608781110f2f 0x253e24f849b0671) (w 0x111a48ec29d1239 0x1774209443d887a 0x1eb4007444787ae 0x19ea4a8c3390f5b)) (q (w 0x23642f749538e46 0x255e4a9869092ab 0xac24acc5e504c5 0x194c340495b8416) (w 0x257638586ba8ca7 0x1c1435bc7230d6d 0x25863ca800e92bf 0xc724b1c1c903f5))) (q (q (w 0x9d4439496585ea 0x99a4b3c8230fde 0x125c19c4969833e 0x1fbc213880092d7) (w 0x1adc367496d8fe6 0x1c6638d871892df 0x224a4b8c1bb031d 0x25ce3f9882704ea)) (q (w 0xb8c45687c51239 0x1e940c7497585be 0x1a7419547a590d2 0x5c40b982c092ef) (w 0x1384271863a92f3 0x182c4bc891d12f7 0x22b43e2818e923b 0xa5c14e891d0f8b)))) (q (q (q (w 0x20c42b58820915b 0x5ec327866a923b 0x19ae03b814a8c9f 0x47c4bcc0cb0291) (w 0x25fe2db85fe92fb 0x2606402897d1291 0x25c24c1c60b0c89 0x17fc30084e30b76)) (q (w 0x25f4007497182de 0xc4a3cac7e70f2a 0x49c0a74985926e 0x26261ec8416930f) (w 0x262e0b7817304cd 0x49c091811f0f4d 0x263e0e781f8931b 0x48c4c8c077029d))) (q (q (w 0x18540e785449327 0x265e3048644932b 0xac44ccc6870cf9 0x13342a0499b84aa) (w 0x267e0908148933b 0x1b0a4d0c3b7129d 0x269635c89a38e36 0x1c5432c49a788ca)) (q (w 0x200c4d087fc8cb3 0x16dc2fd49a18fee 0x144443549a98ba6 0x145428349ab90de) (w 0x25940c749ad832e 0x1eae3d58889112a 0x26be3ed85110fbd 0x2e24d8c28d063d)))))) (q (q (q (q (q (w 0x26c12283ff0272 0x26ce0cf85068273 0x1e324dac19f03fd 0x1f924dbc2d1059e) (w 0x22fa4dcc76f05b6 0x3a4ddc78505b6 0x262c00749bd8f22 0x4cc05c498b8bca)) (q (w 0x21aa4dfc09d07fe 0x3a4e0c84d0ae2 0x138c2cf47a18f42 0x241c2c249c389ba) (w 0x129c17d8140938b 0x27261e98416938f 0x14820d4c16f0351 0x272e2c1857f06ca))) (q (q (w 0x27362b685691171 0x273e26f84e30bf9 0x27461b183690b09 0x274e3ef85670fb9) (w 0x27563e884270fc5 0x1dfc44a848110ed 0x7ac0f9854493af 0x13841c8856493b3)) (q (w 0x60c0c482a893b7 0x1be638586f893bb 0x158a391c7230de9 0x6fc2c2857f0722) (w 0xe2c1bf49df830e 0x52a4f0c47508f2 0x6dc0d349e38096 0x1e8403c87ce834f)))) (q (q (q (w 0x279e06f814893cb 0x27a6311893d0621 0x19f24f5c93d0c45 0x27be37b89ed8e36) (w 0x52232bc6570de9 0x8fc18246f5821e 0x188c328871c93e3 0x37c00746518e12)) (q (w 0x13842b1470981ca 0x17842ee88b293e7 0x21ac2ed887093eb 0x8fc16149f593ea) (w 0x1c6438349f78472 0x27ee2f6861f13f3 0x5324fec0df133d 0x243c15849ff8176))) (q (q (w 0x1c4c3234a018622 0x5ec00086651407 0x281e28585ec940b 0x1c1237bc71b0ded) (w 0x17544394a098e46 0x27d443a886b0b56 0x283600d81489417 0x283e45a85e110e5)) (q (w 0x283c2ea85d710d5 0x22f413a882e941f 0x284e2d588609423 0x175c4384a1590be) (w 0x17744394a178ba6 0x250cca17118e 0x52a323c6490c8e 0x16ac2c84649822a))))) (q (q (q (q (w 0xabc4cc82549437 0x287e090894a943b 0x288612988e30be1 0x288e0b7817103fd) (w 0x289613982750ed1 0x60c0c283050631 0x1f1c13a87ca944f 0x195632a868c9453)) (q (w 0x532346c5ab0c45 0x175c42f4a2b81ca 0x2ec0a44a2d909a 0x28c60528148945f) (w 0x1342519c0bb029d 0x1c5a51ac17509ba 0x28e61588a378d0a 0x28ee02780510a8d))) (q (q (w 0x28e43114a3d8c86 0x28fe2a485409473 0x15fc2c18365077d 0x12c02685469483) (w 0x291646f85f09487 0x7ea523c5510a81 0xb2431e4a49839e 0x26641274a4b8b52)) (q (w 0x29362a886389333 0x293e3f985d91125 0x29462ec85d70fdd 0x278a529c2110b25) (w 0x174c26849e3809e 0x178c2684a558baa 0x12544b544d18bbe 0x295e1fc85cc92d7)))) (q (q (q (w 0x296621e80cf0829 0x7ea52dc12908e9 0x288c3c84a5d83d6 0x8441584a23801e) (w 0x29860fd87e094bf 0x15f2531c1fb0f8d 0x15242be4a658a26 0x29a61fe863e94cf)) (q (w 0x1aba35ac7130d69 0x4844f246af8e26 0x5340a48049109e 0x29ae171863c93cb) (w 0x20d22a5c54b0c49 0xd741a54a6d84f2 0x29c620e841714df 0x1dd2539c48f0671))) (q (q (w 0x10e42604a7585ae 0x29e61fb833894ef 0x29ee21c843f0671 0x29f620b80a90259) (w 0x1b0a53fc4510671 0x60c15546c393da 0x180412185ce93db 0x12345394a818bf6)) (q (w 0x2a1621685ee9507 0x1c22543c1250295 0x7440ff479b8f36 0x2a2e0f9831c9513) (w 0x185429f49db93b6 0x2a3e0db81a8951b 0x1d2c0074a9184c6 0x2a4e11f831c8e97))))))) (q (q (q (q (q (q (w 0x280c34e4a95863e 0x3a34ec32b0002 0xedc19c417d82fa 0x17ec2718a809407) (w 0x2a66036814a952f 0x2a6e262838f0981 0x2a76196833308b6 0x130210fc21f058d)) (q (w 0x18e254fc4c306c6 0x4243bd4aa187f2 0x13742674aa390c6 0x61c01a8338899f) (w 0x2a961ae8348806b 0x12ba4c2c985096d 0x1912256c4ad0666 0x174c4bf44af8bba))) (q (q (w 0x10741ae841692ff 0x11e41c58474954f 0x2aae27e8a349553 0x130a556c21704c5) (w 0xa0c0794aaf8766 0x1b0c128402b8056 0xa0e1e5821108ca 0x1b0e1b783730d39)) (q (w 0x2ac61b2835b0a0d 0x18e2559c441082d 0x1441bf4ab583e6 0xc4255bc47508e2) (w 0x25541884ab985b6 0x1fcc1de872c92ab 0x158a55dc16102ba 0x49c1614563872a)))) (q (q (q (w 0x2afe2888584957b 0x2b06205896f0975 0xce2561c5d50bf9 0x1612562c453089a) (w 0xa042f88ac78a16 0x29fe2258a7e9593 0xb02501c3b11405 0x1912565c23d048e)) (q (w 0x181431c4acd8c22 0x21c00a803a959f 0x11f42334ad18116 0x119449f84b695a7) (w 0x163436b86fa95ab 0x15e42f64ad78d8e 0x2b6e0de803895b3 0xdd4326868f0d61))) (q (q (w 0x155c29f4add8002 0x2b86521807a95bf 0x1af2571c06d0289 0x58c3e546538ca6) (w 0x1aec46e84b695cb 0x66c28a85028d77 0x2b9e1d284ba91bb 0x1dba574c2f70635)) (q (w 0x11f423f87e505da 0x664148826495d7 0x1a96352832a8333 0x1774576c60d0c89) (w 0x3de07b808295df 0x189233dc8e50cf5 0x58418888e5927a 0xe8425c493d85a2))))) (q (q (q (q (w 0x2bce2e98aec95e3 0x1f3a35ec6d70d79 0x52257ac7db0ae2 0x52a57bc0a70146) (w 0x1a6c3414af9809a 0x2bee16b876e8d07 0x105a57ec94f0981 0xac257fc4130046)) (q (w 0x15c43ed4b0185ae 0x2c1606881489607 0xc7a583c269063d 0x2c2e2c28b09837e) (w 0x1b5436b871f0c49 0x2c3620f84c08dab 0x2bd4587c5db0c89 0xd2c2094b118c1a))) (q (q (w 0x110425f4b1395fe 0x2c5e09387c8962b 0x2c66369895d0811 0x180258dc0a504c5) (w 0x2c7628c8503036e 0xcaa58fc19b0a05 0x941a446a18d42 0x142c590c5010a06)) (q (w 0x2c9628885fa9647 0x12e2593c5b7159d 0x123c2384b298d9e 0x6ec28f4b2b86ee) (w 0x2cb62d486228a3f 0x17aa351c6a30655 0x11045894b2f91be 0x105c067874c9663)))) (q (q (q (w 0x3a067c41f086a 0x1c240a6810f00e2 0x24a43b7872b0222 0x100c3c8815b02c6) (w 0x1b1e36b86c68e13 0x1f2a3c8c12b08f1 0x12545674b3385ea 0x14fc029837c966b)) (q (w 0x126c5674b378a82 0xfdc2624b398b7a 0x142c2bf4b3b8986 0x2c26584857e967b) (w 0x2cfe3ef856b0f9d 0x15f25a0c94f159d 0x1240a64b438a22 0xa044aa4b458292))) (q (q (w 0x6e60dc8902968f 0x8aa267c175099d 0x5bc0d2422b82e6 0x172627185c8834b) (w 0x173a2e6c4e30b99 0x5d426945cf89c6 0x8a60b9822889a7 0x7620eac17103a9)) (q (w 0x5c40eb41d982e2 0x6ae0b781aa83af 0x23ea116c1730459 0x138c2e548fb89be) (w 0x89e0b982268b97 0x23fa112c1730449 0x138c2e848ff89c6 0x158627085608ba3)))))) (q (q (q (q (q (w 0x1592291c4df0a45 0x137c290456589c2 0x240e0b9890a8a43 0x69a485c5e31365) (w 0x138c52b41a782de 0x29560ba8a5494af 0x2672268c17509a1 0x1754592499d8c1a)) (q (w 0x7160b481c4964b 0xdd2287c4d70a1d 0x136c2da43758646 0x16ce26d85b28b6b) (w 0xf3a2a7c4d90a9d 0xc941e643cf864a 0x64e0b38192879b 0x132a1a1c3210685))) (q (q (w 0x1944e344cb82da 0x271e03b8a8880cb 0x2b3206bc0d70331 0x25d445641998bbe) (w 0x25c62e98970915b 0x84a4bac5d51639 0xc8c56e416b82d6 0x1b0e19186c28427)) (q (w 0x2325c64b0001 0x19940bd40018c9a 0x1996333817a8c9b 0x8da0bdc66902f5) (w 0x1a7c19542378cf2 0x199e35683588657 0x19721acc6ab06b1 0x1c6c11b465d8e36)))) (q (q (q (w 0x196e385865a846f 0x199a1acc70b06b1 0x1b5c32f46678de6 0x198634d86608cbf) (w 0x1a9a334c7130db5 0x1c4c33646798e26 0x199638a86648cdb 0x1b72195c7150655)) (q (w 0x1c0c373469b8e06 0x5ee381817a8d3f 0x192a350c7030d41 0x1b34351464b8d9a) (w 0x19d634786748d47 0x3a000c68f0001 0x604007416f82de 0x5d60ba800e8303))) (q (q (w 0x3a0b8c171001d 0x5fc007417382e6 0x1a3e3ce800e82ff 0x3a353c7b1001d) (w 0x1ee400746ab8f7a 0x1b363b6800e8d5b 0x3a36bc7c1001d 0x1ca400746db8f6a)) (q (w 0x1e003818e801f 0x63a005c00b031d 0xc9c265400d801a 0x1374269418f89aa) (w 0x134e0dd88fa8997 0x1f1a36ec60d161d 0x2c02373c7cb051e 0x39c3e346f38212))))) (q (q (q (q (w 0x1c2e30286448e07 0x522389c60f0c89 0x1c0b947158152 0xb3c188471b8016) (w 0x1db61ca85828e53 0x1f2a3cec55b0b05 0x2bec31147b18636 0x99a3dac47b0942)) (q (w 0x257c20447b9951e 0xfcc2d347bd8bde 0x41c0a547c18b42 0x2a262b787dc91f7) (w 0x1a722dcc5b91649 0x4ea547c341067a 0x2b76088814b008a 0x1f3a57dc2f30639))) (q (q (w 0x2c44580c7dd0ade 0x2c8e2648b22963b 0x2da1f0c0a507c1 0x4ec09f809b048a) (w 0x437040b78292 0x2d262508aae827f 0xb7c5a5c04b03ad 0x2d360a582c3058e)) (q (w 0x2d3e18a88d90be1 0x2c00680071379 0x82c1e185a296a3 0x142c0c8850696a7) (w 0x41c51945078676 0x2d56002812c9467 0x2d5e11080dd04c5 0x2c3a474c20b11d1)))) (q (q (q (w 0x112c2dc4b598c1e 0x2d762a48b3696b7 0xc724a1c94308c9 0x11ec3118b5f8592) (w 0x1f8c3f285ab16c3 0x1f843ec83390936 0x2cdc5a64b63963a 0x424264820b0f92)) (q (w 0x11942c68591020e 0x2d8c38b86c10e46 0xf2c3b7847b13b6 0x16ac32285e10fa2) (w 0x126c24e87e30fca 0xce424687d315ea 0x276e58e87e10fb2 0x1a6446b8ad9061d))) (q (q (w 0x26e431187210e3a 0x178c4ed87cb1452 0x16ac24e847b0c8a 0x1f9458e87e10fc6) (w 0x2bd43ec83390936 0x27ac55c49db8fbe 0xce44ed8b3a93d7 0x13245ae49db8fb2)) (q (w 0x1be438b858d0c3e 0x2b6623286c50d82 0x2b823dec0c50f79 0x1f740a4814b0036) (w 0x163408383710992 0x1b04391846508c6 0xc7416486230e2e 0x2b861e587cf0b56)))))))) (q (q (q (q (q (q (q (w 0x28a44dc815713d5 0x178c3e88ae10f96 0xef439586450bc2 0x16ac3e9876f08f6) (w 0x2bd44ed8b3b0fca 0x123424e849b0fc6 0x2c743f087d90672 0xb0408f82288e57)) (q (w 0x175432249b9858a 0x27ae39588d113b7 0x27ac514cb2515e9 0x1f6419c83fd07ee) (w 0x175c322472b8e56 0x4244a1862293d7 0x14b430f494385ae 0x14b638c84630b1a))) (q (q (w 0x2c02570c6c108c9 0xf2c4a187c90c2a 0x12743b7847b0fa2 0x16ac395848d0fa6) (w 0x1f9458e87e10fc6 0x2bd63ec83390936 0x195437982110e05 0x1f2416b86230e42)) (q (w 0x185454447038b56 0x2bd420b87cf0e06 0x1dbc1f883f708f6 0x190c24687d3093a) (w 0x2c743f087e30e56 0x1f6419c849b0fca 0x84418786e68e07 0x1c5c31286f30aea)))) (q (q (q (w 0x1b2436086990caa 0x1f2416b810908ca 0x274a373c3cb04d2 0x11ec3ef86e70c2a) (w 0x1f44514876f0fca 0x12343e9849d0936 0x1c0c2ff8b1d0fc2 0xfdc395864307fa)) (q (w 0x1192373c7d90672 0x28a631186f30b16 0x1b9c59f8b251661 0x190c1fe870307e2) (w 0x1f6419c83f70e56 0x1c0e456831a8dcf 0x1cae26485490a7d 0x1302456c3f30c79))) (q (q (w 0x3142044af58dce 0x2d7600e816e969b 0x17ba3dec2790f79 0x2c8c2f546518ca2) (w 0x15445444b238b1a 0x1f6a5b1c7e50c72 0x1ef42b887c70bc6 0x19143e78b630b56)) (q (w 0xfe43e8874d0796 0x2bd420f8439089a 0x1f8c37387d90672 0x2d8e59f8b1d0fc2) (w 0x17ba5b2c551166d 0x1a6438283111496 0x1912525c6bf0d6e 0x248c3ed4b678bc6))))) (q (q (q (q (w 0x153c35186ee96d3 0x2db6372850e96d7 0x4fc0c746658cca 0x2dbe038814c827f) (w 0x11d405080511379 0xf4420b8aff08e2 0x2dce5b387c696e3 0x1a0c1288211162d)) (q (w 0x9e406285ef0e22 0x15c43ed8b670f8e 0x2adc52687e50b56 0x2cfc58bc4750f9e) (w 0x11341fc87d10e9a 0x2bd420f843907de 0x1f6419c8b630fa6 0x2c743f087e30dce))) (q (q (w 0x296406c89bc967f 0x2966071814c81b3 0x1f924a1c4811285 0x1f7459186070b56) (w 0x15c42b787db1647 0x1ae435b86f70e0a 0x2c8a5b1c7cf0c86 0x1b1437c88d70ade)) (q (w 0x1b0c0a4810708d2 0xcf405d80bf0fb6 0x101c2048341067e 0xf2c321878f0fae) (w 0xf9c5b187cf0fa2 0x11343a6841f0fc6 0x10e43e883cb167e 0x1f843ec833915ea)))) (q (q (q (w 0x41c51740bf963a 0x1f4c3098b008d87 0x255205fcb3f017e 0xc72580c28105a2) (w 0x112c57a4b2385be 0x2bd63ec8339017e 0x18e259fc5d90c89 0x144459045c18b82)) (q (w 0x2dd62aa857e96c7 0x188c13485a90bfd 0x12040848a2896ef 0x2de654d8af49453) (w 0x17325bdc2470c7d 0x2b5c2314b7d848e 0x52407a813a95af 0x2dfe00f841c81eb))) (q (q (w 0x235c2f5850b0af9 0x15ac3ef4b818d8a 0x160a5c2c3b11707 0x2e042314b878aa6) (w 0x1f7423d839506e2 0x2e0c1d88b870986 0x1f842d58af50796 0x2c0a5c4c7e3163a)) (q (w 0x107c5c487d10bc2 0x17ac4fc87b49713 0x15f430a850b0f92 0x15ac2b787df0fba) (w 0x1ed62d58395071e 0x19143da8b850985 0x1f8c3e78af51712 0x1ed620f8b1d0fc2)))))) (q (q (q (q (q (w 0x2df631c8b7d0c7d 0x2bd424f83910985 0x2df43038a88970b 0x127c58e8333170a) (w 0x1f3c3da87e515ea 0x14fa3dacb790fa6 0xe842be4b798716 0x2d463ec8b50970b)) (q (w 0x12d25c4c5150afd 0x1b442038b8b8736 0x2e3636289a312ba 0xe7425a896f080d) (w 0x2e365c684630732 0x2e3e28581910a05 0x171c17d8b8916a1 0x2e4e0da850e9723))) (q (q (w 0x2e5620b80d50e99 0x105a5cbc3cb1719 0x2e6e1e18b9981aa 0x129c19c4b9d8b1a) (w 0xa745a84b9f894a 0x2da25d0c2f1063e 0x2e6c2314b698ae2 0x15bc58887dc9747)) (q (w 0x2a861fb8aa0974b 0x5841884ba796fa 0x104c05283e49753 0x2eb61a28bab8836) (w 0xb24384831d0f95 0x79c2a747098c46 0x153a5d7c61f0c46 0x144c2804bb18dda)))) (q (q (q (w 0x2ed61a285e11767 0x1f943038b6913a9 0x2e8a5dbc56f0fba 0x63c36f86a306de) (w 0x17843e687d7173a 0x1c5c39186c70fb6 0x2e762d587090b56 0x16ac5ce871f0e11)) (q (w 0x41c1e184648e13 0x1912494c9291732 0x1b044944b9d8c2a 0x15bc38484b90d9e) (w 0x1c262b887db0bc2 0x1b7c0c78b9b15ad 0x1f5c1cc83a30d46 0x178420f856f0f9a))) (q (q (w 0x16ac38485710fb6 0x109c219841f176e 0x10d43a689d5085e 0x181c5b447098fc6) (w 0x24a63f2856f0fba 0x1dbc56bc2f70639 0x2da60b081550f96 0x1c245cb89290fa1)) (q (w 0x6d41958b6c9253 0x118c2f585ef0792 0x1c5c38e86c111ae 0x1a841e4846296db) (w 0x2ebc2a486ed1702 0xe941d18b6d0c3e 0x15bc2b883a10732 0xca45d74b6d8b56))))) (q (q (q (q (w 0x193c37586f10a1e 0x17bc0f381b50466 0x235c30f86230bd6 0x12d436886d30e32) (w 0x24a42d58b6d036b 0x1f8c3c787cd0fae 0x15bc2b8856b0fbe 0x2e4431f42338e12)) (q (w 0x181c2a88b7d0c72 0x15c42b787db0fba 0x11f423f87e50ede 0x15ac3ef823308f6) (w 0x35420d42338b12 0xd7c1ad857c8dd7 0x160c1b2857e8e13 0x8cc58887e09253))) (q (q (w 0x133429f42339512 0x2db659e85ea9623 0x1f8c30486390b52 0x102c04983ce9703) (w 0x2e8418e4093880e 0x2da43a6815b0f96 0x2e4608a8146879f 0x9a4164830d0f61)) (q (w 0x1ec61c6837e861b 0x1ae05d806b1721 0xce428a870911b5 0x91c2de837716a2) (w 0x18e44ce8b1103d6 0x184c3ec85510c7e 0xdec23b48db8bb6 0x160a5c8c11b1623)))) (q (q (q (w 0x2ccc1e74b9b8742 0x122c5cd84bb02b6 0x1f343eb86a10d96 0x2cf433343cf8fca) (w 0x102c05d80ff004e 0x12ec5b4874d067a 0x45423a4027874a 0xf3c243876f0917)) (q (w 0x1c3c35b8935004e 0x10041f987050e1a 0x18e45be8b8107f2 0x11ec3f285510c7e) (w 0x1f4c30989d50fa2 0x17ac5c985ee804f 0x1f241088b72879f 0x16341e18475023a))) (q (q (w 0xf3c38287230b1e 0x1a8c37286df031e 0x121e3e687d70656 0x184c3ed857308f6) (w 0x12243b785ab090a 0x122a333c56f0fba 0x1f4420383c30c26 0xc342f7448b93aa)) (q (w 0x1b4c38286210976 0x1ae44ae86b70e32 0x199c1d2833d0916 0x27543e8847b0a92) (w 0x1dbc3f187e10b56 0x1f4c5d280270912 0x8cc2b8856f0fba 0x122e3098470861b))))))) (q (q (q (q (q (q (w 0x1ae205806b073d 0x184c3ed8573090d 0x1dbc2d5856f0fba 0x1acc46b8b6c873f) (w 0xf0c245836d00d6 0x2e6c1cf833d080e 0x12144ea87d108f6 0x1dbc3f187e10b56)) (q (w 0x1f4c5d280270912 0x8cc2b8856f0fba 0x1b941e7406b861a 0x1c145b6432b8656) (w 0x16ac186806b0d6e 0x1f8c5d287e1004e 0x8cc2b787dd13aa 0x154446d8b7c804f))) (q (q (w 0x9c1f384830fca 0x1f6c2b787dd0c26 0x11ec11987d30ae2 0x1ae2f18262804f) (w 0xf32013c0271705 0xc362c7858d0132 0xe7e2a983770a7d 0x17841e6c6130c89)) (q (w 0x1f6c2b787dd07cf 0x2dc2243c7d30ae2 0x15445268b7d07f2 0x8cc243448b8c26) (w 0x1c645d74027804e 0x1a8419586ed0e0e 0x1a7c376432b8b56 0x1c643828baf079e)))) (q (q (q (w 0xf1c20386b90d6e 0xe6c1d283a30656 0x6d42d5856f0ae2 0x6d62b785710b56) (w 0x1c3c49a8b9b0969 0x6d43f285511702 0x1f343eb856f0fba 0x1f4c3ef87e30f1e)) (q (w 0x9c2b587d10466 0xf1e494896a8657 0x6d43ee87e50aa2 0x1f343eb87d90ade) (w 0x8cc3e987e30f1e 0x9c2b587df0fa2 0x1c4c3e941b58656 0x15c43ed85db0466))) (q (q (w 0x187a0dac1b50fc2 0x1c8c38c858d0e56 0x1c4a195c7050e0e 0x121c0da46678bba) (w 0x248425b41b58466 0xc4449b84b6890f 0xb5c1088a388d3f 0x46c095876f0f92)) (q (w 0xdec3e38479020e 0x105c57f89bd01b6 0x10d43a6841f019e 0xc32067c6130b56) (w 0x1ad40c78baf0cae 0x1a8c4bb86df0dde 0xce41a286ea8237 0x33c1e8811b0702))))) (q (q (q (q (w 0x1f343eb87d90a4a 0x10bc2138433083e 0x15cc21a874d0fa6 0x2a242f084e50b56) (w 0x2e52067cb030fc2 0xf5c2ee841f086a 0x1f4c4ea8027019e 0x9e3f181b50466)) (q (w 0x1f642f083c70915 0x7ac0ea40cf8aa2 0x182423a863f0572 0x1c2406c84148237) (w 0x3663ec811b12d6 0x3641e8846b16f9 0x14fc2a0837706f6 0x18242a880cf146a))) (q (q (w 0x1d344ea841f1512 0x1f4c3f181b5086a 0x9e01387e50466 0x9c1eb85dd1731) (w 0x8cc3e989d5083e 0x1f8c0da84350e9a 0x2ec20440279706 0x14241af8502819f)) (q (w 0x46e58c84b681b3 0x4ae2f083470835 0xb1c162823b0451 0xd8c1b48912836b) (w 0x11dc05483e28467 0x123c1bb8b2b061b 0x2c5c3a643818666 0x280c25f841f08a6)))) (q (q (q (w 0x1302245c32f0fb2 0x29c13146a1958a 0x1f442458b828d67 0x9c3ea80bf0fc6) (w 0xf3c20f84c48d97 0x163c0c786690dc6 0x280c5b387c70422 0x15c42b587db0fbe)) (q (w 0x1c5c38e872311ae 0x124c3b782d70c46 0x1f8c2d587d908f6 0xd3419780270faa) (w 0x1f543ec88ea8cd3 0x1bae1f180a9004e 0xcbc2e486690d96 0x9c3ea8381017e))) (q (q (w 0x2fe29287e50fc2 0x1f5457a83b1170d 0x1ed43ea4669804e 0x280c26146cb804e) (w 0x1f5454f86ca8ddf 0x1adc06746cb804e 0x152430f87170292 0x107c1b481070afa)) (q (w 0x1f6450184c515b2 0x1f7c3e983cb0b56 0x1284373849d0ad6 0x250c3b786cb08f6) (w 0x1f5405f87d30796 0x1f842d587d1004e 0x2fe54487e30fca 0x33e05f86131511)))))) (q (q (q (q (q (w 0x1314299835d0a01 0x1f7c2898a030afa 0xcbc2b8856b0fb6 0x190c06786190f6a) (w 0x9c3ea87d9017e 0x41c4ad40bf8f92 0x33e30784750b46 0x2a2205fcb1d017d)) (q (w 0x1bac24546698cd2 0x1f4401387d50fc6 0x122e197832d0fc2 0x17bc3a6827916e5) (w 0x235c262841f08a6 0x15f42a4861f0e3a 0x2c0c30a83b70a26 0x9c3ea848b08f6))) (q (q (w 0x17243f187e10b56 0x18543f28669065e 0x2d9c581448b817e 0x114c3a687bd0f8e) (w 0x1f4c1e584c5083e 0x16ac3e886150916 0x1f541db87e30fc2 0x1f9405f8669004e)) (q (w 0x2fe5c18b1d1512 0xc6c08181390209 0x122e53b86ee8273 0x1f5405f8b830fb2) (w 0x280c26245c9804e 0x123c53d856b0fbe 0x2fc3ec85c9091a 0x2eaa2e4c0270faa)))) (q (q (q (w 0x24ea334c32f06b6 0x2eb2365c7b5087e 0x2fa373c32f0bc2 0x2e0c01387d50d96) (w 0x144c2c240bf8b92 0xccc3048b7c8b93 0x130c57a87b50722 0x8cc49d46cb953e)) (q (w 0x15bc3ee8b830dd7 0x253c05f80270faa 0x1f5405f87d90d96 0xdfc23b4027804e) (w 0xf8c00480a9017f 0x144c51a46cb956e 0x181c2a88913166e 0x9e58e80268e1b))) (q (q (w 0x40c082809b0171 0x1cae2ee870a8e1f 0x1f6a3c7c61313b5 0x184c013857113b6) (w 0x9a42d48ac28f6b 0x1a6438c83110c46 0xe8425c86d90da2 0x19c40e247c9957e)) (q (w 0x175c1e6467182f6 0x1f2628887c88faf 0x12e23dac7b50fa5 0x122416b87e38daa) (w 0x99411c822a91b7 0x38c0d1895b84ce 0x1ed63da8a889473 0xce21cfc613073d))))) (q (q (q (q (w 0x10ec19c4a778a36 0x108425a443b888a 0xd745904ad98906 0x113c19c4aff8a02) (w 0xa8418f444f88ae 0x2c5e1fe8a8088af 0x2c6628885d5164a 0x233e1fb838f119d)) (q (w 0x2c76197851b1501 0x11c2595c5530af9 0xb44188430d861a 0x2da616883129667) (w 0x2a0256fc37715bd 0xe025b6c32f06ca 0x15545a843818c26 0x18042e2857f0546))) (q (q (w 0x17542888b251502 0x15c42b587db0fbe 0x10a43a680270fb2 0x1ed43f2847d172e) (w 0x1f423edc7d50fc2 0x1f6e01387db13d6 0x17fa5b8c21d04cd 0x25d45a84b738512)) (q (w 0x17142bf85330aaa 0x1f642888b251502 0x1f6c0138b830c86 0xbec31f45c59606) (w 0x2e0630385590fb7 0x9c5c9c60713b5 0x15fa2e2c5c5172b 0x2e8e2a88ba18a3a)))) (q (q (q (w 0x2c0a2e2c5c51605 0x2bd41998a810a22 0x9c2e287d9163a 0xcbc1998af48b8b) (w 0x17162e28b829503 0x9c2e285d51605 0x15c42b589ae8b8b 0x2c0c5ca85c4935f)) (q (w 0x2bd650189128b8b 0x15fa2e2c5c51511 0x15bc3ee8b958aa6 0x10ec2b587df0a22) (w 0x107c5cb87d10fb2 0x9c3f087b508fa 0xb444c247b58b8a 0x1f7e30386448fbb))) (q (q (w 0x9c3da8b930fc9 0x26164d780268f6b 0x2c0c3ea87b51511 0x26be5018b2a8f6b) (w 0x2e0a581c1070291 0x1f6453f8a81135e 0x26142e280270f6a 0x16ec5b940279512)) (q (w 0x174c32245c58ba6 0x1f6616887c88f6b 0x18ea013cba5004d 0x11ec26049858aba) (w 0x28a616b8a289503 0xd0a544c5530671 0x410986a90652 0x11940098043011e))))))))) (q (q (q (q (q (q (q (q (w 0x84e204840708c6 0xce2194c0df0de9 0x156431d46a987e6 0x2d362148b4c8deb) (w 0x18244b585c10671 0x2dce05182c28b83 0xd0a5c1c5a90c05 0x4e20484070026)) (q (w 0x181c19c855716f9 0x84e1e582128687 0xc525d2c6071499 0x25622bcc5f10af2) (w 0x12da5d6c58f0416 0x81c32748df91be 0xb8c38142038406 0x162e2c58250840f))) (q (q (w 0xc6a118c23102d5 0x1bfc2d94703851e 0x38420b45b38d46 0xf6c20b46ff87b6) (w 0x8cc5508338975f 0xccc22c4bb78aa2 0x299c3124bb9865a 0x11661b4845894cf)) (q (w 0xc6a5ddc2ef0635 0x2a2c2c14bbd848e 0x88e11182c6977f 0x1b3c35b86c10425) (w 0x145c2fd4213896e 0x2f0e21384ba9783 0x5225e2c3d508e9 0xfbc1f24bc781ba)))) (q (q (q (w 0x2f2e35e86fa9793 0x2df6199855b16f9 0x175428c82a30c01 0x2f3e2ed870a979b) (w 0x51a5e8c3cb0811 0xf2c2034bd3821e 0x2f5e2d5895497ab 0x130a1a1c94f0685)) (q (w 0x9c3e74bd98922 0x2f6e1fe8338804f 0x2f7631c88cf0bf5 0x15f22dfc5bf0c79) (w 0xa0a5efc339072a 0x2ac1f14283818a 0x2f8e121831a97c3 0x173a5f2c2430c75))) (q (q (w 0x8aa5f3c5fd07f2 0x8ae130826501ba 0x5325f4c4870c3d 0x4242324beb81a6) (w 0x2fbe2ef8aec97db 0x5ba5f8c5d90c01 0x1f1a5f9c021014a 0x15bc3f64bf580ea)) (q (w 0x2fe61bd8bf78ff6 0x52a3eec47d0fb9 0x43c4b04bfb97ea 0x2ffe2b587ec97fb) (w 0x1d3a600c2811001 0x73c1634c0381aa 0x301e0278170980b 0x302623e893916d1))))) (q (q (q (q (w 0x20044b684351805 0xb5c3124c038966 0x2ff60888bfc9817 0xb1a472c8e516d1) (w 0xa0434f4c0d83a6 0xb64188469f886a 0x8d4311427d84fa 0xce216cc2d90622)) (q (w 0x2c3a607c4a1093a 0x9ec1884c118c22 0x8ec163427b8596 0x2c4b04c13858a) (w 0x163260ac7f7001a 0x16143fe4c178b56 0xd8c1b48c198ad6 0x11fc56a4c1b8fda))) (q (q (w 0x30560038c14983b 0x1fbc2888b2b0875 0x1fdc2b88b970ff2 0x2de45264b2b883e) (w 0x2edc28885f5146a 0x1912489c9130aa2 0x1fb22bec57d0be6 0x1fbc2f9c47d172e)) (q (w 0x154c53f843b0fe6 0x1fdc48988030afa 0x15f63ff8bf7083e 0x1c7446b8ac70bd5) (w 0x16ac20f847d0c3e 0x244c26187f29227 0x154419c880307ee 0x306c3fb85490aa6)))) (q (q (q (w 0x244e2c187ff17ee 0x15f62be8c1f9002 0x1fcc23e8b2b0fd9 0x1ffc48988010882) (w 0x2fdc2be86071006 0x181c2f988029227 0x1fe42b887ec8be7 0x29fc4d785111657)) (q (w 0x1fdc2f987f30896 0x15f43ff8bf7083e 0x15f660f89130fde 0x19142f9c4f703f1) (w 0xfbc23885391227 0x154c30f833908f6 0x1c1c38c85830a92 0x107c3fb85ab0bd6))) (q (q (w 0x15c43fc86131836 0x2df260fc50b0f8e 0x30863098bb712d6 0x200c3ff8c1f0b09) (w 0x15f43f885e91842 0x20043fb8c1b17ee 0x1fb42b887f913b6 0x2fdc2be87f10c26)) (q (w 0xfe41f7859e8afb 0x13341cf8339183f 0x7e2610c60d0bb6 0x2e1c19c4c238376) (w 0x2cac2ed84cd183e 0x306c3fb857d0c1a 0x2ffc3fe457d97ee 0x7f22bec57d183f)))))) (q (q (q (q (q (w 0x103c3224c2580e6 0x184c6108471061a 0x15c43fc8c1b0fee 0x1192207c56b0ffa) (w 0x2e343f784111606 0x107c3f9847d0786 0x25840e88054971b 0x39406f8bfd1266)) (q (w 0x1fbc3b885e1083a 0x1c645c68b971452 0x1b3c36886550d82 0xe8423e84b50db2) (w 0x1fc436e87ff0726 0x1fdc4678333081e 0xe441c489950fce 0x15ac3fe83b10fe6))) (q (q (w 0x1fe43e3841f0afa 0x276c5be40558ae2 0x1b7402a88030c0e 0x15c43fc87f7119e) (w 0x1562be856b0ffa 0x1a324cac07503f9 0x2e5c3f74b8d85a2 0x1b7432287ff0bc2)) (q (w 0x15c43fc841f08fa 0x15ac3fe8a4d1006 0x306c02a833907f2 0x30863fb857d119e) (w 0x9a4140831f0fd1 0x16ac1e5832b0bde 0x15c43fc85db0ffe 0x4f408987e68657)))) (q (q (q (w 0xa044aa82c905a2 0x309e2b587fd1576 0x15fc0fc85350a09 0xbbc1548515032e) (w 0x309c3f4831d063e 0xcac2d584810ee2 0x1d3c36e86450ffe 0x29ec56288010fde)) (q (w 0x1fc461087f30896 0x107c52684711006 0x15c43fc857d119e 0xfec3e3856b0ffa) (w 0x15419c83ef07f2 0xaa2195c7f71836 0x15fa549c31f1526 0x308632185010a66))) (q (q (w 0x1fbc5cbc47d172d 0x1fdc562843d0fe6 0x2aec5804c27883e 0x20042d58a930fd2) (w 0x1d3c2b587fd083e 0x2a4c2888c209527 0x1ffc3f889ad184e 0x183430988030fce)) (q (w 0xcac32186070c2a 0x1ff42b887f90afa 0xcae02a87c70ad6 0x68455dc07903f9) (w 0x11d409089611603 0x15f4467861317f2 0xfbc3e385710ff2 0x1fdc60d80550672))))) (q (q (q (q (w 0x14457c457d8656 0x154195857d06fa 0x18540e782c480a3 0x2fdc02887ec80ab) (w 0xcae0e881fa80a3 0x12d227fc4ff0c89 0xf2c4d3457d88fa 0x48423a49a797aa)) (q (w 0x29ce1fb8a7295f3 0x7e252dc61714b5 0x26bc53f4bf983b2 0x14445ca4c218896) (w 0x15ac3fe85710ff2 0x30a63f6856f0ff6 0xd2400f802503f9 0x1fdc614843b1857))) (q (q (w 0x30a63e380511836 0x140a60ccc190fd9 0x309c5498c2d832e 0x1f9c3ff87f10a66) (w 0x185430686130afe 0x1f1c2b887f90c86 0xfe45d288031852 0x1fdc60d833907ee)) (q (w 0x15bc3fd856b0ffa 0x13fc0fe4c278fda 0x30641df8c2700ea 0x15c43fc80511836) (w 0x13fe25987ed0f8e 0x10f436e8a930ffd 0x1cc0e78aa50fce 0x1fe402881fd03f2)))) (q (q (q (w 0x200c61487c70ae2 0xce41fb83f9174a 0x15ac3fe87f71836 0xefc3f6856f0ff6) (w 0x14427c8c1b0966 0x15c43fc84ff0a2a 0x1ce3f6856b0ffa 0x7e42c185370c89)) (q (w 0x13fc27a84f900e6 0x1fe42b787fb00a2 0x1f1c2b587fd0ae2 0x2e1c3fe40738fda) (w 0x10f62b787fb0ad6 0x1ffc2be85ab165d 0x14fc303860d1006 0x103c28584f10fe2))) (q (q (w 0xe241d088010afe 0x14421e87f7119e 0x30a403983330aa6 0x15c43fc856b0ffa) (w 0x107c3f6856f0ff6 0x1fcc1d8843c80e7 0x1fb42b587fd00e6 0x103c53d8c2a881f)) (q (w 0x1f1c0288c1b0fee 0x52a028c0730fe6 0xfbc1f040738226 0x12dc49f846287c3) (w 0x48c08f8960881f 0x15041c6837c887b 0x13e632184f58a8e 0xc7a27fc7f71829))))))) (q (q (q (q (q (q (w 0xa5c18d4537853a 0x25b2549c2ef127f 0x2002552c5d50bc2 0x294621a842914a2) (w 0x2cbe17982ef09fd 0x106a5c3c1bb0355 0x7e260ac14d003e 0x29c1604c19832e)) (q (w 0x7c40334c1b858a 0x13fa0f8c13b027a 0x1732613c297053a 0x11d22cbc59707e6) (w 0x17ea614c60912d6 0x8442c74b17962e 0x104c5f9841a9857 0x142c0c88a2097e7))) (q (q (w 0x5ca617c5010a12 0x272a618c0a30036 0x185c3c84c338306 0x30d6504858c8f23) (w 0x11d261bc389077d 0xce41bf83f70c26 0x30e611d830686ff 0x252a61dcbc90835)) (q (w 0x28c0b94c3d81ca 0x31061ec8a70987f 0xf5c2cf823d0b4d 0x310c11285a69887) (w 0x7340da4c4387ae 0x11e4554837e988b 0x311e0cf826486ff 0x31260b8816f03fd)))) (q (q (q (w 0x312e07280df0f4d 0x2562626c1610eb5 0x49450f47b98f72 0x26664cc82b0943f) (w 0x313e3ac80df0e95 0x1642621c60f1885 0x8441274c518422 0xda41af841a98a7)) (q (w 0x105c00f8a6e98ab 0x7c2844a6f883a 0x185c1624c57803a 0x105c1a2837e98b3) (w 0xeb44284345883a 0xf4c1fb841686ff 0x38c06e892c875b 0xf8c1f8847698b7))) (q (q (w 0x2407547918f22 0x38c61f4c5d8006 0x188262fc26504c2 0xfc41f14c6193f2) (w 0x12544568c2898c7 0x144428148ad865e 0x16ac21a865098cb 0x2b1e1d08ac68ca3)) (q (w 0x2a544c9d11511 0xe342a341f583ea 0x122425b438d8a82 0x31a62aa854098cf) (w 0x1aaa635c64b0ce5 0x31b6452800b000e 0x31be0fc81eb03b1 0x2c003817103f1))))) (q (q (q (q (w 0x31c6005800702de 0x204400580070f2d 0x49c30b82c698e7 0x31de03c814c98eb) (w 0x4844bc4c7981a2 0x31f603b81fa98f7 0x24d437d4c7f839a 0x7e40248b5c9903)) (q (w 0xf2c56a4b5d83f6 0x31ce0068c729907 0xb1415f86110451 0x7360e68170990b) (w 0x2d72643c1230589 0x346384c899836 0x322664482c498e3 0xfc41f24c8b838e))) (q (q (w 0x31842f6446d88da 0x2c006894898c3 0x2522646c82b000e 0xe444f94c8f80f2) (w 0x602648c57f0b0a 0x522649c07700f2 0x1dc6474c9581a6 0x72403c8170991f)) (q (w 0x17ba64bc1f903fa 0x48c4a448df91be 0x178c2844c99823e 0x327606c83489937) (w 0x99c64fc0a7178d 0x328e26685029943 0x7e2652c23f0581 0xbac4dc4ca7836e)))) (q (q (q (w 0x29a653485cc9373 0x3292654c55d1865 0x29a42e54ca58472 0xeac1d7885a8b97) (w 0x11f423f878c94d3 0x48c08f894a9957 0x5543a64cad901e 0x10d43ad4caf8ede)) (q (w 0x31542904cb19106 0x32ce501858498ab 0x6aa65ac5510afd 0x7ec0fc8079036e) (w 0x32e602781fa996f 0x3a4f3c11f13cd 0x32ee03c807500ee 0x39465ec079029d))) (q (q (w 0x33062d588de997f 0x13d2661c0e71315 0x11f456a44f58c2a 0x31660938c58998b) (w 0x2212663c0e70291 0x32ae655877d0912 0x1d0a509ca1310b9 0x2202664c7470b56)) (q (w 0x12c1624ccb8b56 0x12c2666c1230296 0xb0a667c4c11536 0x18ea618c14b1862) (w 0x28c6424cd18b6e 0x1aec5e84c85857e 0x1b8e33686e28d77 0x20c044839300d1)))))) (q (q (q (q (q (w 0x30c66668c3099a7 0xaf632282bd03fd 0x329a2b0c3950ac1 0x73c27a42bb8576) (w 0x333601088ec89eb 0x141266ac07903fd 0x31c266bc5db0996 0x336616f82dd194e)) (q (w 0x137419884df1641 0x2451889e099b7 0x275e65589d69463 0x18f266ec29f063d) (w 0x2c322b0c63b0ac2 0x73c6484b0d88f6 0xee419c4cdf83f2 0x840fe4ce18766))) (q (q (w 0x339661f8ce38036 0x12aa673c26504c2 0x2e7c1c7894f12d6 0x183451a4ce987fa) (w 0x31a2675c5450a86 0xda428f4ced8396 0xefa28fc5fd0bfe 0xea425c4cef8666)) (q (w 0x7f402581d899e3 0x33ce0db8183194e 0x172267ac03301fd 0x33de19785c99406) (w 0x29362a88b7b1499 0x2dee31d8ce90c7d 0x18ea25fca03097d 0x8fc2fe4ce98aa2)))) (q (q (q (w 0x170c31c86410c86 0x33ee1dd833899f3 0x33f608e861708e9 0xf945d580050695) (w 0x146628c85029757 0xc0a3dec42d0f79 0x1902180c3010312 0x1f52181cb9f05f6)) (q (w 0x945f949d593aa 0x7cc4e540258006 0x7ac0fc4bf38316 0x34060b78c5e99ff) (w 0x340e213842d0eb9 0x340c3b484291125 0x219421a87589a0b 0x3426145831e9a0f))) (q (q (w 0x2f6a650c0dd1941 0x131454d84c106ca 0xcbc19983c097b7 0x484092816e9a17) (w 0x341468388729a1b 0x1d5c214884c9a0b 0x8f611e82609a1f 0x11ca688c98b1259)) (q (w 0x2c4a1bcc48f06f2 0x1d8a239c41306be 0x2242689c88d0852 0x7e268ac7670852) (w 0x67c4e54d178096 0x60c0f581f303f2 0x346e1b380389a33 0x7f2484c1d11211))))) (q (q (q (q (w 0x2b1449d4d179a2e 0xfe45444d1d865a 0x2a263008c910bfa 0x190c11582b704c1) (w 0x2f445e58592856f 0x6ec0fe4bcb8796 0x348606f8c489a3f 0x3342691c51d1921)) (q (w 0x7dc1634cd18c0a 0x8741318643029e 0x19d43584d2581ba 0x349e24988ea8d63) (w 0xce2694ca7b0989 0x56c4a245c78b8e 0x10fc5394945859e 0x32c068896094e7))) (q (q (w 0x295626e8a549a57 0xf82268c4dd09a1 0x2a423643e18822 0x11b627085628823) (w 0x309a2b1c0e718b5 0x178c552428d851a 0x309e6818d06954b 0x2cd262dc0d31a55)) (q (w 0x179437f45bd8b7a 0x2b7e3098ade8dff 0x1c6a111c6110445 0x3445b7471b801a) (w 0x32a60c58ca8966b 0x2932681c1cb03f5 0xd8c3344a4d8c0e 0x2c761988b1c8cd3)))) (q (q (q (w 0x2cc2621c5dd1885 0x181c5db4b318bae 0x28e60028a38976f 0x1ee22d9c4db0b65) (w 0xcdc45647b98bca 0x22b626f8bda866f 0xc0a28fc9cf0a3d 0x48451843038316)) (q (w 0x28c60c18d22939f 0x28e25abc5df16ad 0x62c6194a398bc6 0x30ce0048c4497b7) (w 0x1c3219bc609066d 0x58434f470d865a 0x20464088c728d3f 0x1f063e085d10b41))) (q (q (w 0x256a5bfc01b16fd 0xb6c4f44c45833a 0x2f965f2831a98e7 0x320a683c47b08e9) (w 0x2d52691c47f0212 0x34ae0a78b558006 0xc62696c9dd0631 0x1d1a697c28505e2)) (q (w 0x1de2698c8610756 0x762699c7270756 0x34d60fc8d1703de 0x13124f9c32d13e5) (w 0x3745564d3794fe 0x34e61c4837c955b 0x137419a84e1166d 0x1c2e2ef870a9a77)))))))) (q (q (q (q (q (q (q (w 0x34f626f84e10afd 0x61411d806b0351 0x16a41e185a480d7 0x34fe1a5841a8353) (w 0x2f1a290c9f30a41 0x67c28f49f3821e 0x8841334d418bb2 0x1dd26a2c0dd1a87)) (q (w 0x14ec2654d4782aa 0x140c06c85229a93 0x148e06e817081b3 0x32673cd1719cd) (w 0x1acc5e34aad955a 0x4440a546b381ba 0x5326a6c0771a97 0x14c0ea4d4f80ea))) (q (q (w 0x5ba6a8c5410a7e 0x2ab462fcc5f033a 0x355612385fc9aa7 0x311a1bfc37f0e71) (w 0xb5c3464c478bc6 0x16ec6a082609aaf 0xe342b24d418432 0x3462445658a82)) (q (w 0x2c00686d69ab3 0x14226adc8a9000e 0x1dc5434c9d993a 0x2ef65de85fc9abb) (w 0x357e43b8bd110c9 0x35862d1860d099d 0x11a26b1c0770299 0x16ac43a4d6586e2)))) (q (q (q (w 0x17945384d6790e2 0x18540e78c889ad3 0x35b61f984169ad7 0xc626b7c1cb03f1) (w 0xb746384d718592 0x17945ce4d7385be 0x15742e589849aeb 0x35e62508a7a9aef)) (q (w 0x35ee30a81cf0a81 0x1c005800d02e9 0x67c06c44dd89ba 0x85438d4d7d8bc6) (w 0x35fe006816e842b 0x23022e7c3f30b9d 0x22026c0c8c50b56 0x20026c1c7890902))) (q (q (w 0x361e3ff8d858b56 0x15e02180570261 0x15026c4c60b0c75 0x172c6c44d8b8c2a) (w 0x10741ae8a789b1b 0x10b45e84d8f882e 0xd941b186009b23 0x14862908c909b27)) (q (w 0x1a324acc0e112b1 0x248434646578cae 0x4a45ae4d95896e 0x36660e78c189b2f) (w 0x9e421680c51441 0x28e40cf8c9c9443 0x367626586431b37 0x13726cfc21104a1))))) (q (q (q (q (w 0x13126d0c2890526 0x3946274da38882 0x15ac3ab4c4f8806 0x2c006874a9b4b) (w 0x369e3af80070ebe 0x2ad46d4c6090c79 0x1c36d4ab58c12 0x227644e800d0016)) (q (w 0x36ae006800702e1 0x3400580070f41 0x85c1304dad90aa 0x291e3038a469b5f) (w 0x2d42160c60b0581 0xbd40b7817103f2 0x34f40034db185e2 0x36ce18d82f505e2))) (q (q (w 0xbc46d88d3d0015 0x36c66d9831b05ea 0xbd46d88d3d0019 0x36c666e831b05e2) (w 0x31c2160c2e30581 0xa645a88db39a7a 0x7e25a8cdb1053e 0x2d426d8c1910382)) (q (w 0x11fc3d34b5192ca 0x252a6dac6cd1296 0x36de005800d000e 0x36e63668159001d) (w 0x36ee0ac81550e49 0x50c09e804700cd 0x9632180248287 0xc00e81d903f5)))) (q (q (q (w 0x6dc0d381ab1b7b 0x18b6316857e834f 0x36da6dfc00b001d 0x1c3534db79112) (w 0x370644c800b001a 0x31b2316c62d0639 0x363c23a4c6d801a 0x111a554c3d71552)) (q (w 0x23fa223c35b06c6 0x1040e248ff87f2 0x31426c7c2af0562 0x11843114c518796) (w 0x1bdc38c82b10b22 0x22b430044618d0e 0x190c456c4550bfe 0xd9c04080389b87))) (q (q (w 0x52404e80ff0073 0x17ea040c0cb029a 0x7d26e2c4e309be 0x36b2025c04b008a) (w 0x7ea0fac29b0546 0x6244f64dc780ea 0x37262b3886e93db 0x1a8a6e5c5630291)) (q (w 0xa045d446a38906 0x3736088892c9753 0x37340a54dcf98f2 0x30c661881489b9b) (w 0x16ca6e8c1f31911 0x120c3524235846a 0xdec2a34dd3890a 0x2b9e2198ae69bab)))))) (q (q (q (q (q (w 0x8aa351c4850d45 0x1d40394dd78b12 0x363c0bb81929bb3 0x367c1088c530022) (w 0x64a6edc68512a6 0x43c4bc4ddd8022 0x21c46b38c2a9bbf 0x378603a814a9857)) (q (w 0x378e326866d0325 0x12e26f2c1cb1339 0x32042c74de788fa 0x315e62b8c9c9903) (w 0x2a626f4c4890ef5 0x1e44964deb8222 0x37be08f892c9bdb 0x14626f8c5111585))) (q (q (w 0x5ec5d84519832e 0x24540f78c909763 0x37d63418c529be7 0x192c33786731bb5) (w 0x12746704ddb8082 0x37e62628df78982 0x376a6fdc6dd1381 0xac4157808f0022)) (q (w 0x254c3428d9f18a6 0x376e10883110d22 0x143a6fec9db12cd 0x440c9c1930dc6) (w 0x367c62981ad06aa 0x19f447e85ed0bde 0x28fa371c6930e0e 0x30ac31081c10992)))) (q (q (q (w 0x1a1c37b8719055e 0x282c426856b0dc6 0xb4430d8645141e 0x37f427288710422) (w 0x1fbc4368dfb1382 0x14c461548fd9046 0x1b8c34386f7055e 0x283c505821104ea)) (q (w 0x21ac3228b0f13ea 0x1fbc47e85670ada 0x14c641182d10c36 0x55c3ac8ddf0ef5) (w 0x1dc39a892d02ba 0x24b2371c07500f2 0x31e43ac48fd809e 0x28fe0658bd29417))) (q (q (w 0x21b2298c5311015 0x37ee4358c2b8ada 0x2840fd8ce311f9 0x37f62b6886a91fb) (w 0x37fe436856f1099 0x14be312852f08cd 0x1dea700c60d1bfd 0x5740ab87591b9e)) (q (w 0x1b8c0a6814b0142 0x380e70085309b9f 0x376e2b785711bb5 0x367c702c6c30561) (w 0xc4434889530d0a 0x381e438821105a2 0x21bc704c56b1099 0x11f44e087c91c17))))) (q (q (q (q (w 0x37fa706c2d110c6 0x370c4328e0d0c26 0x9a44b382730eb2 0x381e3f788231c0e) (w 0x13c1398a0b1259 0x64433f81ff1b3e 0x284158899b0d12 0x5340a580bb020e)) (q (w 0x21c41088e070dc6 0x208c16885311c06 0x280a298c80b0fde 0xbcc3d2467f96b6) (w 0xbcc14e87a49417 0x380e549831d063e 0x7e2703c1b70f49 0x29744f84e0d8322))) (q (q (w 0xc74701831f1c1f 0x384e33a81c49c23 0x7f40e081911439 0xbbc5054a1d83f6) (w 0x93c0f58e0c9417 0xc7418f826913e2 0x26742b7886c9c1b 0x1b744354e15909a)) (q (w 0x385e2b3856910da 0x17fa70cc56710d9 0x379a70dc5bb0532 0x2ec4cd4de7875e) (w 0xa645dd4e1d8322 0x387e24088629777 0x7ac0f98e151395 0xc7c54a8305053a)))) (q (q (q (w 0x21a47018457063a 0x14c270ace1710de 0x15b44d54e21952a 0xc64436857f0552) (w 0x1e940f581cb03de 0x245465b49ab90de 0x1e944d582a903e6 0x176c3e049ab90de)) (q (w 0x6fc2bf85351382 0x26ac14f8cf3194e 0x3854710831d063e 0x14c430d8e1710de) (w 0x118463d88629c2b 0x1dc33e8d67125a 0x3844706887300f2 0x84430d8e0308ae))) (q (q (w 0xc74164880b10e2 0x38361ad83489c07 0x2e242c285350a0a 0x26ac0db8ca7037e) (w 0x15bc2b5886d10de 0x26ae03c884d1382 0x26ac0fe8a5d1c0d 0xc7418f8a951c06)) (q (w 0x381e29887ef1c2a 0xb244d589ff1439 0xc7418f8a951c06 0x381c70088710422) (w 0x14c6298880b0fde 0x38044ffcb0f1381 0x38067028250943b 0x23f60a588fd0299))))))) (q (q (q (q (q (q (w 0x2bdc1164e038dc6 0x1e92116c531143a 0x32d2298c2f905f6 0x24a45cf4a1d8a2a) (w 0x38162ae8af78c7e 0x21b443585591bc9 0x381443785670ad2 0x21aa6f2c60510d2)) (q (w 0x21b469a856d032e 0x21a457b8e078aa2 0x15a4587886a95ef 0x14544e04e1190de) (w 0x18147088e070afe 0x385650185829c23 0x30aa710c01d170d 0x21ac2b4886f196a))) (q (q (w 0x21aa711c1970376 0xe445624e258ad2 0x14c42df87a49c4f 0x11fc5f645bf8c0a) (w 0xfae1f585b49c53 0x382a2dac66d0c99 0x18f431c85311c0e 0x14c43198ba08c73)) (q (w 0x381457b87a48cdb 0x19b62e188690cda 0x189c43689151bf9 0x378a336c66d0c0e) (w 0x23e46cf8011035a 0x6b616582cd0422 0x21ac48a86271be1 0x21b42b3856d10de)))) (q (q (q (w 0x15743d242cb8c0e 0x80c370818e8c4f 0x80e43785670ad2 0x16fe6f28e110b7d) (w 0x14c247cc51b1965 0x27fa2dfc5bf1c22 0x8444388af78c0a 0x8b443a880b0fde)) (q (w 0x8b42df88749967 0x20ec6ed884c8b7f 0x2cc09e4ddb8f46 0x1dc711892d0a62) (w 0x7040fd81f900f2 0x14c615882af020e 0x16a433682030b1d 0x1be434883130c72))) (q (q (w 0xb2c29886890d0a 0x376c134896704d6 0x32cc43a87a310ce 0x21c4405822d1046) (w 0x24ba101c7ef0b7e 0x14c60a4814b0196 0x1a143f78e011015 0x9cc188869112a6)) (q (w 0x1fbc65982030eb2 0x112c26042039046 0x31e46e6444b8dde 0x380c10145bf947e) (w 0x43c49642039046 0x31e42df853100ee 0x16fe2d48ba48a63 0x15bc2ea87df10d9))))) (q (q (q (q (w 0x37b231cc84d1382 0x19b60a4814d021e 0x19b4087809b0279 0x23f403c8077125a) (w 0x3382101c2030592 0x19b626084c3089a 0x18e44b3492f90ca 0xb3c11688751bb6)) (q (w 0x1fbc41182030ef6 0x21d231cc80b10e2 0x18e631c822d15ee 0x2bde30285b70c79) (w 0x56c39a892f0eb1 0x21a431c8dcf02a6 0x80e101877b1046 0x28448f8c5d0259))) (q (q (w 0x12446a783b90296 0x8b443a8869129e 0x286231cc0750406 0x19541888a5f04ea) (w 0x56c25c86d90d32 0x253c4b588651546 0x160c32289290742 0x24be3bd847b10d2)) (q (w 0x1a5c49a8cf11099 0x213641189670622 0x1914659c569141d 0x37d44fa4dcd8bd2) (w 0x378e25b856d0db2 0x146c59281a70c05 0x34d40c88de31a0a 0x15442ae864510da)))) (q (q (q (w 0x2744494862b0c62 0x5844348b9f08f6 0x1d6413984a310ca 0x208c10187ef0a62) (w 0x69e405822d10ea 0x1a6434181ad0629 0x385c2b486d910e2 0x21cc4268d05096e)) (q (w 0x21940b087a310ce 0x1fbc411875904e6 0x18ae2f48cb2835b 0x18ac32286071c31) (w 0x14c40d3886f035a 0x8b443a880b0946 0x297a0d3c20308f6 0x181430488711546))) (q (q (w 0x36f427b8b86835b 0x15442ae8d350b0a 0x12e449786450742 0x1a5c3428935035a) (w 0x2134188886f0d22 0x21d43f7886502b6 0xb3c101847b045a 0x208c40581a70ef6)) (q (w 0x27fc438462b92ce 0x1a4434281ad14be 0x2a8c39a81570622 0x259c31584910c72) (w 0x80c11688750fde 0x202c0d3877b059e 0x1544615462b9046 0x19144378a0f125e)))))) (q (q (q (q (q (w 0x8b443a87ef1b9a 0x17a440582cf0406 0x69c3bd88230c56 0x376c13482ca8f47) (w 0x56c167860510e2 0x1fbc3d1877b10ca 0x202c0d3822d10ea 0x1912165c62b1046)) (q (w 0x1a140d68a5f142e 0x21bc10483130d22 0x55c167886911f2 0x18e455187350ef6) (w 0xb2c4a784910936 0x202c43481a70c56 0x208c11688750fde 0x1a1452f41a78406))) (q (q (w 0x32d467941ad8d22 0x2bc42c14203837e 0x189e10186268597 0x26aa315c203063d) (w 0x1e9418f88fd053a 0x8b443a8a9505ea 0x69e0d3831d034e 0xce2116c68714bd)) (q (w 0xe562c189d1072a 0x24ea31cc8d7140d 0x128453f47a394fe 0x1f423f7c4c3098a) (w 0xfac2c941a7834e 0xfae380818f0b1e 0xfaa380cab114c9 0x15442c143eb8dc2)))) (q (q (q (w 0x219e1de84c2909b 0x2e9a1cac3f70729 0x124426184c11c4e 0x14ac43648f98c12) (w 0x1c645f782b30c4a 0x2ae434886930d0a 0x14c43bd8aa302b6 0x218c23e869f0eb2)) (q (w 0x69c40582d110ca 0x23f60d385df0e26 0x1b8e3ac86e317d5 0x24b247ec8fd10e5) (w 0x24be0a28ae300e2 0x23f643a88fd0fa1 0x219434f86e313d1 0x1b8e0d3880b05a2))) (q (q (w 0x1d64682816117ad 0x37a24d5c87310ca 0x1f4443286e30a62 0x23f44388d671356) (w 0x21cc405887505a2 0x1dec08a892a8dc7 0x23f623e848910c6 0x69c0698c471381)) (q (w 0x9a414087590fa2 0xaca371c8730dc6 0x1b0438c852f8a5e 0x24ae34886930d0a) (w 0x1e924d5c5490b05 0x29da4ffc2890526 0x157e2c185850abe 0x157c50bc3b519f5))))) (q (q (q (q (w 0x1b8c2ec8aec94ef 0x15241654aa3834e 0x1d6434b893d126a 0x69c13482950622) (w 0x202c43a82d110ca 0xf842d24af18dc6 0x864131425984b2 0x1e944b885bb04b2)) (q (w 0x28c412cc1fb0392 0x2d5c62f807719ce 0x1f6455184cf15e2 0x1764389886308fa) (w 0x1b8c43a8865034e 0x8c24b8c7d11016 0x25615982af012a 0x40c07e83fb14ed))) (q (q (w 0x24b406b802f0f4a 0x98c49782190222 0x1cd414a80d316ae 0x5840b1877b0eb2) (w 0x2194434897102b6 0xbe0d386e30bb2 0x1c642a58bef10d9 0x7243d240d78d26)) (q (w 0x317c65d819503f6 0x8246a08b5719ce 0x35c1888b6904d2 0xbc437880b05a2) (w 0x1764389886308fa 0x21d443281a70dc6 0x44462f40d78fa2 0x1c5c596851e8393)))) (q (q (q (w 0xac449686850346 0x24bc10581070222 0x23f45ab826304ca 0x1d6439a829501a6) (w 0x56c0b081630ef6 0x2194126802f01ae 0x1764405887505a2 0x33aa017c1a70dc6)) (q (w 0x24542c18929186e 0x35e0e585551b8e 0x2ab4649832b18bd 0x27fc67381950f4a) (w 0x1b8c2ec886901ae 0x36746fe41a3834e 0xbc37181a7167e 0x68e3e881a310da))) (q (q (w 0x21a118c613167d 0x1dec1d0807500c2 0x379c51484b90e6a 0x1a143608719126a) (w 0xc4434886930d2e 0xb440d3826913fe 0xbc43886e31016 0xbe43a886508fa)) (q (w 0xbc673819f1c49 0x1b8c2ec823110c6 0x68c43787d1034e 0xbe0d1886f1c32) (w 0x311c1308d1719c9 0xbc4114061833e 0x28fc0e48144805f 0xa543e880d300ea)))))))))) (q (q (q (q (w 0x58c3bd87590e6a 0x1764017815b02c2 0x219441181a70dc6 0x90c11f863a805f) (w 0x72668b8bf88347 0x21ac32286051b39 0x8c643681a70ada 0x1d461b42658fbe)) (q (w 0x32d44e589291a3e 0x21a42a8853f109a 0x69c26885e30c86 0x9942f1886b1856) (w 0x996437802f034e 0x11ec23f8ab510c5 0xc4434b89350972 0xe84181877b059e))) (q (q (w 0x15fc2c189290bee 0x9a414489ff0c4e 0x170228fc1a71016 0x14746a9454b873e) (w 0x15442bf890901ae 0x69c2ec88690c0e 0x9942ec851f0462 0x208c43281a710de)) (q (w 0x178c71240d7805e 0x24b2118c1a70fbe 0x8c470c40cd819a 0xbe3e880d7005e) (w 0x2c7a06bc5d90fbd 0x1612118c5e3037e 0x2372132c5130776 0x14c43e845138bc6)))) (q (q (q (w 0x56c0b0877b0eb2 0xbe4118865005e 0x98611d823f04c1 0x82c13389c70ac5) (w 0x67c2f1880b08c2 0x2d9a230c693034e 0x9a4030451f8c26 0x14c62f182d10622)) (q (w 0x21c46b3846110c5 0x21cc43a8bef0a3e 0x27042988dff034e 0x208c405887505a2) (w 0x177c3894461834e 0x118623087d08bef 0x325a313cbef034d 0x2fc44ff8349000a))) (w 0x1444610890b163a 0xbc43489c1033e 0x189c0d384610bb2 0xdc7))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,846849518089030855946956030024),(18,1130522268155568263),(19,174),(21,693282995252667918627511648273),(23,1008923977161588822),(26,954875282531164297),(28,941344690694856838),(37,71335035919336430130815115),(40,14564114486),(42,1058449279075868826),(43,703177750375228977241928114187),(48,1108012514275680431),(50,9334975834338937225364),(53,467996952189899595032875417734),(57,12550643854),(64,7969934784533892325510),(73,846853145309220565352855535686),(74,52174511276858908223245567086349860904),(91,8117522241875204046988),(95,75566497793053147725512842),(102,64684283546847403920375894),(103,6369285755799394025239218410192955),(107,139104932946103),(108,74962477695182193261084838),(122,8117544759873340907660),(123,6825984441038381629580),(141,29319845722928921511723030),(149,1040450275608019079),(156,8154433764214355206280),(159,262474119589653374185372729350),(161,66498447197157976588845200),(181,282280554095039643588122443794),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(189,14647165183078376472610),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194620672491619),(201,33853797224871842992676870),(204,16308986039),(209,1139548160517415093),(210,819750800968704134),(211,117660227911766),(212,9076892583231310700627),(213,1035927981128999046),(214,11843327642267988451354),(218,75566792792319196128297106),(220,109962371203209),(226,1342130966025822218),(228,1053944579131539622),(230,842269349062525062),(234,837765199746654346),(235,1053937981860438154),(236,1053944578930204810),(248,66498447057536491931697290),(250,1121498023584800846),(257,9335137971074227364009),(259,9334921798840996798588),(265,1282437145588709876344517400990511179273355296),(266,8412557571359201657000),(271,9224466514380846350490),(273,1094477525197996179),(274,837769598330101906),(275,1089973376620331187),(276,1089971177462849682),(277,74357866968202067710476454),(278,15385102504420222361626),(280,1040455771153162409),(281,1139543212648243401),(282,297140974714950986839901093945),(283,126034796609696959604080660),(286,9076901567341157327014),(300,186346394037564306975289770086585427717116885969494102),(304,1107989424464371878),(306,132506654941329),(317,11806208973589042167833),(318,11806479223652350337056),(321,2332704912893443004169322554933273),(326,869296444452053046),(347,75869024256231153060970662),(349,9261116808148521705641),(350,9076640353613826449550),(352,1139516821147631786),(357,12987593325150603018272),(364,114859759342597481028821024),(384,1135012671898730652),(385,9335151509361906786461),(390,75566792940958327749902538),(404,14429692051),(405,129204361478283),(411,1139531116543705242),(417,626472622208501129055070486728),(418,41543364913038334341374276187655946378),(428,127243279833567804797796360),(442,12175328513094859710474),(444,8302021236950171861131),(447,1008885488952279121),(448,8929282601297611768013),(454,1126029114627170474),(458,1085492869354692816),(463,1085496717980950733),(470,9076793497994543677587),(483,9335137998564904116443),(486,16510705883),(487,931039717331005828323848421448),(496,119861331779735),(499,129208120205527),(501,8276139231400080858977336694308914),(519,29319845736440270149992480),(520,133055739748507),(541,1121521666105204940),(542,842273196279382070),(547,1094495120404390089),(549,1121528813669064924),(551,1121521666105114777),(555,16711688345),(556,9150634522432981614804),(560,76171477184658083800596512),(566,1135037413930541228),(569,9076847549436611190994),(579,1715924790516842528),(581,1085492869623152855),(598,1135030266232520860),(599,16779206871),(607,8892357587952868196564),(613,16242262243),(615,15705358563),(616,16577749175),(617,136355079839911),(622,124806650757288),(634,8670987648018593210506),(636,9113750042584395628682),(639,819754099772031030),(643,1108012508973162535),(647,13282160193960348811304),(649,1085494518957400233),(652,9187586561224450891945),(655,129208120205495),(656,623996742093045890855977975976),(657,824252750187544710),(662,69293514628534381390676508779802746962),(663,63145348290970494991996903881989120026),(664,792351447361022650406603808800),(667,12953395353),(677,5132066196709925290091024949665992),(679,13429734148749316948012),(687,9187564041576107344045),(688,76473782561672416254722220),(689,100615448510550),(690,76171551088751611135492266),(700,931027628072796158036596424736),(702,12987070831177367224400),(709,93696068076206599713513494),(715,1117028513717313716),(729,297140974714950986839901093940),(730,10884029392041627942946),(732,9187573055923462799573),(734,1139544312226996437),(735,1139543212648267893),(736,76473745632148873740386504),(738,1121529912375042229),(739,9335156008563756302517),(740,8892371100401353261257),(741,75567014414489848808702132),(742,1117027414004367540),(743,1135041812513841332),(744,1135043461982617780),(761,1112517216568729770),(763,16309248183),(787,1094503916430114902),(789,9335137974922585170089),(790,1139548710609158337),(796,1896143544348737592),(803,14351864145614343323654),(804,14698127502),(805,14942159955973048975366),(806,14315123789751604543522),(807,15089887040847405711394),(808,309521584070576447955929595929),(809,2810167),(810,3547451),(811,13688047119174080364604),(812,3219733),(813,3449113),(814,3416349),(815,3514653),(816,3547421),(818,2271889873848535090615370251567138),(819,16309248215),(820,9076888075236120600777),(821,11745312907),(822,1026944424863801489),(824,262473513392650549699564290058),(826,3350827),(827,118209782169742),(828,3187015),(829,2892087),(831,75264598474125008059506897),(833,3547447),(834,3383611),(835,3416379),(838,14020088512500852293692),(839,80273610948675),(844,3547457),(845,3252579),(846,2028448957264014187361744988487686),(847,4464548965583463874585),(848,1026944424864219289),(849,122408351372412926619615298),(850,15052993570294320398402),(851,1035908187906162790),(852,1103507267192979656),(853,1089951383434608754),(854,1080944184179867760),(855,3187019),(856,2711851),(857,135252279746707),(858,3187027),(859,3383639),(861,284755528881373903497283764246),(862,3514711),(864,3383643),(865,221207),(867,3514715),(869,619043168288843961339609776332),(870,702641815480746012),(874,1589839395187032124),(875,1116972981198831736),(877,1053922586415644778),(878,16309379303),(881,5111763978251444473743615185305632),(883,8929264583050610270409),(885,1139543212648308937),(887,1085492869623152852),(889,11585118278274758623261),(890,9335178535360066453677),(891,3416435),(892,3449203),(895,1094493471136735379),(896,9076883581533171556518),(897,136902151209143),(900,132506990485703),(901,16980533431),(902,76473487400253688167137481),(903,65289816507438526236926088),(905,16510771419),(906,14161199251),(908,3416445),(909,1026919683100868776),(913,3383667),(916,11806208973589243494429),(917,16980533463),(933,684627416971264024),(950,132505983910093),(967,136904970133723),(968,5071201630088516470234298402881675),(970,6715303969448559853622),(971,837749804301860922),(973,968379483135492160),(974,139104395854029),(976,80273610948686),(977,9187564041576979726537),(978,963869287847886934),(979,981864992377716826),(981,8265010638717283434592),(982,125903880405126),(984,130307833028746),(986,16779256051),(988,69521167552049472674644102),(990,4464634531228745654297),(992,623997346814250652546679341234),(994,1135006073687965820),(996,5050916748228279694518374927663136),(1003,136904970035415),(1004,5050916748228279694518374927654944),(1005,9335178530961013186717),(1006,309514329630174497402702397472),(1007,16980558059),(1009,37782916796576829731733536),(1015,1121521666642018461),(1032,837768498281513018),(1062,139104396075216),(1075,132506252443793),(1102,1053941280395296874),(1110,1121531562246471833),(1126,1884273),(1127,125359158403281),(1128,16108011694),(1129,9150621011629736509529),(1130,9150666047626010296409),(1131,3449209),(1132,3088705),(1133,37782916796570231252451357),(1135,36574286124867380446691360),(1136,36574286124865180886564896),(1137,3088695),(1138,309517654212968340240143351840),(1139,2892091),(1140,1107986123713880115),(1141,9224398981279640150170),(1142,1058448728514674830),(1143,8855419025868775497821),(1144,8855139778499468304443),(1145,1204366),(1146,16108011627),(1147,1094477525801844870),(1148,76473708765682324488282265),(1149,1163291),(1151,1135043461982658745),(1152,16175136973),(1153,837771247731761298),(1154,1108003719860527254),(1155,126457864577158),(1157,1044962120432017583),(1158,1139548161054187691),(1159,2629947),(1160,8154325639884241059904),(1161,1126028015450841258),(1162,136905372827879),(1163,9076843046387410460847),(1164,16778977463),(1165,851266649557827642),(1166,16107700288),(1167,123709018415257),(1168,3121505),(1169,16779108567),(1170,14429659278),(1171,14429667481),(1172,16175169737),(1173,794795288101094706618315530266),(1174,963850593868234838),(1176,1013428123927216264),(1177,819735406127923254),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,132506252411081),(1182,309517654397557380915957006361),(1183,106115490029721),(1184,2842939),(1185,4612208486017445355549),(1186,29319845686888028321480733),(1187,1134987379708313724),(1188,864771402066083904),(1189,1008886590141939808),(1190,837755852756664378),(1191,1139536065151606984),(1192,7822338331537795268742),(1193,3383607),(1194,36574286084320138514333728),(1195,2629943),(1196,968375087236792467),(1197,74357866968201516813566098),(1198,3449175),(1199,3088727),(1200,819735405792378934),(1201,96218878427275),(1202,16980123821),(1203,9150548936445525671993),(1204,9076838516396282732694),(1205,1139536064883155144),(1206,9150593984536427307062),(1207,2892119),(1209,9150593972441799458873),(1210,1121523315976634537),(1211,14315123807345938333762),(1212,10336018579),(1213,139105000005820),(1214,12550611091),(1215,1139547611231617208),(1216,7084238850922750935098),(1217,16980558011),(1218,9335178535360469106861),(1219,120409073827982),(1220,9076784491345178968211),(1221,7932924192900087103622),(1222,102814740168794),(1223,129205167055014),(1224,96217603424395),(1225,102816082477195),(1226,11745411217),(1227,16980558043),(1228,18136064262251954405949466),(1229,18136064257745605194104854),(1230,1094504467595583658),(1231,14698070163),(1232,68010231755555856700014646),(1233,3416411),(1234,2842967),(1235,34760011924706101771681818),(1236,1139547611231748312),(1237,16174940269),(1238,9076883578782177681577),(1239,72846451646456524242059469),(1240,12953510041),(1241,9076843046385531412655),(1242,1040432130981970062),(1243,1134992872366907451),(1244,626473226671194738295756398762),(1245,9298212941231439749181),(1246,95667310641286),(1247,121508115734677),(1248,15436791894),(1249,1126035163082170578),(1250,1085495068981780614),(1251,129204361674891),(1252,9076770979996406825107),(1253,9150670557827942875304),(1254,16108044391),(1255,137454658740371),(1256,16175014089),(1257,16108044462),(1258,1117015867252916313),(1259,1135030266030686301),(1260,1126029113016426669),(1261,16779256039),(1262,1116994424628682904),(1263,9298244509315087302825),(1264,9224425999578197868682),(1265,1400971),(1266,10067066958),(1267,14429937811),(1268,37783211921949166198521888),(1269,16779256023),(1270,1116998273120706712),(1271,3039543),(1272,9298010295746184970396),(1273,12282208403),(1274,135797337276502),(1275,1126002723596443802),(1276,3121529),(1277,37783396497499936804012088),(1278,14698602643),(1280,19647258443769736931311642),(1281,1085492869623087313),(1282,2028404384168011861222355525255174),(1283,1693481561117065272),(1284,3088755),(1285,7896075762190894997590),(1286,10335936647),(1287,135797739929686),(1288,9150639008432972570679),(1289,1135040155125456974),(1290,1135043453391888462),(1291,1085492868750647441),(1292,135797740027990),(1293,13651153631026661179442),(1294,1139543212648358057),(1295,1008926723457204320),(1296,4464580488031405129753),(1297,80273879416966),(1298,1116976274834137143),(1299,9298028310144627318940),(1300,940939013525403965817992208413),(1301,14429569159),(1302,135797739798606),(1303,1261591),(1304,1135044011470176425),(1305,9529679895),(1306,16242229475),(1307,3121467),(1308,1089998115900416135),(1309,1126029114626760843),(1310,1112518315744649355),(1312,1085497267602423952),(1313,1126029114626662539),(1314,1589837195895308344),(1315,1139543212648317098),(1316,129205167054990),(1317,6957492967278382196123699555794976),(1318,1139543212648267957),(1319,1112512261316673590),(1320,9113511280876987007001),(1321,13651108582383788974135),(1322,16712130787),(1323,1117027414004408500),(1324,12282085511),(1325,990912328639144083),(1326,103915594293390),(1327,11585073225236054728730),(1328,133052316631154),(1329,100066967797814),(1330,1085497268072218825),(1331,114856845238982770749571132),(1332,131947905556497),(1333,9335178535359059861691),(1334,9150449786876590481433),(1335,9076834030390988685455),(1336,9076834030390988685446),(1337,8412728729038447386839),(1338,7084252354570109820987),(1339,9187564041576107057297),(1340,1026942225639637192),(1341,1026944424662982860),(1342,4990012569645366546987853376831626),(1343,1121521666642092236),(1344,15101263965),(1345,1026944424931451080),(1346,13872496542762007986201),(1347,14698004619),(1348,5111783788617615370635499674206380),(1349,15906381997),(1350,1062978719843958971),(1351,16617114724944771795730637837180223498),(1352,609136019315345003808002588806),(1353,106115020071065),(1354,1581237),(1355,76171514222288910174322900),(1356,10335953035),(1357,15101264077),(1358,1117016417008984216),(1359,15101296841),(1360,1139548160517677269),(1362,1112516116586635318),(1363,1108003719927636118),(1364,619044377546740998092642009238),(1365,133056142303399),(1367,123709823754385),(1368,1108012515953549478),(1369,9187586557925178097814),(1371,9224426000128558121164),(1372,11806479192865420607517),(1373,11745411207),(1374,1126020315983863986),(1375,136905372786896),(1376,29319698144468883111936022),(1377,1121530463204991160),(1378,1026944424662892697),(1379,16174096465),(1380,113647919311233919278915609),(1381,1126034609567867050),(1382,16510771387),(1383,1139544862452711644),(1384,7674746346957826039948),(1385,12765709902292852490266),(1386,29319845736440270149648410),(1387,16980123805),(1388,12987070831177098764368),(1389,900821639964467334),(1390,120956816359563),(1391,1139539913509396685),(1392,1860037229746470938),(1393,84672462856331),(1394,864786792476581905),(1395,12987052816778052313120),(1396,139101174431901),(1397,6973711528656550731867),(1398,16510771435),(1399,16309379287),(1401,16712098027),(1402,76473450479742294387597524),(1403,1139547611231649980),(1404,1126020867820241043),(1405,12953428125),(1406,1139536065151566024),(1407,9076843046387410739414),(1408,15503581319),(1409,1228827),(1410,10336018567),(1411,1581113),(1412,132506990420137),(1413,132505111371945),(1414,15100256345),(1415,16779206887),(1416,9224430503728185032843),(1417,9076834030941080535240),(1418,1121520017039089872),(1419,623997044508990752148858577112),(1420,623997044361412295409798979800),(1421,9076748444953826705555),(1422,76171514222288910778302665),(1424,9076843046387410714824),(1425,12953542829),(1426,1121530463808970968),(1427,1139547611231781084),(1428,1855536378965262368),(1429,15436529718),(1431,7121294492848293650486),(1432,9187514500331140169928),(1433,11806479192865622130720),(1434,10268844167),(1435,9224435015574619898060),(1436,1139544312227045589),(1437,15101239504),(1438,16175169641),(1439,16779255991),(1440,76473561196237732687126728),(1441,1121528814205984976),(1442,1228939),(1443,36574286084320138514137113),(1444,123708816728209),(1445,1053937981860438159),(1446,12618009843415447429145),(1447,36573843362462369216593952),(1448,139104932995265),(1449,9224480056519835672627),(1450,981886983818403975),(1451,133603012305043),(1452,16309346523),(1453,9187573055923462873301),(1454,96218677207186),(1455,1581117),(1456,1711489367388692596),(1457,75264709154589450182508744),(1458,76473782548158868056916172),(1459,16779108535),(1460,11806479192865622065184),(1461,2271899778577775247328590166507564),(1462,623997044508990749949029916873),(1463,10067517575),(1464,9076640358011872919699),(1465,9224218816399394660499),(1466,132506923630765),(1467,940909694565930950099722534969),(1468,9224435015574619922637),(1469,76473782525637020488368316),(1470,76473782579687914745856205),(1471,1108003719927160967),(1472,1139539913106366621),(1473,1121523865061097589),(1474,132506990739537),(1476,132506990731433),(1477,12986944727638820380743),(1478,114852565094406981989965883),(1479,1108012517093613607),(1480,9224430503728185057419),(1481,139104932946151),(1482,132506923630797),(1483,37783175050993312446734415),(1484,1108004270019068057),(1485,16175169617),(1486,16510705851),(1487,1139536064882999453),(1488,136905372827817),(1489,1139547611097555113),(1490,1139544862318485724),(1491,76473782579687914410311897),(1492,11806461196059701379097),(1493,4990071994998603429497121143414984),(1494,916140615623211750071573831778),(1495,9076892577736235860115),(1496,2271899778577775211286597128749090),(1497,9076883578784056942790),(1498,1085494518957662409),(1499,9335137998015148269772),(1500,1117015867454570701),(1501,136902151151773),(1502,9187586561771992187061),(1503,132505111371949),(1504,9187586568371612352713),(1505,12987052816778589241376),(1506,9224362949183616008339),(1507,12282183827),(1508,1089990971155439762),(1509,34760233285634986286137366),(1510,1121523315305160857),(1511,16980533479),(1512,12618090910408166268950),(1513,86321730314382),(1514,12618090910408166268998),(1515,309521584070535900715876286496),(1516,139103322202320),(1517,1117025214578606253),(1518,5132068675008224475499102383931601),(1519,72846340947973834312122568),(1520,1089988771796639923),(1521,134703127953589),(1522,9335178530959201370293),(1523,623997044508990752148120076468),(1524,37783211994024354570240032),(1525,12282175630),(1526,12765561280206010277917),(1527,16309379255),(1528,1121523865061097655),(1529,9150670554526656077992),(1530,100065290084406),(1531,15704965174),(1533,100065894080566),(1534,819741454247182390),(1535,12214738998),(1536,9150404751430072582169),(1537,9150404798711757217846),(1538,9224430485583491883162),(1539,94018647244934),(1540,309514329630138468605683433504),(1541,14020088505352482938909),(1542,9224430485583491711115),(1543,1026944424931295389),(1544,16309346491),(1545,1126002723327918234),(1546,1108004270018576519),(1547,13651153631026661310546),(1548,127005338452137),(1549,1126003273486385299),(1550,29319808829438021958082586),(1551,16107618358),(1552,75264524660127665212891353),(1553,128104850079913),(1554,96218408689799),(1555,1008923974476701785),(1556,9335079442422691332250),(1558,9076843046387410395305),(1559,4990044759108075033841701747089430),(1560,137451571470490),(1561,75566792792319196463841419),(1562,1697920838911410258),(1564,9298023808193931870364),(1565,609139647384242586384453517458),(1566,8265109701964690702432),(1567,98416425255046),(1568,74357424394980126599831686),(1569,73450582456316567458594962),(1570,609139646203506830684535799943),(1571,1040432681274695830),(1572,788210208669253766),(1573,981902926401323098),(1574,8043465016613079097377),(1575,968357492902936600),(1576,111829918476942290041921591),(1577,11437499272096421175334),(1578,74962477663656445375479958),(1579,9076838540038198575247),(1580,120409141239978),(1581,84122774093878),(1582,963870386017198219),(1583,9076626847213594755210),(1584,37783396497499936803749944),(1585,1089992620221554834),(1586,9187586566722344992934),(1587,12987070831177165439005),(1588,9224457533572756381866),(1589,11031450212346624032774),(1590,8929251051358054056050),(1591,8633927509091969974410),(1592,1026919682832433320),(1593,37783211921949165929889821),(1594,120409074057386),(1595,11745280135),(1596,11745304711),(1597,14698094739),(1598,11745443979),(1599,12550791307),(1600,1589834447854518322),(1601,284755528881373903497283764250),(1602,56826413423925238221193367),(1603,1126003273486385291),(1604,1126003273486426282),(1605,1126003273486426285),(1606,864790096045736000),(1607,864787345521631296),(1608,1135039612953886892),(1609,99517547561103),(1610,12282183833),(1611,96218878623890),(1612,864793943195304000),(1613,1040455772025577638),(1614,9076838540038198575238),(1615,12282388627),(1616,135252212498579),(1617,9076892588182737838246),(1618,1126002723596443818),(1619,101716571013289),(1620,1139547061341700269),(1621,1135026963334570077),(1622,1008891537675518010),(1623,783712107270774817),(1624,9150566928848098377817),(1626,139104396075240),(1627,1035929631336030378),(1628,96217670467723),(1629,96217066496016),(1630,96217603424391),(1631,118209245298823),(1632,309521584070576447957808644128),(1633,968374534997622918),(1634,37782510941183411468107802),(1635,14429905050),(1636,9298248963432396005392),(1637,8929205985121787617370),(1638,8670811983991209574535),(1639,9298172442927037055132),(1640,1139547611231781052),(1641,6346382602622079156360),(1642,96218677297287),(1643,9113745542284175786150),(1644,68915893012529461171970218),(1645,135255434240214),(1646,16711688361),(1647,76171219011303095642980518),(1648,1026944424327389329),(1649,11745288327),(1651,1107986675685253286),(1652,9335178535360469491900),(1653,1062978720112394410),(1654,9224457533572756398253),(1655,1008923428546740368),(1656,12987016787981905813536),(1657,1053944579802652841),(1658,7969898747490334834833),(1659,1085494519091962057),(1660,9335174027362191507637),(1662,990912328639144093),(1663,103915594293414),(1664,9076626847211648532614),(1665,129204361732238),(1666,1117015867252736089),(1667,1126020317459988573),(1668,12953510057),(1669,131955691233424),(1670,120407731691654),(1671,963853889651286094),(1672,6752183951195412414550),(1673,8634085116382599127127),(1674,8929233021562488823895),(1675,11745411211),(1676,74962293173675168007315629),(1677,941344690761965702),(1678,1085492869622997145),(1680,7932888164652555518086),(1681,284755528844466903999347687453),(1682,56524071293057989317181587),(1683,9224398981279572533402),(1684,1026944424528707788),(1685,8043618171440029876359),(1686,9150454358654328348824),(1687,139101174423733),(1688,1134986279256858705),(1689,702640713217220636),(1690,1067481767030939814),(1691,1121521666642018508),(1692,119860794843274),(1693,137454725931226),(1694,1974501),(1695,74357424381469331073187974),(1697,9076892559591005667475),(1698,1108019111278198931),(1699,7084252339176946802713),(1700,138004951490731),(1701,10537255051),(1702,11745337483),(1703,11745280145),(1704,75566571647587284057178284),(1706,9187586561771723751605),(1707,114852565094406981989916701),(1708,564555066033151200969620537478),(1709,1116991675178483832),(1710,14698274955),(1711,846818694760842776950768074774),(1712,74357941011908833029275826),(1713,11745280139),(1714,12765628834200420999194),(1715,9298249001915302977622),(1716,8486470663287281467526),(1717,129205234262191),(1718,9076901584935491117206),(1719,129204361732262),(1720,12953518141),(1721,8412584596256037658792),(1722,129207046201527),(1723,626473226892803397595906343085),(1724,8412728729038313152669),(1725,1062978719843836079),(1726,74962256293718160435437736),(1727,68915413320611904489603206),(1728,9298249016208954138736),(1729,8929206002164486258781),(1730,9150404784419448447030),(1731,9150675031733708955702),(1732,1139544861982556347),(1733,1062978719843836074),(1734,626473226892803394847127330996),(1735,94911671576630870917136428),(1736,103367622207080622914215958),(1737,1121531561172869304),(1738,309521584070576447957808676896),(1739,986391134476779675),(1740,1058472918575866025),(1741,609139647863907473545265340591),(1742,621519048367464258734650745007),(1743,11437499272096421175318),(1744,1121521114201645228),(1745,136904298914000),(1746,10201473048),(1747,810742502202212376),(1748,1139544860909068476),(1749,8412526040113959207050),(1750,98967590600782),(1751,9076626847213997572243),(1752,11744403495),(1753,1085466477988249768),(1754,67707889381477186628796509),(1755,1008905284121591904),(1756,47153494062834282639663137),(1757,684626314707345437),(1759,564555065922452710034360025104),(1760,1035926881885814886),(1761,1130540410768654489),(1762,136905708314840),(1763,11745443985),(1764,131955757506646),(1765,100615649837142),(1767,7895994640765840269329),(1768,9224439492782545281194),(1769,123315045737123898500644930),(1770,9224430507026720047243),(1771,74355800923858063028699251),(1772,102816082534545),(1774,1324114368224616471),(1775,10537345171),(1776,11745312913),(1781,10537279627),(1783,7896048721899419648086),(1784,1121530463808970936),(1785,76171514199766513991082155),(1787,8412728726288996737169),(1788,1026944424595398801),(1789,128658297241686),(1791,15705227350),(1793,963866533296611361),(1794,76473782548155017215713437),(1796,14362222678),(1798,117661771554950),(1799,76169300342752747478810766),(1801,1842030524663947274),(1802,1085497267871031508),(1805,9187586567820849717429),(1806,50478224155869445255217178),(1807,8043744255183340355613),(1808,1049465169229701263),(1812,12765583798204147130397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457769,get4 s2457769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27cc51c89c71259 0x184c4318a290ef6 0x1a14360871913b6 0x67c29886910d26) (w 0x1b8c437856910d6 0x202c43a862710e2 0x1f440d384611046 0x23ec03b8dca8c4f)) (q (w 0x3722371c1a7020e 0x1fbc2608a7f0762 0x24ac23d84810ef6 0x96246ec2d110d2) (w 0x339c62f819500ee 0x14c413484cf16ae 0x186437188dd0622 0x21d4168802f0c8a))) (q (q (w 0x11842ec88231016 0x218c313886d034e 0x366c435402f8fa2 0x21b423085d90ada) (w 0x17dc31384cb034e 0xbe01781a70fa2 0xf0212cc07712c5 0x2702230c5510aae)) (q (w 0x181c32281a70bc6 0x178c6cd4531805e 0x132c436856d10d6 0x69c017870b0a62) (w 0x1341be402f8fa2 0x155e0ca822a8a63 0xecc313ca7f0981 0x380c3e843b38986)))) (q (q (q (w 0x1f42017c823005e 0x247a371c8231b9e 0x55c3bd48dd8772 0x2426544857e91fb) (w 0x1e24495c5ab0f19 0x23d44e688ae925f 0x22ec2b7885c91eb 0x232c23e888292e3)) (q (w 0xc4430e85ee939b 0x71c648461d8e0a 0x16461e5859093ff 0x109c51fc3ab10bd) (w 0xc1a544c4b70972 0x2a8e16182c703d6 0x2ab619083250819 0x2ad613882050629))) (q (q (w 0x188a578c1ff004d 0xb6c3bc4b1f88fa 0x2d5e0f98914965b 0xcf421283a51581) (w 0x12dc21387449583 0x159c42d4a899512 0x34cc5e14b878ade 0x34c45e14bf98f16)) (q (w 0x2a245fc84891196 0x1ccc1d487409513 0xeac4274a6994d2 0x2fe625b84bb08fa) (w 0x30065128c010e9d 0x29b65128a6d0ea5 0x1d5c615c56f0ec5 0x32ce0058daa986f))))) (q (q (q (q (w 0x138e27184e11b11 0x1cb2636c8a518d9 0x1ec2672c74504ea 0x1cda029c0530a72) (w 0x1de23d8c74708fa 0x8aa673c84f0212 0x135c2f54cfb8336 0x14443004d1f89b6)) (q (w 0x1c0068dbe9a67 0x2e162858b849a83 0x354e0ad81630e4d 0x366e13a84270be1) (w 0x36ae1fb83ff01fd 0x36f606880710289 0x1e926dfc8cf0275 0x9d442f4dc985ca))) (q (q (w 0x9ac3274dcb8fda 0x1c00686cc9b9b 0x4445714dcf8016 0x1c00686ac95c7) (w 0x56c3bc4ddb8016 0x8441e585929bc7 0x15fc0f98c909bcb 0x22fc23e887c9bcf)) (q (w 0x168405589029bd3 0x434325459f8b3e 0x16ec2fe410b8216 0x17f623f87748b43) (w 0x15fa481c55b1685 0x2d4445e4b4383e6 0x13726f6c8bf1172 0x24fa6fac2f505e2)))) (q (q (q (w 0x584418493f85e2 0x1c3d34dfd8eca 0x376a700c00d0016 0x10d442f4ddb9142) (w 0x21e47004e038eae 0x381e21a881a9c03 0xeac3a284350e49 0x382e25b84b91c06)) (q (w 0x3502160ccb30581 0x57c3934d418e76 0x373a6ddcdbb0e92 0x232a708cda702aa) (w 0x1d4270bc76b086a 0x12243c54e079c0e 0x1de424488609c33 0x12dc23e8d309c47))) (q (q (w 0x11f470b4e258976 0x38644654e279c16 0x389e7138e249c33 0x1de2715c4290ec1) (w 0x38be3ab8e2d82aa 0x38c63b281550f0d 0x38446d381550f01 0x8ae130822a9c23)) (q (w 0x2f826a8c5511aa1 0x126467e82c3066e 0x2fe219bc60b023a 0x389c3d888851962) (w 0xeac3a147b19c16 0x178c67d4be190ba 0xadc5b34bf9830a 0xa2c18c81850336)))))) (q (q (q (q (q (w 0x2c0038d7e8337 0x1bd617a86f4856f 0x105c20e835d08b9 0x15642e586f488bb) (w 0x17322e5c60705ea 0x324237aca571ada 0x3652658c1830a2a 0x1e046e74cfb88fa)) (q (w 0x1d94214886e99fb 0x344e689886c9adb 0x35fe3a884291015 0x373e3a484290ef5) (w 0x2a1a0eac9e303a9 0x38c5b749e380da 0x38c42b58e2e9c17 0x4944e18aa89c4f))) (q (q (w 0xc724e1c60f07ae 0x1240964b439686 0x21c1b3803a9c5f 0x5401c403b8106) (w 0x313e06a8c4e8073 0x172a67bc33119ed 0x17744e145cb8312 0xcd619a89ae9387)) (q (w 0x35424d7c5dd1551 0x34f44e54aa98c0e 0x2db61988b6c9397 0x35da035c23f00d5) (w 0x47c6924d518312 0x35de3058d8c9a4b 0x2025b5c4d916d5 0x13645d84081800a)))) (q (q (q (w 0xd162f083449763 0x29da2afc18b0abd 0xbb419b4a778316 0x36360c58e04866f) (w 0x245a484cd3d1211 0xcc468e49178bc6 0x26be30789ae8663 0x2db2030c5e300c1)) (q (w 0x34f41ca4b6d86c6 0x347617d8d8c872b 0x33ba3c8c04d0f21 0x38c2914cef865e) (w 0xfc419980be8a47 0x20ea05fc9e107c6 0xf8e190884717aa 0x230c4378d811509))) (q (q (w 0x5cc1634d8d8eca 0x6c3c885231c0b 0x49c0a58149178e 0x7c61d47918c2e) (w 0x7bc6594b7f96fe 0x24b464186aa83df 0x41c259898d1b6a 0x1c6c160498d8246)) (q (w 0x30760848c1c8583 0x160a61dc5e30fbd 0x57c3a84db58aba 0x34ac5384e338e5e) (w 0x1bdc2964a6f94de 0x41c570452d9346 0x131459d845a95c3 0x1dca71aca9d0782))))) (q (q (q (q (w 0x97a71bc80d0902 0x1312035c23b00d6 0x11343774e39958a 0x327271ec4c11c77) (w 0x2c0068e3f82de 0x10b43b14e41800e 0x42443d4e4390da 0x8740b94e458f06)) (q (w 0x202c213880e9c8f 0x22c42b8885a9017 0x10b43b048cd919a 0x15b445b4e4990d6) (w 0x15b44594e4b917e 0x14844e54e4d9176 0x222c2b888508a43 0x39462b888609c9f))) (q (q (w 0x18943108489125d 0x1884240892e9ca7 0x24be3108ccb0c4a 0x412665c56d1139) (w 0x1502082c4c51a36 0x35240fc4d1b8c26 0x178c6be819f0c8a 0x9c18f828b119a)) (q (w 0x9c54a8db29a93 0x34640134db39a12 0x35246d9818b063a 0x35265f788f49a33) (w 0x67c18e8d1718dd 0x6640138bef1a92 0x2fcc2904c6f9a32 0x272a513c319144e)))) (q (q (q (w 0xa141458c711516 0x722513cd3d144e 0x6ee64885210376 0x6ee0dd8afb144d) (w 0x148640a856d1025 0x289e3c1856d0f09 0x2a2e43d856d10f9 0x2bb40cc81bb004d)) (q (w 0x6ee68c85df18de 0x177c2918d43192d 0x67c0fc8d1703b2 0x2bb40dd8199004e) (w 0x98a0ddcd190bbe 0x11f443d4bf381ce 0x7ec0e082b29a33 0xac45a98bec9a87))) (q (q (w 0x155a5a9c6850d82 0x15a46e04557830a 0x355e2408d569a93 0x12342478cf70671) (w 0x395e2b788569cab 0xaba728ce51116d 0x35246ed4e598382 0xc7c142828b12ca)) (q (w 0x109c44742858376 0x206a145c8c310de 0x32a46d9480b9016 0x260a142c1bb050a) (w 0x25946384d498bc6 0x66c26f80271a5e 0x31bc5b3870b0c5a 0x25620cdc1bb050a))))))) (q (q (q (q (q (q (w 0x34340a541bb843a 0x137e1108958850b 0x1592316c06f0655 0x3844c44c6f82e2) (w 0x7b60f6803a9313 0x57c3984d2f83f6 0x396e08f8bc69b67 0x97a4c6c1131319)) (q (w 0x97e10e80dd1a4a 0x349664781631975 0x1d4272ec1610e95 0x1ee272fc80502c2) (w 0x1ab23dcc21d01c2 0x532730c25f1326 0x2752731c0d31a4a 0x34424eac4b30bca))) (q (q (w 0x121c58f4d1181b6 0x2ac4ad448788fa 0x2a445b84e6584ce 0x8740b84a91843a) (w 0x332733c2c50586 0x11ec08d40cd81b6 0x36e23c84770786 0x1d2a08dcdb30ea5)) (q (w 0x5543a94e69992a 0x4440a6877501a6 0x179420b4e6b8092 0x39b620f8427005e) (w 0x262e09085631315 0x33605080cd0e95 0x39be08880d30e91 0x1d2a6eac1d11ba9)))) (q (q (q (w 0x8741634d119a22 0x235c2bc4e71839e 0x15e636c86d30d32 0x12ec2bd8577169d) (w 0x3b415545778af2 0x3444680817d0302 0x20922bcc4030bca 0x58473445fd8bfa)) (q (w 0x399a5a7c66b1292 0x2d3a688c60b05da 0x2d3e013819b178e 0x262c05489f314dd) (w 0xbc2b185e50af2 0x25247318e5c8ac7 0x350e32a8d4294df 0x97a10fc611043d))) (q (q (w 0x399c164831104d2 0x397603b867684bf 0x65412080f90555 0x137c37f8267015a) (w 0x3842f2822107b6 0x169430288fe81f3 0x48c36b44df8b4e 0x31fc01346ff823e)) (q (w 0x398e19f885c91ff 0xf9419783ef1a7d 0x20b42b6882e9a7f 0x21642b688569cd3) (w 0x1b045ea8463073a 0xf2c25b86cf0d6e 0x1be03781fa9ce7 0x103a035c9f700d5))))) (q (q (q (q (w 0x1f843e88aeb0796 0xc1c2a88a8d06da 0x20cc67d891a860f 0x19443f2440f8592) (w 0x103c14087e115d6 0xc1c6888c950e9a 0xb240f581d700d6 0x190c4ea8e67058e)) (q (w 0x87406e87b91522 0xab4466819b137a 0x3812035c8ff146a 0x75e30a8e71039e) (w 0x2f542c684ed115d 0x1b4435b87230a5a 0x16ac1e584b70d9e 0x37ec7258e4d08fa))) (q (q (w 0x103e2138dfa860f 0x15b436d4307860e 0x1a6412f84ed8d4e 0x1de212fc4b70db2) (w 0x11fc296c7830ae2 0xc1c734860b04be 0x66c03588ff03ae 0x23fc0eb83071a22)) (q (w 0x1ac0eb840f00d6 0x11f4660425f91fe 0x106a207ce4b1c9a 0x1794207841f138a) (w 0x260c0dd826901c2 0x3845b8819518aa 0x75c12f85e50af2 0x23fc466819b00d6)))) (q (q (q (w 0x6ee3e9806b8332 0x23fc0dd81d71515 0x398c459406b80d6 0x29c20ddcbd10816) (w 0x2ec4c841d79a7e 0x103e64a876284bf 0x103c2b68c950ec1 0x1c1425d83a11592)) (q (w 0x109c5e886b70d9e 0xbc7348e4d04be 0x66c466806b1cba 0x97c0dd440f804e) (w 0x109c71286cf0d6e 0x291c0378e5d005e 0x28d4013840f03a2 0x6ee03588cd0336))) (q (q (w 0x19c212fc79d0671 0x79404a81690a56 0x189413e8d1f04fe 0x195438c88d70622) (w 0x1b4c3ee82d10d32 0x12dc73486d90da2 0x9342138e4b08fa 0x234c2b68762812b)) (q (w 0x25472e802e84ff 0x162401e819b0a42 0x6ec03580270e16 0x35420ddc1bb17de) (w 0x181c5548a4703d6 0x1e761688486881f 0x1f4e45b87b98b56 0x6040b98a470f81)))))) (q (q (q (q (q (w 0x1f06306817502e2 0x15b43f2c57110b1 0x246e72b88ae91a7 0x1ee44a349bd91a6) (w 0x1ee64a487970d56 0x235c5ea84eb0bd5 0x12dc36786d30d6e 0x206440e85ab08fa)) (q (w 0x20824e2c4271026 0x15c44308a130f3a 0xbc4e284270f3b 0x20b24eac06b0336) (w 0x271421389d50fa6 0x1f4e035819b005e 0x22cc4eac57110b9 0xdf23e9c7d31427))) (q (q (w 0x181c2a8853f16fa 0xe2e1c5837c951b 0x1544546c53f151a 0x6ec4de87d30c0e) (w 0x2eb23e9ca35119a 0x17ac2f784e704d2 0x1b3c369872311ae 0x207423e85ab096e)) (q (w 0x22da273c8131032 0x1c643ce882d171a 0x38427384b70da2 0x11f43ce88b69523) (w 0x3840cd84e71522 0x1f7c46944e79426 0x139c3ef891b0bca 0x6ec2bc85e500d6)))) (q (q (q (w 0x1602273c7d30336 0xa1c40a88110aaa 0x204c70389070ada 0x16ac16889e88b03) (w 0x2084430879d88fa 0x1e7445b48d384d2 0x66c4698571105a 0x1c64533479d84d2)) (q (w 0x11f416883110d26 0x1e7441988c9120e 0x107c20d88cd0336 0x1e7613485e501c2) (w 0x9fc1438ccb1b81 0x16043ce8ca90fbe 0x39944ac819509a6 0x10d4736841b0156))) (q (q (w 0x15e407084e7083e 0x12cc0cd87d30bca 0x233401381bb00d6 0xa1e1408a8484ff) (w 0x13b2273cbef0a41 0x15c441045818f82 0x6a456a479d905a 0x37a4168810d090e)) (q (w 0x16242678e4b012a 0x15b45f781a98bbe 0x1604110879d005e 0x1ac0dd84e70bbe) (w 0x66c466827f0e16 0x4340e182b2890f 0x1b6404a81a90caa 0x11f416884b717de))))) (q (q (q (q (w 0x8843ce8487116e 0x16240cd802f0b02 0x139c466870b0bbe 0x25603581bb04fe) (w 0x25207cc0f90af1 0x9fc07c802f084e 0x1ac0cd81bb004e 0x21ec2b8884e80d7)) (q (w 0x3e60ca81f8812b 0x2520d4c55517b5 0x17944c4406b80d6 0x6ec72e85788377) (w 0x1ac66387908377 0x88631b83c68387 0x11ec5f4427f9a7a 0xf1e29f84770a92))) (q (q (w 0x2022243c3ab0e5d 0x402273c8130ae2 0xf5404f833913a2 0x21543ab87a1014a) (w 0x30d41e745818ae2 0x1a8c36f86e9031e 0x1a9c1ea8339069a 0x160442088971132)) (q (w 0x36542d585730786 0xa0468384e705a2 0xb446ca8bd704d2 0x16ac1e3837b09ce) (w 0x28d4509839f0a4a 0xd36728879d137a 0x26f21e3c0ab1635 0x1ac0e1834d0c26)))) (q (q (q (w 0x37521a6c19b119a 0x6ec01743cf8c26 0xd3420f81c3084e 0x6ee03580270336) (w 0x26f45d28a4d0b2d 0x6ec4cb860908ea 0x27821a6c06b119a 0x92c4c884ed013e)) (q (w 0x65412d825d18e2 0x25ac49486311a6a 0xb3c18882691a7a 0x39a42908a2704fe) (w 0x1a6424c89970c12 0x27e23d84b70db2 0x148c0a780751481 0x27c2a88a47079e))) (q (q (w 0xbc213834d092e 0x9c65489970bca 0x66c51a81c30376 0x17dc03588cd0966) (w 0x27e091806b80d6 0x15e20ddc3071515 0x66c04f81bb023e 0x39cc726409f80d6)) (q (w 0xbc04a8e4b08fa 0x186448c809f0336 0x246401741bb813e 0x18640cd81bb084e) (w 0x1ee43d3409f813e 0x20dc24487748377 0x49409084ec8387 0x96e092898a8497)))))))) (q (q (q (q (q (q (q (w 0x27e035824b013d 0x251c49683cb1989 0x2212125c7a70d56 0x152416484671ca6) (w 0x151c2a08c1b06da 0x1b0438c8027039e 0x32ac25b86cf0da2 0x28ec083824b022e)) (q (w 0x37ba08bca350c2a 0x28ec6ba8117084e 0x1ac51a809f0c2a 0x12242138d94822f) (w 0x251c4a4892d05b6 0x4a436685790d56 0x185451d8117023a 0x27c51a806b0336))) (q (q (w 0x4760fd8026822f 0x1ac125c04f0092 0x6c40f2816a84bb 0x9f455c86f31816) (w 0x228c46487890fba 0x1a6432a87191066 0x2b5436c86d10796 0x27140878cab096e)) (q (w 0x254017808d020e 0x45c12e81bb049a 0x2846b4806b0336 0x45c12e81bb0152) (w 0x15e2046c06b0336 0xbc0668e6d0152 0x9740468427086a 0x23608b806b0336)))) (q (q (q (w 0x33635385710f41 0x28d43098a3b0242 0x236035809f011a 0x66c09185791319) (w 0x27e035811f00d6 0x66c09185791259 0x47c04f842700d6 0x27e035812700d6)) (q (w 0x13c08bcb5d004d 0x5ae04f806b025a 0x1ac0b581110199 0x24201856282d7) (w 0x14846918a268377 0x6ec0178a8b1c9a 0x2840548e6d021e 0x66c04f806b02d6))) (q (q (w 0x154451d8a8c82d7 0x28d4035816b0c0e 0x96a0b5c8cd011a 0x46417e41bb8806) (w 0x11bc0b88a4d0c7e 0x291c51d853f17b6 0x5ac30489bd0aa2 0x66c51a808d013e)) (q (w 0x169a035c06b119a 0x26f2046c0a70152 0x1c92035c06b17de 0x39ba04fc16302c2) (w 0x39ac0a6815b02c2 0x56c36641198092 0x96e5a7806a82d7 0x354c3ba81590e61))))) (q (q (q (q (w 0x43c0a6807504bb 0x96c08c8a6f0142 0x1ae013806b0336 0x46645a857110bd) (w 0x1a2c18888e90561 0x18245be425b8d2e 0x9fe0028b7e84fb 0x1b32183c90f055d)) (q (w 0x258c005434d82ae 0xf560908bc486db 0x340413380d30555 0x6040be816f02e6) (w 0x13b65b683c08557 0x3102236c46d0b05 0x2e9a290c5e501c2 0x158e2208a7b0722))) (q (q (w 0x297a2bcc23117f1 0x17843ef45818592 0x169e4718d9e8b2f 0x2dba2fbc1570e49) (w 0x3940a4463181ca 0x1ba606a8d4e8d47 0x1c9a392c42d0ead 0x2eba3c8c15302ba)) (q (w 0x17dc3a447b981be 0x1d040ae87648bef 0x1f4e0bf8c6e8f83 0x3623eecc3f0291) (w 0x27a206cc16f02fa 0x1f4a44cc2db0b56 0x49458847d382ea 0x22d60ae800e9147)))) (q (q (q (w 0x27a2469c1b7063d 0x18042fd82690b52 0x23a62ea8b9c91c7 0x241e1f883fd0b49) (w 0x246608f81230d59 0x246e47980eb0299 0x258e1db8a830915 0x1f824c4c0e51829)) (q (w 0x27744f8498b8cd6 0x8da4c6c31f063a 0x2a62057c0af041a 0x290c0a542378246) (w 0x289e2e98acc938b 0x3fc08182410171 0x4b406f83ac94cf 0x159c6ed43ad999e))) (q (q (w 0x5fc36d83b714df 0x3944a8817d0302 0x53400f89509517 0x43c54589050836) (w 0xeb61c783ad093a 0x17da482c0491971 0x54c3b945f78f22 0x92c1d649518ea2)) (q (w 0x184430686050bba 0x15bc40a43ad898a 0x29b43f44a8b9012 0x30fc0ba8906951b) (w 0x333c06f80e51523 0xeb430285dd0292 0x1b6c5018a6e9573 0x1eb40be818102fe)))))) (q (q (q (q (q (w 0x13140a480df01ca 0xeb43068ab9093a 0x20bc2b788208f5b 0x2e1c2b588b894df) (w 0x2b2633580269573 0x106a1d6c3ad0f5a 0x99a3d6c01f0036 0x105c20d859d09a6)) (q (w 0x2e1c42c44d38bba 0x2b361c7876c8b3b 0x1f6423983f10952 0xb4434f885f11c6) (w 0x11ec42888210eae 0x238e1d686050bba 0x22f43b182d10d3d 0x134a575c88d105e))) (q (q (w 0x1eb41a544d381ce 0x106e07386770836 0x1a440a483c315c1 0x238c18880d51732) (w 0x20840b182d11b96 0x11ec428884f0e66 0x1b6a33bc3ad0bba 0x1eb408888e38ade)) (q (w 0x2e640a6814907b6 0x2b8630685dd01aa 0x2b86570856f15d5 0x12b423d84d30cee) (w 0xeb4302860d0b0a 0xfc43b684a889a7 0x17742698abf08e6 0x134e3028585075a)))) (q (q (q (w 0x134c236cafb08d9 0x183430283ad095a 0x19de6a7802689a7 0xb4434f8aeb989e) (w 0x2b84428882110be 0x9a34fcdeb0c1a 0x29dc0ec8ae19b8e 0x1a7c55f847307e2)) (q (w 0x16142698deb08da 0x12b4308860d08f6 0x7662ee8605075a 0x37ac20b80df1521) (w 0xe3c2548cef07e2 0x12b42ee898903b2 0x22fa0ecc605075a 0x764236c8610ade))) (q (q (w 0x1ee20ecc6050c1a 0x58c39f44738bba 0x1a7e47187a089a7 0x1e843dcc1111591) (w 0x177423989891572 0x76430284ad0c1a 0x18443068a8b075a 0xeb62b7888c83b3)) (q (w 0xe52471cde1004d 0x29de0ec8989897a 0x29dc254838f0729 0x7660ec83f70c0a) (w 0x21522cecab90b39 0x7642ce4a778ad6 0x313441241d98c1a 0x20bc0b087629523))))) (q (q (q (q (w 0x2c6e13c8c2e9623 0x12a25a7c93b181d 0x12ba254c32d065e 0x134c44641d983b2) (w 0x1d740ae8738895f 0x15bc427409f813e 0x2ae442c44d390fa 0x2dc61dc84c496df)) (q (w 0x21fa5bfcdeb0db5 0x13721d4c84f0752 0x2e365498afb0a6e 0x212588cb111119) (w 0xeb44284bad80da 0x2ebe2a88928875b 0x1cda5e2c18505f9 0x46c4134be982ae))) (q (q (w 0x10fc4a7411b813e 0x30566f1882097f3 0x2d4a478c8f11061 0x2cb44304b538212) (w 0x30960d08c24965b 0x30be1a381a10a11 0x30d618882c91911 0x31061f883f71625)) (q (w 0x223a60acc1510a1 0x1bb2626c78702b6 0x2dec2c1469b8d36 0x98a376c97b0aa2) (w 0x31045d543e187c2 0x22f2620c1d91626 0x1bca62ac85f0ade 0x1b9a637cd57146e)))) (q (q (q (w 0x1a32655cc0f1af2 0x280251bc2b1146e 0x311c13382690416 0x2a0c6204267833e) (w 0x2bec5dd8c6c9403 0xf842d24c4199ba 0x266e16b899a87c3 0x32e63c182d71025)) (q (w 0x6aa660c5d31c35 0x2fb2662c1fb003a 0xa646384cc79282 0x38840fd429f853e) (w 0x6c13f4ccb83f2 0x9fe30589b88037 0x2c9469982430b9d 0x19a624886689373))) (q (q (w 0xa92655c4931955 0x1e43f042a58486 0x341e30a8a3099f7 0x9a481c3b11205) (w 0xe542624d1180c2 0x85e10b89589a47 0x1aa2070c0e11391 0x1aa630085ff0a36)) (q (w 0x37c24acc9350975 0x1a7211ec289047a 0x245204bc3e9012e 0x43c35543e98aaa) (w 0x2b8c59a869d8292 0x1c403686aa9393 0x58c4e487429a6b 0x5843b3815b0f12))))))) (q (q (q (q (q (q (w 0x3446f586aa9393 0x1e243a189c90196 0x5840ad81630ece 0x352c03b87e09393) (w 0x34406586aa9a7f 0x35a62b5885c9aaf 0x4d40414d759182 0x52c00bc017063a)) (q (w 0x27244198d350d56 0x355c3b3815f0e86 0x1d43f049c99a7e 0x2724050814b1b83) (w 0x355c3b3815f0e86 0x3dc18f49c99a7e 0x52c0278a6081ef 0x1d9c3a18d5700da))) (q (q (w 0x27243c4815502b2 0xa7414b8c6c9393 0x34fe4e4814894c3 0x1240878cfb0d55) (w 0x353c3f04cfb829a 0x33ec3c481590e86 0x5324e4c9c91a7e 0x33ee0a4810f1a6a)) (q (w 0x52c47980170d55 0x5e6f58cfb1b82 0x9a042c1370109 0x1aac18f81b71576) (w 0x7c4177810f18da 0x2a741fd8add0286 0x2bec452848b0dde 0x22446b488c11882)))) (q (q (q (w 0x31b200bc0171392 0x262400b4137952a 0x27244488d691182 0x13045a78d74802f) (w 0x272444888a5002e 0xef46918866802f 0x1d0c6b488c11313 0x1d9c00b878902a2)) (q (w 0x2b1200bc9c91122 0x1314261876d8eda 0x5c4e48891114a 0x404068810495bb) (w 0x355c63e87e09883 0x53401c80fe98fb 0x298418e81eb18fa 0x13041ff85371882))) (q (q (w 0x2b741de8a03089a 0x5c4e48891114a 0x1aac63c87e0802f 0x5e00b8d7495bb) (w 0x26fe26089bf01fd 0x303609186151819 0x35d245dc5671175 0x55c3c48c0f0662)) (q (w 0x20cc4e48891114a 0x1312620c743002e 0x35a446083bd0eda 0x272444888a51882) (w 0x310613a87fe8edb 0x272444888a50cd9 0xe4c07a4c7d8eda 0x31f43a181570f12))))) (q (q (q (q (w 0x1db426088a5158a 0x5c41989c91122 0x1db44e488910986 0x4440878adc81eb) (w 0x1d0c0ab878901ea 0x3d600b883318fa 0x37840508ce30d55 0x1d9c0ae87431a9e)) (q (w 0x1f8400b883301ea 0x1db402d8bac8edb 0x37e460784bd06d6 0x5743a181530f12) (w 0x5c41980f50ece 0x2b7645289c91122 0x1db402d81110275 0x2b742618ce107f6))) (q (q (w 0x54c3a187891bf2 0x20cc07a876702ba 0x22944e48891002e 0x10542f0834a802f) (w 0x2f44412405b9732 0x4a405289e081eb 0x257c54241298c2e 0x30121a5cd910b56)) (q (w 0x268c231476d8c2a 0x67c64d495f8d72 0xaf615e814e9393 0x2f5256ec5ab1509) (w 0x175457f4bad8d7a 0x1c6ac4aff8a22 0x31f66818c058016 0x326e2ae81eb0c81)))) (q (q (q (w 0x2f02662ccc503f1 0xa6c3014bc18baa 0x19042fa890099f7 0x1d4c06287e89a6b) (w 0x79c0f082b29a7f 0x2a366008a8c83cf 0x1b2a600c49f0985 0x127c5be46cb8922)) (q (w 0x356667084c296fb 0x13024ccc2111331 0x245c0134d698946 0x37565b88afc9b83) (w 0x2bf205cc0b901fd 0x241be4afd9276 0x175c5d583de9bc7 0x17545b143df87be))) (q (q (w 0x152e2a8854a96c7 0x132a3edc55d0fb5 0x14744d489751746 0x25d62ae89148a3b) (w 0x2c942e1851d1b5a 0x2eae1e584649353 0xf526d4c96b1b51 0x1dfa1eac33912d6)) (q (w 0x37be413880f0e52 0x256a6fcc55116f5 0x2cda702c00501c6 0x26f259bc53f0712) (w 0x33b43e74e1b8c0e 0x386c59f4e21937a 0x243465b4e259352 0x25fc2db81a309ba)))))) (q (q (q (q (q (w 0x389470d8a351746 0x26a43e789bd0aa2 0x68c28d86029c4b 0x2e841c58dad0a96) (w 0x154429f8855174a 0x170c5d18dac8347 0x388452381d10346 0x386c4de87cf1c4a)) (q (w 0x73c61a41a39352 0x2c841ad85008717 0x152e6e588208a7f 0x180e1ba86b10389) (w 0x73c6448cd9063d 0x1f3e25c88648d63 0x30642798b750f49 0x208a42ac1cf03f2))) (q (q (w 0x23f616e82e511fa 0x24b24d4c5371ae5 0x8de4be8b35046e 0xa3e0cd828f063d) (w 0x37843e84b21834e 0x24b4038808296eb 0x2dd4091811f00d2 0x1d640aa8865153a)) (q (w 0xb8414e81bd0ef6 0x1e9466e831d063e 0x21965908b23152a 0xbc0a982370eb1) (w 0x1f4211bc8651046 0x1dec432802f1bb2 0x1c0c0cd4237846e 0x5444d887588337)))) (q (q (q (w 0x1cd46848a0b0ef6 0x1d620cdc19b046e 0x1dec3d281510a6e 0xc7417088fd05be) (w 0x8dc39a819b034e 0xcc46078e3c8337 0x1cd40cd86e285c3 0x11f425b419b846e)) (q (w 0x1b8e1748dc8846f 0x161203fc07f1b7d 0xd8c05c47038a2a 0x8fc6aa40b9865e) (w 0x168614c85a086c7 0x1e9239ac01f0691 0x180216fc2dd05be 0x35aa152c5fb054a))) (q (q (w 0x2ac114460183e6 0xebe1d784b88157 0x1d6633688dd129d 0x1db2432c47f08cd) (w 0x73c6ff48fd823e 0xb9c5658d889363 0xb8c18e4a0b8c16 0x253c24d85c89643)) (q (w 0x6ce0d986648b93 0x7f4282835b0e69 0x199628a81970e06 0x1db4054846f14b5) (w 0x290c11d892d06fa 0x29244c78c89003a 0x18540e7838d0a8e 0x33b40e78c190f4a))))) (q (q (q (q (w 0x382443781a70c2a 0x15fc6e88c9086fb 0x11be08f8b5c871b 0xdf64e0837d1bfd) (w 0x1db44f48d971c3d 0x8ec41189670ef6 0x322416482df0dc6 0x6140cd88751ace)) (q (w 0x32945658df110e6 0x21bc51a88550c2a 0xdf426581cf1c12 0x154450542df834e) (w 0x28d442a81cf05be 0x21bc0d3837d0996 0x18e434a42df9c12 0xb7e16f87d086fb))) (q (q (w 0x322231ccb21034d 0x69c16f86111362 0x1dee5878dfa8dc7 0x21bc16f8611174a) (w 0x1f3a3d2c1a71c12 0x160c49483a11682 0x24d43d2847b0c6e 0x289c4b383110d2e)) (q (w 0x208c16f88690336 0x21bc0d382c90c72 0xdf418846379c12 0x18cc43989670afe) (w 0xb2431b85a90b6e 0x3824437819b0dc6 0x1f4431c882305be 0x1844292877a86fb)))) (q (q (q (w 0x3312319c1a705be 0x9c319886d039e 0xb7c3088b0f034e 0x21b40e78c23034e) (w 0x18ce0d380270c66 0xe3231bca4518cd 0x31fc47b438d93fe 0x7ec00e846f0eda)) (q (w 0x18cc1c681cf03f2 0x21bc16f861106fa 0x760d387d11c12 0x1fcc4b684891b29) (w 0x1dc43ff88031002 0xba41728c70834f 0x1fec1e58d6485bf 0xb963ff87f10fda))) (q (q (w 0xba621084250d49 0x15445d282210c75 0x15ac2b787fd0ff6 0x20021bec6090fee) (w 0x30fa1c6c7f90baa 0x1086476876d0042 0x2f420f1c1e30365 0x18ce21484bb12de)) (q (w 0x1fe231cc10910c9 0x15bc3fd46e38ae2 0x7fc27d8a3d0ef7 0x1fb4595814b009e) (w 0x1ff23d2c8f312c2 0x338c3d247cf8ad6 0xf2c4a147a5829a 0x17843ff8d87003a))))))))) (q (q (q (q (q (q (q (q (w 0x1fe44d085db0baa 0x2ffc2b884c1098a 0x1f9c3b887ed00a2 0x258408f81210fe2) (w 0x1f463d2807900ee 0x2e9a42ac5ab1285 0x13042618a9f08c2 0x190c1728bed08f6)) (q (w 0xb963f887ff0796 0x1ffc17289a51b21 0xb96084845f1002 0xb941e588551005) (w 0x15c43fc85db0ffe 0x1ff2172c8010fda 0x2a0c0288bff1276 0x1fdc17287f111d6))) (q (q (w 0xb960a480bb0c86 0xb943f3876d0ef5 0x30fc03a87710fda 0x37c00e8c5b0e9e) (w 0x1dc4b087d10292 0x1b8a172c7a500f2 0xb963f682e50baa 0x11860a48079187d)) (q (w 0x1f3a3bdc6431a4d 0x1fb43fb8051169e 0xe4c09d47a585ca 0x1b8a09dc1f10986) (w 0x1e9409d47d18bb6 0x52403c89610136 0xb940a5866b1bc2 0x364419f838c8f4b)))) (q (q (q (w 0x130219fc3cb081a 0x119423d838d80a2 0xf2c19f86b91346 0x39400e87d10ffe) (w 0x1fc40a6874f0176 0x2ff408a807918f2 0xb943f687a5020e 0x2a3404f838a85cb)) (q (w 0x73c3588dc70fd2 0x1fe42b785d50ff6 0x1fb432187f70ae2 0x2b7440146b185ca) (w 0xc7418f82f704d2 0xc5456081e285ef 0x5845d485f104f6 0x1dc417b87e9151a))) (q (q (w 0x1f9c2ea8e291002 0x15c435887f90ad6 0x1fcc52887930fea 0x1afc34c83cb05ca) (w 0x1adc38286b91346 0x78e3f6874f067e 0xb4413483190fd1 0x361c34688e10592)) (q (w 0x30a213dc8010b12 0x11ec13d8803175e 0x1c6432187f708ea 0xdf213dc4bb0da2) (w 0xb3c0d389550b52 0x69e40087710b12 0x30cc2108129017d 0x2fe3218127130e))))) (q (q (q (q (w 0x4a63f48a8d034d 0x5340508ce312c1 0x69e03a8de113c6 0x2a5450e85cb09fd) (w 0x100c2c48129131a 0x1ff42b787fb055a 0x15c43fc85d50ad6 0x271a094c7ed05ca)) (q (w 0x31e44998961050a 0x294499428598f6 0x19240a4827b00f2 0x17541428129022a) (w 0x15ac3fc87fb0ffa 0x1cb41d585710ade 0xb943f987ed034e 0x31e449986488253))) (q (q (w 0x5643a7877118f6 0x9ee17287f302be 0x31e44998a8712c1 0x4a4528874f18f6) (w 0x1fcc0d3872d04f6 0x2ff40a4412985ca 0x1fb455286e2834f 0x1b3c25a427b85ca)) (q (w 0x38a44d386c10736 0x41c5fe877108fe 0x316c0a442858796 0x1fb463c82850cd6) (w 0x1fc413d82e50fe6 0x1e414242f78252 0x78c05d814d0292 0x4a43f8827b05ee)))) (q (q (q (w 0x4a617287f30fda 0x78c3b689cf0fe1 0x52449980bb187e 0x190c21e814b0cd6) (w 0x1fc213dc1290fce 0x53405f80bb03c6 0x100c2c4827b00f2 0x19aa05fc1290fce)) (q (w 0x2fc63c8795087a 0x1b8a05fc1290fce 0x1fb405f801d0bc2 0x4a603c8a2a817f) (w 0x2caa0f1c56d0ff5 0x2fe05f87ff0bb6 0x280213dc3b71505 0xa1658a84410bae))) (q (q (w 0x3982172c5e312d1 0x6740ca8ddb047e 0xcfe0ce891885ef 0x87c51a8d8b11e9) (w 0xbdc0f981eb067e 0x95c730421f833e 0x87c0ce81c7057e 0xafc0fb814e84af)) (q (w 0x6544508257042a 0x6560ce8919043e 0x65455d421583f2 0x6564c9821d0d5a) (w 0xb9410a81cf11e9 0x31fc3564195832a 0x6560ca80dd01c6 0x257a10acbe717e1)))))) (q (q (q (q (q (w 0x1e1210fcbd50796 0x201212bc8bf0902 0x9a17bc81b04ea 0x1754699433f8eda) (w 0x10862ed8ca286fb 0x102c21ec6531b3d 0x1ac6216856d818a 0x1e4e6cf89571665)) (q (w 0x1d9c463844f06f9 0x2294134827304ea 0x22c02280688f2b 0x2845b940458112) (w 0x10d450c87de8f4b 0x1fd649a84b88fa3 0x3f4080836b14f1 0x21960268d3881fb))) (q (q (w 0x21a622684530685 0xe520e9c1d3190d 0x176410a4395919e 0x303c5a48626842b) (w 0x3d607a88228c4f 0xf92411cd6d111d 0x21ce5e485ff07e6 0xdfe534837f111d)) (q (w 0xe001805d0075 0x21fa02eccaf0fa9 0x19fc55f47d58d76 0xb94013467f8316) (w 0xa242dd8df090eb 0x16ec1f085c491e7 0x335a10cc2890432 0x26b460c85050a6a)))) (q (q (q (w 0xf865c481970a2a 0x10a4282c0c50815 0x9fe0c4827e8b77 0x17162488a7b097d) (w 0x146247ac427096d 0x1e940a745198baa 0x24b621388bc8f4b 0xc5a0f7c4e103dd)) (q (w 0x278c36d4957853a 0xcd24afcc7b166a 0x178461743358666 0x25a63058a6a92cf) (w 0x74a4b6c60719d1 0x185c55e41d38c2a 0x9f624b827c930f 0x2e42290c0050a41))) (q (q (w 0x1794070498f8c26 0x8662e9821881c3 0x341a4c9c5d51371 0x176411e49a18c16) (w 0x18063008d7a847b 0xa1cacd3d0729 0x371458b40038306 0x25ee4bd8b7a934f)) (q (w 0x2d92057c2d3015d 0x5a433842d38c0e 0x6ce26b81b282d3 0x2e226bc2790d61) (w 0x115443440b986ce 0x106e2f2841a8ce3 0x16a358c55b1a69 0xc9404b405b81aa))))) (q (q (q (q (w 0xf5630483d4812f 0x1b2a434c1831a5d 0x18541c546cb8c12 0x26c627985428717) (w 0x7ec0268ceb0afe 0x1360e581f90aaa 0x1aa2d0c5d30b41 0x9b4057406b8bd2)) (q (w 0x9b630386ec815f 0x158a376c6071bf1 0x178c13344bd897a 0x158e288890884cf) (w 0x1022484c1150291 0x109c46f49b99496 0x4841a381749383 0x17744e189af083a))) (q (q (w 0x9e446f49c387ae 0x16662cc8412939f 0xc722e2c3d10b89 0x138c16049ff94ba) (w 0x2d5c2b142c185c6 0x138e72f880e85c7 0x160a2b1ca45046d 0x1062505c553166e)) (q (w 0xd1e1a385090042 0x1f9a20cc1cb1989 0x282c16942f785ee 0x282e1ad83be8a13) (w 0x286642f856b1185 0x2c9a1fcc3f90ba1 0x2cca2e8caf703e6 0x11f44304a2784ea)))) (q (q (q (w 0x1dcc16d881c9487 0x290c42742db936e 0x11dc6318478936f 0x239616888e488ef) (w 0x290e09281211291 0x84423489410569 0x82c1724a458796 0x16242648a350b26)) (q (w 0xb5c3ef88c49497 0x296e6c188c894a3 0x29a61fb88cf17bd 0xbe017828f0039) (w 0x1dfc41381570e71 0x2764668425d84ba 0xe946e945598ab2 0x1932535c4b70976))) (q (q (w 0x6c431282d903ca 0x5a216cc3130622 0xac4157804103ba 0x17941348bf283bb) (w 0x3240638a048c9b 0xee43134a0584ee 0x29ec6fb46278fde 0x2c6253ccb491a52)) (q (w 0x297a543c51114d2 0x8446374aa59282 0x142c2a489fa9577 0x1ef24fdc5850b06) (w 0x15c43ab4abd8796 0x34ec375894e9583 0x233424889bd0c0e 0x18a63148b3e8dd7))))))) (q (q (q (q (q (q (w 0x3fa565c2750ff5 0x1e12081c1030482 0x20ac4a742418ade 0x128c3c0894e95ef) (w 0xd601a8044962b 0x2082022c2410ef1 0x2092120c779059e 0x227258bc75b04e6)) (q (w 0xa1c3ad4b278ade 0xa1e43188251106 0x8da431ca7b0dcd 0x26945f64b37883e) (w 0x224a4d2c3cb17a2 0x56c3b487450eb2 0x22a6454815302ae 0x2d0644981630e89))) (q (q (w 0x102258ec5891639 0x162e35b89530b16 0x2d2648a8391157d 0x236266860d0119) (w 0x167e2e9859f0bfd 0x1d243ae815b0ea5 0x2d960a9877e8bff 0x301a5b9cc0f0985)) (q (w 0x37846e38c790196 0x326454c4b759a9e 0x1db24c0c8051302 0x237454148f791ee) (w 0x15445bc82d291bb 0x43c4a44a998c0e 0x16ac6284b798292 0x454506864896f7)))) (q (q (q (w 0x28361f780fe8c93 0x28325c8c0051889 0x309c5a34a0d87ea 0x2e860528170968f) (w 0x1563b68c3900a9 0x1dba5d1c56f0ef1 0x16a44e0476f80ea 0x1adc34c861c9753)) (q (w 0x1c8c50d461d8d7e 0x10163c98691080a 0x1de24fbc9f71545 0x18042b24aa38ad6) (w 0x248425c4565839e 0x15d42bd87e28c03 0x4840938c428af7 0x1b5a3f1c9af1386))) (q (q (w 0x2cca490c111021e 0x82441749af926e 0x57c00742098e7e 0x270e06f80e5189e) (w 0xce41ad85991769 0x10ec2dc8b250b0a 0xd6e2888d3d1692 0x166615b84dd18c9)) (q (w 0x13c420e859b0c89 0x37ac690814c89e3 0xbcc006459b80ea 0x38ac44545b985de) (w 0x8c15e8a389793 0x67c4e48c9d003e 0x1e452c401f8bc6 0xaf605f86448047))))) (q (q (q (q (w 0x34aa4e4c6151245 0x4b252cc07901a2 0x18342ed808d1476 0x234c0d54bdf899a) (w 0x14147807503fa 0x7ac5ab8cca97cf 0x2fce5918c9097e3 0x158a4d4c9a90639)) (q (w 0x6fc6384563886a 0x34f418f8a951646 0x18da5f9c61b17e6 0x2fc418e463784f2) (w 0xc7c69e828f053e 0x122c13d8d2897ff 0x37ac19486aa84f7 0x17c44634c078c62))) (q (q (w 0x159630a85649847 0x1aaa613c1a119a9 0x231a614c07900ee 0x345425d4c2f84f2) (w 0xcc45418e3c986b 0x123c3d18a829873 0x348c261448f8896 0x1a766ab869c8f47)) (q (w 0x1a72621c0770655 0x1a763f08c791a9a 0x1f843558c3f11f9 0x23f403c8ccc91fb) (w 0x262a47ec9710fc2 0x191247ec8fd0246 0x9e4129498b89f6 0x275449188b2988b)))) (q (q (q (w 0xb924eac8710c26 0x1a14157820b0a46 0x9a40e083110d22 0x67c03081f91a2e) (w 0x33b2631c7e1146a 0x19d43784c879316 0x16429581c50a9e 0x4c431281df007e)) (q (w 0x94a33ac7190a57 0x15243418915185e 0x232425c88db0db2 0xfc02c86028de3) (w 0x4c4159846703be 0xfe32e86871346 0x10d45b581790b65 0x18941d283a307da))) (q (q (w 0x1c5c25c8c670c46 0x141202cc4890d9e 0x2446354179885a 0xacc15881e7038a) (w 0x7161108ba48123 0x109c21284850469 0x12e456c83110c42 0x24d434887170976)) (q (w 0xb44159868b0d0a 0x256434541df908e 0xa7c53082b31a0a 0x20cc18e831f0592) (w 0x1e24194887103be 0x22944488be111b6 0x77e3f080751852 0x2a7c245873503f9)))))) (q (q (q (q (q (w 0x31b423d81b707c2 0x22942a485550c4a 0x8863f0831f152a 0x15fc48a850b1845) (w 0x22cc18f82690442 0x25c42b585711182 0x1c5c34488d710ba 0x3fa110c2b30d0a)) (q (w 0xaa41ff804d1aae 0x280c6368c7d0072 0x18942a485831712 0x186c452847b1632) (w 0x1f8418f8a95051e 0x107c46088b30982 0x25c4110856b0ae2 0xacc342871710ba))) (q (q (w 0x886614814c809b 0x231a026cb5f0099 0x1ffc3ca82751692 0x2304459823580c2) (w 0x9a442e856b0ae2 0xacc34286910622 0x1f84026883305a2 0xc441348234809b)) (q (w 0x15c434888c11166 0xb4415986850ad6 0x248c68242358fc2 0x2bec309878f14c2) (w 0x122423e87891102 0x22445f084bb0972 0x7f42a481de874b 0x2bec2dc81b71712)))) (q (q (q (w 0xc7c18e804d114a 0x7cc16541df8fc2 0x77c3c483050912 0xe943168c250d56) (w 0x22cc18e831f152a 0x15ac2b889351182 0x1f84159868b12e2 0x134448861b055a)) (q (w 0x2d7c42e82351066 0x77e42e82351066 0x24540308c41118d 0x25c42b885511166) (w 0xc4413487e110ba 0xbc43158c6c846b 0x21345d785cb12f6 0x2d444b885510c0e))) (q (q (w 0x1a443f082351066 0x232415682b30d0a 0x21344b8423583be 0xe965d786ec8597) (w 0xb2445282cb12e2 0x77e0ef88c9046a 0x98a11ac8bb1181 0x2062165c2950bb2)) (q (w 0x1f840e081cf009a 0xfb611c82e4809b 0x21c2212c0d3188d 0x141634e8d15180e) (w 0x12cc3b38d150fa1 0xe2c59988188b67 0x9d41c5c0170fc2 0x188e2888df28c07))))) (q (q (q (q (w 0x8821d2c3a51099 0x30d44384221823e 0x1f7c27b8cb48c57 0x158c4ea88808ddb) (w 0x144446382791442 0x23240c880170a16 0x1a0c51782528e6b 0x12e42828be08fa3)) (q (w 0x14162598017096e 0xf0c1ec8b4d10e1 0x184c4c784750d56 0x141423d847d1102) (w 0x25c43b386bf0db2 0xc742ea82e28a0b 0x9cc13c8833118e 0x232428287d104d2))) (q (q (w 0x25c43b381910dda 0x15c4459856b1182 0x14d433247d190ba 0x16e40df857f109b) (w 0x16e618e8329063e 0x141425d85b31191 0x5c34b8699126a 0xb241d2450592e2)) (q (w 0x14141c583111192 0x2f842dc883304e6 0x345c0fe86ab00ea 0x1f8445287d103f2) (w 0x23044b88767002e 0x21742b888b30ad6 0x318c1188c6c8717 0x232417282d10472)))) (q (q (q (w 0x345c3ef81cb0a46 0x178c030883303f2 0x5c3f0828f033e 0x21742b888b312e2) (w 0x37c5f0862a8a0b 0x345c0fe86ab00ea 0x254c49a82530322 0x52434886970176)) (q (w 0x5c3f082730e52 0xe2c3c487670966 0x29022d9c5050ffe 0x31406d837700a6) (w 0xf344918d0513ea 0x42444086130f1e 0x7f40e0807503be 0x12cc00b87e103f2))) (q (q (w 0x15c445989710ece 0x14143ff838b0f12 0x14e42e856b1182 0x1bb439a8b43026d) (w 0x16cc4198053032e 0x23044b887670fc2 0x21742b888b30ad6 0x32f2029c5050ffe)) (q (w 0x14e3f0805319c6 0x2b4c048866100ad 0x1a1436080c10db2 0x16446d86f10972) (w 0x1e244408a5b05ae 0x2f8408781211192 0x2d740c886ed0e86 0x77c0e081f91b8e)))))))) (q (q (q (q (q (q (q (w 0x14143ff8053020e 0x5c3f088470f76 0x23042b789710ece 0x21742b888b30ad6) (w 0x73c237814880a7 0x25c4029881911fa 0x321c0fc40538fc2 0x16647e814880af)) (q (w 0x47c5ae81cf12e1 0x19d202cc7e100b2 0x12e436c86d10cc2 0x4844648a5b05ae) (w 0x7040fc8b5d0dda 0x15c446088b303be 0x25c442e8be10ad6 0x24146ab8d4f0e86))) (q (q (w 0x1e2400b87e1020e 0x16440c80530d3a 0x7ec4bc8c2880b3 0x355c0a440918fc2) (w 0x14c3f0809103a2 0x2062029c97100b2 0x7ec52481c103be 0x8d202cc0170fc2)) (q (w 0x24627289f50fbe 0x229404885c90915 0x24643880531122 0x14c44888a50915) (w 0x180c41940db90e2 0x31b43908a950d32 0x1ffc2a48555125e 0x21940cf8aab0a86)))) (q (q (q (w 0x13402c81f91832 0x186408482d7098a 0x104c20b88fd1032 0x231c60783f10f12) (w 0x2c6444086e70672 0x36c72a8acd072a 0x224400b88a51246 0x27d443887e100a6)) (q (w 0x35d404888c909ca 0x263415d82a88123 0xa3c18e8a95063e 0x4de43289b081b7) (w 0x88647e82210fc1 0x884609805718d9 0x1f8430a81cf1832 0x349c43242219aea))) (q (q (w 0x13ec2c283010a8e 0x7ec0fc85f30dda 0x1f843228221114a 0x8d602988911aea) (w 0x17c401483570325 0x1d9c216802b01e6 0x52405d8d5704a6 0x2df45db8afc8053)) (q (w 0x30a408783010057 0x14c44887e1114a 0x343451e84f881e7 0x3cc0ff81a109f6) (w 0x276c3228221046a 0x77a079cd750fc2 0x206400b81c111f6 0x8846ba80f3046b))))) (q (q (q (q (w 0x1d401487428577 0x7440ef81070576 0x235c32d80f30382 0xc44348869512a6) (w 0x1f844ed88c704ea 0x15cc04884e5002e 0xb2411088191aea 0x7c2014c7ff1066)) (q (w 0x26c6078b730762 0x43c29981490e02 0x1d403c8c29193a 0x190c6ba8403114a) (w 0x14c44880911a9a 0x8d40ff40f38fc2 0x254c129819101e6 0x31413983110d22))) (q (q (w 0x181c18082e10ece 0x5c45287ff0052 0x2443f080531122 0x20cc16482211aea) (w 0xb845ab89ec8053 0x8ac130830105fe 0xa42f1819f1876 0x22446ba87e1114a)) (q (w 0x2e22014c22100a6 0xc7c079cca7109a 0x100c57d82ef18da 0x35d43f080290122) (w 0xc1450e8c6c8123 0x2460488d750442 0x15fc2c18613026d 0x155452e805703f2)))) (q (q (q (w 0xa454a80910396 0x14c2014cd750fc2 0x13cc1d885431a36 0x296a02bc57f0b06) (w 0x189461480bb133e 0x1a4c4a9871904a6 0x154c3ca83110d22 0x67c3ff80570a92)) (q (w 0x5c0fc81fb0322 0x1e2440c88c905ae 0x22941d2831d1066 0x14c4488d750442) (w 0x24ea048c7e10052 0x184c4758a83072a 0x13408381091102 0x22941d288c90122))) (q (q (w 0x14c4488d75002e 0x1e2401482211032 0x181c5c9802a802f 0x1361ca8b4e8057) (w 0x155402c805703f1 0x4f40a181070396 0x130419983fb077a 0x229402686ef0986)) (q (w 0x14c4488d750fc2 0x5e4b880170052 0xa6083820b0ed9 0x26d200bc0171425) (w 0xb9406e828f191e 0x14c0e8852280a7 0x14ec5b3405385ca 0x8e40e5871b0462)))))) (q (q (q (q (q (w 0x20ac029806103f2 0x29bc14787cb033e 0x4243ba4053851e 0x1862b5876480b3) (w 0x1d7c50180918eae 0x50e19a8c36826f 0x1c1c38c89ab0c3d 0x107c0a1850b0bd6)) (q (w 0x10e409b875f14f6 0x1d7c24541438122 0x5c2d5814283a3 0x253c541876b03b2) (w 0x1d7c21f81d108f6 0x1d5c03084410ed2 0x50e4e4875080c3 0x74600b83d7019d))) (q (q (w 0xa3c6f38d2d1921 0x7fe560876083bf 0x241a110caed002d 0x8ae1fe83f11ac2) (w 0x1d3a118c0610989 0x1d8c0a18abb01ce 0xfc43a484170ade 0x17843b4848b093a)) (q (w 0x280c03081ff0eae 0x1dac00b82310ebe 0x50c58c84c08287 0x50e03081ff0ebe) (w 0x8c40a189630eb5 0x1b7461b41438ebe 0x1d7c57e81ff0286 0x313c6a7414380c2)))) (q (q (q (w 0x8d662781488463 0x24211cc4471505 0x353c3a641438286 0xb445bb8b3284c3) (w 0x8e611c81d88577 0x175c27686690781 0x2a8422d42e5871e 0xbfe30385510466)) (q (w 0xc066298db1055d 0xcd610886830caa 0x2a7457e8bb7186d 0x338c3a543578ebe) (w 0x378403a814d0142 0x5c21bbc74d1a9a 0x1d2a1c5c111021e 0xddc2ff4413821e))) (q (q (w 0x8c21bbc09f0612 0x30c2118c74d1a9a 0x44e08982ed0c16 0x52c0278b5d0e99) (w 0xbb6318874b00da 0x98617680df04c1 0x140a176c0d10171 0x3143fe44478baa)) (q (w 0x10b4441445b8eca 0x102c20683cb0eb6 0x116c47787d48a0b 0x280c3f74531911e) (w 0x2fe42454547893a 0x253c71d455395fa 0x2a1a2d9c33115fa 0x175c6e28a010472))))) (q (q (q (q (w 0x172630880168b73 0x25ea2f9cc11002d 0x5a301c5831252 0x2f4400e4611979e) (w 0x5a30fc41f0882 0x2bcc00b45958b2a 0x19a63da80168c57 0x292430a8461058d)) (q (w 0x11865248077039e 0x315423080790dfd 0x88e111801688c3 0x34fa104c5670411) (w 0x1d4a33ac0c506ee 0x107c204469d86ee 0x84413581dc8d57 0x267400b41b18362))) (q (q (w 0xf5e1eb801683bb 0x5a2efc5df002d 0x177400b460f8c1e 0x174e2e980168bbb) (w 0x5a2d1c5a3002d 0x183400b45a58b4a 0x133626680168c1b 0x132a2e6c5890b99)) (q (w 0x162411444cb8b12 0xf962c483e48453 0x5a302c605002d 0xf7400b45b78b6e) (w 0xf6e1ed801687bb 0x5a30cc5890c31 0x16242f345db8bb6 0x89e2c482268bcf)))) (q (q (q (w 0x295a373c5891469 0x162454b46ed8b12 0x6660cc80168de3 0x5a37fcacf002d) (w 0x2d6c00b47019672 0x16f62de80168e0f 0x28e238dc5891631 0x2c3c00b47358b12)) (q (w 0x33e06780168e87 0x2db2186c5890619 0x162438647678b12 0xe062c483808e1b) (w 0x2e9a1a1c5890685 0x1b7400b47898b12 0x1e562c4895a8dbb 0x269a3dac5891865))) (q (q (w 0x162420847bb8b12 0x1cae39580168823 0x5a3e8c5891991 0x16246a847138e26) (w 0x1f862c48d808fab 0x5a3ffccd1002d 0x16246ce481997de 0x211e2c48d769067)) (q (w 0x23e2333c667002d 0x1c2c00b484d8b12 0x21764bf80168e17 0x1bd2438c5891b19) (w 0x16242e546f58b12 0x22065ac80168b97 0x155a1f1c58907c5 0x162419b45578b12))))))) (q (q (q (q (q (q (w 0x137e26f8016866f 0x103a276c58909d9 0x162413e440f8b12 0x6e2c4801a84fb) (w 0x75a448c5891cc9 0x162425e41d78b12 0x15e62c48578897b 0x5a0ecc1d9002d)) (q (w 0x11cc00b48a596a6 0x22ce2c4899288e7 0x2df245dc5891c09 0x162436548c18b12) (w 0xf7e2c483de8d97 0x173a463ccc1002d 0x108400b45cf8b12 0x16862d080168843))) (q (q (w 0x852464c8f3002d 0x162443942158b12 0x19fe33f801690e7 0x19c20dac5890369) (w 0x86400b46718b12 0x9fe2c4827e8433 0x5a23bc58908ed 0x156400b45d18ba2)) (q (w 0x218e2c488628ab3 0x5a479c589150d 0x23400b47e38fc6 0x23e65ef8016811b) (w 0x2e4247ecaef002d 0x162400f49078b12 0x13c62788016803f 0x2aa47bc8f7002d)))) (q (q (q (w 0xd6c00b40ab8b12 0x167e2cf801686b7 0x32aa497cd45002d 0x162401549598b12) (w 0x8ae11580168057 0xb9200bc239002d 0x339439842398b12 0x162646e866c85cb)) (q (w 0x36ca336c8f1102d 0xb8c18c48dd82c2 0x15ac44742e396a2 0x258e0c189de92b7) (w 0x1a7a4b8c56f0f41 0x47c0ba812709ea 0x25c24bdc1230252 0x6d447b49718252))) (q (q (w 0x25c436d8615039e 0x25c6126897b0252 0x25c244cc2751131 0x14444de497193ce) (w 0x28542f6497f8b3a 0x25824c7c8211b96 0x4a44b889e71986 0x14ba4bdc97b0cd6)) (q (w 0x14be084848105ae 0x48430983d90689 0x264e66386f2868b 0x24d45598237104d) (w 0x2aec20f868b106a 0x1dd410884170de6 0x524087808d0152 0x20dc4158345104a))))) (q (q (q (q (w 0x1e6c2f0897b100a 0x2674647814c933b 0x266c3ba499d8f36 0x2ec3358d4d020e) (w 0x201441b82111ac6 0x26744e3819112f6 0x19aa4ceca6f0dba 0x50c2ff49a7920a)) (q (w 0x26ae4828de08bff 0x17fc0a987910d9a 0x17fe07280d501be 0x313c0ae859b001d) (w 0x37c07285ff1a9a 0xca41c58b5c8b37 0xd3465d45ff80f2 0x50c22184170152))) (q (q (w 0x1e42ff825d0f22 0x5240a6807500ee 0x1b621a6c5e10b36 0x5ba2cdc4b71a86) (w 0x367a2ffccbf1322 0x2a2c4c8c69112a6 0x9cc4d3874a9363 0x272606a80df12ce)) (q (w 0x1f7c4a3834d0f25 0x1e5c3d0856f0db6 0x259c2f089c9134e 0x25ec18480df0176) (w 0x18f42ad85c68613 0x2c4a1a6c18d0c7e 0x5021efc64307be 0x9a46b840b5816a)))) (q (q (q (w 0x232426782188283 0x171e4b78bd48433 0x18f6303860b0391 0x1672464c8cf0c81) (w 0x5841bb496f8c0e 0x2756318894a9393 0x277e40b856b1011 0x27b66ed856b1b59)) (q (w 0x69a500c075004d 0x69e6f58b3518b6 0x284e27f8965054d 0x1f1a510c49f1771) (w 0x278c4b04a2f857a 0x1d3c3968b3518f6 0x1cb251ac15502b2 0xfbc1864a398eb2))) (q (q (w 0xe4c05b430d88e2 0x7c251ec33908e3 0x10e41fd8c5d00fe 0x52c0a48a3d0666) (w 0x4542498a9f0986 0x3374597831c80ff 0x265252bc1610fd2 0x5543f94a5b832e)) (q (w 0x1fdc5cf894f0ee2 0x1fa456b877094bb 0x2dc2530c16102aa 0x1dc40a8872d00a2) (w 0x297453087f30946 0xa3418f4a5d8e9e 0x2a1e52e8a6192ca 0x56c0ab8a390fe5)))))) (q (q (q (q (w 0x2a1c3f44a398fee 0x284a543ca5d1472 0x2ba454982a1053a 0x1fcc52e81630fd2) (w 0x284e54387710946 0x33d254bcbfd17f5 0x2a5c6de80d10266 0x212099c7f7173e)) (q (w 0x233c54b8dbd00e2 0x1fdc5cf80330266 0x1c62b487f88067 0x1dc450980330e59) (w 0x1fa2019ca5d150e 0x69c3b88a3914c2 0x1fcc0288dd4810b 0x1d3c3fb877102aa))) (q (q (w 0x1446b44133810a 0x2b5c3f481610fe6 0x21609980850e9e 0x1d3c3f682e10f9d) (w 0x1fa40b1815d0fe6 0x21439687f715ae 0x69e1c687f28267 0x1cb4099877102b2)) (q (w 0x2a6a019c033010a 0x2fd4043408580a2 0x1cb418f828d00c6 0x1fcc0aa874f02b2) (w 0x307a031c771010a 0x5643968063142e 0x1fdc19980850fe6 0x371c3e340638ee2)))) (q (q (q (w 0xc7c18e828d03d6 0x1d3c0aa81a6810b 0x1fca042c771010a 0x5440ac874f0d42) (w 0x1dc43fb80850e5a 0x28d4256408580c6 0x1dc404280330fe6 0x4ce1de87ce810f)) (q (w 0x69e3f687f71c72 0x2a6c18f80fb0115 0x2140d3838f072e 0xef460f408b810e) (w 0x18c04387f71a6e 0x12c40998b3a81f7 0x18c04380850066 0xee401a41a78fda))) (w 0xaa40d38a83091a 0xc7c54a80fb13ba 0x22c04380850fee 0x6380c6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(1,779206308150755467),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,846849518089030855946956030024),(11,8412728729038178885746),(13,9076779987190963822707),(14,14362787926),(15,8523413693229625106547),(17,12282355847),(18,1130522268155568263),(19,174),(20,1058448728513732635),(21,76473450479741744631783539),(23,14362820694),(25,139100435169313),(26,64080743203938902759145617),(28,114910240563337),(29,6198790635633893277830),(31,567608602161276519391595796357003050434577),(34,15704752156),(37,71335035919336430130815115),(38,1085492869623160989),(40,14564114486),(41,15503646784),(42,623992811276126011666770133146),(43,596758434229920725486565384335),(44,7084252335878412132379),(45,7969961829224554897542),(46,1008901984512835617),(48,1013429227599626264),(49,7121262953355706548257),(50,9334975834338937225364),(53,1035928528602734689),(55,96218677125259),(56,126456051933238),(57,12550643854),(63,68917073739274659877331096),(64,972892429752672403),(66,8117436687226312769569),(67,8265010639815989182497),(70,9076856557181527548018),(72,16107372568),(73,846853145309220565352855535686),(74,15436824666),(75,2028471242300489109506482273075206),(79,1008889889078911009),(85,950359589014364275),(87,126034796605192810220724249),(90,66497856869814173953056908),(91,8117522241875204046988),(92,63173790476715710720688274),(95,135801901277238),(102,126453636219014),(103,6369285755798545470503273898672187),(107,139104932946103),(108,614092617278932527193330368646),(109,76171588018245462406693016),(112,972895731307700371),(121,72846451641945225348636841),(122,846816881224440323224990384150),(123,7121132346217734455436),(124,100617059385513),(126,68916926097749931902288020),(129,972877035583225992),(130,557138306461838821665126088838),(133,122407096840672632358789126),(137,16980074653),(139,11409776786),(140,16644882552),(141,1008911879848984609),(142,1392782),(148,14429839495),(149,1040450275608019079),(153,8301976185556708220982),(155,1013426478417903640),(156,8154433764214355206280),(157,68010194627865137105731722),(159,262474119589653374185372729350),(160,12952510521),(161,123709487775768),(180,32040223802813787805122570),(181,47153494035810483368894497),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(188,12618117929805699014681),(189,14647165183078376472610),(190,92918531571846),(191,95117554827398),(192,99515601338502),(199,194620672491619),(201,33853797224871842992676870),(202,1080966727188471920),(204,12550856818),(205,14362001441),(209,1139547611097399374),(210,819750800968704134),(212,1117025214511497389),(213,1035927981128999046),(214,11843327642267988451354),(216,52174531574135881825911143057186021425),(217,277330306866150144393750085666),(218,75564763627946491797192819),(220,109962371203209),(221,986406528176316550),(225,9298023790046486437952),(226,76473561187229983676522685),(228,1053944579131539622),(230,842269349062525062),(232,6369285755798545470506022677741627),(233,129205234262155),(234,102266259734699),(235,609136020606783708958334959731),(236,121510666362994),(238,1062978720179241074),(239,76171477306278366571667608),(241,128655075106870),(243,1414190210337841178),(246,52292351241494230486597766),(247,130304208887976),(248,66498447057536491931697290),(250,1121498023584800846),(255,15436283928),(257,9335137971074227364009),(259,9334921798840996798588),(260,1053947875585564721),(265,1282437145588709876344517400990511179273355296),(266,76171514159206626265301107),(267,968375087236817043),(268,75264524655616365983866994),(271,34760011924706101771714630),(272,16510705778),(273,842266599142613106),(274,837769598330101906),(275,837769598330101875),(276,819754100241612915),(277,9076834033689725124722),(278,15385102504420222361626),(280,968360241749172248),(281,1139543212648243401),(282,118207835881496),(283,12987070831177367224352),(284,616566683415326501548720259187),(286,9187564043223428407462),(288,864776895597092923),(293,1269899),(299,9298212941231439978587),(300,11745468555),(301,8681480432176133911903036615426074),(302,1008911880117420065),(303,9335137994165783757000),(304,118207701721112),(306,132506654941329),(307,4685689757393953241241532473016346),(310,1139543212648104124),(317,8892357587952801079500),(318,9335169526510470668403),(319,9334894774494520754291),(321,2332704912893443004169322554933273),(322,75264118800228997047910600),(323,931005870987166365753912754266),(325,9150666047630171045977),(326,869296444452053046),(327,1581239),(335,9187505475537685831852),(338,616568497062287809880083726488),(341,74962477478983017499279494),(347,1026919682631073959),(349,63144820787425168969048615455581233184),(350,137451168718902),(352,9334921798841533825192),(357,1121496924475826326),(361,9335137998015014060236),(364,64475265903537215234865257122017591328),(365,1135009371148263485),(367,8412566580757211185309),(368,1085492869622636697),(369,9187586566722344722616),(370,9150449851753615007760),(372,123314123386405015691821122),(374,63173790476715710720655495),(379,9150449853955188408377),(383,76473708761182572614697112),(384,6369444191265729078415270944890930),(385,9335151509361906786461),(387,1445688469694595114),(388,571996610391542078202509271095),(390,75565981279714385390551155),(404,14429692051),(405,129204361478283),(408,132506252288153),(410,130872676851656352961331255),(411,9335038907275722072179),(415,129205167079578),(417,626472621950215185175605215347),(418,581901642342913178174944862346),(419,74357461319994025528934535),(421,309521584070549423609117614102),(422,76473782548150619974631605),(427,76473708761177074854723608),(428,127243279833567804797796360),(429,9187586566722344902770),(433,1121531562716274869),(438,8412526041763025109131),(442,12175328513094859710474),(443,1008889883777048600),(444,8302021236950171861131),(446,1121528813870317752),(447,131956428898385),(448,8670983144970533838963),(453,94018781536390),(458,16175046873),(463,1085496717980950733),(466,1139543212648333500),(468,1080983763846643793),(470,15705309280),(471,12987016787981905428497),(473,1121521666642116753),(483,1108001519159402643),(486,16510705883),(487,1058470171944280203),(490,9335079442422288679059),(491,120410953375858),(493,118211661160562),(494,120410684416114),(495,5091501374177411776940705987494003),(496,1085494517078286505),(497,12618536779965616816195),(498,981901281160478835),(499,129208120205527),(500,1121528814138876077),(501,8276139231400080858977336694308914),(502,8523229028602338467990),(508,1135043461982658740),(514,3579439765654531617179110517549393493321203744),(519,626472622171607639805522198643),(520,121510196109427),(521,5792975780659187466264),(524,8671005642625088069800),(525,8486475169636829028506),(528,1058473471284396146),(530,1040432681274695833),(541,1121521666105204940),(542,12654984380961251581974),(547,1121523866068074662),(549,1121528813669064924),(551,1121521666105114777),(555,16711688345),(556,9150634522432981614804),(557,8855256894083166822423),(558,614092616688564651548300476566),(560,1116995523670302840),(566,16913350780),(567,102816082641051),(568,66498742439656890058358936),(569,118761685409906),(571,75565944363699989470396531),(579,6862837367098044964922),(581,1085492869623152855),(583,1121528813669064923),(596,1135030266232520905),(599,8634085111984552419361),(606,626473226154857060261531623539),(607,8892357587952868196564),(613,15705333875),(614,129208120270962),(615,15705358563),(616,16577749175),(617,15705260122),(619,36574249186331140179812377),(622,124806650757288),(623,614092616762360633941204287602),(625,8265006138415116664865),(627,15436562490),(630,623997044508981732303608873075),(632,74357535129494365817454706),(634,8670987648018593210506),(636,9113750042584395628682),(639,819754099772031030),(642,846825948315481241548315213846),(643,1108012508973162535),(644,9335178533710799323354),(647,13282160193960348811304),(649,1085494518957400233),(652,1121523315976298665),(654,9335174030110903435433),(655,129208120205495),(656,1035948325248360595),(657,100616790794378),(661,517276387849255355810583870719605722005521),(662,15436316700),(663,940939013525403961419945697309),(664,326708295049998853493360253717230616502304),(667,12953395353),(671,9076843046387410714833),(675,9187564041576979865757),(677,1116998272918601785),(679,13429734148749316948012),(681,1139543212178546903),(683,74355800923858062693179507),(684,76473782584187663464898674),(687,1121528812595183789),(688,76473782561672416254722220),(689,309521583664748077784295014425),(690,9298240006267967332527),(694,284752808613717738307371589657),(699,36574175444400737622622240),(700,8523413677836462268531),(701,37783101264017565484982304),(702,12987070831177367224400),(704,11585406521845049909274),(708,1026944424796692625),(709,1022573837773095336522956595222),(712,13651113095329869389874),(714,135806129561714),(715,139103993389271),(716,616568497394396776992341328040),(717,3549773284930045095102916887576602),(718,1966314),(719,619045284277990188361474031730),(720,1121523863517569138),(721,9224480056517621858418),(722,9076897086833086054514),(723,13909362977973501091862),(729,1139543212178546841),(730,10884029392041627942946),(731,139104933027954),(732,5111783787105867728240463497011400),(733,12618009843414642122777),(734,1139540462795399282),(735,1139543212648267893),(736,76473745632148873740386504),(738,626470506071762928445400178892),(739,13023919280029776404550),(740,16845856882),(741,9335169523210190692467),(742,1117027411990839411),(743,1135041810433212531),(744,1139547609687761010),(745,16712130674),(749,16577781874),(750,16577650802),(751,16577388658),(755,9150697576126098096243),(761,15503679602),(763,702645114417717281),(766,8043645193034236928064),(767,7932888173449453944978),(768,1715924790516776992),(769,1139548160853377212),(770,16980598898),(774,16846250098),(775,16846119026),(776,16980435058),(780,9298289545313575714931),(782,849264650346164774728439889952),(783,846826250805483333048840445974),(785,9298280541963685781675),(787,1121521666641600657),(788,1139547611365875895),(789,16712032370),(790,129204361502859),(792,14429593735),(793,284755528844462396549617623062),(795,2535600813381616239697596120277017),(796,12765583798203610259485),(798,1139548706179481766),(803,14351864145614343323654),(804,14698127495),(805,14942159955973048975366),(806,118209782366265),(807,15089887040847405711394),(808,309521584070576447955929595929),(809,2810167),(810,3547451),(811,13688047119174080364604),(812,3219733),(813,3449113),(814,3416349),(815,3514653),(816,3547421),(818,8892371099301103132841),(819,14698602610),(820,16779255922),(821,11745312907),(822,8855301948774091194429),(824,76473229087284363451900019),(826,554655172754491303161277718551),(827,1228945),(828,3187015),(829,2892087),(831,9187564043226246914162),(833,3547447),(834,3383611),(835,3416379),(838,14020088512500852293692),(839,80273610948675),(844,3547457),(845,2990435),(846,1008911879848075288),(847,128652659474566),(849,14429667463),(850,15052993570294320398402),(851,1035908187906162790),(852,616568497394383259598470086840),(853,1540350375411466262),(854,1080944184179867760),(855,3187019),(856,76473745654662473696518332),(857,135252279746707),(858,3187027),(859,3383639),(861,284755528881373903497283764246),(862,3514711),(864,3383643),(865,221207),(867,3514715),(869,626468390340871114055342456947),(870,702641815480746012),(874,1589839395187032124),(875,1116972981198831736),(877,1053922586415644778),(878,15772475506),(881,126456051654710),(883,15436898419),(884,118209245290641),(885,139103657795805),(886,1117027412326383731),(887,1085492869623152852),(888,76171514222283411542409331),(889,11585118278274758623261),(890,74962477717691392217759859),(891,3416435),(892,3449203),(895,1139544861982818418),(896,1139540463198052466),(897,132506654998697),(899,9187564043226247241842),(900,132506990485703),(901,16980041842),(902,76473450479734596463829107),(903,65289816507438526236926088),(905,16510574706),(906,14161199251),(908,3416445),(909,623997044324473769616368926835),(913,3383667),(914,684613669787197518),(916,11806208973589243494429),(917,16980303986),(922,1040433780785995891),(929,16779108466),(933,684627416971264024),(940,1139536065151049873),(947,9298280544710786883699),(950,1058448728716075162),(951,85771638923292),(957,9113718516837315223706),(964,76473782579684614801662067),(967,136904970133723),(968,702640711069343769),(969,309519768837001462063827255318),(970,74355800919345115539062899),(971,837749804301860922),(973,968379483135492160),(974,15436611648),(976,80273610948686),(977,16175079632),(978,9224218816399394627726),(979,981864992377716826),(981,8265010638717283434592),(982,1108004270018519175),(984,871585959134110364018242494496),(986,75564763627949240576204915),(988,1286283),(989,76171514222283411877986419),(990,4464634531228745654297),(992,8855121781696299016225),(994,1135006073687965820),(996,5050916748228279694518374927663136),(1000,9297807598024261525520),(1001,76171551088751605766504582),(1002,76473782579687361432887411),(1003,136904970035415),(1004,5050916748228279694518374927654944),(1005,9335178533709792256157),(1006,98416626581638),(1007,16980558059),(1008,9298239943588489093232),(1009,69823878784448974503985266),(1010,15704342631),(1015,1121521666642018461),(1018,1932097572630560800),(1023,1139547610761625714),(1029,9150593984536695742522),(1032,837768498281513018),(1036,15772082290),(1041,8855446079355061403737),(1049,621516630405067988447014543475),(1059,76473708738638733941047411),(1062,76473708702630280034459763),(1066,37783396492986989851140125),(1070,1139547609419415666),(1073,571997215223580456965610479731),(1074,119860794843279),(1075,132506252443793),(1076,6457139632106493821062),(1080,7626810007715084128178995918143544),(1081,75264709050995660817580147),(1082,127005875388566),(1088,15503941746),(1096,74356723270068946821365875),(1100,309521584070553915114050027549),(1102,1053941280395296874),(1105,1126029114224631947),(1106,68626466493937442865940643933122420765),(1108,9335169459979681013789),(1110,1121531562246471833),(1113,76171514199764863649734771),(1114,44131105699797613446176793),(1117,9076635854412245426291),(1120,76473782579687363916177523),(1123,1121515067424546930),(1124,76473561164708136510693564),(1126,1966310),(1127,125359158403281),(1128,16108011694),(1129,12953395367),(1130,9150666047626010296409),(1131,3449209),(1132,3088705),(1133,37782916796570231252451357),(1134,864770299802165273),(1135,36574286124867380446691360),(1136,36574286124865180886564896),(1137,1261713),(1138,37782916774043986778521632),(1139,2892091),(1140,136904970133691),(1141,9224398981279640150170),(1142,1058448728514674830),(1143,8855419025868775497821),(1144,8855301932278463569979),(1145,623997044324473769616368795763),(1146,12987052816778924843040),(1147,71031291772857637833588850),(1148,71032915280008501645238386),(1149,1163291),(1150,15772344434),(1151,1532043),(1152,16175136973),(1153,9335174030110903509197),(1154,11745321099),(1155,74355800919350063341297779),(1156,14698127510),(1157,1044962120432017583),(1158,1139548161054187691),(1159,2629947),(1160,8154325639884241059904),(1161,1126028015450841258),(1162,136905372827879),(1163,1044962122311065775),(1164,1080966725309087856),(1165,963870386017124486),(1166,16107700288),(1167,123709018415257),(1168,1116979029653635192),(1169,16779108567),(1170,14429659278),(1171,14429667481),(1172,16175169737),(1173,9297861641219789971484),(1174,9150638961153368858711),(1175,1107986124788359282),(1176,1013428123927216264),(1177,819735406127923254),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,132506252411081),(1182,309517654397557380915957006361),(1183,139101174407321),(1184,2842939),(1185,4612208486017445355549),(1186,29319845686888028321480733),(1187,1134987379708313724),(1188,864771402066083904),(1189,1008886590141939808),(1190,837755852756664378),(1191,1139536065151606984),(1192,6862891440529069260833),(1193,3383607),(1194,36574286084320138514333728),(1195,106115489931417),(1196,69823878811473873017741427),(1197,131956428505167),(1198,3449175),(1199,1053962719596781674),(1200,819735405792378934),(1201,1135039612953501865),(1202,16980123821),(1203,1040455773166362759),(1204,1139544860908855483),(1205,1139536064883155144),(1206,1139544862318485692),(1207,16980599024),(1208,968376735967035447),(1209,9150593972441799458873),(1210,1139547611097522349),(1211,14315123807345938333762),(1212,10336018579),(1213,14429937839),(1214,12550611091),(1215,16712024297),(1216,7084238854771041632314),(1217,16980558011),(1218,9335178535360469106861),(1219,120409141239986),(1220,16175079569),(1221,137454457479335),(1222,76171477090079192823070872),(1223,7626810007713313096615689295036494),(1224,11843327641718031310870),(1225,37782326473739374294351901),(1226,11745411217),(1227,16980558043),(1228,34758831188952601950732314),(1229,309502843506551433487194472470),(1230,623991603198879142419123068960),(1231,14698070163),(1232,1130540411842420905),(1233,3416411),(1234,284754017687192385712879280150),(1235,1433739),(1236,1026926830463344793),(1237,11745239179),(1238,9076883578782177681577),(1239,13023964301730452537376),(1240,97024930938033243708383254),(1241,9076843046385531412655),(1242,1040432130981970062),(1243,1135026959375114318),(1244,344407298161287724538416036308078697906198),(1245,9298212941231439749181),(1246,1917158),(1247,68010047157495888950247560),(1248,36574286124867380379582496),(1249,7932780074412939157537),(1250,1126029114626752651),(1251,129204361674891),(1252,1008889885924794401),(1253,1117025214578606248),(1254,9298276025712023183453),(1255,299616551934913580619228512281),(1256,16175014089),(1257,16108044462),(1258,8265109699215844524128),(1259,1135030266030686301),(1260,1126029113016426669),(1261,16779256039),(1263,16107651130),(1264,9224425999578197868682),(1265,14698029195),(1266,10067066958),(1267,14429937811),(1268,37783211921949166198521888),(1269,16779256023),(1270,131953476337832),(1271,3039543),(1272,9298010295746184970396),(1273,12282208403),(1274,135797337276502),(1275,623997344747949572024136073370),(1276,3121529),(1277,72845455040332552609693752),(1278,14698602643),(1279,106114617548942),(1280,1187983),(1281,1085492869623087313),(1282,164713282704414588596787910232872816140298),(1283,1693481561117065272),(1284,3088755),(1285,1008921229187932304),(1286,959382729375531144),(1287,135797739929686),(1288,9150639008432972570679),(1290,1135043453391888462),(1291,1085492868750647441),(1292,16644964472),(1293,13651153631026661179442),(1294,1139543212648358057),(1295,1008926723457204320),(1296,9335169515515220246733),(1297,80273879416966),(1298,1116976274834137143),(1299,96718677800160054364004384),(1300,940939013525403965817992208413),(1301,14429569159),(1302,135797739798606),(1303,16778706998),(1304,1135044011470176425),(1305,9529679895),(1307,309521584070553912365539541018),(1309,1126029114626760843),(1310,564567156656573059495279935640),(1311,1116958684795772945),(1312,1085497267602423952),(1313,986393881913376832),(1314,284753715308100463677694885914),(1315,1139543212648317098),(1316,129205167054990),(1317,111834013960417611940257874),(1318,1139543212648267957),(1319,1112512261316673590),(1320,74357793401862564006551581),(1321,13651108582383788974135),(1322,16712130787),(1323,75262347592971967837511705),(1324,8043618181885793083527),(1325,127005338443921),(1327,11585073225236054728730),(1329,100066967797814),(1330,1085497268072218825),(1331,65289816381322892860866696),(1332,8892375604000712237256),(1333,8276094665860160089353458796740640),(1334,1116998270905163831),(1335,15705047104),(1336,9076834030390988685446),(1337,8412728729038447386839),(1338,7084252354570109820987),(1339,1876081),(1340,1026944424528289937),(1341,1026944424662982860),(1342,4990012569645366546987853376831626),(1343,1121521666642092236),(1344,15101263965),(1345,1026944424931451080),(1346,13872496542762007986201),(1348,871585959133831136440144814112),(1349,15704997946),(1350,1116998272919207993),(1351,16617114724944771795730637837180223498),(1352,8043645190835213647905),(1353,106115020071065),(1354,1581237),(1356,9335137998015014084826),(1357,15101264077),(1358,1117016417008984216),(1359,15101296841),(1361,10469908508),(1362,12802558334100885135386),(1363,1108003719927636118),(1364,76473450479738993033724076),(1366,188022327369750),(1367,123709823754385),(1368,1108012515953549478),(1369,9187586557925178097814),(1370,11806208971389213605905),(1371,9224426000128558121164),(1372,16108044367),(1373,37783396492986988307603485),(1374,36574286205931623916429337),(1375,136905372786896),(1377,1121530463204991160),(1378,1026944424662892697),(1379,16174096465),(1380,1261707),(1381,8633895948155819139129),(1384,7674746346957826039948),(1386,29319845736440270149648410),(1387,16980123805),(1389,900821639964467334),(1390,113643639274792352479641625),(1391,1139539913509396685),(1392,1392785),(1393,86321730297995),(1394,864786792476581905),(1395,12987052816778052313120),(1397,118207231901720),(1400,11409866894),(1402,76473450479742294387597524),(1403,9335065932722649694272),(1404,1126020867820241043),(1405,12953428125),(1406,1139543212178546904),(1407,9187564043226314383574),(1408,15503581319),(1409,1228827),(1410,10336018567),(1411,1581113),(1412,132506990420137),(1413,132505111371945),(1414,15100256345),(1416,8634085138375918829601),(1418,1139534415615557660),(1419,8043645190834743615543),(1421,4990044759108075033841701679734806),(1422,76171514222288359344644211),(1423,14020088509750865256508),(1424,16980123835),(1425,12953542829),(1426,1121530463808970968),(1427,1053941280395296847),(1428,1855536378965262368),(1429,15436529718),(1430,1134992873239355453),(1431,7121294492848293650486),(1432,9187514500331140169928),(1433,11806479192865622130720),(1434,10268844167),(1435,12987485177736650776608),(1438,16175169641),(1439,16779255991),(1440,9150593946049359388705),(1441,132506721984685),(1442,1228939),(1443,4543789635498434097596882393235481),(1444,136905372786893),(1445,1053937981860438159),(1446,12618009843415447429145),(1448,139104932995265),(1450,981886983818403975),(1451,1121528813870096557),(1456,1711489367388692596),(1457,9187564043226314358984),(1458,8264843959344669401113),(1459,16779108535),(1460,11806479192865622065184),(1461,277331515939597768003812868140),(1463,16108044394),(1464,123709555286161),(1465,1026944424058880157),(1466,11745304721),(1468,7084256871918599192640),(1469,916113412467674390415538610231),(1471,8633783371911648034922),(1472,1139539913106366621),(1473,1121523865061097589),(1474,132506989699153),(1475,1966187),(1476,132506990731433),(1477,12986944727638820380743),(1478,124807523049625),(1479,1108012517093613607),(1481,139104932946151),(1482,132506923630797),(1483,37783175050993312446734415),(1484,1108004270019068057),(1485,16175169617),(1486,16510705851),(1487,1139536064882999453),(1488,950353539753918598),(1489,10469859356),(1490,1139544862318485724),(1492,74051171000361621890990112),(1493,12765664863547799822362),(1494,15827824379233628250182),(1495,139104396075209),(1496,277331515939561726010775109666),(1497,9076883578784056942790),(1498,1085494518957662409),(1499,9335137998015148269772),(1501,136902151151773),(1502,9187586561771992187061),(1503,132505111371949),(1504,1121530463137759433),(1505,12987052816778589241376),(1506,7084401006900166336668),(1507,12282183827),(1508,8486511163792654278743),(1509,34760233285634986286137366),(1510,1121523315305160857),(1512,12618090910408166268950),(1513,86321730314382),(1514,12618090910408166268998),(1515,309521584070535900715876286496),(1516,139103322202320),(1517,1117025214578606253),(1518,5132068675008224475499102383931601),(1521,134703127953589),(1522,9335178530959201370293),(1523,1035934028912550033),(1524,8043428983966091452445),(1525,12282175630),(1526,12765561280206010277917),(1528,75264524651096823370735789),(1529,8892384591956231446653),(1531,15704965174),(1532,9335079445721964552407),(1535,1121528814004347055),(1536,139103322112205),(1537,9150404798711757217846),(1538,8412526041763293757582),(1540,309514329630138468605683433504),(1541,14020088505352482938909),(1542,129205167079563),(1543,1026944424931295389),(1545,1126002723327918234),(1546,1008911880116879393),(1547,13651153631026661310546),(1548,127005338452137),(1549,1126003273486385299),(1550,29319808829438023770046493),(1551,16107618358),(1552,75264524660127665212891353),(1554,127005338247303),(1555,127005338452103),(1557,128653061644312),(1558,9076843046387410395305),(1560,137451571470490),(1563,15704719384),(1564,1085492869623144601),(1565,139103993389239),(1566,8265109701964690702432),(1567,98416425255046),(1569,15772016779),(1570,11437526291493953937430),(1571,1040432681274695830),(1572,788210208669253766),(1573,981902926401323098),(1574,8855446047466539458593),(1575,118207634554904),(1576,111829918476942290041921591),(1577,11437499272096421175334),(1578,16644915320),(1579,9076838540038198575247),(1580,120409141239978),(1581,84122774093878),(1582,963870386017198219),(1583,9076626847213594755210),(1584,37783396497499936803749944),(1586,9187586566722344992934),(1588,9224457533572756381866),(1591,37783396492986988307562525),(1592,1026919682832433320),(1593,37783211921949165929889821),(1594,120409074057386),(1595,11745280135),(1596,11745304711),(1597,14698094739),(1598,8670996634326321660046),(1599,12550791307),(1600,1589834447854518322),(1601,284755528881373903497283764250),(1602,56826413423925238221193367),(1603,75566756115030769193558183),(1605,1126003273486426285),(1606,864790096045736000),(1608,1135039612953886892),(1609,99517547561103),(1610,12282183833),(1611,96218878623890),(1613,9335151512112028033195),(1614,9076838540038198575238),(1615,12282388627),(1616,135252212498579),(1620,1139547061341700269),(1622,1008891537675518010),(1624,1135039612953878697),(1625,1026919682631098536),(1626,139104396075240),(1627,1035929631336030378),(1628,8486340029207381065789),(1629,96217066496016),(1634,1035927981598785704),(1637,1049465169229766826),(1639,9298172442927037055132),(1641,6346382602622079156360),(1645,135255434240214),(1646,16711688361),(1647,76171219011303095642980518),(1648,1026944424327389329),(1649,11745288327),(1651,981870485908709403),(1654,9224457533572756398253),(1655,123159598211216),(1656,12987016787981905813536),(1657,1053944579802652841),(1659,132506655137993),(1660,9335174027362191507637),(1661,9187577554574280925337),(1662,810742502202245148),(1663,103915594293414),(1664,9076626847211648532614),(1665,129204361732238),(1666,1117015867252736089),(1669,131955691233424),(1670,120407731691654),(1671,963853889651286094),(1672,15503655095),(1673,8634085150470546735193),(1675,11745411211),(1676,8486484127351483146333),(1677,1062978719844098218),(1678,1139548160852861085),(1679,206716307021912),(1682,7084337934513203847201),(1683,9224398981279572533402),(1684,1026944424528707788),(1688,1134986279256858705),(1691,1121521666642018508),(1694,1974501),(1695,7084369463005371957271),(1696,810742502202146832),(1699,7084252339176946802713),(1700,139103724593335),(1701,10537255051),(1702,11745337483),(1703,11745280145),(1705,702640713217089569),(1708,1026944424864284817),(1709,1116991675178483832),(1710,14698274955),(1711,846818694760842776950768074774),(1716,139103322177693),(1717,129205234262191),(1718,8855401009271242760281),(1719,129204361732262),(1721,8412584596256037658792),(1724,8412728729038313152669),(1725,1062978719843836079),(1726,74962256293718160435437736),(1727,7896044216647773003834),(1730,9150404784419448447030),(1735,94911671576630870917136428),(1736,103367622207080622914215958),(1737,1121531561172869304),(1738,309521584070576447957808676896),(1740,1058472918575866025),(1741,113643491624268673533354039),(1743,11437499272096421175318),(1744,1121521114201645228),(1745,136904298914000),(1746,10201473048),(1747,810742502202212376),(1748,9335151504965135564988),(1749,995412625906122888),(1750,98967590600782),(1751,9076626847213997572243),(1754,139104395853997),(1755,1008905284121591904),(1756,47153494062834282639663137),(1757,702645114417979425),(1760,127558852821175),(1761,1130540410768654489),(1763,11745443985),(1766,1012665177679264895597375979554),(1767,7895909108658951888924),(1769,123315045737123898500644930),(1770,1139536065151565969),(1771,74355800923858063028699251),(1773,1080962878159519856),(1774,1324114368224616471),(1775,10537345171),(1776,11745312913),(1777,119860459298963),(1778,111829881506892948957519927),(1779,1135039612953886909),(1780,9298212975316300472413),(1781,10537279627),(1782,8633945489401927565418),(1783,792349332072929274772731658272),(1784,1121530463808970936),(1786,1139535513248047272),(1790,8855301930079440609313),(1792,981883686357368922),(1793,1116976276981882958),(1795,9150422813660022513722),(1797,12282110087),(1798,117661771554950),(1799,76169300342752747478810766),(1800,54408008319310178454085665),(1801,1842030524663947274),(1802,1085497267871031508),(1803,9298275989428407902297),(1804,9298275991627162722397),(1806,50478224155869445255217178),(1809,1134992874514653262),(1811,1080949682677227553),(1814,702614873418506265),(1815,8043618171440365453455),(1816,8855139800492855271457),(1817,6862873421734660751393),(1818,74962256266689966742110352),(1819,8043618171438351753274),(1820,1026944424058912921),(1822,1085492869623152793),(1823,74357461319992921386205318),(1824,609136323207223068872374845608),(1825,8634040080387332194393),(1826,8486484144393913065499),(1827,842273747645841542),(1828,8486466127797655748697),(1831,15436873824),(1832,16913318012),(1834,8892371100401353335003),(1836,1414224295265525810),(1837,12550856851)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53462d804f14c5 0x18c39681510e9e 0x1312045c7710296 0x24ca07dc08700a2) (w 0x36ac06581a781a2 0xe4019845f199e 0x3ec467808b0a6e 0x1cb40a8874f0fee)) (q (w 0x1dc4042808700c6 0x31ec0d380b8871b 0xa5c1c687f11506 0x21c29b80390272) (w 0x21407d88cf0116 0x1cb40a8874f0fee 0x1312031c77100c6 0x1cb43f680510266))) (q (q (w 0x1fa40ad87f302ae 0xa9a031c77100c6 0x35343e34085847e 0x3fa045c063010f) (w 0x25840a6801500a2 0x18c6ef808b18b6 0x258463c87c6802b 0x21c03180150166)) (q (w 0x296c3e3401580c6 0x22e38b8624810f 0x131460783b7183d 0x18c05cc7f70982) (w 0x21c3fc40fb80a2 0x1cb418e8b2f0ad2 0x1fcc0b087e902be 0x18c00a874f01f6)))) (q (q (q (w 0x258c21087f8810f 0x1fb40db80330ae2 0xc7c0df80870ffa 0x1fa4031831d165e) (w 0x1d3c07d87f302c2 0x184c15e40ff802a 0x1fc44b18133804e 0x1ff407f865108fa)) (q (w 0xb245978269010e 0x295c18e831f1002 0x3ec3f981610fd2 0x1d3c03180331006) (w 0x16a42f74015802a 0x21e3068a2e80c7 0x1f1a05cc0510171 0x1c6431040fb817e))) (q (q (w 0x11fc02240ff8d26 0xe8425a404589a6 0x69e2ae89288273 0x32a215ec18b12d6) (w 0x1844654438d8bb6 0x146c5ee8586872f 0x17442db84970b82 0x15740c583970ba6)) (q (w 0x291c4de43b98c12 0x18fc5ab81eb0dce 0x182415e83b90aba 0x244a210cca9057b) (w 0x10842ae857f03d6 0xee430482bd0faa 0x27bc6cf42bd804e 0x2ec2698a8b18a2))))) (q (q (q (q (w 0x624153801d0202 0xa1a153c183049a 0x254c35e870517a2 0x341433a8d9f0d02) (w 0x93400e82a709c6 0x62c57e8965057a 0x9741da85828773 0x6242e683390606)) (q (w 0xed64b2855d0316 0x108641a88a90f15 0xc0c256cae104b9 0xed41ff84011936) (w 0x25942ae83b9034e 0x2b821dcc18b15fa 0x1d40f644b19936 0x2f6c5ba8dc7184a))) (q (q (w 0x60c181825d004e 0x62c57e89650aba 0x69e0d383b90b52 0x1bb42ae89d10605) (w 0xda42c341ed8312 0x233c1fb8a210672 0x1162181c55d0316 0x12c412e43b99406)) (q (w 0x1e441ab43f792ca 0xfdc1de8ac514de 0x15fc6da83b90666 0x69c37681ed0606) (w 0x25942ae818b0312 0x6241758846834f 0x21942798af08607 0x36d465a8ca90a82)))) (q (q (q (w 0x181c3ea81eb13b2 0x157418182bd034e 0xbec0f584ac834f 0xee65a088348667) (w 0x180a0d3c1a7072d 0xce21cbc6050aba 0xbd419943f7893e 0x154a199c18b0aa6)) (q (w 0xa22cc1a70316 0x16c06f817f0096 0xe0c581830312 0xfcc37a834719de) (w 0x12e0c486410dda 0x9741a38003082d 0x12c252839507e2 0x24a465484cb076a))) (q (q (w 0x1cac3ea8db50c0e 0x1f542ee40038aba 0x2594001804b8c86 0x69e0d3833308b2) (w 0x62c02585530005 0x108457183b88007 0xe5c2fe89a48097 0x1f4571898102ca)) (q (w 0x5220b2c0ed12ca 0x59412e43338222 0x28143318333104a 0x20a440f879902f6) (w 0x9d413b826f084e 0x76c0bf803d0096 0xaf4001801d14da 0x9344b281a712e6)))))) (q (q (q (q (q (w 0xf65ba80268007 0x12e4b281a714da 0x43c03280fd0279 0x62c025825d0166) (w 0x25940d38a6d04d2 0x25cc57282e48097 0x9344b28a6d18f2 0x12c0018b35034e)) (q (w 0xe0d3896514da 0x5fc025c259004d 0x29b400180d10196 0x29b42d98965034e) (w 0xe0d3818b12ca 0x97413a8b750f95 0xbec0c585b30842 0xc0d382f514da))) (q (q (w 0x15fc5f880268007 0x56c40740658aba 0x192059c8050ee6 0x26f2032c003049a) (w 0x62c1d280fd922a 0xe2ae800300ca 0x3f2032cc79004d 0x26f207ec55d1702)) (q (w 0x15743ff86e71532 0x157415e891505f6 0x5960f680fd81fa 0x2e7a0bdc7091765) (w 0x181c265817b0316 0x3f417d87d50c86 0xc24013417b8aba 0x105c2658a6f034f)))) (q (q (q (w 0x203c40588e083b7 0x1d442c182e10742 0x2e142f541ed85ee 0x1bec49a84270976) (w 0x1d72137c7230e0a 0x35a41268973054e 0x2af40f68c5104de 0xaf4001818b049a)) (q (w 0x181c0b289650606 0x173420085a90faa 0x5ec32080fd0312 0x7b6201855d05f6) (w 0x35a443b842711c1 0x209413a85830742 0x259415e800303da 0x5ec32085a902ca))) (q (q (w 0x720f6c55d05f6 0x190c12681ed03b6 0x5943ea89650c0e 0x3f40c485cd07e6) (w 0x157417d817b0c82 0xbec3ea860718aa 0x3f607e8ca901fa 0x3f607e86051a39)) (q (w 0x59638885f118a9 0x42439482cf0359 0x21f43c2882f102a 0x76e2b7824082f7) (w 0x2a2a0f6c50b0be1 0xc42137c6070c16 0x15bc1208ce7035a 0xa9e3038a6e84ef))))) (q (q (q (q (w 0xa9c13b856f0a95 0x3f400182bd049a 0x9be137860512ca 0xaf41378a1102f5) (w 0x182c4b280fd0006 0x1ac2137c6070c0a 0x3314227839503d6 0x1d8c2b880270346)) (q (w 0x20bc0bd88af04e6 0xc15e818b0306 0x2454305896501fa 0x1574303860504de) (w 0x17d44644277849a 0x62c5f8856f0346 0x160c13b824d04de 0x9be013855d0afe))) (q (q (w 0x9bc0138ced1379 0x16441242778dce 0xa9e084888280b3 0xb962f688d90621) (w 0x15fc0f58913004d 0x157413b89750faa 0x9d4172427784de 0xa9e153878a85cb)) (q (w 0x17441ca85710345 0x31541728a6e8347 0x15fc28589650006 0x9bc30181eb03ba) (w 0xbee13b855d1952 0x8ac2ac8de30449 0xe3c2cf84ab099e 0x17442db8db5119e)))) (q (q (q (w 0x93417d89150ba6 0xaf42ae818b0312 0xab413b826f01fa 0x206c59e82e4844b) (w 0xbac64580268457 0xc2ae822b05f7 0x2012115c22504de 0x9bc4b2822b05f6)) (q (w 0x68c409422b844a 0x1ffc17dcb5705d6 0x9dc2ae82250456 0xc441d08938844b) (w 0x203c17d82f70b06 0x8ae175855d100a 0x235c1588d9b00b1 0x1b643698c550caa))) (q (q (w 0x259423d822b0972 0x168c10583a10006 0x7742bf850b07e2 0x32a40ec801d121a) (w 0x3f42c1838f0956 0x157437f8985071a 0x9dc11285a9057a 0x7741d6824d04de)) (q (w 0x16a42ae890d1952 0xbee1378277044a 0x233c6f7826910b9 0x1dfc4528db50d22) (w 0x11ec115818b10ee 0xbac2e9855d0dfe 0xe8459442eb930a 0x1e0c43d8db5114a))))))) (q (q (q (q (q (q (w 0x174c5ab82eb0346 0x261423d822b05f6 0x93411285a90dfe 0x3f400182bd0aba) (w 0xe13b826f12ca 0x1574380818b1c29 0x32a2001c2770006 0x62c4a78a0314ca)) (q (w 0x18ec1fe82770ffe 0x157400182c90c7e 0xe3c2c141a384de 0x18ec1fe81a30956) (w 0x9bc00182c90c7e 0xe2ae82bd01fa 0xffc0808adb1b55 0x9446ee824e81fb))) (q (q (w 0x89656b869c8347 0x111a115ce33101d 0x1324277882d0a2e 0x6444158bcb0672) (w 0x9cc58b8a8d01de 0x8441268d9f04aa 0x3d40b08d5e84ab 0x118c1ce885084df)) (q (w 0x10a443b83cb081a 0x1a0435e86c704de 0x66c126867504aa 0x9c28b89b284ab) (w 0x18a42fd42779c9e 0x293c19c827706be 0x10a42168d051112 0x89412a8015083e)))) (q (q (q (w 0x129424c84a70336 0x9de2518ad708f6 0x393c2b58265111d 0x209c19c809f10a2) (w 0xe6441042bd9112 0x2a4425a83cb08c6 0x268c36782bd02c2 0x9dc13786b90d6e)) (q (w 0x1264253819b044a 0x128c56b847b094a 0x20bc50b870c84df 0x20842b5856f1bfa) (w 0x237441583391056 0x28040a2427782c2 0x1cd4571894b021e 0x27c42885711116))) (q (q (w 0x9bc05d8277104e 0x8942718255002a 0x11ec2528499094e 0x44e08984a315ae) (w 0xca46f586311291 0x128c34e882711ba 0x270c4a542258226 0x30f212aca2b029a)) (q (w 0xca44ea426f81be 0x27c0b082778f72 0x44c56b869d044a 0x5845b241138946) (w 0x8946a38826844b 0x30ec41742258d3a 0x20842b8856f105a 0x29bc01487ca857b))))) (q (q (q (q (w 0x1a0c4d1825108ca 0x269435f86b9100a 0xcc69f8a8d01ea 0x29ec0cd83cb057a) (w 0x1cc45b8841f14fe 0x1d4c57b891102a2 0x11ec30d882b0eea 0x894248849f0966)) (q (w 0x1d404440298226 0x1d7c0a9878081eb 0x1dbc0a9874c857b 0xdac670808900ea) (w 0x17dc11282bd1baa 0x126c01482bd129e 0x9a014c113044a 0x3754670836b01ea))) (q (q (w 0x3d624d8089929e 0x31414180ef1349 0x18bc18e40ef8212 0x66c37585e10c8a) (w 0x1e04160881101de 0x11ec0c681870ebe 0x259414780330226 0x22207ac0f50052)) (q (w 0x124424d80f510f2 0x1df40a8875a8113 0x3bc39740f58e6e 0xa3c019819b1642) (w 0x218c37542bd82a2 0x1cec4a782bd0583 0x127c014847b02a2 0xaf6089849101ea)))) (q (q (q (w 0x1e04248849f0581 0xb0615e8b150226 0x1e2c31a85171585 0xbae13482790636) (w 0x1e2c20f85a91781 0x1bdc6c88bd10b22 0x367c340867d0d7a 0x1dcc10886eb05d6)) (q (w 0xb040cd8b21018a 0xa3c01982bd162a 0x124404480f50052 0xd5c04840898226) (w 0x1d7c0a181371a6e 0x22624f849b0112 0x389a09bc2f10639 0x4dc7088035142e))) (q (q (w 0xcbc19681550f02 0xaf6014811312ca 0x37c0a6807500b9 0x20c0de831e8583) (w 0x52c02381371c22 0x18c416086cd00da 0x367a0dec15512ca 0x1afc34182c1960e)) (q (w 0x373c062877317a2 0x1df40de819b1642 0x5543c082bd12d6 0x44c044828f0066) (w 0x256c42841bd8052 0xbae01a83bb057b 0x125c17581371b6d 0x3bc43b849512d6)))))) (q (q (q (q (q (w 0x11ec0cd8b21101e 0xa44b2828f0066 0x2240de877f1112 0x27f44a540ef8226) (w 0x29c209bc63113c6 0xeb42cb86e709f2 0x279c054807503aa 0x9bc4a58149029a)) (q (w 0x4de09b863112ca 0x52c02781fb00b9 0x6f4077813700da 0x13e01481130112) (w 0x1b2418e86550b01 0x3be1e58bed0212 0xd449a8d050271 0x297c708868b19ba))) (q (q (w 0xa3c01982c905e2 0x41c6f0805c806b 0x125424b831d006a 0x2c843a880ef0eb6) (w 0x1d743a482610336 0xcc23d8965009e 0xa40898089051e 0x1d740a8877e8053)) (q (w 0x2240148dbb0e72 0xa5c3d540298226 0xa418f861b053a 0x35040ac8cfc806b) (w 0xbd41788537009f 0x97401a80290636 0x1dcc0ac872e80bb 0xa5c4b2804e8113)))) (q (q (q (w 0x97401a805d053a 0xf2c0cd40358052 0x1b1c3228bed0bc2 0x424158868b0dd6) (w 0x380467e88110422 0xc7429b82c90c5e 0xcc49f896508f6 0xa401a8491051e)) (q (w 0xa430d8965040e 0x6d45a5814a8067 0x17609187b5181a 0xfdc48f82ed02f9) (w 0x33f2077c49b030e 0x44e6468d4102ae 0x48c64a822900b9 0xa4305897d01de))) (q (q (w 0x1760198113006a 0x158409bc9c7004d 0x6d631e80268273 0x5220dec2fd0271) (w 0x3bc0eac0cb137e 0xa8c2e681b5037a 0xdc387805d036e 0x61c1fb84530662)) (q (w 0xd424d80290226 0x324c19540378066 0x158409c805d834a 0x2160c08185010a) (w 0x4e40c0818500b9 0x21408282450ac2 0x41202ec181030a 0x2160c282430492))))) (q (q (q (q (w 0x34c065833100b9 0xd9c08180d1010a 0x6341fb8453123e 0xd401b849b0066) (w 0x33ec198896f0052 0xd9c08180d1010a 0xfdc229891f06ca 0xd401b849b031a)) (q (w 0x7540bf40338052 0x1417640378312 0x174025803680bb 0xfdc229891f06ce) (w 0xa401981890316 0x1e2a019c0350936 0x252a01ac74502ae 0xde03b80791a4a))) (q (q (w 0x1ef202ec23b044d 0x15ac3c340858b56 0x2e2c5ea40ef8ef2 0x1b14360895d0d9e) (w 0xe742e3857c8207 0xf2c08184630732 0x44e32b8b7a820b 0xc0209cc4cb0a7d)) (q (w 0x48c3da41858422 0x1c0d08c96830f 0x5ac4a4418b800a 0x252c0b1894882d7) (w 0x40c232418d801e 0x31c09f41038796 0x1be42068de50192 0x1a241b9839d0d7a)))) (q (q (q (w 0xf2c15a8a450d16 0x1fd437d413f8422 0x205c60e8786834b 0x6f60ba8c9c836b) (w 0x7561d6842718a9 0x6e2103cd0f10a1 0xec6698069065a 0xee61281fd10d2)) (q (w 0x224a0dcc51d0549 0x36847204227939a 0x8a666d82930512 0x47c60d81f70f49) (w 0x22742b78dac8487 0x5bc12182e70493 0xada151c60b030e 0x5bc270811f1826))) (q (q (w 0x13ec15181cf1af6 0x182c0c381970342 0x1f743b642a39a92 0xbae3058187023e) (w 0x5cc0ba8c7509e9 0x61c0e78c2705d6 0x1a7a175cd490c16 0xb9c30582c30436)) (q (w 0xb9e08f869e8587 0x16720e6c0790399 0x132c44e82ed8cca 0x15bc1768dac85e3) (w 0xb9c26582c305e2 0x3524305818700f2 0xb0e13a8310830f 0xa8c175818703f9)))))))) (q (q (q (q (q (q (q (w 0x32c20c3c0271306 0x34f418e8d731b32 0xbae6cc859c8547 0x27b2176c56b1bb5) (w 0xa8e16e82a305d6 0xa8a16ec5671139 0x30c2151c31d030e 0x132c64e864305ce)) (q (w 0x1dc03c81f9039e 0xbc62d58a0685d7 0x235c2ce846d19be 0x9d418782f58d2a) (w 0x34f4026813a85f7 0x26c2fb87c1013e 0xb0a04fc14912fa 0xbec104809f05ea))) (q (q (w 0x11840e68a6f04ea 0x7c64e85d5017e 0x7e40e782b90996 0xa8c0c382eb0592) (w 0x27e03a807700f2 0x11bc69e82df00a9 0xb746ed41cd8aca 0x7341738c911826)) (q (w 0xb1427a82e6839b 0x13ec27b81cd18b2 0x65c03b80790c86 0x86c0b741cd83ee) (w 0x1e46b582e7057e 0x1672104c1f700ee 0x86e11f82471be2 0x2e8a02ac46f00a9)))) (q (q (q (w 0x8fe23682570902 0x263c2f683711595 0x1c7436088d708c6 0x142c11f868d0e2e) (w 0x134c6f385ab0796 0xb24537859d08da 0x31d402a821b08c2 0xadc10482df0476)) (q (w 0x7dc00e81cd19b6 0x61c04f8197033e 0x309c62440558546 0x52c08f81230572) (w 0x48e0cb81fc813f 0x30142708d7b164d 0x7360918dad09ba 0x134a0fbc2e70295))) (q (q (w 0x163410583cb130e 0xd540d942098b1e 0x1c14187898f0bde 0x82437e87230d32) (w 0x15cc537854d0a4e 0x315423685ab0b3a 0x86e2b7854b0f3e 0x8ee630850b1921)) (q (w 0x16742b7854b0436 0x86e62a846d0b56 0x11b42ce823b18a9 0x107c26081d48477) (w 0x91e62a85ab0bde 0x7940c7869b0a9d 0x1a64391830f0412 0xe1412387110e0a))))) (q (q (q (q (w 0x16ac2ce857308f6 0x10ac0d9420998aa 0xc3c2f785ed03ca 0x1c8438e869911ae) (w 0x284411d82090d1a 0x16ac10d87fb0f66 0x16742368a6f0ae6 0x79611784e518aa)) (q (w 0x74c1218c2702dd 0x73e30a81cf11da 0x73c00e81e50399 0x185c4f041cd813e) (w 0x26ec2b78b2c83a7 0x1ce0e78a6f00e6 0x73e2ce86650491 0x15404f80730399))) (q (q (w 0x2c72039c1870546 0x27e2ea8b6315fe 0x7f40d08c7f03ed 0x15601380551492) (w 0x18b40fd838b0075 0xee03a8a5b184a 0x20242b58915102d 0x1a34312881b0a92)) (q (w 0x253471b880505b6 0x181c40e861318f2 0x14dc54a8810830f 0x1194363871f030e) (w 0x20741e5894d1c6e 0x41c3038613101a 0xa846ad418798f2 0x73629b831f052e)))) (q (q (q (w 0x1f1467e8abb1c01 0x73418f8297051a 0x73629b86070c26 0x2e340888ddf1c7d) (w 0x61c63c8643039a 0x61e02a802f004e 0x73616d8a75106d 0x79662a8abf0b39)) (q (w 0x228201cc039137d 0x23d20fbca771a7a 0x2e62104c2c3126e 0x24dc18a421b8886) (w 0x9d421385768477 0x3a607489068487 0x2012123c1f70eb1 0x16920e6c1cd05b6))) (q (q (w 0x29e212bc60d099e 0x2bec638428d83ee 0x2e544b142a383ee 0x7dc19c42b9837e) (w 0xb160fb88ea857f 0x280a16ec1f714f5 0x7dc53f42df83ee 0xbae0fb8ac485cf)) (q (w 0x2a006c1f70019 0x7dc003400b83ee 0xbd60fb871a800f 0x10ea17dc1f70b81) (w 0x7dc5db430183ee 0xc260fb848a8607 0x1bba187c1f715e9 0x7dc1a1432b83ee)))))) (q (q (q (q (q (w 0xce60fb844e865b 0x2e7a1a1c1f71841 0x7dc670434783ee 0xd5e0fb84be86ab) (w 0x21321afc1f718e1 0x7dc3f7436583ee 0xdae0fb8cb286cf 0x395212fc1f704bd)) (q (w 0x7dc25e437183ee 0xdb60fb836c871b 0x2a0a1cbc1f717f1 0x7dc6bc439d83ee) (w 0xeee0fb8c0e876b 0x285a1f8c1f718f9 0x7dc6d443f383ee 0xff60fb8c0487ef))) (q (q (w 0x375214fc1f7053d 0x7dc6ac43ff83ee 0x10860fb8afc881b 0x1aa21eac1f707a9) (w 0x7dc170443b83ee 0x113e0fb8d2885c3 0xa12229c1f70ef5 0x7dc15b428583ee)) (q (w 0x11660fb8d26856f 0x1712237c1f70ce1 0x7dc534448b83ee 0x125e0fb8626892b) (w 0x1f8a24dc1f711e5 0x7dc4d4449f83ee 0x12ae0fb8598894b 0x30e2256c1f716e5)))) (q (q (q (w 0x7dc0e244b183ee 0x123e0fb848e838b 0xeca13dc1f704f5 0x7dc22543b383ee) (w 0x12d60fb8e3c8897 0x162225ec1f70aa5 0x7dc4ac44bf83ee 0xae0fb802a899f)) (q (w 0x5a026c1f70099 0x7dc1d2401783ee 0x13860fb8546874b 0xd12277c1f71c71) (w 0x7dc51e434583ee 0x1fe0fb807e89e7 0x62a27bc1f714e5 0x314622418b83ee))) (q (q (w 0xc7c679835e83ef 0x146e57d8517952a 0x168a293c5c90cd1 0xc9c60b425784ae) (w 0x15bc41c453f864a 0x64e0d781928a83 0x151e29b8a930545 0xb8e17183e9053d)) (q (w 0xfa616182c90749 0xb241a385bf05c9 0x15fc1d28baf0a16 0xc9c529454b8aa2) (w 0x1b744214327864a 0x11ec5f6454d8a82 0x12c42608777107a 0x21222a7c32505c2))))) (q (q (q (q (w 0x153c41f842713b6 0x2ab420f80c50eaa 0x1af41928321080e 0x153419386fb0d8e) (w 0x153c491883a8a9f 0x130420f83e28a9f 0x11ec23e883f0612 0x184c425883d08c6)) (q (w 0x1af4363854f0c0e 0xc9419183270df6 0xc9e2a685411086 0x15441818a210f11) (w 0x1ae437b853f1096 0xc94190841f080e 0x20fa1f1c83b1092 0x12441f4877702b6))) (q (q (w 0x1afc41e8699066e 0xc8c1908407043e 0x20ec4748849064a 0x15344918b21103e) (w 0x210c19388070c2a 0x20fa10fc47b0a82 0x18a015c4270056 0x87c35b8ba50e0a)) (q (w 0x207c13a802b080e 0x212419283211642 0x1534491883b11d2 0x210c19388070c2a) (w 0x118c41e402b8a82 0x20fc260847b0962 0x1af43638407084e 0x14fc04286fb0eaa)))) (q (q (q (w 0x20ec1f1802b1096 0x185447489231092 0xc8c1908327100e 0x15342a08843064a) (w 0xac2b888408057 0x15c441c402b9072 0x15ac41c40639082 0xae0158845043f)) (q (w 0xc9419188fb08d1 0x124411983568643 0x20644214233865e 0xc962a088428647) (w 0xac3f5856f0645 0x2cdc15d43239072 0x1e4650868e864f 0xac3f5832100ee))) (q (q (w 0x14fc37d86c70f9a 0x184c19243218646 0x67c2f18321107a 0xc8601587eb0f9a) (w 0xc8442587df0649 0x212403185e30c8a 0x25ba190c02b0fd6 0xc8c3ef84cb18ca)) (q (w 0x1fac2ec8645033e 0x2112192c7cd0056 0x210c2658c650ace 0x1f340cf85d90646) (w 0x85219bc02b0fd6 0x35bc288823d1b42 0xcdc10f884518ca 0xc842ec8323064a))))))) (q (q (q (q (q (q (w 0x1f3401587eb033e 0x37ac4a4402b80c6 0x160a031c9f31c16 0x37c4a3421587e6) (w 0x7ac1b5421f81ca 0xc8e0c184188643 0x1162192caaf05b9 0x54c3944337822a)) (q (w 0xcde309833687c7 0x12445ec838d0981 0x2f24435438d8c12 0x2afc67786f087e7) (w 0x10a621484ba8833 0x116624482d71b29 0x375a234c02b151d 0x23d4447453f9b5e))) (q (q (w 0x2322a0c47b0922 0x1b74458408d8bb6 0x183c42d89e10ae2 0xf761ee81210012) (w 0x216c55c851f1199 0x1461f899e8a3f 0xcfc55c454d8012 0x154e3f088c28a9f)) (q (w 0x24013876d03a5 0x2944cf41d38242 0x23320e9c54d03a6 0xd14437454d90ea) (w 0x233400480bb08b6 0x264439445598b3a 0x21c401485408ac3 0x29406f847510de)))) (q (q (q (w 0x254c49a8705133e 0x156413c8d9f0d02 0x205c1ee81210eca 0x230c3fe861303a6) (w 0x23342ce851f0f1e 0x1532052c12112f2 0x74e0658979014e 0x23342ce846f0119)) (q (w 0x23bc462888f0982 0x29443f847b0902 0xf764bc810f0f0e 0x164c3ef84c909f1) (w 0x1b144c986f9118a 0x4fc5d583cb0382 0x84442d887f0f6e 0x178410d413f8056))) (q (q (w 0x15c4046813f10de 0x24466859d170e 0x246440b80a9020e 0x43c3c380a5000a) (w 0xf740e987fd12f2 0xd8420a408d90b6 0x16e221893100b6 0x107c14582a10201)) (q (w 0x233447c859c827f 0x100c09f810306c3 0x216c447810710fe 0x4fe05283608207) (w 0x23140ac84591185 0x1f7c3a0841f0892 0x9c2f08d4f082e 0x21bc09f88cd0b3a))))) (q (q (q (q (w 0x2a404e80cb0206 0x2940028919102e 0xf744bc810f0f0e 0x12e2081c08d111e) (w 0x1b1c49a86390732 0xd8409fca5f0d16 0x40c418866d189a 0xf74046888f10b6)) (q (w 0x205c3c381d30ffa 0x25e40838919021e 0x236052887f000a 0x1672081c19f125d) (w 0xd8646681d38dba 0x231423e810510b5 0x21bc43f8dfd15ae 0x292c00f43dd9ada))) (q (q (w 0x1b3c05d845b0e46 0x37841bf84290c66 0xf2c3b288cd004e 0x43c1ee886f0966) (w 0x29443f808d06c2 0x231425181f087bb 0x21bc2f48085153a 0xe3c23841f18eca)) (q (w 0x17545c98d0b09da 0x26c0f888c306ce 0x24466859d0292 0x223c0878bc70ffa) (w 0x29443f83cb07ba 0x238c046836110de 0x28433b409b821e 0x396c29841f191c6)))) (q (q (q (w 0xf2c4478823036a 0x544052887f10de 0x1e1c04687650e82 0x1f7c4fb8262871f) (w 0x23444e985e30c2a 0x656147821d032a 0x424466826700f5 0x53c0ca88170cda)) (q (w 0x1414780dd1062 0x544052887f0012 0x1e1c04687650e82 0x15820cac09b03e2) (w 0x1aac260421d84e6 0xa0c340847b0d7a 0x1192131c3cb1b3e 0x1af4363861f1502))) (q (q (w 0x230c1648a5f0d16 0x98c13482790636 0x544084821d1062 0x8761e587fd0e82) (w 0x524051854f10b5 0x65422d821d102e 0x26c3c381f1071e 0x2343b2836110de)) (q (w 0x872051c0a510fe 0x1ff20cac24d018a 0x246440b81950a9a 0xe3c05180a1014e) (w 0x21bc04d878703e2 0x1d94052887f000a 0x1532002c361011a 0x26e00280df193e)))))) (q (q (q (q (q (w 0x230c1968abb1189 0x2a9c20b8ab30872 0xca40a487870152 0x37c1b080a510fe) (w 0x205c46685e10b3a 0x1ff4002800912e2 0x4fa051c0270136 0x38c4083819594a2)) (q (w 0xca40a4878711de 0xd8404680a510fe 0x17842ce885b01be 0x244b88817119a) (w 0x9c04d87fd000a 0x652002c0a3111e 0x21fc3c388ef0212 0x24e4599408d902e))) (q (q (w 0x9cc1f1409b88fa 0x656600844e8147 0x20f8c02b0c95 0xac4bb40018056) (w 0x98e01586a4843b 0x84a141c02b0c8d 0xac5b542138056 0xe3e0158dd28637)) (q (w 0xba2085c02b0215 0xac53542e98056 0xa0e14182d88057 0x319216cc97b004d) (w 0x12cc4e443dd8baa 0x100e30988a287c7 0xd6a20ac5d50955 0x1754171435b8bba)))) (q (q (q (w 0x18e147806285c7 0x112a238c28f1235 0x241a244ab89c2 0x40e2ef8102868b) (w 0x1422155c28f0555 0x177427844e18c0e 0x8a62ec822889db 0x26f2278cc871add)) (q (w 0x25ec03941cf839e 0x1426147898c80e7 0x27a228fc9b5004d 0x2b6c08044898912) (w 0x4061f783f5141a 0x9a11ec19f0479 0x1e4013419d833a 0xfd62b588c487df))) (q (q (w 0x12ea298cc4308d9 0x1f469881630476 0x14442ea841880fb 0x139c4728e508477) (w 0x15062488a4c8833 0xac2011c023004d 0xc4a020c2af0082 0x79c31241ad835a)) (q (w 0x57c3b041e785aa 0x9e43ab42d58e7a 0x14d4616431390be 0xaa40df8c191712) (w 0x1d842f0831f152a 0x15bc2b880270ec6 0x16140df82a88a9b 0x1cca2a7c31f152a))))) (q (q (q (q (w 0x2a546a0455980ea 0x15c416a819715f6 0x12cc08d8dbb0e66 0x52a2b3c15f01da) (w 0x2a543ce8c250716 0xfc20fdc07503f6 0x584537879d14b6 0x234c151456980ea)) (q (w 0x159c0b081fb0ad2 0x1e1401d814a83f7 0x15bc2b881fb0f06 0x159c03a815501da) (w 0x51409a831c83f7 0x1d400c80210106 0x6dc14f82a88033 0x64434831f152a))) (q (q (w 0x38b44108075051e 0x584076856703f6 0x26540af87328033 0xca470640838032) (w 0xd7c03c8cbb07c2 0xb8c2a78a9503fa 0x1cfc16a87411ade 0x20c2b785710ad6)) (q (w 0x265408d8dbb051e 0x57c07684b30032 0x2a546d34019804e 0x9c3b0812315f6) (w 0x9a041c7570ae2 0x20e04181238a8e 0x4d63d0856b0d59 0x3cc15441459bbe)))) (q (q (q (w 0xb8c18f8a950a9a 0x15c401387630ec2 0x36943ab87650ade 0x3ce14780190246) (w 0x17b20afc56b0e65 0x8443e8858f1412 0x1cda0fdc4c9099a 0x8446378c690c26)) (q (w 0x7ee3a381dd03f6 0x9c2b7855913fd 0x1c9c3a281fb0e7e 0x7cc5a1850b12ca) (w 0x9a0fdc31d03d6 0x17b438882a3866a 0x2e8c3c281dd0b56 0x7ec0ac878b0f1a))) (q (q (w 0xb240f981eb1396 0x2c8c18e850b0112 0xa8402789651686 0xa3c00a8269052e) (w 0xc7c0798dbb0a6e 0x13c0af8740809f 0x57c0ac80ee82bf 0x3a027c0f3009e)) (q (w 0x9746a68c791bbe 0x13c00c869d004e 0x31e45bc40f38966 0x9743e58d4d02bf) (w 0x25246a687ca83bb 0x58c0ee80d10196 0x13c34e825d01e6 0x353a079c0190966))))))))) (q (q (q (q (q (q (q (q (w 0x31220eec0270196 0x1a720f9c02700ea 0x3cc2598019007a 0xb562138b9683f7) (w 0x2eaa2a6c47d0d75 0x23822b3c2b31282 0x223c13c87e10032 0x15a63fe88c30eca)) (q (w 0x15a440b839b09ad 0x135e2f480ed10b6 0x285440485a70bdd 0x9e42f484d70ad6) (w 0x2e3c2f844d7818a 0x1adc341870503ee 0x2c6c19d840b0d7e 0x9e406283cd0996))) (q (q (w 0x191428d80da8ad3 0x265c2f480ed12f6 0x36e1478569003a 0x154a1a2c0df0689) (w 0x163a2a9ca150ad6 0xc0459244e989d2 0x15ac43f45699692 0x15ac430457d909e)) (q (w 0x15c468c4581918a 0x26da2c2c9b71ca2 0x16262be847d07ea 0xb0a1f6c3ed188d) (w 0x93a2c6ca5f121e 0xc640fc82690322 0x297c15a82c90382 0xc6610886810d16)))) (q (q (q (w 0x206c70389cf0ea1 0xbe41a3834c8b27 0x167e68180268b33 0x19da2d1c90b004d) (w 0x32ec01345a58176 0x9861308dba8b67 0x641308231009d 0x9860a1875c8463)) (q (w 0x4444a583ef04a9 0x95611882770652 0x9540a487b904dd 0x18b41d642558462) (w 0x1dfc0a88739004e 0x16de118826104aa 0x1ce42db826f0ced 0x98412a877f02a2))) (q (q (w 0xe5c19242558462 0x5443b9426f87fe 0xed405b43258e5e 0x5443c343978872) (w 0x5443c643ff8e82 0x5443a245b78e8e 0x150c59345bf8f16 0x5c43d0818102fa)) (q (w 0xe441c4812902ea 0xca421f82dd095a 0x4d21c4cafb1a9a 0x131424e82df0252) (w 0xca46a683890982 0x1d9c2dc82388713 0x5c01485090bae 0x1314013897b0712))))) (q (q (q (q (w 0x2a8a014c2550982 0xffc0ec80f51576 0x130c2a785b709ee 0x16fc4bd8325032a) (w 0xa3c00a83890882 0x9c014823104c2 0xcb42ee40f584aa 0x110421f84390fbe)) (q (w 0x3d41d885090b3a 0xe24014844105ba 0xa6013897b04aa 0x1d4146826f1c1d) (w 0x25ec014831f063a 0x1302014c255004e 0x5e22184c5002e 0x9a07ac35f004d))) (q (q (w 0x28743734185830a 0x14dc00641959552 0x36e41c68a1e8463 0x31e41188123025a) (w 0x1cac013897b12ca 0x24fc49389250092 0xa406a86770052 0x98606a867684ab)) (q (w 0x252a137c3ef1249 0x24940248231009e 0x9bc1308017124e 0x33fc18e40178052) (w 0x137c12b84fd00f6 0xc7c20e844907f2 0x5fc1ed80a708e6 0x124130826f002e)))) (q (q (q (w 0x177412a8927124a 0x5e54a802901aa 0x5c4027c1f9004d 0x1ee147829d0356) (w 0x3418e81eb009d 0x1242f081ab00f6 0xc7c14e8927124a 0x1ee014828f152a)) (q (w 0x6444cc80891959 0x7ac01386e903f2 0x279c13481070592 0x2a5418f829d001a) (w 0x86c1478015002e 0x377c03d89270152 0x17ba0d5c31d0052 0x252c20f8b1f13f2))) (q (q (w 0x7ae06a821b082e 0xf9419786770201 0x12406a87a703d6 0x4544f841018b56) (w 0xc741648101024e 0x6ac4a386d702fe 0xc7c13482a100f6 0xa449389250092)) (q (w 0x24941f7801704aa 0xfbc0a640178052 0x1dd203dc0e50053 0x3962fb873102a2) (w 0x13020d5c1fd004d 0x24720f5c49300fe 0x123413d83550bee 0x5c2608a9b098a)))))) (q (q (q (q (q (w 0xde42fb894883f3 0x10e416e84f7081a 0x7ac4fe807b03f2 0x5c0a480d501ce) (w 0x8c6575800e83f3 0x290c366815702a6 0x5c0fc8125022a 0x4d20fcc9fd00f6)) (q (w 0x1ec09284110612 0x9560fc83d713fa 0x1ec36681530469 0x278c2fb423593fa) (w 0x1cc211ac235124e 0x249c0a1815113c6 0x5c11a87751292 0x12b20a8c9fd00f6))) (q (q (w 0x249c2498a9f09e6 0x7e41e8825502a2 0x58c0b0823082a3 0x1ec00b894b1292) (w 0x7e63dc815113fa 0x51c036816b1295 0x7e4112825d01aa 0x5444fe807b002e)) (q (w 0x4540b58a1e828f 0x27f40a88147024a 0x9720a3c07b002e 0x54600b822504c2) (w 0xdc013416b84ee 0x5c0a68329006f 0xf8c3cd41f982a2 0x5ac0fc801701aa)))) (q (q (q (w 0x6320b5c1510f72 0x1ee400b807b0652 0x50a0a8c15102d6 0x574402416b81ca) (w 0x17c1cb418d8e5e 0x252202fc4430222 0x110c030805f116a 0x5c2508329098e)) (q (w 0x394030405f80f6 0x5aa030c0170886 0x184262416b802e 0x18402f844e80c3) (w 0x249c01c892480bf 0x5740a18c4f0886 0x2524007818102fa 0x1ee4194807b002e))) (q (q (w 0x27402d400f80be 0x524024812d0152 0x3c0b580d5124a 0x3e0a8814700f6) (w 0x19dc03d80df03e5 0x26ac0134017801e 0x1ab2007c00f002e 0x1bc0134017800a)) (q (w 0x16e2b580168073 0x3a02fc7b5004d 0x37ac0f9400f85b2 0x2272030c6310652) (w 0x32c5bf406f8a6e 0x43c36d409d8292 0x27659a809d0222 0x2c44257815b0f0a))))) (q (q (q (q (w 0x1ba0a1c4b3105e 0x1be0a182f305de 0x22720a3c143062e 0x255c0a3829715f6) (w 0x1d8a037c14300de 0x3da00cc06f0032 0x1b40a5814d008e 0x1d8c0ac873f0286)) (q (w 0x11e00c878502aa 0x2cd402381dd0db5 0x56439f81550ec6 0x4b200cc0190f0a) (w 0x353c25289050196 0x2744af80271bc2 0x24fc001889c808f 0x1b629b828f0ff6))) (q (q (w 0x1e1413482d70669 0x12ec2a3831f0db2 0x26f41d580271102 0xa3c3fd801910b2) (w 0xdb2037c0470e7e 0x296414b86db00ee 0x9c29b8547063e 0xaca037c2ad00de)) (q (w 0xb5c084809d8a56 0x1c6401385470f0a 0x1b6436886610caa 0x31ec43e8de9046e) (w 0x1cfc00c857300de 0x2dbc03688bf008e 0x1754496886c808f 0x2a436d406d8bc2)))) (q (q (q (w 0x2e64493812b0092 0x22f2037c92501aa 0x1bc436842708ae 0x11c4de841f00da) (w 0x25f447f86da808f 0x11e023881500ca 0x1b64c18bf3117d 0xba4205834f0975)) (q (w 0x2702037c485071e 0x37c20b40f78b56 0x27ac689412b87b2 0x1d8c21a88bd0966) (w 0x1eb40fe4143808e 0x357436d4025804a 0x175c0a180250256 0x107c6898435117a))) (q (q (w 0x9602387630966 0x144455f81390c1d 0x15c445c88af0c8a 0x10a2095c8590ad6) (w 0x1f944574139926a 0x4ae09585d50287 0x2dbc4bf8b431921 0x4ae09589eb0c12)) (q (w 0x199c4de85e101b5 0x1d8c09588bd004a 0x51e14787fb008e 0x25a43418d9f1029) (w 0x2142d486bf117e 0x31413c87bd169a 0xa3c3fd80470ec6 0x2be458086da810b))))))) (q (q (q (q (q (q (w 0x21b46ae80850786 0x220406d8643028e 0x1d8c012812b117a 0x21614787fb008e) (w 0x12dc4e0858b0d9d 0x64440808508f6 0x4ac45e8279004a 0x1d8c0a3886d018a)) (q (w 0x50c14787fb008e 0x12dc33d81f6804b 0x146c0e480450322 0x158a042cb210006) (w 0x22fc0ef80db8a16 0x21f42f48279010a 0x21b4012856b1172 0xa3c3fd80470ec6))) (q (q (w 0x236c3c240858032 0xe842a488150a36 0x37b40f2891517e6 0x22bc45c8085117a) (w 0x216400c85710ad6 0x22f42858636810b 0x1cac1ad88bf03be 0x42425b89350632)) (q (w 0xa3c3fd8785008a 0x205443e80470ec6 0x2144de85e100da 0x6442c856b1172) (w 0x1784036851b004a 0x21642b588b9137a 0x7bc6624045810a 0x2ffc1ad88c70afe)))) (q (q (q (w 0x28c4322806d0c32 0x22f42eb828f16a2 0x344c3b184350b3a 0x94022841f008e) (w 0xfca012c0270966 0x71c01340458ae2 0x315436e8118808f 0x2161688bd680db)) (q (w 0x1a02095c43d17a1 0x15b46cf839b0272 0x50e0cf80268273 0x9a0a3c9af046d) (w 0x65c01341519492 0x20342a6881c82ab 0x56e0c8825282b3 0x9a0b5c3ed004d))) (q (q (w 0x2e5c43d419798be 0x56440741c78ae2 0x96012888c82b3 0x7766d6841505d9) (w 0x9c0f2c28f0645 0x7e60f8866e83df 0x367c0d8c30b0361 0x137415b8c568463)) (q (w 0x95602987e8846b 0x21fa12bc5791af9 0x8c45b4426f8486 0x8c634c86830caa) (w 0x20244058b971039 0x327213bc02f101a 0x1c43fe4007800e 0x9ee14a842480e3))))) (q (q (q (q (w 0x217a146c6d511e9 0x68a14bccf111ea 0x347c453429d8b6a 0x99e1338026855b) (w 0x297a16ec19f03f9 0x20d440088cb05a2 0xbce168858c85db 0x181c46083030841)) (q (w 0x1fb451388608617 0xc5e410880910be 0x1daa16ec2dd004d 0x121425c431985c2) (w 0x95c01343258746 0xcb6483802684af 0x29343ed8a1d1b6d 0x23d414b88c2869f))) (q (q (w 0xba6174802a852f 0xaa12bc4cb04ad 0xc945738263085e 0x67c29f8d008057) (w 0xc420cfc0270bc6 0x41c17943559362 0x78e0f187f886b7 0x1ac074c5e501d1)) (q (w 0xdb4371831686db 0x9d42138699005e 0x1a344f48d950e42 0xb4408c85ab004e) (w 0x1d8218bc4e71ca2 0xbf21b6c78305c2 0x8cc2a0826d1952 0x3fe07f83108467)))) (q (q (q (w 0xd4418d426d8a92 0x272c2a58bc485fb 0xde60018551074a 0xe3626d84d90c41) (w 0xd5e375870106ad 0xb7c187836904bd 0x97e2a8870106ae 0x9c3ef84cb122d)) (q (w 0x85e1448216861f 0xa2624d844505e9 0x15a418085cf082d 0x111458e42f59692) (w 0x225c17488b686af 0x1764149855685d3 0x24542ae84fe86d3 0x14741be82a50536))) (q (q (w 0xa9628885d500a2 0x9a42d4826d1229 0x200c1be8b2505a2 0x2b7c520426d80a2) (w 0x2dc41ce438f8aa2 0x14bc3bc43918982 0x8dc1d4439790b2 0x24fc1af43a38976)) (q (w 0x9a1d4c53712ca 0x1c9442f43d193fe 0xac0c78c8087af 0x133c184402b8dc2) (w 0x22142d5888287b3 0xc4c06d43db8b1e 0xe5a06dc1df0eae 0x77e38c89a30d0e)))))) (q (q (q (q (q (w 0x9a1cbc42b0635 0x12044c942e385c6 0xecc228839c87c7 0x2a7c1e043918722) (w 0x64446439d8986 0x36540a088de8033 0x7142ca838e8283 0x16f432283a5042a)) (q (w 0x13ac0bc41c58aa2 0x1d5c18983d70be2 0x142210ac11910ae 0x21821c8c4bf0722) (w 0xe5a0efc84f03be 0x80c1af43978846 0x2d44207831f152a 0xe1c0f482fc8407))) (q (q (w 0x4c425b84b91816 0xf2432f89350e2e 0x1bcc4c9868b0d0a 0x204c3c18cb91c8a) (w 0x343a098c87b08fa 0x343c06887a118f6 0xba0f4c45f13ca 0xc10142fd9732)) (q (w 0xc1432481708407 0xc7c54a831d196e 0xc1614783cf03ca 0xa7e0f2829f063d) (w 0x27f42f34387804e 0x80c0138305053e 0xa3c30988cd0c8a 0x28ec4e243058dce)))) (q (q (q (w 0xf2662180268767 0x32dc4f8832902e1 0x794094831f063a 0x138414780271886) (w 0xb2408941298dce 0x9c14f831d0232 0x139c72880950b0a 0x4a401786e709c2)) (q (w 0x44e18288cd1c9e 0x2d1463b81210269 0xa2a094c0270292 0xea0f4c1e90ad6) (w 0xf0c1bf84750752 0x100c0f484090976 0x1af449a829708f6 0x4a405d82c10d02))) (q (q (w 0x165c01789df004e 0xa2e089878f0c26 0xa7e63d8da50149 0x31e407784590ed5) (w 0x135c14f81350c92 0xbc01381e91432 0x277c01383e71aba 0x44c3c7828f0516)) (q (w 0x2f8c4b641e9857a 0x28741018df509ba 0xdec23b42038006 0x263098009024a) (w 0x4960b8816f009d 0x282a145c42708b1 0x1c0c15c83e114b6 0x13c418f8a9506be))))) (q (q (q (q (w 0x184c0f48203004e 0x2b5c3bc41e98226 0x15ac42f8427183a 0x20a14fc3cb000a) (w 0x2ec1bf812d0c66 0x1e463b89950296 0x9c2be81350342 0xecc27d89c68107)) (q (w 0x15f4013829f0106 0x277c01786070fbe 0xa7e15e85971726 0x217a00dc01b1455) (w 0x15ac07788611576 0x14c2160c0050652 0x64407781071336 0x271c6a6866b0176))) (q (q (w 0x9c1608135168a 0x6c2be89df0422 0x7a4089829f0bc2 0x109c1d183f4860b) (w 0x89e14b89b7044e 0x1c8c2be855318a1 0xbc13b82270d9e 0x44c0f4829f060a)) (q (w 0x1bcc47383ae844f 0x53443087790ab2 0x1419480df0ad6 0x269c09a4297804e) (w 0x16241088027052e 0xa5e00d857d13be 0x343c4c98ddf0ef1 0x15ac3cf88610426)))) (q (q (q (w 0x61a109c3cb000a 0x3174335807713fe 0x9c1098083168a 0x15f44ef85890422) (w 0x17544ed8297005e 0x1394292828f044e 0xaf408981e9053e 0x8446f283da8107)) (q (w 0x107c4828a7c830f 0x50449380d50a8e 0x11f42d580270b26 0x84e406881d1036) (w 0x275c3be82d7146d 0x1e9c0a48329020e 0x89e44188851896 0x1e3418e82c9027d))) (q (q (w 0x251c0a48329020e 0xaa09fc861043e 0x24ac3bc83731c26 0x119c0f382ad0f16) (w 0x1c6446b86f3056a 0x1b4436986550d82 0x4fc25b86d90d9e 0x105c20f89d70422)) (q (w 0x37c0a481070152 0x84411381250652 0x9c6a685088057 0x84c0158b4501aa) (w 0x139429285e10036 0x7a404181130406 0x151c5ba8a888037 0x61c26486650552)))))))) (q (q (q (q (q (q (w 0xb2419a86d90dfa 0xc7c54a831d04d2 0x6c0178277004e 0x20c10181e9051e) (w 0xa645de401b8226 0x33742888b43082a 0xca4017402b8baa 0x35343ae894b157a)) (q (w 0x1dfc0138b010a8e 0x225444985ab1576 0xac00d880f10ee 0x44c0f480830406) (w 0x20e6ae80268037 0x9a06fc01b0b39 0x32dc18f41138a2e 0x7a6013813f851e))) (q (q (w 0x4fc54a83210639 0x3374113c0270427 0x2aec63d84d284ef 0x14243bc812508da) (w 0x145c28d82590006 0x15bc0138c551602 0x944de802b1516 0x71200dc0df0036)) (q (w 0x2c246fa40df8c1a 0x37c270859512da 0x23d206fc2210aa2 0x23320e2c85f136e) (w 0xa3212cc01b0dba 0x33bc2a480b708f6 0x1e42bf838b00ce 0x6fc16489f1132a)))) (q (q (q (w 0xae458581b703fa 0x84c18f831d0a6e 0xbc62181e5027e 0x393c7288119004e) (w 0x8843a180df0bba 0x6c306866904b2 0x1de2110c59d037f 0x9664308e231816)) (q (w 0x1814146c7431379 0x6fc307828c852f 0x77c40442998036 0x249c717892483bf) (w 0x29c26f8472853f 0x35414f84ed0152 0xc7c18e8de7124e 0x11b426980db0a36))) (q (q (w 0x26f42b7802718aa 0x146c01340a78bba 0x7140ef86d08153 0x29c01780a90ade) (w 0x961d68297004a 0x9466e802b044d 0x6c0df82210532 0xa3c05f87de8037)) (q (w 0xa3c00d8c1e804b 0x37d45f284fe814f 0x37c012840f032a 0x2d444b285510c0e) (w 0xa3c0994025851e 0x14dc040810081b7 0x27ec3a78149029a 0xb2401784351806))))) (q (q (q (q (w 0xc7416a814104d2 0x2c044008d85063e 0x1fe4013802b017e 0x11f402887ed0ae2) (w 0x1fcc06d828f0fe2 0x1b7437140bf851e 0x29c0128803017e 0x2fdc147801b0fda)) (q (w 0x4e200dc28f0036 0x1bcc430402584f2 0x4c445b40a78ef2 0x36e1f88026817f) (w 0x92022c045040d 0x1dac4658861018a 0x314c27485ec804b 0x1d8a080c2110b56))) (q (q (w 0x1f4a099c8bd02f2 0x35743098c7b18f2 0x232c51488828273 0x8e426041419036) (w 0x7aa0cac4411b46 0x1bcc43e41bf851e 0x11c20e2c8bf0f0a 0x160a0f5c14b16aa)) (q (w 0x154421083030762 0xe2c1fd813a8443 0x7f41dd80790982 0xedc16f81b713e2) (w 0x310c3d1831f063a 0x262409f821303ca 0x24ec1dd413b804e 0x9a09fc309076a)))) (q (q (q (w 0xd94162839d0076 0x184c49183810922 0x4e4013403b8dba 0x3440188a668273) (w 0x1f4c68583c10c92 0x31ec25f82eb09de 0x16c18940318c26 0x1a0c0a58d9f00f2)) (q (w 0x1a3451b8721020e 0xb5c50c80270422 0xe441ce847b0b02 0x3bc4ef81290176) (w 0x2401d8031037e 0x1b7430989230702 0xdac00584f88063 0x2e49f853709ba))) (q (q (w 0x1de41eb80c51349 0x5c02d847b1b4a 0x310c03a8079073a 0x7ac4ef857d004e) (w 0xbc0058ad7153a 0x1b743ef85970b96 0x5d406c400b8062 0xee0e58026802f)) (q (w 0x9a03ac1a1004d 0x26b4013407780ee 0x34664b802680f3 0x9a06cc4f5004d) (w 0x338c01341299a2e 0x6fe64980268343 0x9a0e5c833004d 0x18b401340f981f2)))))) (q (q (q (q (q (w 0x7f628c802683cb 0x9a109c967004d 0xff40134239984a 0xa5e1f0802684f3) (w 0x9a14ccc2d004d 0x2f9c013429f89e2 0x7e00f8026855b 0x9a15ac8f7004d)) (q (w 0x332c01342c58aca 0xbae230802685ab 0x9a181cd6f004d 0x166c01343058bfe) (w 0x73e0e780268627 0x9a190ca5b004d 0x62c0134335933a 0xd7e61380268317))) (q (q (w 0x9a039c073004d 0xc8c01341c98392 0x40e08180268647 0x9a11ec23d004d) (w 0x57c013427b84f6 0xd961c4802682bf 0x9a1b4c369004d 0x3a4013436b932a)) (q (w 0x9e580802681d3 0x9e20cdc00f0335 0xc7c09681b705de 0xab41b58a01063a) (w 0x7be1e481ef11c6 0xa3c3ef85e701bd 0x37e466801b001e 0x14e40a48ba108f1)))) (q (q (q (w 0xdac52081150c92 0xc740db82b913e2 0xf240f48227063e 0x37c46686130352) (w 0x2da0f7c1ef055b 0xefc677838b0952 0x6ac2a7806707de 0x27c429b81b70572)) (q (w 0x7a4113831f063a 0x7bc14781a90792 0xe1c06f88cd055a 0xf4415b40df937a) (w 0xc84500836b152a 0x377c3dc87968353 0x203c115808900ca 0x1b7410182bc8113))) (q (q (w 0x6c06f81a901e6 0xa8c38885ee836f 0x31ec13482c91a0a 0x9c092831f063a) (w 0x16ac044800f0106 0x224c36e81b7112a 0x6c06f81a901e6 0x1dfc091875c824b)) (q (w 0x49443b8abb157a 0x224c0db88950b56 0x22436e819b01e6 0x22600d80df0352) (w 0xaf4079c1a901e5 0x37c00d808905c6 0x2bec11a82788113 0x49666e85d51776))))) (q (q (q (w 0x6c04480f30759 0x1374003408981be 0x13246f284cc800f 0x22400a801a81bf) (w 0x141c0fb401b851e 0x4ea079c1790113 0xa846e1413b8442 0x7660ec8308836f)) (q (w 0x14341d3802d06b1 0x2ec4234831b072e 0x119c1e2837306de 0x4245f68c0b03ce) (w 0x1e1439f820f041a 0x22f443e88bf038a 0x5fa016c89b0f66 0x2efc02583950102))) (q (q (w 0x6c25a80270226 0x44c57d8508838b 0x7a622a8a9a83cf 0x144433f85a10829) (w 0x83624d844a83df 0x7be6588cf703de 0x167400d800b1199 0x2c5c9859c8017)) (w 0x42470e400b919a 0x3bc5a2813705ae 0xb0403d8365026a 0x83e2be85810422)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,139104395567159),(2,16107331696),(3,74357461265931035905163430),(4,1058466323317743731),(5,1139542660073603127),(6,98967590600851),(7,1761313),(9,846849518089030855946956030024),(10,12214255649),(11,74962477695182187892129926),(12,128657893703713),(13,15033966778),(14,14362787926),(15,1040455773099319411),(17,1499271),(18,343045835007408607208134679693736576213024),(19,1892487),(20,1228935),(21,136905372786881),(22,173208439168541325721369560739172571808138000946700683468140404791),(23,14362820694),(24,5030631863957386559222713360531511),(25,9335047882586253582369),(26,9150287701274698194977),(27,1008911879446323233),(28,11409694859),(29,15772000427),(30,1253521),(31,567608602161276519391595796357003050434577),(32,1414163272303001611),(34,1035951073960067161),(35,12550774955),(37,1417355),(38,132506252451997),(39,1392806),(40,14564114486),(41,15503646784),(42,1040449174217523315),(43,596758434229920725486565384335),(44,8043645193032022056987),(45,131950657454159),(46,851282596369686643),(47,9224214310050988122227),(48,14429692049),(49,100615851221056),(50,1253511),(53,1035928528602734689),(54,16643981426),(55,67797768039999964398932169738355474454),(56,131956831862838),(57,9150625494890412605555),(58,15503515783),(59,1171595),(60,1108018014988058793),(61,1761415),(62,623959260079304414858322509841),(63,8302021240796919079064),(64,972892429752672403),(65,1794187),(66,309521584070535900715809177632),(67,129204831010870),(68,6288156113451276906255365213446169),(69,1855551773201891388),(70,2743318369542005149370164982242662102600179744),(72,16107372568),(73,846853145309220565352855535686),(74,15436824666),(75,2028471242300489109506482273075206),(77,309514329630138468605683499040),(78,4237569029563800524493242724849603899088388113),(79,76171514199764864320847987),(81,11806208973589176360985),(82,131956093378672),(83,94909974701373114712285234),(84,128655813984413),(85,950359589014364275),(87,126034796605192810220724249),(89,8265006138415385100321),(90,66497856869814173953056908),(91,8117522241875204046988),(92,123707273224246),(95,2810206991017661578817176561220803868230041632),(102,126453636219014),(103,6369285755798545470503273898672187),(104,11611193490),(107,139104932946103),(108,1058470171877269642),(109,129204697235598),(111,916146661986501892092209881143),(112,972895731307700371),(114,7084252369418885275673),(116,968376186748067955),(119,16107405340),(121,6937351681630689067815430565322777),(122,12081004712),(123,309521584070576447957741535264),(124,12282314921),(125,16577380406),(126,547234787217611050929297162374),(127,37783211994006760236449824),(128,62481221061005004897964556338986418231),(129,127005875134578),(130,309519770017741720812610314319),(133,14942272559708702466054),(137,128655813984428),(139,11409776786),(140,16644882552),(141,1008911879848984609),(142,1392782),(145,12953297049),(146,1121523315171139741),(148,1360011),(149,284753715345052498620337020950),(152,2564882454962691987033981940818991464384446496),(153,846825948905777046959218540599),(154,131951194357894),(155,15771943051),(156,1135039063265075353),(157,8892389115899374215354),(159,132506252402845),(160,63145348291008883589319002928257589277),(161,15503646887),(162,1080950232500486278),(163,309514329630174497402702463008),(168,15772115086),(170,15503532199),(172,41875225666774144392830268248814780438),(173,1396207697464320022),(175,7084256873568671973440),(178,15939103901042480971832),(180,32040223802813787805122570),(181,127005875413142),(183,91819019944070),(184,94018043199622),(185,98416089710726),(186,124804368777350),(188,12618117929805699014681),(189,38884340917427581238689006064270499872),(190,92918531571846),(191,95117554827398),(192,99515601338502),(194,94912114339021036592758839),(195,7505115550092362003010017387044919),(197,127005673980039),(198,7084387473003888517145),(199,194620672491619),(201,4132543606551738638342),(202,9187559536327413334131),(203,1107986675685015690),(204,12550856818),(205,704545),(206,12282290311),(207,69822329100303200804716659),(208,1237127),(209,93702598165047054264844328),(210,1670888794243072032),(211,69823804979423092287217719),(212,15503728785),(213,1360014),(214,284745856294081232413839851546),(216,6368961373795884011951493940174897),(217,277330306866150144393750085666),(218,4868238865723254535751849076211744),(219,1130540410768728217),(220,42041886295828619415887038280378007704),(221,986406528176316550),(222,74357461265923337578692742),(223,12147900559),(225,9298023790046486437952),(226,72846414748445533124493465),(227,569518309140647909460374380623),(228,128655344107686),(229,75868729297493650933473395),(230,1135012671697158205),(231,1053966571981406380),(232,6369285755798545470506022677741627),(233,16108019826),(234,1117021365481447511),(235,609136020606783708958334959731),(236,1085491219885908082),(237,864776897543249979),(238,1121523312889266344),(239,126039814907800413132783694),(241,128658296979510),(242,15771771019),(243,9298276034513015881880),(244,136904298832025),(245,65894353244757830843695246),(246,1693481561116835896),(247,76171514199766513923924161),(248,1823976541990764550),(249,80274080743558),(250,1121498023584800846),(251,11437526309087280939033),(252,1328580582980009990),(253,12885696545),(254,136904701657257),(255,15436283928),(257,626470506330044352779500019767),(259,1008923974476439630),(260,299610809352780439751368302624),(262,76171514199764864253624435),(263,343045836792535508268127754905692861325367),(265,127008761372807),(266,931034281850803989561534431287),(267,1121514516997644435),(268,75264524655616365983866994),(269,1108009217821393049),(270,1747451636638908488),(271,1135025313731919996),(273,842266599142613106),(274,1008911880117485601),(276,9187518997881440100524),(278,15385102504420222361626),(280,71947000857817277339220382600986361878),(281,42041866001037801908819393397038465180),(283,12987070831177367224352),(284,15503335559),(285,623997044324473767417009537139),(286,1121528813870047413),(287,1135035759427559515),(288,864776895597092923),(289,36574175444400187866800160),(291,139103321661585),(292,128654941454504),(293,1269899),(298,127006478434358),(299,74962256307231708298010739),(300,114857250725023843218997307),(301,8681480432176133911903036615426074),(302,1008911880117420065),(303,9335137998015282552946),(304,14429659281),(305,1837523629186318408),(306,132506654941329),(307,571983612040409045366091284506),(310,5111783787106088913445938946031648),(311,4868318083307114444611828096360480),(315,16711991489),(317,136904701304985),(318,9335169526510470668403),(319,9334894774494520754291),(321,4237577169921693101025309759306218522854637574),(322,9187514500331140153544),(323,931005870987166365753912754266),(324,76171514199764863985311859),(325,309521584070576445207083221021),(326,16779133042),(327,1581239),(331,132506654916777),(332,1108013067185963177),(334,51509653890049997393332488773183012898),(335,1126032413766246573),(337,15975398314778928021559),(338,76473745654668519332560950),(339,9150566931048664883227),(341,9150693046683383709830),(346,8670811972445465002098),(349,63144820787425168969048615455581233184),(350,16107962464),(351,14228750536),(353,11806461178467179749408),(354,1135039063265132731),(357,1121496924475826326),(361,9335137998015014060236),(362,128108541165738),(364,1761467),(365,1135009371148263485),(366,15503646862),(367,132506252378321),(368,132506251927705),(369,1121528814138876097),(370,36574286156377732552253472),(371,136904298930380),(372,67797767817202491704115577268115963936),(373,136351992373368),(374,6369300612286909530330409959120922),(376,13873000950870357991480),(377,309521584070432314625576140826),(378,5111783788617615343604552839643251),(379,9150449853955188408377),(381,9335174027361318961352),(382,9076770977245815840854),(383,76473708761182572614697112),(384,136903762043084),(385,15772000422),(386,968365739441569938),(387,1445688469694595114),(388,132506252443863),(389,9335169526511544574067),(390,75565981279714385390551155),(391,9335160514364218728563),(393,351604291002770912147912523802),(395,41875712474317008984058252680722128928),(396,9298244504365405536280),(400,15503532177),(401,129208052793517),(402,12987070831176561827872),(403,4237620758467613838740568924691081802153418784),(404,14429692051),(405,132506252443860),(406,9076635854411171684467),(408,132506252288153),(409,10537320587),(410,76170849999863169115676704),(411,129207717552285),(412,136903761952921),(415,129205167079578),(417,9187564045425740357849),(418,1058472920723677331),(419,139103053611165),(421,309521584070549423609117614102),(422,76473782548150619974631605),(423,5132068672589966949346829392912480),(426,4746544395708120701562857948708886),(427,76171514222288359277535347),(429,383799195574960857913384951840),(431,15503540359),(432,1966194),(433,1121531562716274869),(435,136904298856605),(436,1121498574078943347),(437,1360017),(438,8892366595144202551320),(440,1085494518890602715),(442,12175328513094859710474),(443,1008889883777048600),(444,344406966280501673235830836941845789335584),(446,1121528813870317752),(447,131956428898385),(448,8670983144970533838963),(453,94018781536390),(454,208915598712892),(455,76473450479738995584229520),(462,1080987620392665232),(463,1085496717980950733),(466,139104396075196),(470,15705309280),(476,9150593972439249518625),(477,123709890822301),(483,1108001519159402643),(484,1925259),(486,16510705883),(490,1139531115939823763),(491,1116976276444995662),(492,8892371098751414280307),(494,1121528813870399654),(495,5091501374177411776940705987494003),(497,4612095891077415190557),(499,129208120205527),(500,792358098593123057195991621664),(501,8276139231400080858977336694308914),(503,1171591),(507,1139544860841803964),(514,3579439765654531617179110517549393493321203744),(521,5792975780659187466264),(522,9187564043223227007144),(524,623991299897134734488310775840),(525,8486475169636829028506),(528,139104395993304),(541,75264709154581202838585528),(542,12654984380961251581974),(547,1121523866068074662),(553,1112512817716764826),(557,8855256894083166822423),(558,614092616688564651548300476566),(566,16913350780),(567,9335110970919087186035),(579,6862837367098044964922),(580,309520072249075010235386822685),(581,76473450434699150415782092),(583,136905372737755),(586,1085495068377948360),(587,136904298438801),(591,8523382168581922013298),(597,136905372737693),(600,132506252435609),(606,139104395993303),(613,15705333875),(616,16577749175),(617,15705260122),(622,124806650757288),(624,1139543212648317146),(625,8265006138415116664865),(627,15436562490),(642,846825948315481241548315213846),(644,9298276011972557504664),(647,13282160193960348811304),(649,1085494518957400233),(655,127005875323022),(656,1035948325248360595),(657,100616790794378),(659,16711639154),(662,15436316700),(667,12953395353),(681,1135043461646295155),(687,1121528812595183789),(688,284745856257174233466464870422),(691,284754017687187867269845041178),(694,284752808613717738307371589657),(699,36574175444400737622622240),(701,37783101264017565484982304),(702,16107913306),(704,16913399932),(706,1135033564565086301),(708,1135039062123225181),(709,1022573837773095336522956595222),(710,299616248522722925113529073690),(712,13651113095329869389874),(715,139103993389271),(716,9335178533708450144413),(718,1966314),(719,15772000398),(721,127558852591799),(722,1187863),(723,13909362977973501091862),(729,9799065616),(733,12618009843414642122777),(749,16577781874),(750,16577650802),(755,9150697576126098096243),(761,15503679602),(763,702645114417717281),(768,1715924790516776992),(770,16980598898),(774,16846250098),(776,16980435058),(780,9298289545313575714931),(782,849264650346164774728439889952),(785,9298280541963685781675),(789,16712032370),(806,118209782366265),(807,15089887040847405711394),(809,2810167),(810,3547451),(812,3219733),(813,3449113),(814,3416349),(827,1228945),(828,3187015),(833,3547447),(834,3383611),(835,3416379),(838,14020088512500852293692),(844,3547457),(846,1008911879848075288),(849,14429667463),(851,1035908187906162790),(854,1080944184179867760),(855,3187019),(857,135252279746707),(858,3187027),(859,3383639),(861,284755528881373903497283764246),(862,3514711),(864,3383643),(865,221207),(867,3514715),(869,626468390340871114055342456947),(875,1116972981198831736),(878,15772475506),(883,15436898419),(889,11585118278274758623261),(891,3416435),(899,9187564043226247241842),(901,16980041842),(902,76473450479734596463829107),(905,16510574706),(906,14161199251),(908,3416445),(913,3383667),(922,1040433780785995891),(933,684627416971264024),(947,9298280544710786883699),(964,76473782579684614801662067),(967,136904970133723),(969,309519768837001462063827255318),(970,74355800919345115539062899),(974,15436611648),(976,80273610948686),(977,16175079632),(984,871585959134110364018242494496),(988,1286283),(989,76171514222283411877986419),(992,8855121781696299016225),(996,5050916748228279694518374927663136),(1003,136904970035415),(1004,5050916748228279694518374927654944),(1006,98416626581638),(1007,16980558059),(1029,9150593984536695742522),(1032,837768498281513018),(1036,15772082290),(1066,37783396492986989851140125),(1075,132506252443793),(1081,75264709050995660817580147),(1082,127005875388566),(1088,15503941746),(1096,74356723270068946821365875),(1100,309521584070553915114050027549),(1110,1121531562246471833),(1113,76171514199764863649734771),(1117,9076635854412245426291),(1126,1966310),(1130,9150666047626010296409),(1131,3449209),(1133,37782916796570231252451357),(1136,36574286124865180886564896),(1137,1261713),(1139,2892091),(1140,136904970133691),(1144,8855301932278463569979),(1146,12987052816778924843040),(1150,15772344434),(1151,1532043),(1152,16175136973),(1153,9335174030110903509197),(1156,14698127510),(1162,136905372827879),(1166,16107700288),(1168,1116979029653635192),(1169,16779108567),(1170,14429659278),(1171,14429667481),(1178,3514721),(1179,2892097),(1182,309517654397557380915957006361),(1185,4612208486017445355549),(1186,29319845686888028321480733),(1187,1134987379708313724),(1188,864771402066083904),(1189,1008886590141939808),(1190,837755852756664378),(1192,6862891440529069260833),(1193,3383607),(1194,36574286084320138514333728),(1202,16980123821),(1206,1139544862318485692),(1212,10336018579),(1214,12550611091),(1220,16175079569),(1221,137454457479335),(1232,1130540411842420905),(1244,344407298161287724538416036308078697906198),(1246,1917158),(1248,36574286124867380379582496),(1259,1135030266030686301),(1261,16779256039),(1263,16107651130),(1264,9224425999578197868682),(1268,37783211921949166198521888),(1272,9298010295746184970396),(1273,12282208403),(1274,135797337276502),(1280,1187983),(1287,135797739929686),(1292,16644964472),(1293,13651153631026661179442),(1294,1139543212648358057),(1297,80273879416966),(1298,1116976274834137143),(1299,96718677800160054364004384),(1302,135797739798606),(1303,16778706998),(1305,9529679895),(1309,1126029114626760843),(1311,1116958684795772945),(1312,1085497267602423952),(1318,1139543212648267957),(1322,16712130787),(1327,11585073225236054728730),(1335,15705047104),(1336,9076834030390988685446),(1346,13872496542762007986201),(1349,15704997946),(1350,1116998272919207993),(1354,1581237),(1357,15101264077),(1358,1117016417008984216),(1359,15101296841),(1362,12802558334100885135386),(1368,1108012515953549478),(1370,11806208971389213605905),(1371,9224426000128558121164),(1373,37783396492986988307603485),(1374,36574286205931623916429337),(1375,136905372786896),(1379,16174096465),(1380,1261707),(1384,7674746346957826039948),(1386,29319845736440270149648410),(1390,113643639274792352479641625),(1392,1392785),(1409,1228827),(1410,10336018567),(1414,15100256345),(1419,8043645190834743615543),(1423,14020088509750865256508),(1426,1121530463808970968),(1429,15436529718),(1432,9187514500331140169928),(1433,11806479192865622130720),(1439,16779255991),(1443,4543789635498434097596882393235481),(1444,136905372786893),(1448,139104932995265),(1451,1121528813870096557),(1456,1711489367388692596),(1457,9187564043226314358984),(1459,16779108535),(1460,11806479192865622065184),(1469,916113412467674390415538610231),(1473,1121523865061097589),(1481,139104932946151),(1483,37783175050993312446734415),(1484,1108004270019068057),(1485,16175169617),(1486,16510705851),(1492,74051171000361621890990112),(1493,12765664863547799822362),(1494,15827824379233628250182),(1495,139104396075209),(1498,1085494518957662409),(1505,12987052816778589241376),(1510,1121523315305160857),(1513,86321730314382),(1514,12618090910408166268998),(1515,309521584070535900715876286496),(1524,8043428983966091452445),(1525,12282175630),(1526,12765561280206010277917),(1531,15704965174),(1540,309514329630138468605683433504),(1545,1126002723327918234),(1546,1008911880116879393),(1551,16107618358),(1557,128653061644312),(1563,15704719384),(1565,139103993389239),(1567,98416425255046),(1577,11437499272096421175334),(1578,16644915320),(1579,9076838540038198575247),(1582,963870386017198219),(1591,37783396492986988307562525),(1593,37783211921949165929889821),(1601,284755528881373903497283764250),(1602,56826413423925238221193367),(1606,864790096045736000),(1610,12282183833),(1616,135252212498579),(1624,1135039612953878697),(1651,981870485908709403),(1655,123159598211216),(1659,132506655137993),(1660,9335174027362191507637),(1664,9076626847211648532614),(1669,131955691233424),(1670,120407731691654),(1672,15503655095),(1677,1062978719844098218),(1688,1134986279256858705),(1695,7084369463005371957271),(1701,10537255051),(1705,702640713217089569),(1709,1116991675178483832),(1716,139103322177693),(1727,7896044216647773003834),(1730,9150404784419448447030),(1735,94911671576630870917136428),(1736,103367622207080622914215958),(1737,1121531561172869304),(1741,113643491624268673533354039),(1743,11437499272096421175318),(1760,127558852821175),(1761,1130540410768654489),(1766,1012665177679264895597375979554),(1775,10537345171),(1781,10537279627),(1784,1121530463808970936),(1793,1116976276981882958),(1795,9150422813660022513722),(1797,12282110087),(1803,9298275989428407902297),(1804,9298275991627162722397),(1809,1134992874514653262),(1818,74962256266689966742110352),(1825,8634040080387332194393),(1826,8486484144393913065499),(1827,842273747645841542),(1828,8486466127797655748697),(1831,15436873824),(1832,16913318012),(1836,1414224295265525810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x48c54e8b610739 0x1c8c1f1871701de 0x83c00e85910796 0x16042a9857d0352) (w 0x233400d828f0062 0x16744ef82110016 0x1dc02d87788063 0xf2c0f583e307de)) (q (w 0x15f40ca801d024a 0x1e3c14781a90b02 0x19140db83610036 0x167400d88cd0baa) (w 0x2c1b082110062 0x4ec00d400b93be 0x15a091c00b0063 0x36c181803b0aaa))) (q (q (w 0xc7c170853713e2 0xee00d8a95063a 0xaa41ec8349052d 0x1e8c1db803b0a12) (w 0xa3c013831f152a 0x48c10180278036 0x714284403b8016 0x44c054818312ca)) (q (w 0xee005803b137a 0x15e01d86dd0245 0x184465881c503cd 0x2c01d8057137a) (w 0x2d4417181ee8077 0x6c005803b04ee 0xc414780710017 0xc6005828f03c6)))) (q (q (q (w 0xee147800b183d 0x14401d8421004d 0xa3c018801b0dba 0xa3c0058bf70016) (w 0x6c0158c1e8037 0x2e018828f0016 0x1e7200dc1a10299 0x2c1bc40278016)) (q (w 0x181c32285e7001e 0x4644668027049a 0xc601b8a228057 0x393c01dcb9b1785) (w 0x9c1f48697126a 0x19142ee801d0aa2 0x9340158607119a 0x354c6ef80308057))) (q (q (w 0x5841bb803d00ca 0xac0138e4f00af 0xae08c83c90016 0x4404b40719ca2) (w 0x286c24284330f5e 0x1e4c0808c530082 0x84418b82f3010a 0x1a144a982750016)) (q (w 0x1a5446b86910e46 0x289c3498719071a 0x18439e40a985a2 0xe6c42b40db8756) (w 0x87435a809309d6 0x51c242848306a6 0x109c47a8bc31b36 0xe3405488fd003a))))) (q (q (q (q (w 0x1adc38c88d7126a 0x1a4434986950d2e 0x9340388a2705a2 0xac01384e704ea) (w 0xf2402b402b9c9e 0xac005802700e3 0x24e6ef825c8057 0x2a6032803d1296)) (q (w 0xae08c802b1c9d 0x35a409f82e105fd 0x1b9c11984e08227 0x2c466825f0226) (w 0x32c4a441238056 0x5a2092c06502be 0x34fc00e413b83c2 0xfa0afc13f05c2))) (q (q (w 0x1964372403f8902 0x16c404c850f0162 0x94407881af0b5e 0x2a142f88409067a) (w 0x39240bc80c503ee 0x7410a85710ec2 0x235c32d813f049a 0x1a4434a89530d6e)) (q (w 0x4bc1708e51144e 0xfa04cc2750ae6 0x12c4399809519ce 0x177400e8215007a) (w 0x4043bc860d0c8a 0xfe292824d0ae2 0x21ec72284810139 0x15cc01e84b10e7a)))) (q (q (q (w 0x6bc09d409d8f06 0xabc07f82e5015e 0x8442d58c530082 0x1a44342895304ea) (w 0xb0c3498719071a 0xcf41a08192815f 0x39240bc81f70be2 0x183432285dd13ea)) (q (w 0x1e0c04e8761015e 0x15cc292803f10ae 0x1adc342895304ea 0x1c6432e86910e46) (w 0xb0c34a88d70d26 0x26416d80991ca2 0x48c466802709ce 0xb843ab403f8056))) (q (q (w 0x55c39940998ef2 0xb8401e809d8ef2 0x1360268866815f 0x5740a987330ef2) (w 0x2be2b880af0eae 0xf41b681570e79 0x1343c140b181da 0x1d840ae81530e7a)) (q (w 0x233401380af0162 0xae08c802b007e 0xfe26d84d50b1d 0x194397894d11c5) (w 0x201427180b302c6 0x34fa026c00b101e 0xb545c140af824a 0x1c5c19340b18c42)))))) (q (q (q (q (q (w 0x1a2c34289350d22 0x35fc06281588167 0x203c126801d0ea2 0x15445d782fa81e3) (w 0x7840584101873e 0x10415781c102d2 0x8c419c87210a4a 0x149412688530eae)) (q (w 0xb4410886e7073e 0x1e4c135827104d2 0x10641008d8e8163 0x7c42a48e230ce6) (w 0x2ec0648d1b1212 0xabc058808f0382 0x742928a5f0082 0x3944168824d0fae))) (q (q (w 0xac37382110202 0x3b43cf800b0f3a 0x2c6466803d0e66 0x189448480bb00dd) (w 0x2904327854904b2 0x2ccc55a820104d6 0x24d4348871716d2 0x2c434586850d7a)) (q (w 0x741cf803d0e66 0xb44727824d0fae 0x1e7437381011ca2 0x139c005802b119a) (w 0x1e4a037c79f10a6 0x1d5a058c273018a 0x40472880b100de 0x139c005879d0dce)))) (q (q (q (w 0x233401587d7003a 0x24243c1406f849a 0x1a9c2a480cb11b6 0x41c0e08b051a36) (w 0xf243738a5f055e 0x8046e640ed8422 0x2da45998ab505d2 0x1a1449a8691064a)) (q (w 0x1cf41d580ed0d16 0x1ebc44b8761007a 0xb44058806f0ae2 0x393c3ce81011ca2) (w 0x2c3eb801d09ce 0x1b9c466802b049a 0xf7c1e9887280df 0x11245cc864506ae))) (q (q (w 0x3b62f4801d145a 0x1de40328ddf0f41 0x7d407683cb07c6 0x98c020800081db) (w 0x2f406083830166 0x24f451683510862 0x2c40a387930136 0x1e7c076875704e6)) (q (w 0x8442f4824d10a6 0x377c35340bd85a2 0x36c00e40ed80ca 0x1d8413980b10136) (w 0x2f42b8813101da 0x1e7404a85851ca2 0x138427382111c9e 0xac292800b00de))))) (q (q (q (q (w 0x233437383230ae6 0x1e72037c24d0792 0x2c0378e4f00e2 0x1382037c02b0c56) (w 0x1a140c240718202 0xc4405ec69112a6 0xec421d826901b7 0x11041ab82851662)) (q (w 0x3b637380710bae 0x2661b685710131 0x262080c4b103fd 0x40404a83cb07c6) (w 0xb44076801d0162 0x139c10880711ca2 0x2334015824d004e 0xac31586e700de))) (q (q (w 0xf8c255852c804f 0x394404a82110796 0x66c37384e109ce 0x23340378027091e) (w 0x9e015862b0056 0xae43b826f1105 0x5a037c7b90249 0x1ec2f087b90652)) (q (w 0x380c2b588d480e3 0x4242c64099857a 0x26c2cb858081db 0x23442d410184ea) (w 0xdfc13080990aee 0x1c450c82750202 0xf9c48e82bd0afa 0x9c00589df0bc2)))) (q (q (q (w 0x1ab4582845a811b 0x238436780a50b16 0x9d42138bc30486 0x238c1bf82bd1432) (w 0x2c126891d022a 0x15841f78a328133 0x23c43c386ad0b1a 0x286413a8243014a)) (q (w 0x24740048099057a 0x2c12689df003a 0x37ac00d81f28133 0x6ca00dc0051402) (w 0x2f546cd82cd067a 0x1adc46b82c3062a 0x1b3c36985ad0d32 0xdfc5e188e10db2))) (q (q (w 0x90c3db885b0036 0xaf450c8275084e 0x247404c802b09ca 0x9c00589df003a) (w 0x90c0da401b849a 0x6c15e8a19084e 0x247404c802b0796 0x234126800b003a)) (q (w 0x286455d85808037 0x277c03880ef0afa 0xae01383e70b2e 0x1de42c686c30ac1) (w 0xc1a038c2750482 0x23c41af82c30382 0x2864038856b00b6 0x16e1088009066e))))))) (q (q (q (q (q (q (w 0x2363dc80650289 0x160430384a31371 0xf5c3ab8085018a 0x10f46c840999432) (w 0x15ac3b2845b014b 0x15f41e5808d0132 0x1e1a04cc24d1432 0x1c42b588f101da)) (q (w 0x26604c8a190afa 0x16c04c82751431 0x2c01389df123a 0x934015801d0036) (w 0xae0fd82bc8037 0x4aa02dc01b0016 0x2a7c20f8e350b4a 0x24204ccd690946))) (q (q (w 0x15f404c8553157a 0x26650c808d066e 0xc3409a853906bd 0x2a7c26083d50f12) (w 0xe0400486130922 0x4e40a9809081db 0x3b600780ed01de 0x11bc12380330981)) (q (w 0x3174050812c8203 0x3c2fb867711c6 0x16044a180ee8247 0xf2c09181010aa6) (w 0x9d404c80ed0afa 0x16c4ef891d1432 0x3c013824d0016 0xea00dc01b0336)))) (q (q (q (w 0x363a01dc01d126e 0x19bc33981a302ee 0x165c01d405b83e2 0xee126855107d2) (w 0x26649380651299 0x381c47083ab1011 0x203c030872f0132 0x2c12682f71036)) (q (w 0x202447184868133 0x238423e880d022a 0x26400e880b1382 0x93417b881b101e) (w 0x12243b940998016 0x20742d58099039a 0x206c40282f70076 0x2c013824d101e))) (q (q (w 0x2ea44b640998036 0x7452682f908f6 0xc50e8597191a 0x2bc6cf40ed849a) (w 0x1c4441286830012 0x109c4e085ef08fa 0xcd441b801d0b56 0x2a32057c24d01da)) (q (w 0x20d412680af00de 0x1040fc81a280df 0x314c2f882c9035e 0x235c4b680c9018e) (w 0x16a42c586830caa 0x270436c86cf0da6 0x2934213847b096e 0x28742cb8c8d003a))))) (q (q (q (q (w 0x844272824d0006 0x3dc00e40af8f32 0x2bc19a88370386 0x32c05640af849a) (w 0x242a2894908d6 0x41c02c81c1160a 0x17412282b1055e 0x19541d2800b0592)) (q (w 0x109c23d84b70db2 0x165c646801d149a 0x181c0018551143a 0x844013824d0016) (w 0x20dc145801c8013 0x2bc5468009066a 0x20d4413806f0eea 0x6c0058027049a))) (q (q (w 0x37c16940098132 0x1264253872310ee 0xec1a78691003a 0x93430383e90b2e) (w 0xca41ad894680b3 0x1763dc892700f6 0x1d2a037c083128d 0x1e4c21a80bb0666)) (q (w 0x454351806f010a 0x1be02e8275068a 0x80410286830539 0x1f0c3d8807d0db2) (w 0x1ee70b87471156 0x34c403d85ad11c1 0x1ee13a84e51c2e 0x289c34b89350f61)))) (q (q (q (w 0x174108806f00f6 0x10404b8a1a80df 0x3043428723070a 0x1a4407f89e9086e) (w 0xb4417980850f26 0x221c44a8a270b56 0x174037875d0f52 0x17613a821100c2)) (q (w 0x1ee40328ddf128d 0x9d42138085004a 0x289c2028084804b 0x17400e8025112a) (w 0x9d4108824d00b2 0x324063805a804b 0x1a1416785610082 0x743d4877f12a6))) (q (q (w 0xfa42cb803b0d22 0x8442728525049a 0x23c02d403b84ea 0x367c02081670022) (w 0x1a444a9868518a6 0x734008c2c30b1a 0x149413a80250076 0x6c005802709ca)) (q (w 0x9600480990422 0xb4c1d081a501bd 0x1264253870d1106 0x283c526859908f6) (w 0xc50e87df1ab6 0xbb201dc4e50c0e 0x1a4405d86851606 0x232c1268b330f26)))))) (q (q (q (q (q (w 0x24844bc86d680b3 0x16451287b900ca 0x41f5403b8076 0x31c34287230082) (w 0xc442b086910192 0x2902000c2cf0422 0x2eaa02cc55104fa 0x16444182a7154a)) (q (w 0x11ec0008a25007a 0x356c507822f149a 0x186c0018a1d0fbe 0xb3c3df84e50a4a) (w 0x2f459940018f16 0x12e447381b080b3 0xf43a28a3f128a 0x232c70c8059144a))) (q (q (w 0xec3c582cf0002 0x2401288a71126 0x2c01385250132 0x7ec41340018036) (w 0x238c11c838a8013 0x15c054811b15c2 0x892012c7b90012 0x9401dc25d007a)) (q (w 0x6013800b0002 0x742d58abd1019 0x4fc40e8751066e 0x6c126811305c2) (w 0x6a012c81b0002 0x2f5a02cc0010616 0x73440e8899161a 0xbdc012877300b2)))) (q (q (q (w 0x934005881b100a 0xd2c41240598002 0x20d40af88370ea6 0x314052405b951a) (w 0x1e4a02ec319110a 0x1be02e82f30d86 0x1bc46580b10ed1 0x2a3419b801d00b6)) (q (w 0x93408982e1027e 0x34fc2d38adc80df 0x20942588a8d0ea6 0x20dc19a8abb003a) (w 0x4203dc24d0eea 0xc2c0e6807b04ea 0x84401384e50a4a 0x6c000805900de))) (q (q (w 0x31450740118016 0x184c25886450ed2 0x1a1436087190282 0xc442b086910d26) (w 0x1e2c18582cf09ca 0x164008883500de 0x9c005801b0002 0x74507821a80f7)) (q (w 0x220c1f183c30796 0x232c03d8a250962 0x4441a878b0616 0x93402c821100de) (w 0x6c005802709ca 0x55c39740118002 0x944a88773007a 0x96008800b100a))))) (q (q (q (q (w 0x44c170833700b5 0xc841328ad080b3 0x1d4c03480e5077a 0x12c40418381053e) (w 0x20dc55d88250c26 0x93441a80590eea 0x104a02cc19b001e 0x2ec06281490052)) (q (w 0x2dec14340298f72 0x934546805d0b56 0x1b7c1a0810a80b7 0x5b40c7885f1106) (w 0x14140c3805b05da 0x1af434386f70e0a 0x367c340867d12a6 0xb8454683370052))) (q (q (w 0x1d1a02dc525049a 0x1df202ec78d02ae 0x123415f406997d2 0x48c54e886704ca) (w 0x1bf2037c00f0bee 0x1a413a8b7b0546 0x12c401e803500ba 0x16402d81cd00de)) (q (w 0x3c0cd80250616 0x139412680010022 0x600d800b004e 0x4008c6dd004d) (w 0x6e32982528003 0x960008b93004d 0x9c30989db0001 0x1a444a9824e806b)))) (q (q (q (w 0x9cc0d583110322 0x1661308a010122 0x15ec32a889f0361 0x12e404d8c090db2) (w 0x1624168805906fe 0xcd42be82bd0b02 0x23407740598422 0x16041f180b10122)) (q (w 0x7448e857d0796 0x2c4ef821100b2 0x940138525049a 0xae01a800b0056) (w 0xafc59284010279 0x17541ab82890602 0x1f240e682c91692 0xd7a02cc00b08fa))) (q (q (w 0x1644a682130a76 0x203c23e87c9039a 0x19140058805103a 0x107c11d40598baa) (w 0x740788b97007a 0x2074406880900b2 0xd4012824d101e 0x16601380010056)) (q (w 0x245202dc47d0fb1 0x1a604f805d8a66 0x1ee2ea8645066a 0x8ec20b81e5043d) (w 0xc0203ec5d51166 0x1914034807d1692 0x4012802b0baa 0xa8c36c407d804e)))))))) (q (q (q (q (q (q (q (w 0x107c22484bb162e 0x18455f823b0742 0x1f6402d89d700d2 0x20e16885d50c8a) (w 0x26613084490475 0x2643ae827301b5 0x1f4041806905a2 0x2c02c864500f6)) (q (w 0xd401280270baa 0x191202cc0010056 0x164007809f00ba 0x9c01580250baa) (w 0xa6c20a402b8002 0x16619c837d179a 0x7202ec00b1239 0xf040588a9b0882))) (q (q (w 0xd9c24b80910ece 0x1a62c0824d011a 0x1a1424085750115 0x339c0538779035a) (w 0x1ee16882110ad6 0x1c5c00e84410575 0xf8c34283cb0d22 0x1ec3c384810de6)) (q (w 0x9342be858100d2 0x17401a89df0422 0xac01280270baa 0x1eec26040358002) (w 0xd4034c5110686 0xac01280270baa 0x7a43a840358002 0x125c3b3818d0782)))) (q (q (q (w 0x167a03dc00b06ce 0xa6c40880810b66 0x115426286451b86 0x1dcc22a8bcd02ae) (w 0x2c402807b12a2 0x574399407b8baa 0x125c3e080910ad6 0xf2c1f180ef011a)) (q (w 0x17541e6857d0b02 0xd403d82110336 0x9c00080250056 0x94015806900ba) (w 0x4401380010baa 0x1d8c05187848003 0xdc049811a8023 0x56c0d540259402))) (q (q (w 0x2c012814d0176 0x4cc04485f0804f 0x93400e8e430ec6 0x1cfc0ab87848057) (w 0xde000859c806b 0x176000800b14dd 0x124413e848b156d 0x454540698c12)) (q (w 0x1f600089bc80f7 0x24940df817d0491 0x1632040c3290f72 0x5ec2b7824119ce) (w 0x248c30480810107 0xdc001800b0426 0x20613a80010996 0x24d40b28ac71785))))) (q (q (q (q (w 0x64462986810d06 0x401b80030392 0x75402e827500f6 0x160a044c001075a) (w 0x2d4033855b0726 0x1841a38181021e 0x76c00840618666 0x1a4418882c900c2)) (q (w 0x55462980f512a6 0xc00581c90322 0x69c01b8bb50426 0x7404080010996) (w 0x17412682750112 0x462a807d00f6 0x1ee401e825c8023 0x6ac010816f01d6))) (q (q (w 0x940a6814b0142 0x9340058011001e 0x74014812a8023 0x1fc25e841f09a6) (w 0x8612682e11ad2 0x8400584b10105 0xa6000803704ea 0x9d4000800b0105)) (q (w 0x1d8c062835480c3 0x1c41a6856f0592 0x1b2c00e81cf065e 0x1824248827d00d2) (w 0x9d4010802900c2 0xdc001824d0016 0x1ec00880010996 0xa60008c5500ba)))) (q (q (q (w 0x91c22680330655 0x108413a802100de 0x440148c55137a 0x174000824d00f6) (w 0x41464011806e 0x37c2008c0110c0a 0x6442e18c5304d2 0x132c0fe8447082a)) (q (w 0x16ea010c5110006 0x203c3a880c50036 0x1a045d6875a8037 0x7400d80210ada) (w 0x125467c855b0602 0xd74134829b07ee 0xd8c5928df1083e 0x64419d84150b86))) (q (q (w 0x132c22385010532 0x17540018001049a 0x184401b80110a22 0x1640dc401b80fa) (w 0x1754288890305ce 0x934005801b00fa 0xe00880370006 0x9d4512803d0771)) (q (w 0x140a008c00b004e 0x314c0c88c5505e2 0x1a4434a895311ae 0x4265807d1666) (w 0x8613a8c548037 0x403e85e10036 0xe1421580968037 0x1a340428a1b01fe)))))) (q (q (q (q (q (w 0xfc0b38c550b56 0x1c646298a5f0082 0x3244a986850e46 0x2ccc3c986910d26) (w 0x8416882110002 0x934236801b003a 0x1ec02e80010006 0x4001846c8037)) (q (w 0x19f4083822c8043 0xb4400880250296 0x6c02680090042 0xe641ba40278016) (w 0x119423180430a52 0x2e6410e83c30d5e 0x107c21784330706 0x11f411b809b0c4a))) (q (q (w 0x176c06a849f09a6 0x380a014c2d1071a 0xce62a84351856 0x134c2d4847b03a1) (w 0xcc0a38955096e 0x1b0438c89350052 0x1a4434986970d0a 0xeb462a8275144e)) (q (w 0xa616885db049a 0x4a01fc0f30be1 0x101c10e839b0cf2 0x33c5e183c306a6) (w 0x16a4342893502ca 0x120c24284d309b6 0x1a5c34c847b0c3a 0x8240a389550d22)))) (q (q (q (w 0x31540ea8275144e 0xb44014801d075a 0x93402e807b0042 0x9c2ed84e50002) (w 0xe412e401380fa 0x1d40b781c11a96 0x41c0d580a10566 0x19f40a5814d0d0e)) (q (w 0x241688011004a 0x1f40098021009a 0x1c4c0ec40098016 0x4601b807d0bb6) (w 0x77c11f856f0059 0xdc2b982e1007a 0x134c03d80090006 0x1d5a009c7190002))) (q (q (w 0xac2b783d7007e 0x235c008801d0026 0x254c34286b70d82 0x289c34886930d2a) (w 0x1740108c5504ea 0x6c2ed807b0e26 0x2403e8001049a 0xd42b7809c8023)) (q (w 0x1cfc0ae87628027 0x1ccc0ae87568037 0x4c170801b0ade 0x2c01b898914de) (w 0x2600880010012 0x1d468681a70291 0x1c4c26583dd013e 0xeb4545805b09a6))))) (q (q (q (q (w 0x4005846d14de 0x1f400485d50006 0x1ee402b4011806e 0x15bc53783ad182a) (w 0x400580110032 0x4667b820c8003 0x4438382df157d 0xc03e80090002)) (q (w 0x38415f4001806e 0xe2ec83570602 0x46c4a58deb0efd 0x4614a88ac8013) (w 0xc12009c001183d 0x75c07385210376 0x3a407387950286 0xfbc03b81728033))) (q (q (w 0x6200dc2dd10ea 0x8629080198bca 0x4a40d583ef0d59 0x38c1964005800a) (w 0x1ee401182aa804b 0x328400b402793e6 0x50c45d8257026e 0x74c00988cd0bc6)) (q (w 0x640de4029919a 0x50c45d89f30f72 0x339c06e82668057 0x4dc01587a10482) (w 0x15ac40c878f0046 0x1754005859d13be 0x4c02981430052 0x4c0a18005119a)))) (q (q (q (w 0x50c1b54005919a 0x40028015119a 0x17dc069801a8027 0x50c02980271942) (w 0x124680402b8bc6 0xa5464a8beb0d66 0x584004402d8bb2 0x89409789f300c6)) (q (w 0x26705802d0d3a 0x32540888295032d 0x2412e811b13e6 0x400a85d90016) (w 0x462ec80108013 0xe4c05b8111032d 0x17646c983c10776 0xd9c68589f30022))) (q (q (w 0x1ee40bf8228806b 0x27cc01a88cd0046 0x540148009001e 0xd600280130002) (w 0xde2fb80e50ea5 0x240098011006a 0x1400a800b0052 0x459540058002)) (q (w 0x4e18184dc8023 0xa6000800b04a9 0x4005830f0549 0xd62ea80050a22) (w 0x50c1b480130995 0x1f9a009cdc1047a 0xa4002800104da 0x142888013006a))))))) (q (q (q (q (q (q (w 0x1e7418b8e4e8027 0x484270803593ae 0x148c0b88bd3029e 0x2b84373800b03ca) (w 0x28040d58011033a 0xe2c4714039800a 0xe601c89bc807f 0x106002838f09c1)) (q (w 0x393c728828b0a59 0x242401784e70232 0x10e00880d30042 0x27cc490806b1295) (w 0x34c1998c9500ca 0x440058043006a 0xb442d58b46806b 0x139c08c8e5103fe))) (q (q (w 0x44010800b0f3a 0x161418b4035806a 0x10401a879d1c9e 0x26f401c86e70016) (w 0x3ec1e68bf6806b 0x14f407c40398002 0x224400f84dd08f2 0x3741a2812102d6)) (q (w 0x184c18181370556 0x1060a187350bc6 0x132c00f8ca10031 0x178c0a180410087) (w 0xc4a024c0350072 0x10d4167847f0212 0x20043f8874f0ee2 0x6ac0a187e70fe6)))) (q (q (q (w 0x280401e8239007e 0xf6014800115c2 0xb4423e8601163d 0x181c5fb403f9b0a) (w 0x19141d5803f1006 0x1fb407d872d0fe2 0xfe00087e70fe6 0x33bc558845d0691)) (q (w 0xa4428985350b0e 0x3407c80790a2a 0xaac06e816b1122 0x141818137033e) (w 0x10c0a187350bc6 0xf401f85e30286 0xd601a80290092 0xf608a8453004d))) (q (q (w 0xa600580290f39 0xa042168bd71ca1 0x7fc0178233059e 0x844de84e70a5a) (w 0xf400284b10016 0x8601480350072 0x1041b883090395 0x1401a802116ce)) (q (w 0x10408c40218072 0x8601c802118aa 0x27cc01187b90199 0x113407e84c08073) (w 0x34c19887a305be 0xe4268801e807b 0x405c813f004e 0x2a3200fc035000a))))) (q (q (q (q (w 0x31cc1e183cb05fa 0x200c6c2848110aa 0x3ec3b88a2f0c0e 0x1f9c02887f117ee) (w 0xe601480010016 0x82c1e5864d005d 0x1204637885518e6 0x14b42708e510b56)) (q (w 0x1b9c4de84e7012a 0x9a4639403f800a 0x20740cf85ab0902 0x20343b98c3b026e) (w 0x50c39a80291516 0x1a1472c80f88083 0x21d4348800d0416 0x9a406e831102d6))) (q (q (w 0x4dc0e6819f0556 0x178c0058c3b0606 0xfc02081430e6a 0x8400f80390052) (w 0x186425e81ca8083 0xe401f8b670082 0xa40108005006a 0x37436b4035803e)) (q (w 0x8c0a18267026e 0x46444182cf0212 0x1e2c40d880118aa 0x4014801f006a) (w 0x5743a5401f8042 0xc44a485b305c2 0x2c4f987b91446 0x400a8023000a)))) (q (q (q (w 0x84005803a8043 0x262401e85f68063 0x8c01080290062 0x400f8015000a) (w 0xf1c2fc8900803f 0x29c408780030836 0x35c073801906ae 0x442ec8025137a)) (q (w 0x1425580090026 0x1c641414003803e 0x23c08680c30d32 0x1b64368879f10a6) (w 0x12dc0828ad50d76 0xc01780450796 0x25401682d103fe 0xf3401285851ca2))) (q (q (w 0x444de85d901ae 0x4c727802909ce 0x7c00284ab0012 0x5400980108007) (w 0x2cc15840218002 0x275c4308ce7109e 0x9044de80d7079a 0x2c40488511042)) (q (w 0xf3405f40238bb2 0x26f42b8856f01ae 0x82c01185d90ae6 0x9ec00480d30596) (w 0xa540028b3f1b86 0x393c00f80030042 0x2cfc14a8dc304f6 0x29c2011c01f0042)))))) (q (q (q (q (q (w 0x9407380190e2a 0x339c641884e805b 0x26f406b83cd13ae 0xb40178809040e) (w 0xd601085d90966 0x35c1e681c7116d 0xd44de80450ae2 0x12cc004802d005e)) (q (w 0x7c00180210bb2 0x157a004ce4f0046 0x85c070800d05be 0xda400280190882) (w 0x5ba006c01f0042 0x13c08e80dd00ee 0x2fb40e086c704b6 0xf2c24081090ace))) (q (q (w 0x35c1e68e51012a 0x14b427389bd059e 0x842ec80250052 0x34017801f0006) (w 0x262401b400d8012 0x140058009001a 0x342001c0230006 0x8f400780071942)) (q (w 0xda400180130286 0x7c00280210bb2 0x4440c89bc8007 0xc44040078006) (w 0x21c5fb4009800e 0x51a006c0010006 0x11b454580d30066 0x6c13484d3075a)))) (q (q (q (w 0x344408180531032 0x3400380030e16 0x9c006400f8012 0x4600180070bb6) (w 0x235c2d1842d03d9 0x1a541a48c37005e 0xc4407180d301ce 0x40c134801b00da)) (q (w 0x3c40c8cf71a22 0x1c2c00881cd0052 0x3400280070006 0x3e018800b8016) (w 0x20644c4802b1379 0x40058015001e 0x772000c0050006 0x40c0a1829301a2))) (q (q (w 0x2410c80071a22 0x1400080031032 0x2ac4f04001801a 0x185c60982c700be) (w 0x185400040038002 0x1e0938000800b 0x2004c11f0001 0x11c000400b8c16)) (q (w 0x3e4be8000801b 0x2008c1990001 0x88c00040138be6 0x666428000802b) (w 0x200dc0d90001 0xcfc000401f973a 0x8e4d080008043 0x2012c8ff0001))))) (q (q (q (q (w 0x9fc000402791d2 0xae15a80008053 0x2016c2c50001 0xb64000402f85d6) (w 0xce03980008063 0x201ac0550001 0x391c00040378a4e 0x60a880008073)) (q (w 0xee0028a3b0035 0xc42f3801f1379 0xf61f78000803f 0x26f4015c3c90056) (w 0xe201fc01f000e 0x401083ef00ee 0x2401e81748073 0x7c1e4802b0036))) (q (q (w 0x26f200dc9bd007e 0x52c1f78c3f0042 0x1f7200fcac90292 0xf24000802107de) (w 0x1e003803a8003 0x143228a550002 0x26f2000c9bd0036 0x44373801f000e)) (q (w 0x262c02740018002 0x2e00589da800f 0xbd400c80a1022d 0x2afc5ab876716c6) (w 0x132c3118023082a 0x1754322800b006e 0x4a005c001004e 0x400680118066)))) (q (q (q (w 0x14003802c8033 0x6401880350052 0x5a003c59d0002 0x1c2ed8015004a) (w 0x1e000801906be 0x4006835f02fd 0x44004c0090496 0x1672003c001000e)) (q (w 0x1e0008007004e 0xc401a8005053d 0x2af40078c36800b 0x2fdc23684d30b56) (w 0xa400e80050006 0xd4006811d005e 0x2c0c5817f0062 0x6240c1804b0012))) (q (w 0x1c0188001006a 0x315a001c0010026 0x2428f80390996 0x178c0188035001a) (w 0x4c00080030286 0x2 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h79 h80 h88 h95 h97 h103 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457769 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4048,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1196,(R u98 Z2163 98),(R Z3122 u128 128)⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,Z1413,Z2339,Z3578⟩,⟨(R Z614 u80 80),Z1549,(R Z2641 u119 119),Z3849⟩,⟨(R u82 Z903 82),Z1905,(R (R Z2908 u88 88) u119 119),Z3954⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4067 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1277,Z2224,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1439,Z2370,Z3635⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1663 1) 34),Z2697,Z3879⟩,⟨Z962,Z2011,Z2960,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1328 82),Z2255,(R Z3229 u128 128)⟩,⟨⟨Z520,Z4162,Z520,Z520⟩,(R Z1495 u95 95),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3733⟩,⟨Z722,Z1764,(R Z2748 u119 119),Z3914⟩,⟨Z1023,(R Z2060 u103 103),Z3003,Z4014⟩⟩,⟨⟨⟨Z287,(R Z4113 u103 103),Z287,Z287⟩,(R Z1389 u95 95),Z2283,Z3458⟩,⟨Z554,Z1529,(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z796,(R u98 Z1829 98),Z2802,Z3934⟩,⟨(R u18 Z1083 18),(R Z2112 u97 97),(R u127 Z3061 127),(R Z4031 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4053 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1202,(R (R Z2193 u47 47) u59 59),(R u127 Z3153 127)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4134,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1424,Z2345,Z3593⟩,⟨Z628,Z1606,(R Z2646 u119 119),Z3860⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),Z2912,Z3958⟩⟩,⟨⟨⟨Z146,Z4071,Z146,Z146⟩,Z1285,Z2230,Z3209⟩,⟨⟨(R u65 Z450 65),Z4150,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1444,Z2376,Z3651⟩,⟨Z663,(R u34 Z1719 34),(R u55 Z2703 55),Z3899⟩,⟨Z966,Z2019,Z2965,Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4099,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1334 82),Z2259,Z3318⟩,⟨⟨Z532,Z4166,Z532,Z532⟩,Z1500,Z2488,Z3741⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z1794 u97 97) u103 103),Z2753,Z3918⟩,⟨Z1052,Z2070,Z3012,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4117,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1394,(R (R Z2302 u47 47) u61 61),Z3491⟩,⟨Z558,Z1534,Z2598,Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),(R u63 (R u55 Z2811 55) 63),Z3938⟩,⟨(R u18 Z1095 18),(R u34 Z2122 34),Z3071,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4058,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1248,Z2200,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1428,Z2358,Z3614⟩,⟨(R u79 Z646 79),(R (R Z1629 u31 31) u64 64),Z2678,Z3864⟩,⟨Z917,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z176,Z4075,Z176,Z176⟩,(R u18 Z1290 18),Z2236,Z3220⟩,⟨⟨(R Z484 u2 2),Z4154,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1470 u31 31) u61 61),Z2380,Z3670⟩,⟨Z695,(R u98 Z1737 98),(R u55 Z2713 55),Z3903⟩,⟨(R u18 Z981 18),Z2051,Z2978,Z4006⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4105 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1364 u31 31) u59 59),Z2266,Z3333⟩,⟨(R u79 Z543 79),Z1504,(R Z2538 u97 97),Z3759⟩,⟨Z788,(R u34 Z1810 34),Z2781,Z3924⟩,⟨Z1065,Z2091,Z3017,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4121,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1399,(R Z2323 u111 111),Z3521⟩,⟨Z588,Z1539,Z2623,Z3817⟩,⟨(R u82 (R u65 Z862 65) 82),Z1866,(R u63 (R u55 Z2823 55) 63),Z3944⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),(R (R Z3096 u59 59) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4062,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1265,Z2220,Z3175⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1433,Z2365,Z3619⟩,⟨Z651,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2682,Z3874⟩,⟨Z951,(R u55 Z1961 55),Z2946,Z3987⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4079 u103 103),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1316 82),Z2250,(R Z3224 u128 128)⟩,⟨⟨(R Z510 u66 66),Z4158,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1481,(R (R Z2459 u47 47) u64 64),Z3718⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2736,Z3909⟩,⟨(R u82 Z999 82),Z2055,Z2994,Z4010⟩⟩,⟨⟨⟨Z262,(R Z4109 u103 103),Z262,Z262⟩,Z1381,Z2270,Z3413⟩,⟨Z547,Z1513,(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨Z792,Z1824,Z2788,Z3929⟩,⟨Z1074,Z2103,(R u127 Z3051 127),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4126,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1404,(R Z2328 u111 111),Z3564⟩,⟨Z607,Z1545,Z2630,Z3837⟩,⟨(R u18 Z894 18),Z1887,(R u55 Z2866 55),(R Z3949 u103 103)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2157 98),Z3117,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4049,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1197,Z2170,(R Z3123 u128 128)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4131,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1414,Z2341,Z3579⟩,⟨(R Z616 u80 80),Z1550,(R Z2642 u119 119),Z3854⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R (R (R Z2909 u88 88) u119 119) u128 128),Z3955⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4068,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1280,Z2226,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1440,Z2371,Z3639⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),Z2699,Z3881⟩,⟨Z963,Z2013,Z2961,Z3995⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4093,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1329 82),Z2256,(R u127 Z3253 127)⟩,⟨⟨Z521,Z4163,Z521,Z521⟩,(R Z1496 u95 95),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3735⟩,⟨(R Z723 u80 80),Z1769,(R Z2749 u119 119),Z3915⟩,⟨Z1043,Z2064,Z3004,Z4015⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,(R Z1390 u95 95),(R (R Z2297 u47 47) u61 61),Z3471⟩,⟨(R u79 Z555 79),Z1530,(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨Z797,(R u98 Z1836 98),Z2804,Z3935⟩,⟨(R u18 Z1087 18),(R Z2114 u97 97),(R u127 Z3062 127),(R Z4032 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,(R (R Z2195 u47 47) u59 59),(R u127 Z3154 127)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4135,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1425,Z2354,Z3595⟩,⟨Z637,Z1617,Z2647,Z3861⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),Z2922,Z3959⟩⟩,⟨⟨⟨Z158,Z4072,Z158,Z158⟩,Z1286,Z2231,Z3211⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1446,Z2377,Z3654⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R u55 Z2704 55),(R Z3900 u23 23)⟩,⟨Z967,Z2020,Z2966,Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4101,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1337,Z2261,Z3325⟩,⟨⟨(R u79 Z539 79),Z4167,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1501,Z2511,Z3745⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z1795 u97 97) u103 103),Z2755,Z3921⟩,⟨Z1053,Z2076,Z3013,(R Z4019 u23 23)⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,Z1395,Z2307,Z3496⟩,⟨Z562,Z1535,(R u55 Z2600 55),Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),(R u63 (R u55 Z2814 55) 63),Z3939⟩,⟨(R u82 Z1107 82),(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4059,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1259,(R Z2217 u111 111),(R u127 Z3164 127)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1429,Z2359,Z3615⟩,⟨(R u79 Z647 79),(R (R Z1630 u31 31) u64 64),Z2679,Z3866⟩,⟨(R Z940 u23 23),(R u98 Z1944 98),(R (R Z2938 u59 59) u61 61),Z3983⟩⟩,⟨⟨⟨Z185,Z4076,Z185,Z185⟩,(R u18 Z1299 18),Z2240,Z3221⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,(R (R Z1471 u31 31) u61 61),Z2435,Z3683⟩,⟨Z704,(R u98 Z1739 98),Z2731,(R Z3906 u103 103)⟩,⟨(R u18 Z983 18),Z2052,Z2989,Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4106 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1366 u31 31) u59 59),Z2267,Z3337⟩,⟨(R u79 Z544 79),Z1506,(R Z2539 u97 97),Z3760⟩,⟨Z789,(R u34 Z1811 34),Z2782,Z3925⟩,⟨Z1069,Z2094,(R u127 Z3045 127),(R Z4024 u23 23)⟩⟩,⟨⟨⟨Z332,Z4122,Z332,Z332⟩,Z1400,(R Z2324 u111 111),Z3524⟩,⟨Z590,Z1540,Z2624,Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),Z1867,Z2859,Z3945⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3105,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1267,(R Z2221 u111 111),Z3177⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1436,Z2367,Z3620⟩,⟨Z653,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2690,Z3875⟩,⟨Z952,(R u55 Z1964 55),Z2955,Z3988⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4081,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1319 82),Z2252,(R Z3225 u128 128)⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1482,(R (R Z2460 u47 47) u64 64),Z3719⟩,⟨(R Z719 u80 80),Z1746,Z2744,Z3911⟩,⟨(R u82 Z1000 82),Z2056,Z2995,Z4011⟩⟩,⟨⟨⟨Z275,(R Z4110 u103 103),Z275,Z275⟩,Z1382,Z2273,Z3434⟩,⟨Z548,Z1516,(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨Z793,(R u98 Z1826 98),Z2793,Z3930⟩,⟨Z1076,Z2106,(R u127 Z3055 127),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R Z349 u103 103),Z4127,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1406,Z2329,Z3572⟩,⟨Z611,Z1546,Z2635,Z3840⟩,⟨(R u18 (R Z900 u2 2) 18),Z1898,(R u55 Z2869 55),Z3950⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2158 98),(R Z3118 u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1199,Z2174,(R u127 Z3151 127)⟩,⟨⟨(R Z401 u80 80),Z4132,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1421,Z2343,Z3589⟩,⟨(R Z617 u80 80),Z1551,(R Z2643 u119 119),Z3858⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R (R Z2910 u88 88) u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4069,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1282,Z2228,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1441,Z2374,Z3641⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1668 1) 34),Z2700,Z3895⟩,⟨Z964,Z2016,Z2962,Z3996⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4095,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1331 82),Z2257,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨⟨Z522,Z4164,Z522,Z522⟩,(R Z1497 u95 95),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3737⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1780,(R Z2750 u119 119),Z3916⟩,⟨(R Z1046 u23 23),Z2065,Z3007,Z4016⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,(R Z1392 u95 95),(R (R Z2299 u47 47) u61 61),Z3488⟩,⟨(R u79 Z556 79),Z1532,Z2594,Z3794⟩,⟨(R Z798 u15 15),(R u98 Z1837 98),Z2805,Z3936⟩,⟨(R u18 Z1089 18),(R Z2115 u97 97),(R u127 Z3063 127),(R Z4033 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1236,(R (R Z2196 u47 47) u59 59),(R u127 Z3161 127)⟩,⟨⟨Z406,Z4136,Z406,Z406⟩,Z1426,Z2356,Z3596⟩,⟨Z638,Z1618,Z2667,Z3862⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3960⟩⟩,⟨⟨⟨Z160,Z4073,Z160,Z160⟩,Z1287,Z2233,Z3212⟩,⟨⟨Z455,Z4152,Z455,Z455⟩,Z1447,Z2378,Z3656⟩,⟨Z669,(R u98 Z1735 98),Z2706,Z3901⟩,⟨(R u18 Z971 18),Z2021,Z2969,Z4004⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4103 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1341,Z2262,Z3327⟩,⟨Z541,Z1502,Z2525,Z3756⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1799,Z2762,(R Z3922 u23 23)⟩,⟨Z1063,Z2086,Z3015,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4119,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1397,Z2309,Z3498⟩,⟨Z565,Z1536,(R u55 Z2606 55),Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),Z1852,(R u63 (R u55 Z2817 55) 63),Z3942⟩,⟨(R u82 Z1108 82),(R u34 Z2131 34),(R (R Z3093 u59 59) u64 64),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4060,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1262,(R Z2218 u111 111),(R u127 Z3165 127)⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1430,Z2361,Z3616⟩,⟨(R u79 Z648 79),(R (R Z1631 u31 31) u64 64),Z2680,Z3868⟩,⟨Z948,(R u98 Z1948 98),Z2940,Z3984⟩⟩,⟨⟨⟨Z186,Z4077,Z186,Z186⟩,(R u18 Z1303 18),Z2242,Z3222⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2456 u47 47) u64 64),Z3697⟩,⟨Z705,(R u98 Z1740 98),Z2733,Z3907⟩,⟨(R u18 Z985 18),Z2053,Z2991,Z4008⟩⟩,⟨⟨⟨Z244,(R Z4107 u103 103),Z244,Z244⟩,(R (R Z1367 u31 31) u59 59),Z2268,Z3339⟩,⟨(R u79 Z545 79),Z1509,(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨Z790,(R u34 Z1813 34),Z2783,Z3926⟩,⟨Z1070,Z2097,(R u127 Z3049 127),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1401,(R Z2325 u111 111),Z3525⟩,⟨Z595,Z1541,Z2628,Z3833⟩,⟨(R u82 (R u65 Z866 65) 82),Z1875,(R u55 Z2863 55),Z3946⟩,⟨(R Z1126 u88 88),(R u98 Z2152 98),Z3111,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1273,(R Z2222 u111 111),Z3196⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1437,Z2368,Z3632⟩,⟨Z654,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),Z2691,Z3876⟩,⟨Z960,(R u55 Z1970 55),Z2957,Z3991⟩⟩,⟨⟨⟨Z194,Z4083,Z194,Z194⟩,(R u82 Z1323 82),Z2253,(R Z3226 u128 128)⟩,⟨⟨Z515,Z4160,Z515,Z515⟩,Z1493,Z2472,Z3722⟩,⟨(R Z720 u80 80),Z1751,Z2745,Z3912⟩,⟨(R u82 Z1010 82),Z2057,Z2997,Z4012⟩⟩,⟨⟨⟨Z276,(R Z4111 u103 103),Z276,Z276⟩,Z1387,Z2275,Z3452⟩,⟨(R u79 Z550 79),Z1527,(R u98 (R u82 Z2577 82) 98),Z3769⟩,⟨Z794,(R u98 Z1827 98),Z2794,Z3931⟩,⟨(R u18 Z1077 18),Z2109,(R u127 Z3056 127),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z353,Z4128,Z353,Z353⟩,Z1407,Z2332,Z3574⟩,⟨(R Z612 u80 80),Z1547,Z2636,Z3841⟩,⟨(R u82 Z901 82),(R (R Z1900 u97 97) u103 103),(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2160 98),(R Z3119 u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,(R (R Z2191 u47 47) u59 59),(R u127 Z3152 127)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4133,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1423,Z2344,Z3591⟩,⟨Z618,Z1552,(R Z2645 u119 119),Z3859⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),(R (R Z2911 u88 88) u128 128),Z3957⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,Z1283,Z2229,Z3208⟩,⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1442,Z2375,Z3642⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1669 1) 34),(R u55 Z2701 55),Z3896⟩,⟨Z965,Z2018,Z2964,Z3998⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4097,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1332 82),Z2258,Z3317⟩,⟨⟨Z528,Z4165,Z528,Z528⟩,(R Z1499 u95 95),(R (R Z2487 u80 80) u128 128),Z3739⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z1792,(R Z2752 u119 119),Z3917⟩,⟨Z1051,Z2067,Z3010,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4116,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1393 u95 95),(R (R Z2300 u47 47) u61 61),Z3489⟩,⟨(R u79 Z557 79),Z1533,(R u55 Z2595 55),Z3795⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),(R u63 (R u55 Z2808 55) 63),Z3937⟩,⟨(R u18 Z1094 18),Z2117,Z3068,Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4056,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1247,Z2199,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z417 1),Z4137,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1427,Z2357,Z3613⟩,⟨(R u79 Z645 79),(R (R Z1628 u31 31) u64 64),Z2670,Z3863⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z172,Z4074,Z172,Z172⟩,Z1288,Z2235,Z3213⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,(R (R Z1469 u31 31) u61 61),Z2379,Z3661⟩,⟨Z671,(R u98 Z1736 98),Z2710,Z3902⟩,⟨(R u18 Z974 18),Z2031,Z2977,Z4005⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4104 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1363 u31 31) u59 59),Z2265,Z3328⟩,⟨Z542,Z1503,(R Z2537 u97 97),Z3758⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1800 34),Z2776,Z3923⟩,⟨Z1064,Z2089,Z3016,(R (R Z4022 u23 23) u103 103)⟩⟩,⟨⟨⟨Z329,Z4120,Z329,Z329⟩,Z1398,Z2311,Z3505⟩,⟨Z584,Z1538,(R u55 Z2607 55),Z3816⟩,⟨(R u82 (R u65 Z859 65) 82),Z1854,(R u63 (R u55 Z2820 55) 63),(R Z3943 u23 23)⟩,⟨(R u82 Z1109 82),(R u98 Z2145 98),(R (R Z3094 u59 59) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4061,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1264,(R Z2219 u111 111),(R u127 Z3166 127)⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1432,Z2363,Z3618⟩,⟨Z650,(R (R (R Z1653 u80 80) u88 88) u95 95),Z2681,Z3873⟩,⟨Z950,(R u98 Z1949 98),Z2941,Z3986⟩⟩,⟨⟨⟨Z187,Z4078,Z187,Z187⟩,Z1311,Z2243,Z3223⟩,⟨⟨(R Z509 u66 66),Z4157,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1480,(R (R Z2458 u47 47) u64 64),Z3716⟩,⟨Z706,(R u98 Z1742 98),Z2735,Z3908⟩,⟨(R u82 Z998 82),Z2054,Z2992,Z4009⟩⟩,⟨⟨⟨Z249,(R Z4108 u103 103),Z249,Z249⟩,Z1369,Z2269,Z3341⟩,⟨Z546,Z1510,(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨Z791,(R u34 Z1815 34),Z2787,(R Z3928 u103 103)⟩,⟨Z1072,Z2102,(R u127 Z3050 127),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4124,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1403,(R Z2326 u111 111),Z3553⟩,⟨Z599,Z1542,Z2629,Z3835⟩,⟨(R u18 Z890 18),Z1886,(R u55 Z2865 55),Z3947⟩,⟨Z1167,(R u98 Z2154 98),Z3112,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1274,Z2223,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1438,Z2369,Z3633⟩,⟨(R u79 Z656 79),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),Z2696,Z3878⟩,⟨Z961,(R Z1980 u47 47),Z2959,(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4085,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1325 82),Z2254,(R Z3227 u128 128)⟩,⟨⟨Z516,Z4161,Z516,Z516⟩,(R Z1494 u95 95),(R (R Z2482 u111 111) u128 128),Z3724⟩,⟨(R Z721 u80 80),Z1763,(R Z2747 u119 119),Z3913⟩,⟨(R u82 Z1011 82),(R Z2059 u103 103),Z2998,Z4013⟩⟩,⟨⟨⟨Z282,(R Z4112 u103 103),Z282,Z282⟩,(R Z1388 u95 95),Z2276,Z3456⟩,⟨(R u79 Z551 79),Z1528,(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z795,(R u98 Z1828 98),Z2795,Z3933⟩,⟨(R u18 Z1082 18),(R Z2111 u97 97),(R u127 Z3057 127),(R Z4030 u23 23)⟩⟩,⟨⟨⟨Z383,Z4129,Z383,Z383⟩,Z1412,Z2333,Z3575⟩,⟨(R Z613 u80 80),Z1548,Z2640,Z3848⟩,⟨(R u82 Z902 82),(R (R Z1901 u97 97) u103 103),(R (R (R Z2907 u88 88) u119 119) u128 128),Z3952⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),(R Z3120 u128 128),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
