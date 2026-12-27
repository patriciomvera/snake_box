import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2521488 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 100065759117336) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 15638077641) (lf 7181459499)) (node (node (lf 1433735) (lf 1335402) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 6107603027) (lf 66528305946681)) (node (node (lf 118208171532423) (lf 16912449603) (lf 118208171532423) (lf 118208171532423)) (lf 94300641436780481642561560) (lf 123709622509769) (lf 3440927)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 139103053717661) (lf 3440987))) (node (node (node (lf 11208302727) (lf 95667980976156) (lf 11208302727) (lf 11208302727)) (lf 3825606697) (lf 5436448843) (lf 925803)) (node (node (lf 10403094675) (lf 126455514972206) (lf 10403094675) (lf 10403094675)) (lf 4094107701) (lf 7852433491) (lf 1121530463204868280)) (node (node (lf 119309428007061) (lf 138553095848026) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 9150593986187843141784) (lf 3244337)) (node (lf 157232310509594) (lf 1441187618913452080) (lf 15101296856) (lf 3211625))) (node (node (node (lf 2885902347) (lf 10940039198) (lf 2885902347) (lf 2885902347)) (lf 837764100167843978) (lf 15906480269) (lf 16175169768)) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (lf 31339772796951) (lf 1761367) (lf 139104664527069)) (node (node (lf 32437673615379) (lf 16913309820) (lf 32437673615379) (lf 32437673615379)) (lf 138001394393259) (lf 1126020867820175514) (lf 3277117)) (node (lf 35736342732825) (lf 1679561) (lf 7047274595) (lf 3506553))) (node (node (node (lf 918820095555379338) (lf 11677319203) (lf 918820095555379338) (lf 918820095555379338)) (lf 3288719399) (lf 15101206729) (lf 112434676557187076642734132)) (node (node (lf 47832447049751) (lf 119859653066816) (lf 47832447049751) (lf 47832447049751)) (lf 1107986675685179542) (lf 1777753) (lf 3350935)) (node (lf 102815008776331) (lf 33539064504349) (lf 105181121517887267174711324) (lf 3293511)) (node (lf 1859747) (lf 127008023044231) (lf 136905372803303) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 117657945423896) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 15638012041) (lf 68726792478797)) (node (node (lf 9731940489) (lf 16644333688) (lf 9731940489) (lf 9731940489)) (lf 92484965266054652776169490) (lf 120410953392339) (lf 1693419987324829752)) (node (node (lf 7895918115861830975622) (lf 15369683030) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288719529) (lf 119311441666201) (lf 3195173)) (node (lf 121506572230797) (lf 139101174472885) (lf 9298167940976811344028) (lf 3318163))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 12416524455) (lf 7315529805) (lf 876591)) (node (node (lf 12013723795) (lf 138550143057966) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 7852433429) (lf 138555311210682)) (node (node (lf 972878684850667668) (lf 131956428636256) (lf 972878684850667668) (lf 972878684850667668)) (lf 9150418326558640242840) (lf 1558296054712647754) (lf 3408183)) (node (lf 10671571094) (lf 12953551032) (lf 1859683) (lf 3309935))) (node (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (lf 4094042157) (lf 1712327) (lf 7852417075)) (node (node (lf 954862087250813074) (lf 117660227125306) (lf 954862087250813074) (lf 954862087250813074)) (lf 1396146674501828630) (lf 1540279456911474710) (lf 1139548161054703836)) (node (node (lf 50031738740763) (lf 138553901154406) (lf 50031738740763) (lf 50031738740763)) (lf 138001260044443) (lf 53332555817045) (lf 3440961)) (node (lf 53330676293661) (lf 1876173) (lf 6913024039) (lf 3375485))) (node (node (node (lf 1187979) (lf 12482723875) (lf 1187979) (lf 1187979)) (lf 11745444006) (lf 15101206673) (lf 139104664330421)) (node (node (lf 100615582834835) (lf 126456722931776) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136309) (lf 66526963769431) (lf 3547567)) (node (lf 120409073868939) (lf 68723570860061) (lf 139103322218715) (lf 3211601)) (node (lf 1417379) (lf 5973286983) (lf 136904835915945) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 126454038577176) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 58829979607051) (lf 139104396091597)) (node (node (lf 1204243) (lf 102266258800686) (lf 1204243) (lf 1204243)) (lf 102816619585683) (lf 119861130461395) (lf 136905641238745)) (node (node (lf 7896026205551422750854) (lf 136353804124246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 136903762026649) (lf 3326245)) (node (lf 990878240020267148) (lf 139100905971869) (lf 1843297) (lf 3490145))) (node (node (node (lf 92919001325703) (lf 10469810204) (lf 92919001325703) (lf 92919001325703)) (lf 15637749897) (lf 14832738507) (lf 7584194665)) (node (node (lf 14161436819) (lf 117659958689846) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 14295916693) (lf 1711436585663037500)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 32439015923739) (lf 121510733439179) (lf 3211577)) (node (lf 53328528793629) (lf 1581240) (lf 860261) (lf 3506547))) (node (node (node (lf 13624369291) (lf 123155906297886) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 62128917192781) (lf 203416228479026)) (node (node (lf 30238650343447) (lf 15369453626) (lf 30238650343447) (lf 30238650343447)) (lf 101717107957911) (lf 135804250415303) (lf 1139544861982818492)) (node (node (lf 120407194837147) (lf 136355548954736) (lf 120407194837147) (lf 120407194837147)) (lf 1126003273486385306) (lf 51133398294557) (lf 3178821)) (node (lf 53330676293649) (lf 12027736542807803314182) (lf 128108608413863) (lf 3506557))) (node (node (node (lf 11745353873) (lf 14362001443) (lf 11745353873) (lf 11745353873)) (lf 62126769446959) (lf 132505178579089) (lf 16712130791)) (node (node (lf 118208171548823) (lf 138551351017536) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 66526426882073) (lf 3277079)) (node (lf 8043618171440365453450) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3359063)) (node (lf 1876137) (lf 5436416009) (lf 8855486620552901755048) (lf 9664544784)))) (node (node (node (node (lf 4764917767) (lf 138548666662936) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 120410282221707) (lf 1135039063399366860)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 837769598262853778) (lf 119861130453138) (lf 1121531563521933528)) (node (node (lf 84628054252200188107210760) (lf 126458467762266) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280857) (lf 136903761928345) (lf 3309867)) (node (lf 990895282651824268) (lf 9298010295745849426076) (lf 1585320401323032608) (lf 3260771))) (node (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (lf 90068884478223274941366282) (lf 15906513101) (lf 7583965233)) (node (node (lf 86321931657363) (lf 15369420854) (lf 86321931657363) (lf 86321931657363)) (lf 16443220149) (lf 16443482325) (lf 139105067245789)) (node (node (lf 50029725442067) (lf 16108003440) (lf 50029725442067) (lf 50029725442067)) (lf 1414162721943142426) (lf 138003407790235) (lf 3440955)) (node (lf 35736342749201) (lf 811075) (lf 1908965) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 10604068894) (lf 112710479093899) (lf 112710479093899)) (lf 1062952877763674252) (lf 12396716465226405969936) (lf 8121131061)) (node (node (lf 47830836371475) (lf 136351925076026) (lf 47830836371475) (lf 47830836371475)) (lf 135801968418983) (lf 972895731106496662) (lf 3187075)) (node (lf 120407060603019) (lf 35738222026805) (lf 53332555767837) (lf 3293509)) (node (lf 811043) (lf 118210990497927) (lf 1108013067185733798) (lf 85771570872336))) (node (node (node (lf 1302667) (lf 15033720928) (lf 1302667) (lf 1302667)) (lf 35737416572945) (lf 132506252353681) (lf 16577781943)) (node (node (lf 100615985488019) (lf 15435874371) (lf 100615985488019) (lf 100615985488019)) (lf 35737953443865) (lf 103972048106303450790821912) (lf 3391773)) (node (lf 51129505521691) (lf 106115557187741) (lf 123709890928797) (lf 3539287)) (node (lf 1026919682631073954) (lf 14564270279) (lf 7315742795) (lf 85772107743256))))) (node (node (node (node (node (lf 548871) (lf 102264782405656) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 14027399305) (lf 7181262891)) (node (node (lf 1433759) (lf 16107044899) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 6107619411) (lf 1693419988130267224)) (node (node (lf 118209782210711) (lf 119861129461846) (lf 118209782210711) (lf 118209782210711)) (lf 106115288719541) (lf 136904298930391) (lf 3490079)) (node (lf 86322065875085) (lf 139100906021037) (lf 139103053652125) (lf 3490139))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (lf 7046832169) (lf 6241755211) (lf 925799)) (node (node (lf 12013707411) (lf 11677810734) (lf 12013707411) (lf 12013707411)) (lf 3825639445) (lf 5973385237) (lf 16980599003)) (node (node (lf 119309428007049) (lf 15369764960) (lf 119309428007049) (lf 119309428007049)) (lf 7084382990303170461848) (lf 9150593986187708924056) (lf 3162419)) (node (lf 157232310509590) (lf 1441187618913452064) (lf 15101296848) (lf 3309929))) (node (node (node (lf 5033385995) (lf 95668115193886) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 8707854109071898132620) (lf 16175169744)) (node (node (lf 117110136283283) (lf 138550679928886) (lf 117110136283283) (lf 117110136283283)) (lf 31339772698647) (lf 48934106587159) (lf 139104664527037)) (node (node (lf 50029859659795) (lf 15435907174) (lf 50029859659795) (lf 50029859659795)) (lf 138001394393243) (lf 9224362949183415074970) (lf 3350935)) (node (lf 53328528777241) (lf 1745097) (lf 7047274567) (lf 3539321))) (node (node (node (lf 918828891648401546) (lf 11678277678) (lf 918828891648401546) (lf 918828891648401546)) (lf 3154468903) (lf 16174948553) (lf 139104933028053)) (node (node (lf 47832446984199) (lf 123158187999296) (lf 47832446984199) (lf 47832446984199)) (lf 1107986125593821334) (lf 53332287348821) (lf 3416479)) (node (lf 120407194820747) (lf 68723570860085) (lf 105181121531399715324264476) (lf 3342663)) (node (lf 368681) (lf 1035945575462789254) (lf 132506789404873) (lf 102264245534736)))) (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 8560262142083443769480) (lf 68726792478765)) (node (node (lf 14026940557) (lf 16912449571) (lf 14026940557) (lf 14026940557)) (lf 102816619602099) (lf 118211795902611) (lf 136905775554777)) (node (node (lf 7896026205551489900690) (lf 126458199326806) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 106115288719513) (lf 136903762043033) (lf 3227941)) (node (lf 121506572181645) (lf 106115557073053) (lf 9298167940976811278492) (lf 3375457))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 5436448781) (lf 843823)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (lf 12685058227) (lf 14564368595) (lf 2072701)) (node (node (lf 7969822186296669536392) (lf 136354475212896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9150449853405433495704) (lf 1558296054712647706) (lf 3424567)) (node (lf 18144022470681) (lf 12953551032) (lf 106993846205060452603936802) (lf 3359091))) (node (node (node (lf 1400971) (lf 10603749406) (lf 1400971) (lf 1400971)) (lf 3288702989) (lf 1663175) (lf 203417436569682)) (node (node (lf 954862087519248530) (lf 119859250413626) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 1540279456911376406) (lf 1139548161054703804)) (node (node (lf 87421711769747) (lf 16107044970) (lf 87421711769747) (lf 87421711769747)) (lf 846779546229620890) (lf 53332555817037) (lf 3506497)) (node (lf 35736342700049) (lf 1876181) (lf 6912794663) (lf 3391869))) (node (node (node (lf 10671497351) (lf 12483584058) (lf 10671497351) (lf 10671497351)) (lf 35737416622125) (lf 16174948497) (lf 1135043461982748852)) (node (node (lf 118207768879251) (lf 12885770304) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558569) (lf 53332287348761) (lf 3383707)) (node (lf 8043492070650799079562) (lf 68723839311925) (lf 123709890977949) (lf 3244369)) (node (lf 1482915) (lf 7047028807) (lf 136905372803273) (lf 123154966773776)))) (node (node (node (node (lf 89070240874630) (lf 10201415704) (lf 89070240874630) (lf 89070240874630)) (lf 8486285992611741450374) (lf 12175328511995280900106) (lf 139104396091565)) (node (node (lf 1812111379) (lf 105564793733166) (lf 1812111379) (lf 1812111379)) (lf 837769598330101922) (lf 981902380739747986) (lf 136905641238713)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 136904298930377) (lf 3162407)) (node (lf 990895282651873428) (lf 139100905906333) (lf 53332555800609) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 15369207836) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 15906480331) (lf 7584194609)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622741) (lf 14832836821) (lf 1711436585662906428)) (node (node (lf 17044376608779) (lf 868453) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001642) (lf 138003542139091) (lf 3277113)) (node (lf 18144022437905) (lf 581699) (lf 893029) (lf 3539315))) (node (node (node (lf 15944059559947) (lf 10604027934) (lf 15944059559947) (lf 15944059559947)) (lf 12684992653) (lf 53331750395921) (lf 2007157)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 118211661586583) (lf 2056439)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 9224218816401005428890) (lf 51133398229021) (lf 3195205)) (node (lf 319523) (lf 14430052551) (lf 1108013067185963206) (lf 3539325))) (node (node (node (lf 1302673) (lf 14362632278) (lf 1302673) (lf 1302673)) (lf 62125695688721) (lf 132506252353737) (lf 16712130775)) (node (node (lf 100615582834823) (lf 14362001475) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136281) (lf 66526963769429) (lf 3375385)) (node (lf 8043618172539877081226) (lf 95509714830349899516968988) (lf 121510733389981) (lf 3408215)) (node (lf 1482925) (lf 7047159881) (lf 9150634525732254580904) (lf 131951059927056)))) (node (node (node (node (lf 4765048839) (lf 86871887822876) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 14698504331) (lf 1135039063399366828)) (node (node (lf 5570256915) (lf 123156980039726) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 1744981) (lf 1121531563521933496)) (node (node (lf 101715094462613) (lf 14630600794) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 9150593986187843240136) (lf 3326251)) (node (lf 1302559) (lf 9298023808193998979228) (lf 1585320401054597152) (lf 3309923))) (node (node (node (lf 900812294115631238) (lf 136349911810076) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082665643) (lf 14027432077) (lf 62129722695729)) (node (node (lf 99516071190675) (lf 126456051843126) (lf 99516071190675) (lf 99516071190675)) (lf 16443154581) (lf 14832803989) (lf 139105067180253)) (node (node (lf 32437539397643) (lf 16643981413) (lf 32437539397643) (lf 32437539397643)) (lf 103916399648939) (lf 1126020867820241098) (lf 3506491)) (node (lf 53328528793617) (lf 598083) (lf 1941733) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 131951999451166) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 15101206733) (lf 8389566549)) (node (node (lf 47832446984211) (lf 138550948364346) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 1108004270019068054) (lf 3260675)) (node (lf 120409073885339) (lf 35738222026797) (lf 68725987057741) (lf 3342661)) (node (lf 1368227) (lf 15503909063) (lf 1108012517094375590) (lf 86871082516496))) (node (node (node (lf 1433739) (lf 15435874339) (lf 1433739) (lf 1433739)) (lf 62126769446953) (lf 8855446076609772716176) (lf 16577650871)) (node (node (lf 118208171532435) (lf 868419) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023593) (lf 123709622509781) (lf 3522845)) (node (lf 51129237069845) (lf 139101174472891) (lf 139103322218701) (lf 3293529)) (node (lf 1368103) (lf 15638012103) (lf 7315742763) (lf 86871619387416))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105563317338136) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 15638143177) (lf 58830516477995)) (node (node (lf 783713206245867654) (lf 16107462768) (lf 783713206245867654) (lf 783713206245867654)) (lf 3959857203) (lf 5839151123) (lf 1693419988130267192)) (node (node (lf 118209782145159) (lf 123159664394326) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 123709622509721) (lf 3522847)) (node (lf 103914386186389) (lf 139100906021021) (lf 9298167940976811344076) (lf 3539291))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 7046897705) (lf 7315497035) (lf 925743)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (lf 7852204085) (lf 7852499029) (lf 16980598971)) (node (node (lf 828746454143238280) (lf 126458870415456) (lf 828746454143238280) (lf 828746454143238280)) (lf 9150449853405433594024) (lf 1794139) (lf 3277107)) (node (lf 157232243359766) (lf 1441187618913386528) (lf 15101264080) (lf 3309933))) (node (node (node (lf 5033517067) (lf 100066161770526) (lf 5033517067) (lf 5033517067)) (lf 4094009387) (lf 14027415751) (lf 16175136976)) (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 11437233557518980268054) (lf 1540279456911474758) (lf 139104664395965)) (node (node (lf 32437673615371) (lf 131956831289446) (lf 32437673615371) (lf 32437673615371)) (lf 102816351084699) (lf 1126020317460381850) (lf 3375425)) (node (lf 35736342732817) (lf 1876169) (lf 7047274535) (lf 3187075))) (node (node (node (lf 10671497355) (lf 12214255651) (lf 10671497355) (lf 10671497355)) (lf 1360113478899417126) (lf 14027399313) (lf 139104933028021)) (node (node (lf 84022336846697872777953286) (lf 12885729344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1515577) (lf 48934106603545) (lf 3449251)) (node (lf 120409073901723) (lf 33539064438813) (lf 123709890978005) (lf 3293515)) (node (lf 10773348927599370633250) (lf 1646665) (lf 132506789404841) (lf 105562780467216)))) (node (node (node (node (lf 1204363) (lf 123155503644696) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 1663051) (lf 68726792233005)) (node (node (lf 14026940553) (lf 16912769148) (lf 14026940553) (lf 14026940553)) (lf 100617462112403) (lf 120410819158163) (lf 136905775456473)) (node (node (lf 7896026202252887867526) (lf 14362165334) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136902151184567) (lf 136904298930389) (lf 3260709)) (node (lf 121508719730837) (lf 139101174472877) (lf 9298154428528259072156) (lf 3408225))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 7315628109) (lf 1648379043383132206)) (node (node (lf 12013756563) (lf 105565330604086) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 14832804051) (lf 68727329235005)) (node (node (lf 972878684850667656) (lf 138553498501216) (lf 972878684850667656) (lf 972878684850667656)) (lf 9150449853405299277976) (lf 1558296054712582170) (lf 3506487)) (node (lf 18144022470673) (lf 12953551032) (lf 15302680738) (lf 3391859))) (node (node (node (lf 1663115) (lf 117658348077086) (lf 1663115) (lf 1663115)) (lf 7315365933) (lf 13960298694) (lf 203417436569650)) (node (node (lf 954862087519273109) (lf 123157785346106) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396146124410372118) (lf 1540278906820018198) (lf 1139548161054572732)) (node (node (lf 87421711769739) (lf 16643981418) (lf 87421711769739) (lf 87421711769739)) (lf 1126003273486450858) (lf 68725987057755) (lf 3522881)) (node (lf 53328528744465) (lf 125358554317000) (lf 135805324288199) (lf 3416479))) (node (node (node (lf 11745239175) (lf 12885426211) (lf 11745239175) (lf 11745239175)) (lf 35737416622121) (lf 132506252353741) (lf 1117027413064843444)) (node (node (lf 87421443301511) (lf 131954281152576) (lf 87421443301511) (lf 87421443301511)) (lf 35737953558553) (lf 66526426882121) (lf 3178773)) (node (lf 8043618172539944263826) (lf 68723839311917) (lf 139103053766869) (lf 3162451)) (node (lf 1417385) (lf 5973352521) (lf 136905372803241) (lf 15369109520)))) (node (node (node (node (lf 2617319431) (lf 131951596797976) (lf 2617319431) (lf 2617319431)) (lf 8486322021408760414342) (lf 14698520779) (lf 132507057627309)) (node (node (lf 3422724115) (lf 11677491246) (lf 3422724115) (lf 3422724115)) (lf 819754100241744018) (lf 117661972979858) (lf 136905641107641)) (node (node (lf 48932092911641) (lf 123159932829786) (lf 48932092911641) (lf 48932092911641)) (lf 106115288703129) (lf 123709622395033) (lf 3309863)) (node (lf 990895282651873420) (lf 7084401006900703232156) (lf 1585320401323098192) (lf 3539297))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 13758980237) (lf 7584161873)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 16443187381) (lf 16443449557) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 1876074) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272303001626) (lf 138003407855819) (lf 3359035)) (node (lf 35736342749209) (lf 614467) (lf 958565) (lf 3342709))) (node (node (node (lf 86321394720907) (lf 15369224222) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 53331750363153) (lf 8389599349)) (node (node (lf 47832447000599) (lf 12483117114) (lf 47832447000599) (lf 47832447000599)) (lf 135802102669463) (lf 135804116164759) (lf 2048246)) (node (node (lf 120407060603027) (lf 138555109113976) (lf 120407060603027) (lf 120407060603027)) (lf 1126002723126591642) (lf 68725718605853) (lf 3227973)) (node (lf 352291) (lf 15503794375) (lf 1108013067185963174) (lf 3383707))) (node (node (node (lf 1433745) (lf 14630469667) (lf 1433745) (lf 1433745)) (lf 35737416605713) (lf 123709085524113) (lf 16712130743)) (node (node (lf 118207768879239) (lf 14630469699) (lf 118207768879239) (lf 118207768879239)) (lf 35737953542169) (lf 66526963769417) (lf 3424537)) (node (lf 1286173) (lf 106115557187765) (lf 139103053766813) (lf 3424599)) (node (lf 1876141) (lf 7047028745) (lf 9150666052578913616040) (lf 136349106503696)))) (node (node (node (node (lf 1122439) (lf 10469269532) (lf 1122439) (lf 1122439)) (lf 3825541159) (lf 119860459298954) (lf 1080994217999302828)) (node (node (lf 5570453523) (lf 11677769774) (lf 5570453523) (lf 5570453523)) (lf 4094074931) (lf 5973385299) (lf 1121531563521802424)) (node (node (lf 101715094446217) (lf 131956025983066) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184553) (lf 8265118743802991411352) (lf 3359023)) (node (lf 18144022454295) (lf 1581121) (lf 123709890961617) (lf 3342691))) (node (node (node (lf 900812294652502150) (lf 138548935098396) (lf 900812294652502150) (lf 900812294652502150)) (lf 102816082649227) (lf 15906611405) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 12214681654) (lf 117108257235091) (lf 117108257235091)) (lf 9002857885867424759956) (lf 16443416725) (lf 139105067180221)) (node (node (lf 50029725442059) (lf 16644874360) (lf 50029725442059) (lf 50029725442059)) (lf 138001394393267) (lf 990912328639266970) (lf 3522875)) (node (lf 53330676293663) (lf 630857) (lf 2007269) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 136350046027806) (lf 112710479126669) (lf 112710479126669)) (lf 26941189349415) (lf 16174948557) (lf 68727597867093)) (node (node (lf 30238650327047) (lf 12885450816) (lf 30238650327047) (lf 30238650327047)) (lf 1107986675685277862) (lf 1108004270018969750) (lf 3293443)) (node (lf 102815008776339) (lf 35738222026781) (lf 53332555702301) (lf 3162439)) (node (lf 1400995) (lf 14430036103) (lf 1908841) (lf 10939924496))) (node (node (node (lf 11745353863) (lf 15436374118) (lf 11745353863) (lf 11745353863)) (lf 62126769446929) (lf 1728595) (lf 1117028512710705334)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023577) (lf 136903762043093) (lf 3359007)) (node (lf 51131384569877) (lf 103916399665309) (lf 123709890863261) (lf 3359067)) (node (lf 30239724216359) (lf 13490512009) (lf 59930565173323) (lf 10939990040))))) (node (node (node (node (node (lf 1138823) (lf 10201096216) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 14564270217) (lf 1941613)) (node (node (lf 1187857) (lf 16643981347) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 102157552558725185994768402) (lf 1693419988130136120)) (node (node (lf 6715326495144419672198) (lf 14362124374) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614297269) (lf 136903762043081) (lf 3178789)) (node (lf 121506572230805) (lf 106115557138589) (lf 8265136760400524181660) (lf 3244381))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 7046766601) (lf 6241787981) (lf 876647)) (node (node (lf 10403111059) (lf 136351119769646) (lf 10403111059) (lf 10403111059)) (lf 7852236853) (lf 6241820693) (lf 16846119099)) (node (node (lf 972861642219094152) (lf 15033253984) (lf 972861642219094152) (lf 972861642219094152)) (lf 9150449853405433594008) (lf 51133398212635) (lf 3359031)) (node (lf 10671579287) (lf 1441187618644951072) (lf 123709823844560) (lf 3285391))) (node (node (node (lf 1155211) (lf 102265185058846) (lf 1155211) (lf 1155211)) (lf 7315234859) (lf 1712331) (lf 132506990739664)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828646) (lf 12617969311018801217558) (lf 139104127525053)) (node (node (lf 50029859659787) (lf 136354877866086) (lf 50029859659787) (lf 50029859659787)) (lf 138001260109995) (lf 1810525) (lf 3408193)) (node (lf 53328528777233) (lf 1745101) (lf 6913024071) (lf 3219847))) (node (node (node (lf 11745239179) (lf 12215148598) (lf 11745239179) (lf 11745239179)) (lf 11745452199) (lf 16175079633) (lf 136905641074869)) (node (node (lf 87421443301523) (lf 15369502784) (lf 87421443301523) (lf 87421443301523)) (lf 35737953558581) (lf 53332287348809) (lf 3514795)) (node (lf 120409073868947) (lf 68723570860077) (lf 123709890977997) (lf 3342667)) (node (lf 1384611) (lf 5436416071) (lf 136904835915977) (lf 117657408552976)))) (node (node (node (node (lf 1335435) (lf 15369175064) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 58829979623499) (lf 110016382146554406048989228)) (node (node (lf 114358941221000) (lf 100067235512366) (lf 114358941221000) (lf 114358941221000)) (lf 102816485367955) (lf 120410953375891) (lf 136905775456441)) (node (node (lf 7896026205551489900678) (lf 131955757547606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 123709622493337) (lf 3309861)) (node (lf 846763051944411276) (lf 139101174472861) (lf 9298167940976408625308) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 14027432139) (lf 1974385)) (node (node (lf 14161240211) (lf 12214362166) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 16443416787) (lf 1711436585663037532)) (node (node (lf 972878684850651272) (lf 15435874405) (lf 972878684850651272) (lf 972878684850651272)) (lf 1531963) (lf 1558295504352788506) (lf 3522871)) (node (lf 35736342749213) (lf 1581244) (lf 827491) (lf 3424627))) (node (node (node (lf 11476885643) (lf 119857371365406) (lf 11476885643) (lf 11476885643)) (lf 12684992683) (lf 1712209) (lf 203417436438578)) (node (node (lf 1237015) (lf 12483076154) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 119311441748119) (lf 1139548160517701820)) (node (node (lf 102815008792731) (lf 16912449642) (lf 102815008792731) (lf 102815008792731)) (lf 1126003273486450842) (lf 53332555816989) (lf 3547567)) (node (lf 53330676293657) (lf 1630279) (lf 135805324288167) (lf 3441021))) (node (node (node (lf 1187975) (lf 12886237248) (lf 1187975) (lf 1187975)) (lf 35737416622097) (lf 123709085556881) (lf 1135041811574325428)) (node (node (lf 100615985504407) (lf 136352327729216) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 48934106505241) (lf 3277077)) (node (lf 8043618172539944263818) (lf 68723839311901) (lf 121510733455517) (lf 3342675)) (node (lf 1482921) (lf 7047094345) (lf 132506789159081) (lf 126453501706256)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 8486322024707295297670) (lf 13758980235) (lf 139104127393965)) (node (node (lf 1812127763) (lf 117659421818926) (lf 1812127763) (lf 1812127763)) (lf 837768498751226002) (lf 119860996235410) (lf 136904835801273)) (node (node (lf 84628054252200188107210772) (lf 15369715802) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184565) (lf 136904298930329) (lf 3244331)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 1585320401323098144) (lf 3162467))) (node (node (node (lf 110511187435657) (lf 10469851164) (lf 110511187435657) (lf 110511187435657)) (lf 58827831894059) (lf 14832771277) (lf 7584161841)) (node (node (lf 10182981059645553156114) (lf 12214640694) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12685058197) (lf 14564368533) (lf 139105067245805)) (node (node (lf 50029859676187) (lf 16107044965) (lf 50029859676187) (lf 50029859676187)) (lf 1414163272302936090) (lf 120410684874907) (lf 3391803)) (node (lf 53328528793625) (lf 680003) (lf 1876195) (lf 3252619))) (node (node (node (lf 95118293049483) (lf 126454441230366) (lf 95118293049483) (lf 95118293049483)) (lf 15906218125) (lf 62128917192721) (lf 8121131093)) (node (node (lf 30238650327059) (lf 131953878499386) (lf 30238650327059) (lf 30238650327059)) (lf 100617327796375) (lf 1108004270019068102) (lf 3162371)) (node (lf 102814874558603) (lf 1548349) (lf 68725987057749) (lf 3260741)) (node (lf 417827) (lf 127008023060679) (lf 1044962122311188646) (lf 83572547584016))) (node (node (node (lf 11745353867) (lf 14631067738) (lf 11745353867) (lf 11745353867)) (lf 62126769446957) (lf 132505178546321) (lf 16577781975)) (node (node (lf 118209782161559) (lf 15033172035) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 66526963769369) (lf 3490073)) (node (lf 33537319477275) (lf 106115557187757) (lf 139103322218709) (lf 3490135)) (node (lf 1876149) (lf 14027399367) (lf 7315742819) (lf 138548129792016)))) (node (node (node (node (lf 10134560903) (lf 10940022812) (lf 10134560903) (lf 10134560903)) (lf 7046766631) (lf 1679437) (lf 1135037413527748780)) (node (node (lf 10134659219) (lf 15369355310) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 6241820755) (lf 1121531562716496056)) (node (node (lf 119307280490633) (lf 136354072559706) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184537) (lf 9150562459341049888920) (lf 3211569)) (node (lf 1288047087694594070) (lf 35738222010417) (lf 123709823844560) (lf 3178857))) (node (node (node (lf 1138699) (lf 10603487262) (lf 1138699) (lf 1138699)) (lf 783720904639398026) (lf 14832738445) (lf 132506990739664)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 9003002018649834406036) (lf 139105067049149)) (node (node (lf 50031738724379) (lf 16912449637) (lf 50031738724379) (lf 50031738724379)) (lf 103916399583387) (lf 1126020867820241050) (lf 3244349)) (node (lf 18143888220177) (lf 11953940565911115726914) (lf 1892455) (lf 3449251))) (node (node (node (lf 112711552966797) (lf 138549069316126) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 14027432081) (lf 68727597867061)) (node (node (lf 47830836371463) (lf 117660629778496) (lf 47830836371463) (lf 47830836371463)) (lf 1107986675685277846) (lf 1108003719927611542) (lf 3326211)) (node (lf 120407194820755) (lf 68723839311931) (lf 68725987057693) (lf 3211591)) (node (lf 1466531) (lf 15503777927) (lf 108807456308923179341512744) (lf 95667175669776))) (node (node (node (lf 1302663) (lf 868387) (lf 1302663) (lf 1302663)) (lf 91882494582086001678942224) (lf 5839167571) (lf 2039929)) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (lf 94298575369917379513745432) (lf 119311441764505) (lf 3408159)) (node (lf 85837127663781805736280084) (lf 139100906021045) (lf 139103322218653) (lf 3391835)) (node (lf 56628540137479) (lf 14564335817) (lf 7181459531) (lf 95667712540696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9ce139827d1125 0x9cc3ef82710fc9 0x228403a87ee84e7 0xf324abc6230c4a) (w 0x1894450495987fe 0x18ac452495b928a 0x1bf24adc95b0c46 0x25763a286fd8faa)) (q (w 0x13dc408495f833e 0x258e3ea874492c3 0x20524b2c95d0749 0x259e4a8892909ee) (w 0x1d324b4c149033d 0x2584492474d8dd2 0x1b9c3a54961928e 0x1ef24b5c703074e))) (q (q (w 0x25be3a4896d8f7e 0x9f41d349718d0a 0x25d60a488cc92e7 0x1c724bbc5090799) (w 0x1efc3c7471d8faa 0x166c4bdc7bd12f3 0x166a4bfc68712fb 0x1bf43c54981837a)) (q (w 0x26163ea87b89307 0x261e37287bd0d0d 0x1c9a39ac7d50e69 0xb9416f4985930a) (w 0x262e11585f49313 0xf32217c42f12b1 0xf32232c45f08ca 0x1ba43824417882e)))) (q (q (q (w 0x263607089688e0b 0xd7441c498f837a 0x264e31389449323 0x5240d049958c42) (w 0x1faa4ccc1bd132f 0x1fba4cdc1bd0372 0x1c8a4cec7e707b6 0xbbc16347238f8a)) (q (w 0xfec2e885f2933f 0x191421c86409343 0xfdc1ff84dc9347 0xfdc22e83cc934b) (w 0x6dc06881a2934f 0x26ae39a87449353 0x15a447849ad8666 0x10ba4d7c8e111c6))) (q (q (w 0x14fc2d085a30956 0x1edc3aa49b18a82 0x17524d9c3bf0f0e 0x19d42f089b58416) (w 0x23b444988ad11d2 0x19ec36a49b791de 0x26ee4ae81a29373 0xde446d49bd874a)) (q (w 0xc540fc49bf91e2 0x270e28a85a49383 0x26fc1c783851189 0x1f2c3e6878c937f) (w 0x271e23385a4938b 0x27261c286a5069d 0x6a24e5c6770da9 0x210c44b89cd81e2))))) (q (q (q (q (w 0x27464398012939f 0x1f224e9c083111d 0x1e4c3c849d58dd6 0x16644ecc74b13af) (w 0xc7c28b86a093b7 0x27762dc85bd127a 0x1caa4efc4730b49 0x2786165872b8dca)) (q (w 0x1d1a4f1c9830b31 0x4a4f2c7cb0f9a 0x1df24f3c15502b2 0x27a63c5877d8faa) (w 0x1bfc4f5c7cd0e6d 0x21ac4f388ca93db 0x21de43b801293cf 0x279c0ad815302ae))) (q (q (w 0x27be3be87c893cf 0x4a4f8c88d0025 0x21e4009486f90de 0x21ae435801293e7) (w 0x1c441df86e10eb5 0x27de23083cc93eb 0x16842d2857b0aee 0x27ee1ed844c93f3)) (q (w 0x168a4fbc56713ed 0x143c1e6857b08b6 0xf324fec9f90a2a 0xeba4ffc57b0aee) (w 0xc6c4e04a01871a 0x15c420a85409383 0x13fc4bb4a038d46 0x28164ec83a492ef)))) (q (q (q (w 0x5b2503c07913e5 0xf320b6c16f001a 0x1f54393416f88b6 0x282e4b786869413) (w 0xb2c506ca090e89 0x284633d82de941f 0xb2c509c6e70e59 0x16f43644a158e06)) (q (w 0x1efc3ba4a178b76 0x132c50dc7011433 0x287e3ea8770943b 0x1cac3804a218f72) (w 0x1c0c50982cc9447 0x289e0538110944b 0x492433c8670025 0x2442514c30b01de))) (q (q (w 0x28ae46f88b105de 0xf32516c20b05c5 0xa1c1664a2f8ae2 0x22c427488c09463) (w 0x287c3c54a33916a 0x28de3e687ca946b 0x1a72381c6e70e05 0x258c3b84a398a16)) (q (w 0x238c177892a8ee3 0x1f1c3844963916a 0x166251dc1e50e62 0x230a373c6e70f22) (w 0x27023c8c8b913fa 0xddc1bd8941111a 0x242443981f8947b 0x28fe3a883be90e7)))))) (q (q (q (q (q (w 0x29060ee81df0699 0x290e2dd85bd0d95 0x29063528a411382 0x22364a0888d03f1) (w 0x291618a831b1482 0x291e312862b0bbd 0x1b860f286e10e21 0xa8e1df82a30eb6)) (q (w 0x6a2388c6a50da9 0x292e0ae8a4981ce 0xd3a526c3770755 0x123c26d4a4f86f6) (w 0x76c0ef82e294a3 0x2956308863e94a7 0x295e0b0815d0025 0xcd452cc9eb0e51))) (q (q (w 0x2976143833494b7 0x6a252fc6a30da9 0x298e07c8a6182be 0x1dfa532c47313fd) (w 0x29a63b98a678f9a 0x242a535c4830a55 0x190a536c90f0bc2 0x120c4274a6f8c22)) (q (w 0x8142f285d894e3 0x24b450081f894e7 0xec243cc8791246 0x6340654a758616) (w 0x2120c6c2b70976 0xf3253bc44d009a 0x29e62d1844d0862 0x29e253dca1d0345)))) (q (q (q (w 0x27c0c64a7d88b6 0x636097812d0b42 0xadc05081850195 0x28a40c681a9096e) (w 0x63618583ad01de 0x2162514c41b0a75 0x2a0642d8a7f8c42 0x2a0e1af835d1079)) (q (w 0x2a16469835d1069 0x2382538c6a714e1 0x2352543c6a70906 0x2a2e4488a898c52) (w 0x2a3641b836f129d 0x119c321825104d1 0x25ae4b581a2951f 0x4a548c8630025))) (q (q (w 0x32a529c67b14a6 0x2a4e05084bb030e 0x245254ac2ad0195 0x191254bc82f026e) (w 0xe4c0cb49a7934e 0x122c26d4a998b06 0x84a54ec4ff1537 0x10042f9421383b6)) (q (w 0x252a54fc6430c82 0x20d2550c6270c46 0x2a8e4698857026a 0x2a961ba828b0699) (w 0x2a9e2dc85bd0d35 0x2aa6074829105bd 0x2aae1ff84050c89 0x2ab64a586291149))))) (q (q (q (q (w 0x2abe31286211145 0x13a44534aad955a 0x18a44934ab1912e 0x245255ac89b1567) (w 0x2ade417892d0aaa 0x1ef455cc6550d0d 0x7bc19346e58dca 0x7cc19443278656)) (q (w 0x1ee455c432b83da 0x2ae613783a68f7b 0x1eba39bc7370665 0x2aee39c87af8f7e) (w 0x187a3eac7d50f55 0x8bc32286410872 0x7cc1924abd83e2 0x19543594abf83da))) (q (q (w 0x2b0e37187cb1583 0xe8a562c3a30e8e 0x2b263598ac793ca 0x1ca24f2c9e50d65) (w 0x2b363d68acb8f9a 0x275635989d50f55 0xe62567c22f0815 0x1ee434443998562)) (q (w 0x40407d801295a3 0x2b562dd861e95a7 0x2b5e15482b1069d 0x28dc3dd4ad98da6) (w 0xe8c4d5833495b7 0x8fa56fc28715bb 0x295c1a78355049e 0x295e369807900fe)))) (q (q (q (w 0x1a12570c7c50dad 0x13dc3434ae38bba 0x2b9e32a885c95cb 0x19323d6c7cd0f59) (w 0x295a3d5c6eb0f56 0x101c01d4a578522 0x251c33b891095d3 0x19c4339890a95d7)) (q (w 0xbbc4754aeb95d6 0x2b9c42f4aed929a 0x1b6436b800495cf 0x1bac39382c88daf) (w 0x2bbe32a864e8db3 0x26143444af1850e 0xb2257ac2cb15e7 0x1bac3938af7850e))) (q (q (w 0xe8c393c7450dd7 0xd5c1d14af986be 0xbb4177881695f7 0x236411b88a695fb) (w 0x223c1778892846f 0x2c0623183cc95ff 0x2b92374c6e90e79 0xbbc1d3473d85e6)) (q (w 0x2c0e4bd868895cb 0x2c1632983570d99 0x212252cca59058d 0x19d44954b0785de) (w 0x15b45174b09916a 0x19b2585c53b145f 0x28341644b0d896a 0x25dc07584d8961f))))))) (q (q (q (q (q (q (w 0x2c4e32986cc9623 0x59c29f4b158a8e 0x1b3c15c86c8962f 0x2c6e25784949633) (w 0x18fa58ec3090755 0x181c31f4b1f8bc6 0x2c8e25c86ce9643 0x1d443b6c7c50ed9)) (q (w 0x27de2b289f6964b 0x167a593c5a10b4a 0x20c5484b2988ce 0x17743444b2b80fe) (w 0x1b32597c645165b 0x9bc3f94b3186f6 0x96c1388b33914a 0x2cce1398b32966b))) (q (q (w 0xf3259bc2f311dd 0x137c26d83d309f6 0x14041e984dc9673 0x2cf62b383cc9677) (w 0x137a59fc369104d 0xf325a0c029005a 0x269426d8b438966 0xf4c2264b45886e)) (q (w 0x8cc3718736968f 0x14041e646e38e52 0x144c1e6473789f6 0x2b2e565877e9693) (w 0x19ba5a5c1ed0659 0x2d3634c869f056a 0x1b525a7c5651679 0x13c43434b518d4e)))) (q (q (q (w 0x193a5aac65516a7 0x8bc2f849d593aa 0x5ba5abc6990d3a 0x119c226416f88c2) (w 0x2d6e114821296b3 0x4a5aec2e305be 0xac41d747fd8ffa 0x2b843a84b5f8762)) (q (w 0x16823a8c3bf000a 0x4a570c4db095a 0x11cc1e641e783ce 0x1a642de8b4c88e7) (w 0x169421b85a096c3 0xf041e3851f16c7 0x27d64fa81e496cb 0x2d9e2d183ff0b41))) (q (q (w 0x12525b4c4b50d91 0x28142cb4b6b8956 0x16241e3858a940b 0x115e22b859a8b13) (w 0x1a722c5c5690d99 0x136a5b6c699045e 0x165a5b7c4df07f2 0x2dce0cf8b719306)) (q (w 0x2dd62a284310a7d 0xb7a5bbc0d3033d 0x1f3437f4b79851a 0xcd44f681a096f7) (w 0x2dfe1af81b916fb 0xb225c0c46f0b45 0x120c143852b1596 0x10041fb85d89597))))) (q (q (q (q (w 0x2e164f683369707 0x1b225c3c50309b5 0x288c0d14b8984aa 0xe8a5c6c2c91717) (w 0x282c1d14b8f86de 0x187e21e861e9417 0x19125c8c165069d 0x28d42cd4b938bc2)) (q (w 0x2dec3bf4b958996 0x52429689690eff 0x2e5e338869a96f7 0x2e6628a850f0799) (w 0x2cba5cdc5dd0c89 0x14345a44b9d85fa 0x11ce23684729693 0x2aac32086150799))) (q (q (w 0x2e864c1859a973f 0x4d40cf4ba38342 0x34c2758a1c974b 0x6b43fc4ba796ee) (w 0x7401e4ba98fae 0xf6c26f403d811e 0x2eb62a6852c9757 0x165a5d7c02514ed)) (q (w 0x1ec24f4c52b13d2 0x2ec63c1864b0f26 0x1d9a5d9c22d0075 0x1420986df0e86) (w 0x284e5098776976b 0x288c1644bb78592 0x165a5ddc19f1773 0x68a3bac77512f2)))) (q (q (q (w 0x67a4bcc4c91436 0x28740cf4ba19742 0x17942ea4a1d81c2 0xe3c1d64bbd840e) (w 0x2f060db87fe977f 0xefa5e1c3790759 0x3dc3ff475b8eb6 0x2f1e31e8698978b)) (q (w 0xec23bbc7930eed 0x1d345c749c19382 0x1d3c3974bc98f2a 0x135c01584da8e5f) (w 0xf3c227844c9797 0x2f3e013844c979b 0xcd25e8c35f1125 0xb941d84bd386d2))) (q (q (w 0x2f5e11783b097ab 0x1f2c35a4bd98c8a 0x1cc42147cb8f9a 0xf8a5eec7df17b7) (w 0x167a5efc44d179e 0x3840cf4be18a06 0x10f421c859e97c7 0x2f9e1d7889297cb)) (q (w 0x6dc44989c10ffd 0x270644f8863037a 0x1e3c5f4ca190991 0x2fb605582de97d7) (w 0x17a42ea82290d3d 0x2fc610385d497df 0x176a3aac755077d 0x262c2ed4bf387be)))))) (q (q (q (q (q (w 0x178434c498b8ba6 0x2f065e0884297eb 0x218c0098ad301d6 0x2b4e11585f090c7) (w 0x16525fbc1490a59 0x148a5fcc4cb146a 0x2fee26b84df01ee 0x1a0a3acc759077d)) (q (w 0x2bfc1d14bfd92f6 0x6f40e88bdc97ff 0x2c9659283be9803 0x15123c1c7930f05) (w 0x3841644c0382d2 0x2ffe5ff8892980b 0x2f125e4cbc90b2d 0x2f164498aff05fa))) (q (q (w 0x22a2603c96f0745 0x3844474c098d92 0x30361ab83aa9817 0x303e2d184b30b49) (w 0xeaa608c379069d 0xf6c26b4c13845e 0x305e2f0863e982b 0xa5a54ac0a31529)) (q (w 0x76c108429783be 0x85e0ed82168423 0x19ba336c5bd0cd9 0x7842d6466f8b7a) (w 0xa560ef82948b5b 0x8fa120c1dd0481 0x76c10a423f83ba 0xa660ef8298842b)))) (q (q (q (w 0x19aa4d0c5b91341 0x77c149466b8b7a 0x18762dd861c8527 0x17d22f8c5b90be1) (w 0x16ec30c45f58b72 0x186e2dd861a8c33 0x2cca2f9c5b90be5 0x1e45954b33873a)) (q (w 0x2c362de8b0c9657 0x2eaa5fac67117e9 0x75411c4bab8cee 0x177e2d885de8473) (w 0x1982209c3b50825 0x75c14446618b6a 0x16ce2d9860e8513 0x802243c3b7090d))) (q (q (w 0xecc1e8420183a6 0x7660ec85aa87a3 0x2a722d5c5b1148d 0x17c54c460f81d6) (w 0x162e351858a948f 0x2fba51eca3d1489 0xed45da4a458ce2 0x29f61e08a7c9533)) (q (w 0x1252bc01114ad 0x1b7c00246dd8dba 0x1636d80048dbf 0x79236dc70703c9) (w 0x1c2c0f247078e12 0x1c2e38681e48e13 0xefa0f2c70f03c9 0x1d5c1df470d8ea6))))) (q (q (q (q (w 0x18b63d4862c877f 0x1bd237cc7cd0df1 0x1e4c37b46f58f7e 0x1bee3a786fa8def) (w 0x1d72387c7c50f2d 0x1f14389474f8f8a 0x1c1e3e387068e27 0x1c22386c7c70e19)) (q (w 0x1edc3aa47098f6e 0x1d563d387988ea7 0x1c2a002c7a70009 0x1e9c1df470b8f4e) (w 0x1d5e3c48760877f 0x1dea3aec7890ec9 0x1e2436e47618f12 0x1d663c487588dbb))) (q (q (w 0x1b7a38dc7430e35 0x76c00946df8e86 0x7ae0f5801283b7 0x4a0f0c1e10025) (w 0x77c00941dd83ba 0x7a60f4801283bf 0x4a3a1c8410025 0x2214009476590fa)) (q (w 0x1e2640f80128ef7 0x4a3c9c8890025 0x1f7400947979102 0x2e00581f88027) (w 0x7e2007c00f03f1 0xee40ec40118022 0x16dc2d641d98b5e 0x16b611589a083f3)))) (q (q (q (w 0x2e9a3ccc37b1481 0xf2453e47a7836e 0x1ede0418a568f53 0xcd23dfc3cf0899) (w 0x17cc32247c593d6 0x190c3e3cad503da 0x1f7609f8bd28f9b 0x77a40fc02505c5)) (q (w 0xe8a420c00f0016 0x10f4321487d86ba 0x2216027823e9103 0x8fa444cb5b05c5) (w 0x26861aa834f049e 0x682520c00d015e 0x28842644a578efe 0x10545ef4a7d8d0e))) (q (q (w 0x1f163e286fe953b 0x2f8a5adc96d0d11 0x6844214ba7826e 0x2f4e026841c976b) (w 0x95430e4bef889a 0x1b7a60dc6cd1833 0x30760d180df01b2 0x78260fc36d0dc1)) (q (w 0xeba610c0ff01f2 0x13c45ce4c238716 0x309e0558492984b 0x65404f82b70191) (w 0x2e02064c1a90322 0x10344fd4c298afa 0xe9c4b786889857 0x440058a90985b)))))))) (q (q (q (q (q (q (q (w 0x4c42974c2f801e 0x30ce14089889863 0x2fa638084f117d1 0x2a4261ac2e51819) (w 0x1ffa61bc0fd020a 0x14aa61cc84316ee 0x29a42644c3b93de 0x13c40698c3d8a56)) (q (w 0x1e0c2954c3f8906 0x35453e4c418f62 0x310e33886d494fb 0x30ba622c6271145) (w 0x311e44f8317063a 0x1aca624c77f0a55 0x30ee1b4813f1876 0x1aba625cc451141))) (q (q (w 0x28dc294864b0bfa 0xf3425989c68bfb 0x2f7a626caad113e 0x19242954c4f97a6) (w 0x1aca3eec6b30fba 0x28f41d64c518c92 0x314e1438bba947b 0x1b3262ac19f1085)) (q (w 0x34c5f44c57870a 0x316606a84c897d3 0x29f262dc02503b5 0x2c143434a7d85e6) (w 0x287c3a687b90746 0x19e436a4b058ef2 0x1c1c3d085de98bb 0x2e3c2aa89e498bf)))) (q (q (q (w 0x31862e3864a93cb 0x2a42631c04d1521 0x14ec29f80a700a2 0x14624484db1796) (w 0x1245e5cbcf1521 0x192434345378a6e 0x6cc5bb4c658592 0x1c044b68b9c98cf)) (q (w 0x31ae23385a298d3 0x30ea626cc4d155a 0x57c5484c3b8aaa 0xddc1d74c6d82c6) (w 0x306e60d86c898df 0x198c3644c718cc6 0xb94329869c98e7 0x4fc3ee4c758d66))) (q (q (w 0x155429547dd8aaa 0x19546044c77826e 0xae43364c098ca6 0x31ee3d7878098f3) (w 0xeb25d8cbb10a51 0x31e43674c7d8616 0x227c6174c798d92 0x17740fd85d4985f)) (q (w 0x320611285de98ff 0xf32641c0f109b5 0x2da22c0c5810b06 0x321663c8b698966) (w 0x321e17e81cf0745 0x125a644c38f075d 0x322e26e84d70156 0x19dc646c5e30ba5))))) (q (q (q (q (w 0x17745904c8f87ae 0x14b2590c6830d5e 0x842648c13714ae 0x32244104c9381ee) (w 0x32560e781c31126 0x224a64bc1d90c99 0x7e42e94c99871e 0xc6c18a8c2e9937)) (q (w 0xfec1fb863e993b 0x190c2008640993f 0x328e1d688929943 0x32063418c810d0d) (w 0xb041d68bd10511 0x2f4614e835705ca 0x329638687a11901 0x13403580ab1521))) (q (q (w 0x329e29f85410352 0x32a60e483b11125 0x1582655c1551521 0xb7a2b0c7530f0e) (w 0xb0444787878cf2 0xb94067864f0502 0x192c04e8486995b 0xe1c007409d8c9a)) (q (w 0x224c64e87fe995f 0x32a60e481c31952 0x218c08080f51781 0x2f0665684c890c7) (w 0x1acc656c9c50b2d 0xe8c4ec85969963 0x276592809c93b3 0x1752592c7150401)))) (q (q (q (w 0x8fa659c5db07f6 0x165a65ac3550706 0x113c31f4beb97d6 0x19dc1f084dc996f) (w 0xd4415582949973 0x278c0cf4cbb86aa 0x32fe0ab8350997b 0x330607a80eb1521)) (q (w 0x330e2a080af0929 0x2282662c4730b45 0x2c45204cc78ba6 0x331427d85a09483) (w 0x19dc1eb8c8a9993 0x178c3224ccb8786 0x28dc4b68b20999b 0x4bc04f80ca9643))) (q (q (w 0x5444104ccf825a 0x15cc2b783cc99a3 0xb943298b9699a7 0x1d3451b83a30d66) (w 0x113c2cc87950f1a 0x1c5c11c4cd59726 0x178466a47178e12 0x1940e687de99ab)) (q (w 0x6a44e788630ffe 0xeaa4e7c8971086 0x5446534cd7861a 0x16644e286b4994f) (w 0xb60168210938b 0x174a66cc6110d91 0xa5a016c5d5005a 0x336e17182e10552)))))) (q (q (q (q (q (w 0x224a66ec0ff041e 0x32a665481c91402 0xf3266fc5eb0799 0x174a27ec50709fa) (w 0x14441e64ce18bce 0xabc3374ce38a32 0x223c1898b9705be 0x33c06980e10ffe)) (q (w 0xc7c1d84ce58ce2 0x2fd425c8b4c99cf 0x2562674c5e10ce2 0x2d32675c4b3086e) (w 0x14ea676c3c30bd6 0xd7c1d14cc39986 0x14fa678c89319df 0xd7c1d24cf382aa))) (q (q (w 0x1994183869a99eb 0x33e61bf86cc99ef 0x2b414a4cfb8cca 0x2d3267ec34d06a2) (w 0x1b5267fc3c30802 0xa441714d018ce6 0x341615c866e9a07 0x341e1e183c71899)) (q (w 0x17c62f881ef0cdd 0x34261c88393185d 0x3156067810318a9 0x1b42685c1491085) (w 0x113c3224d0d9a12 0x3446522802c9a1f 0x3332689c35f19a9 0x34244104d1587fe)))) (q (q (q (w 0x345e2a3854f0d9a 0x67a68cc2550d99 0x275c2cd4d1b81a2 0x347e21b83cc9a3b) (w 0x1b2a690c3130d39 0x10343df4d238c26 0x1f761b487dc8f7f 0x1df426287bf0a51)) (q (w 0x178445047bf943e 0x34964518627155a 0x70c4218cd1139d 0xf6c2e949cf836e) (w 0x6dc0e68bdc99a3 0x1a6c68283ac97bb 0x14446008893063e 0x1652693cbdd0ffe))) (q (q (w 0x131450c878f1a1e 0x144461c4d298906 0x14f41e6813118da 0x1914675845d088a) (w 0x1c1450f84c508fa 0x227c2cb87950f16 0xf7c1e78d1509c2 0xf3c69488991a4e)) (q (w 0x174c668889709c2 0x228c31388a103f2 0x30e644d8d25155a 0x34a622683f917bd) (w 0x30e4695c6711895 0x34b667586c89873 0x2ab252aca551559 0x13f46928a5508ba))))) (q (q (q (q (w 0x338a52acc39113e 0x325431f87ff0c22 0x1efc3c58597155a 0x325669284e1113e) (w 0x228c0fc8627198d 0x1e2c50f84c5079e 0x349464a844f0b2a 0x226c52a88970906)) (q (w 0x2ed252acc3909c2 0x10546614c959656 0x295452f8898998f 0xf4252acd2b1872) (w 0x1b7c54c8763077a 0x14ac00c8043012e 0xef626484c50a52 0x15140988c6d1769))) (q (q (w 0x2f3c1e784c508fa 0x86c4fa4a99889a 0x14ac5958d0a93eb 0x1c7a5dac47d0916) (w 0x137238fc27f0e0e 0x2d5a61cc3dd0046 0x2282685c3c30cc6 0x7e4692862719a2)) (q (w 0x1a45484d2f9146 0x30044494d3180de 0x1ffc67388929a67 0x131269ac1cd03a2) (w 0x224c27581cf0eea 0xf3c189830d0ffe 0x1a7c45085d31a22 0x228c0fc8d250c4e)))) (q (q (q (w 0x226c69788970906 0x13ac62c4d3794aa 0x2ab4692864498b3 0x1a7c1898d109a73) (w 0x31c663883cc9a77 0x224269ec3c7198d 0x34d435388931a26 0x34443ef86d5061a)) (q (w 0x349469c846b0d3e 0x7e452f88a9155a 0x34dc44c8a551136 0x28bc63983cc94ab) (w 0x29546254c738d46 0x27ec61c8c6294ab 0x3446054834e98c7 0x2caa69ac1311929))) (q (q (w 0x34ac52a4d3781ce 0x131400c83d094ab 0x2ac26e4d2b8992 0x318e60a83db18c6) (w 0x195434186310d5d 0xef624183bc9a73 0x1e3a431c86309b9 0x322a590c78d1642)) (q (w 0x1ffa69fc3c307a6 0x138427b84dd1982 0x1a2431b83a69983 0x19341408a109a83) (w 0x14de05785369a87 0x25b44c4c9890d11 0x11f405885290f02 0x8441e38c3717f6))))))) (q (q (q (q (q (q (w 0x134012841d1522 0x27ec61584e1080a 0x177452a88a718c6 0x33441ed85db0456) (w 0x2f12615c89903f2 0x2ed41728bab0762 0x22a436a86a51122 0x25b434186890caa)) (q (w 0x16543c5878f0efa 0x22642ee88a71136 0x262c22e83cd089e 0x30ac2008a5507b6) (w 0x2ed644f81f919a2 0x13743ff80071925 0x2f1627084f71982 0x84424480fd1755))) (q (q (w 0x106c01283cd1522 0x318c4fd8405082a 0x2da2615c22b113e 0x30544548c378d46) (w 0xf3434184890caa 0x1e3c31e845d12da 0x113c20085951316 0x8ac5e28bb51856)) (q (w 0xf6c66885db0bba 0x2954453889b113e 0xe3c4104bb583f2 0x1a9444883af027e) (w 0x17fc32586551152 0x299c3d685290a56 0x300426288930ee6 0x324e241844d079e)))) (q (q (q (w 0x107432b841f0e19 0x1774026875f0d06 0xf9c00c85d307a2 0x286426284c9079e) (w 0x16fc20685290f02 0x107e24187bf0f72 0x165420f8c930da9 0x22743df878b0b2e)) (q (w 0x226424188a3112a 0xa044c48210883f 0x194411585dd004a 0x33c2ff85db0ba6) (w 0x13142648529079e 0x287c3be87d512da 0x113c2ca878b0f1e 0x228c44c8483083e))) (q (q (w 0x25b45cd8682883f 0xd7c5f349898f9e 0x1eec51b86b306ae 0x191432a85dd0d06) (w 0x1a9c35188911152 0x324e05e80b297cf 0x107c5568be70da9 0x2fe25f3c1f9112e)) (q (w 0xf3c391848517a2 0x174c36d864b0c9a 0x89430585f706c6 0x1abc35986870bba) (w 0x224445486550d06 0x218444e86a70d46 0x302451788a8890b 0x177431e86830caa))))) (q (q (q (q (w 0x121436a4723913e 0x1e3c3ea8a3712da 0x113c2ca878b0f1a 0x225c558841f17ce) (w 0x2954453889b176a 0x165a20fc8a303f2 0x25dc431448592f6 0x227c22684150836)) (q (w 0x218e26089cf0ffe 0x312a4bdc6271141 0xe24617441f883e 0x9ec37049cf871a) (w 0xdec51e427784ee 0x4a40508b2a947b 0x19dc6254bb58352 0x19241644bd1883e))) (q (q (w 0x3541798c5917cf 0x1e2c50f87950e5e 0x330607081a29813 0xec26a2c4830f7d) (w 0xfac5fc4c9d993a 0x1934652888f0582 0x17dc304849b0cf2 0x1a0c34383cd1142)) (q (w 0x117423186270d5e 0x1f5451b896d089e 0x1e2c3c6878f1642 0x18bc44a889d113e) (w 0xebc69946098caa 0x19544c486b306ae 0x165c2ca844f1152 0x2ab445188a90c12)))) (q (q (q (w 0x1fc6364609912e 0x14fc0988be31086 0x227c3228463145e 0xec457f4b218da6) (w 0x1e3c4b6868705ca 0x228c31388a10cf2 0x28fc1f5868897f3 0x104432886d70582)) (q (w 0x6406d85ff081e 0x120c26284c90a52 0x28bc4e786cc81b7 0x1b4c44f85e30bca) (w 0x3845da88428583 0xf3426484ab019e 0x2c8422e846308fa 0xb9457f82c10c8a))) (q (q (w 0xb0633c888f113e 0x11f4207c6010ca1 0x22441438b210666 0xd5c1d1889306f6) (w 0x19142318a2f0d9a 0x227c16086890bba 0x228433c888f0da6 0x273a160c8a30c4e)) (q (w 0x2bfc1d689cf97b2 0x2082590cb2f05ca 0x71c0e886cd1932 0x11ac23187df145e) (w 0x36c44c82c11642 0x194c32b8c090ffe 0x228433c888f17f2 0x1df43ea896d0c4e)))))) (q (q (q (q (q (w 0x1d3438286e9143e 0x227c3ca878b0f1e 0x1b4c4308895113a 0xeba06dcaad1146) (w 0x16542278d33139e 0x2ab430480db0b2e 0x2ac444b841f114e 0x36e44d8a5517a2)) (q (w 0x18fa160c0250421 0x11742f089fb0866 0x18264cb8842883f 0x1912430c45d1601) (w 0xf3423189cf8bd6 0x2c062318b4694ab 0x146a590cbd313f5 0x33c25a3c3c1078e))) (q (q (w 0x2fba5dac2e50616 0x10cc3e34bd187a6 0x302612a83ae8f8f 0xec41548c2f0c86) (w 0x1f1e3e3864298db 0x2ffe1ab837b17fd 0x1e2c50f877d0779 0x295c29543bd8b2e)) (q (w 0x3266392828894af 0x1942678c5e70d31 0x1c140d14d338502 0x3526274859a9a8f) (w 0x14f26a5c5e119a1 0x353e26f8d4d8896 0x25f2697c6d31a5d 0x30ac4bec683089e)))) (q (q (q (w 0xf6c66885db0bba 0x229c32a86271142 0x22640fc88a31a5e 0x226c06d88a90a9a) (w 0x17945e24d518da6 0x2f161ed8cd10bb6 0x354469788a712f6 0x2ab445186d3112e)) (q (w 0x2e52697c89b03f2 0x144469d4d519a1e 0x35440698ce50ffe 0x349445085d3079e) (w 0x33960fc88a30c4e 0x35426a9cd470f85 0x329434185dd07d6 0x18bc44a889d1aa6))) (q (q (w 0xa3402d83969aa3 0x2cc0c8819318da 0x14d429c8d310172 0x1b4c2ed844d175e) (w 0x2ed41704c6d8d4e 0x166c2278c6d0b5a 0x1f0c3e0874d13ae 0x151c2ee85e50d06)) (q (w 0x2244369855f1042 0x22a42a688990d4e 0x2ed6453889b01b6 0x1ac41ab835f1945) (w 0xb7c140864d0bee 0x28dc4b6868705ca 0x1e2c3c6878f0faa 0x166a636c0cf0caa))))) (q (q (q (q (w 0x2ed46368ca39a1e 0x384069888f0ffe 0x189c4508d51019e 0x155c67288a70caa) (w 0x2244369819b0ab6 0x7e455688a30d4e 0x226c06d854d1132 0x22825dacd2f1152)) (q (w 0x1ffc3138d251a76 0x2ed42708ab109d6 0x228c0fc8d2f0982 0x25f25dac89b0da6) (w 0x17744538c2b0caa 0xf6c6688d4b0bb6 0x153444c897b0cee 0x228c454889b01b6))) (q (q (w 0x2f14453497d912e 0x25ec5e2c6771a96 0x228c44d889712fa 0x1a0c1f78ca492fb) (w 0x31b63c587b90b36 0x11f45148cab0a7d 0x17742e98bc107be 0x14fa514c6830d0e)) (q (w 0x6845488131091a 0x176c2f18025079a 0x33ca5e0c89f0ba6 0xf7c2628a9108fa) (w 0x106c20a8bc1079e 0x275c2cd844f1532 0x20842a38a290f82 0x1bf42a688990abe)))) (q (q (q (w 0x195463687d5143e 0x155c2ad862f0b7e 0x227444a889b01b6 0x19e46058d509453) (w 0x310c45386551452 0x36c2ad85570b7e 0x22a40fc897d1136 0x228c4bd8bb5155a)) (q (w 0x178462e802c9453 0x2ac44bd8a450ce2 0x25f42608a2909c2 0x2ed455688a303f2) (w 0x123c6a7497d9136 0x1b4c0a88b2b01f6 0x2a6622486449453 0x17845dac5d30bc2))) (q (q (w 0x2ab40fc86d31783 0x329623e8d4c9817 0x844655c0f90351 0x176c2f280251656) (w 0x7e436981510ba6 0xf3c65284c499cb 0x19546368a1f19ca 0x22742df8c0b114e)) (q (w 0x544556862f112a 0x25f44218a29112e 0x22642a3855f1042 0x36c2a685570ab6) (w 0x228c4bd889b1152 0x329669b81a89817 0x225c60584eb0ffe 0x210c0a885471452))))))))) (q (q (q (q (q (q (q (q (w 0x20842a6889912fa 0x226c06d88a90abe 0x14fc2478b2a9453 0x25f442181511452) (w 0x22642a3855f1042 0x226c06d88a90a9a 0x132406781a89817 0x229c32a8c6d143e)) (q (w 0x225444e85bf1886 0x302c44b8aad0c5e 0x544514853f08fa 0x25f442188990a8e) (w 0x155c2ad855f1042 0x226c45480db0a9a 0x25f46218ab092fb 0x28a46058c451142))) (q (q (w 0xf7c2ec48a19136 0x1826039860892fb 0x28a65d584ab092d 0x318c0268a910046) (w 0x3052605c67713f6 0xf6c33b84dd0156 0x8440528bfa988b 0x10d401283c7032e)) (q (w 0x8ac4fd8b211816 0x19dc0fc85d30bb6 0x12d460a4bfb87b6 0x18f41e686d1095e) (w 0x8ac6848bfb08ba 0x176c2e98d4b191e 0x151c44f8aad03f2 0x22642a788211142)))) (q (q (q (w 0xf6c33b889b01b6 0x29c5d54bfb912e 0x1c1464a4c63815e 0x302c227859b0f2a) (w 0x226c5fd813118c6 0x1a725fdcc4b112e 0x8ac014821105a6 0x322c26e84af1316)) (q (w 0x332c2ed85d3178a 0x227c33b83db182a 0x228c0fc897b09c2 0x2f1644d889717f6) (w 0x2fee2e984051315 0x34aa5fecbfd0b35 0x328a605ca3f0e9e 0xf3c2628a190f1e))) (q (q (w 0x339633885e10ba6 0xaec3be8c31032d 0x1b44329866d18da 0x184420684351a12) (w 0x2fbc22685e5078e 0x226444a889d0ba6 0x229c31785bf03f2 0x1b442f28d08886b)) (q (w 0x3040cb4c318c7e 0x2cac03c814b00c6 0x1af41e689971086 0x182461886130c22) (w 0x287c3828c6d0ca6 0xf3c1ea84c50ef2 0x1b4c3528891086a 0x151c44a889d113e))))) (q (q (q (q (w 0x229c317854f1042 0x15242df8aad19ca 0x120c0fc80db0a96 0x226c4508bc51132) (w 0xf1c3088c78886b 0x30c62f286448c13 0x287c63686531a2e 0x18245f783cf098a)) (q (w 0x151c44a889d086a 0x2ab467288a70c5e 0x36c2a585490b7e 0x2f1444c848303f2) (w 0x343221ac89b1142 0x176c2e982070c7a 0x194c5df8aff0cf2 0xfac344868305ca))) (q (q (w 0x25b42628c0b079e 0x166c3c5878f143e 0x16fc44a889d089e 0x2ab421a8ce5114e) (w 0x15242a588a10a8e 0x226c06d854f1042 0x7e444c8bc50906 0x1a7a21ac8a312f6)) (q (w 0x2bfe33885e90642 0x7e469d85e11559 0x13ac3ff8c4b0ce2 0x130421a84e11562) (w 0x84221ac89b178a 0x2eac5a0813118aa 0x280a5a0c6770a7e 0x122424783cd1a6a)))) (q (q (q (w 0x2d06351889f1682 0xa450180491521 0x14462284dd079a 0x1bf43c5859b09c2) (w 0x8ac22784011682 0x7e466885db1856 0x226c44f867707b6 0x10d435180db0a8e)) (q (w 0xf5467040519142 0x10d452f88a09683 0x6840af8842978b 0x2242605c131192a) (w 0x1b341ab8bff066a 0x109c63686530c92 0x1d143c5859b0c42 0x227437f86fd13d6))) (q (q (w 0x228c2df889b112a 0x4c4028889708fe 0x36c2a3847d0a7e 0x19e445084350d46) (w 0x302c5e28671114e 0x36c2a3847d0a7e 0x30ae45084350d46 0x33c07081a91085)) (q (w 0x1bf450f8c0b0992 0x123466683cc98ab 0x14fc66088431656 0x113420a889f1816) (w 0x103c1994c0b911e 0xd5c5ff8891050e 0x1e7c640440f911e 0xf44366874f0ca6)))))) (q (q (q (q (q (w 0x131420780e307ce 0x27ac3d68a190992 0x166c60586ff0e02 0x31543a2878b0f72) (w 0x229c4478aad0c5e 0x226c5e286710cf2 0x10d435180db0a8e 0x14444b85bf1142)) (q (w 0x103a3a7cc2b1146 0x31b432986cd18ba 0x229c30483cd0936 0x2ab4310842719ca) (w 0x1ba43d6878f0b36 0x1dcc50c8a1f0e9a 0xf3c1ea84c50ef2 0x225444e889f0e9e))) (q (q (w 0x1a8c06d85471136 0x225c2df88a1086a 0x30ac45181f900a2 0x2fe42078b128e9f) (w 0x229c39185d30cf2 0x2ab41e78ce508c6 0x287c3ea896d098a 0x1e2c3c7874d0dd2)) (q (w 0x1d3c227859b0f2a 0x1a8c06d85471136 0x14444b88a1086a 0x103e61588a303f2) (w 0x2ac4391c67114bd 0x228444d8051081e 0x3062028cc4b086a 0x103e36686c90872)))) (q (q (q (w 0x14ea21ac3c70c39 0x14de20a8a030a6e 0x2f743ff8d271a75 0x1d3e2f081f90da6) (w 0x18a431c3db10c5 0x64c12989c117b6 0x10541e680c70322 0x1ffc44f853d0836)) (q (w 0x14e45e5489d97ba 0x1ac2450c04902aa 0x28dc1ab864b0bee 0x224c3b983af0f5a) (w 0x11341e78c01098a 0x228444e847d0a6a 0x229c32a8863112e 0x164c2a38ccd0e9e))) (q (q (w 0x1b4c451855f1042 0x22a42a6889900a2 0x14d6556889b01b6 0x6a444e80ab1655) (w 0x1f7c0dd884302a2 0x2ab429a846b08c6 0x157c41080510a8e 0x36c454854d1132)) (q (w 0x14d6451897b1136 0xe1c5ec838b185d 0x329c421474f875e 0x224c0e881bd0fbe) (w 0x20842a38aad0e9e 0x153444c80510abe 0x14d444d80db1152 0x210c0a88ca48a6b))))) (q (q (q (q (w 0x1d3e5ee87ff0376 0x1f7c29a846b1559 0x153444c80510e9e 0x36c454855f1042) (w 0x120c26445359136 0x3004644889290c7 0x22865008c9c913b 0x20824e0c4830989)) (q (w 0x14d444c854f113a 0x227644d805101b6 0x210c0de88a11125 0x2f743ff86a3194e) (w 0x14d444e8ca91042 0x226c06d854700a2 0x36c3a787de81b7 0x226c44e8ca91042))) (q (q (w 0x14a2028c53500a2 0x68c37f8a670906 0x36e44b884301a6 0x35143dc87c91a71) (w 0x227c0288d0702de 0x225c44c8645114a 0x151c2b58405114e 0x13846268b490e6e)) (q (w 0x5bc2d28c290b46 0x144454889f1a0e 0x1d3e32a8a0a8a6b 0x226e1ed864312b5) (w 0x34c44ec48312f1 0x22965558c4c9143 0x144683816f0b45 0x120c53e4ab1913e)))) (q (q (q (w 0x52c655888f0caa 0x151c06d8b139656 0x229c27088a91132 0x1cdc44b8b990ffe) (w 0x1134206856b1692 0x15f462685a507f2 0x144683816f1562 0x2c4c42140db913e)) (q (w 0x1ffc44b80db0366 0x2d245cc8737114e 0x341c0b785a509c2 0x14d43ef88a9113e) (w 0x2ac42b588990afa 0x29a426640db80a2 0x1f7e24185358a52 0x2d62453c49709b1))) (q (q (w 0x5bc44d4ab1879e 0x226e44f80511a0e 0x292c5b28b931559 0x31dc44888431656) (w 0x1dcc3748a670fba 0x1efc4e087c90ef2 0x226c44b8bdf0906 0x1ea4218843d079e)) (q (w 0x168c270858d0782 0x144683816f0b4a 0x22a444c8555113e 0x190a06dc0db1042) (w 0x1f7622687bf8866 0x2ab445285670b45 0x227c0288d0702de 0x33344bd482181b6))))))) (q (q (q (q (q (q (w 0x159c6268aad1146 0x5bc06d88210b3e 0x36e44f80511a0e 0x3132410c3f917dd) (w 0x227c683816f14de 0x2082448c05101b6 0x2ab444888998782 0x227c0288d0702de)) (q (w 0x226e3398d3e9123 0x228c5f783d512f5 0x22442cf89ff0af6 0x36c44f8d0702de) (w 0x14dc452489180a2 0x1a8c2b4859f155a 0x341c0b780db1122 0x1a72028c051113e))) (q (q (w 0x144c4ff40db8cca 0x2e3229bc5a50b46 0x10f431f489181a2 0x354565489f879a) (w 0x22965d785da9147 0x1a7a454c45b1691 0x15a4594497b863a 0x2c4e348863e9597)) (q (w 0x34125e2c6110d92 0x2f2e34e83ad0972 0x2f662cb8ac30f19 0x1a6c5edc4b50cdd) (w 0x2fe633a86d497bb 0x32c25ffc55f1961 0x662600c55f038e 0x1b943c741218242)))) (q (q (q (w 0x4fc29546e58b2e 0x306633a869e9817 0x30ae01480ab03b5 0xef2625c3dd09b9) (w 0x8f41a84c4d8a9a 0x10ac25182a298ab 0x6040bf82210496 0xa8e0a588668497)) (q (w 0x2f22215c50509b9 0x120c4f444a38abe 0x31b617e88c09793 0x1ad264ac36f1185) (w 0x5341514c9d86d2 0x329632a88c08547 0x329e0a081450dbd 0x32a617b836b0745))) (q (q (w 0xe8c152c2a50d65 0x9b436d4cb186d6 0x51c36e4ce184d6 0x15e41e641438286) (w 0xbd41d14ce58afa 0x9b40f24cf386b2 0xaac1aa426b84d6 0x189c45d4d0786a2)) (q (w 0x189c45e4d09917a 0x4400788669a1b 0x32544114d0f9172 0x345e32a864a992b) (w 0x349e45f86211179 0x191445f4d2f9556 0x300269ac8bd0c42 0x9540cb882306d2))))) (q (q (q (q (w 0x2b54455865504ae 0x1a8c35385391186 0xf345f784b3096e 0x22e432186d50866) (w 0x1f842268d2f09c2 0x2304314888f00ea 0x188445f8d350bc2 0x14e645e86271176)) (q (w 0x25b434482e50249 0x4c405381a10e02 0x12dc2558bef0a7e 0x146c2908b470966) (w 0x6ec29c86d30cee 0x274c42284e1116a 0x1f84226804d10ce 0xec2f088c10bba))) (q (q (w 0x189c45d8d350bca 0x1d46978621117e 0x22f4314888f0102 0x34d66078a788a73) (w 0x34d269bc24104d1 0x14e629c8d2f1172 0x343a69ac54f13d1 0x173c1344d398016)) (q (w 0x3546312888e9a77 0xec68782b10249 0x1324102820d019e 0x22c40fc84830bae) (w 0x326c33886770a42 0x2da4366863d0c26 0x22ec314888f19d6 0xf3425a84b70c4e)))) (q (q (q (w 0x287c45c8d2f08ba 0x1f840dd859b0f16 0x119c45a84e108d6 0x188445f8539089e) (w 0x265c4554521917a 0x1e5438285210d4a 0x11ac3f081bb0b36 0x22fc23388b509c2)) (q (w 0x14e422788bd0c42 0x2da632a86828a43 0x174c2ee85e11182 0x22ec31088bf03f2) (w 0xce264dc8bd0c4e 0x326c4614d0f8c06 0x166c3c7896d0a42 0x11ac3f081bb089e))) (q (q (w 0x188445f8467116a 0x355627088bd0a72 0x120c35785f70c95 0x19dc46088b10caa) (w 0x230c2a68d550ce2 0x1e343ea8a370a42 0x13840dd859b0f16 0x22d431388bb089e)) (q (w 0x22fc23587e108ce 0x148645e85390c42 0x14846aac9d31089 0x274a290c8bd0c52) (w 0x30da4e9c8bd0c52 0x326c2e988c30c7a 0x166c3c7896d03f2 0x1f844e988450376)))))) (q (q (q (q (q (w 0x119c45a84e108d6 0xf3429088b3089e 0x189c45d8d2f08ba 0x14e445e8621117e) (w 0x111c29d49d39172 0x148445989d30da6 0x34bc22e83cd0956 0x33ac45e8621117e)) (q (w 0x124a290c8b90a72 0x287c4e044938956 0x15342ca85398f16 0x2e4c28d45959186) (w 0x30de3bb89c093a7 0x223c64dc6291179 0x28d44c04d5780f6 0x356617e8686946b))) (q (q (w 0x22fa6adc5fb0d61 0x357645e862118d6 0x357459ec4b31679 0x14826afcd2f1172) (w 0x1a9c58b4d618896 0x1504057853a962f 0x146c2f089a28a77 0x22fc69788b9079a)) (q (w 0x22ec6af83db0c42 0x358e29088bd0c4e 0x338c3c68ac31181 0x157c1b488010b2e) (w 0x211441187a70362 0x14f4098815f02aa 0x22ac6b183c70956 0x14ec35186a71186)))) (q (q (q (w 0xf3c27088b91ac2 0xf7c43383db1162 0x148445e86271176 0x2b0e6af88b51aae) (w 0x2b0c2598ceb13a5 0x22fc69788b91abe 0x189c45d83db0c42 0xf324e9c521117a)) (q (w 0x22e42598ceb1102 0x22f431088bf1a5e 0x34be35286ce9587 0x22e41e38cc5168d) (w 0x22ec1ed8621117e 0x2b0c29088bd0c4e 0x2d1e3dc8c249587 0x1b5456a86a50481))) (q (q (w 0x17342e8826904a2 0x189c45d86450c86 0x18a44478621117e 0x2b0c2908d57117a) (w 0xf3c2708594911f 0x189c45d83db1162 0x148422789d31166 0x188445f8467116a)) (q (w 0x32244114595917a 0x7440e38ac3915a 0x270450f878b0b36 0x11ac45a87e10b2a) (w 0xf3c270844f08ce 0xf6c4588621117e 0x148445e86271176 0x29ea290c9d31166))))) (q (q (q (q (w 0x2e4c447459581a6 0x189c45f88bb0a42 0x1752290c8bd0c42 0xd7c3a7488f840a) (w 0x12cc255853e93a7 0x12ac6134a7b8da6 0x309e45c8d38984b 0xec269cc4690b45)) (q (w 0xc541d64d578636 0x16926b0c3871abf 0x30a45cc4d638a42 0x359e0a981929acb) (w 0x35a633886771465 0x309a6b5c3870759 0x359a6b6c38b070e 0x19cc2f94d67817e))) (q (q (w 0x35be2e683fb17be 0x35c60ca80a10331 0x23c11884090079 0x35d611582149ae7) (w 0x35de037806910cd 0xd326bcc20504d1 0x18a6bdc351015a 0x35f60c8819304a6)) (q (w 0x35fe3c58a1f10c5 0x360618a831b184d 0xf326c1c1370341 0x176a6c2ca0307aa) (w 0x71c40d4d8783f2 0x2c2e3518b0a9b13 0x362e3518a2f0a7d 0x14f26c6c36f1035)))) (q (q (q (w 0x106c2268ceb0092 0x2d342f88b569b1f 0x2d36231844c8be3 0xb943258acd0595) (w 0x364634c869f0ca6 0x364e26b8c2b09b9 0x176c2ee81fb15e9 0x8c0ef4af58ba6)) (q (w 0x7b454f4d958152 0x300e3538c029b2f 0x77a507ca0f074d 0x12b468f4d998152) (w 0x298268fc5450a82 0x25b43424a6181f6 0x367610582e09b37 0x283a6cfc4370a79))) (q (q (w 0x8ac1084a0f85da 0xb1a6d0c5d30bb6 0x22245084da3850e 0xd740e283a49113) (w 0x24a423587ea9b4b 0xcd26d3c27104de 0x3ec0d44a5994b2 0x202407d87fc9b53)) (q (w 0x36b61ed85da9b57 0x36826d7c3d70799 0xa5c16f4db187b6 0x336c10981ef0452) (w 0x1b2c21e85869b67 0xa1c3274db58d9a 0x36e6553893c9b6f 0x16dc2dc8cd11261)))))))) (q (q (q (q (q (q (q (w 0x10141fd84dc9b77 0x34163628d049b7b 0x36ce6d9802519b5 0xd425f9c02517e5) (w 0x26945e84dbf8d4e 0x9bc67a4bd18782 0x3fc07c89d09b83 0x371625684949b87)) (q (w 0x300e6018dc78a82 0x43265accb5069d 0x35626e4c007001a 0x371c2a24d5989e2) (w 0x372e56d86b09b8f 0x2e6a6e6c5e10ba9 0x15e40b74b9b889e 0x374645485369b9f))) (q (q (w 0x361a6e9c3d513fd 0x10c420e4dd587be 0x37661fd83e29baf 0xf8a6edc2ab052d) (w 0x17ac31f4ddd87f2 0x378607084c89bbf 0x1f926f1c36f105d 0x379647188490376)) (q (w 0x6a25dbcbb718b1 0x4d441c4de7829e 0x165a6f4c8d710b6 0x3845c64deb8abe) (w 0x9a412782409bdb 0x3c005886a9bdf 0x57c5244df191a2 0x7740ed82689be7)))) (q (q (q (w 0x316a6fac00f0016 0x37c262dc2690092 0xa541a54df18022 0x37e611e81dc9bef) (w 0x37d26fdcd7b18b5 0x37ec1a84df58022 0x1d0a6fec23b1bf7 0x4442a800b001e)) (q (w 0x12e43364dff90aa 0x1a12700c6cf0d96 0x444374dcb9b96 0x8ec11e800b1c07) (w 0x3c7014e0591ce 0x21ba701c8e70016 0x10e456a4e0780fa 0x30ea704c6410c8a))) (q (q (w 0x1dc7034c3b8caa 0x121624286869c0f 0x382e0ae816110dd 0x8a415482cf0649) (w 0x38360588544859f 0x9a2373c6e70f81 0xe0c67e4e0f8452 0x2c8e591866c9c23)) (q (w 0xb8a019c033024d 0x184c6cb4e13815a 0x2c8e591866a9c2b 0x385e2a6854f1079) (w 0x23340b0815d13e5 0x386e5338a6a9c33 0x19126decdbd0be5 0x7e42ea4e1d88e6))))) (q (q (q (q (w 0x23342a788249c3f 0x388e0a58da89c43 0x4a6d4c15d1b51 0x389603e807100ee) (w 0x82633d820905c5 0x389e622869719a1 0x36fa714c48b0799 0x157c4904dbf82ca)) (q (w 0x163270bce17105a 0x37da715c5a116c6 0x218a716c34b0152 0x1c4c3cf47758eea) (w 0x38be1ba83ac8f3f 0x1b2c718c43d0c39 0x10fc0314e338d9a 0xf041e1858c9c6b))) (q (q (w 0x2ade70b8ab68b1b 0xec271bc58d16cd 0x287c3de4e39863a 0x38c671886cc8f7b) (w 0xf3270fc6d31c3d 0x161a71dc46f08ea 0x160421b89ff145e 0x82c42b4e3d8972)) (q (w 0x38fe314862700a2 0x1a6c34e840515a5 0xf0c569869e9c83 0x2b4e720866f096a) (w 0x383c721c04b0481 0xdc0934e4583da 0x39261bd83aa9c8f 0x392e1e184731999)))) (q (q (q (w 0x38f63658e3d0d9d 0x1b2a726c5e10c81 0x393e352866506fe 0x2fd4728c62710ad) (w 0x14942c384b31ca7 0x161e0ba859110b2 0x206c2c389ff10a1 0x17ac5178581109e)) (q (w 0x10f433288550c8a 0x161e72786a519f6 0x161c42a8ceb1ca5 0x1a943328cfb10b2) (w 0x2db436086408b0f 0x17b43224e538bda 0x394c42a8ceb1cab 0x215c31388589ca7))) (q (q (w 0x394c72cc6711caf 0x1d2c4eb8ca29ca7 0x21243fd81cf0746 0xb9418e832106ae) (w 0x17b4352869b0d9a 0x2aac1e64ca389c2 0x18a44214e5b90aa 0x19043088e5a9cbb)) (q (w 0x394c72c8ca30cc6 0x11b45e24ca38bda 0x215465188511692 0x19125e2c6a51ca6) (w 0x2f145b6866310c2 0x161c6ff85ed1cb2 0x1754728458790aa 0x1a7c42c81f90452)))))) (q (q (q (q (q (w 0x30625e2ce590bda 0x4fc56f4ca38622 0x2fd472b4adf86ba 0x18f43644e538cca) (w 0x2f147298dfe9cb3 0x394e2f08e56978b 0x2f1442a8ceb0c89 0x18a442c4e5b9ca6)) (q (w 0x3972421c8431cbf 0x2164369869b1c8a 0x1a6c33a88449cbb 0x1d341d182e505da) (w 0x39860e7859b0f2a 0xc74728cb971ca1 0x1b341ab8e611092 0x1fec42886631cba))) (q (q (w 0x21646718b49079a 0x138442a86410c22 0x37fc32283ff089e 0x396c7298bc50b0e) (w 0x1b4c158869a9cbb 0x398633286c90da2 0x120c06a8287176d 0x1a6c427884505ca)) (q (w 0x211c36986a319ee 0xac47284bb78cca 0x1fec4288bb70d9a 0x13f46718b49109a) (w 0x199442c8e610c22 0x2f147298e5b1cba 0xf322c3c8550b0e 0x2046cc4bb788ee)))) (q (q (q (w 0x1b4c16e82e100f6 0x168425c8e2a978b 0x56c353853e99ef 0x394e20285f49ca3) (w 0x175272dc697045e 0x13c453e4e5d8bd2 0xf8c2188bee94fb 0xe4c3684e6397be)) (q (w 0x10042fa4e658b02 0x39a61868c189ccf 0x39ae27484f11019 0x39ac40b84eb1255) (w 0x241427b88089cdb 0x39c618483b09cdf 0x384e07c8e131955 0x2442739c4830a5d))) (q (q (w 0x2742736ce6d1cde 0x106429e4e7594a6 0x13ac40944198ace 0xe341d54e77924e) (w 0x39ee02582689cf3 0xb8416e80a9052d 0x9a41058a9e9cfb 0x39fe0f6824f04aa)) (q (w 0x3a061c583871bfd 0x3a0e1e08b9913bd 0x3a1618e83171bfd 0x1b4c73e833d05b9) (w 0x3a262f68e089d0f 0x1a7a68dc1ab1a35 0x3a2e33984d707f6 0xb7c369826706a9))))) (q (q (q (q (w 0x3662746c0f90522 0x3a3e1a78351047a 0x2f0a38dc71b0ecd 0xff401d4767863e) (w 0x1f6c0e888509d23 0x15ac4d8499b9336 0x168c27d816e9363 0x3a5639b85a49d27)) (q (w 0xf3274bc0c5025d 0xc6474b4e998cd2 0x140459e4e9799c6 0x39c0768866967b) (w 0x1014204812e9d37 0x133c6124e9d8be6 0x341625c8d04984b 0x34c230fc5bb0c3d))) (q (q (w 0x19dc6684d3180ea 0x33ee3528cfa99a3 0x370a5a0c6711681 0xc2c6c04dc38206) (w 0x266e4cd8de49b03 0x39ba6b4c6791ad1 0x3bc74d4de59cd6 0x352e3388d4a9cd7)) (q (w 0x21026b3c37d1acd 0x118c6ef48418022 0x38560fa8e149bbf 0x33b2104c1050411) (w 0xffc44c4ced878a 0x389e33b8e269133 0x1ea2737c5071d15 0xf2c68547a9878e)))) (q (q (q (w 0x33760048cdc9a17 0x3902444c67b1111 0x7d47324e41954e 0x3a260f68e889ccb) (w 0x2e7a745c1f71d2d 0xf0454e4b9f83ea 0x42c004810e953b 0x43e33b8c148217)) (q (w 0x226a60ac6771b59 0x19e466e489b8a0e 0x365e0fa8d9699bb 0x18726d6c6771b61) (w 0x6c441e4db184a2 0x23446f84e97925a 0x1ef63de89c091a3 0x37c62a7813f1791))) (q (q (w 0xeaa195c32b0755 0x90274dc3030712 0x3a7e1348e7b04a2 0x3a866fa83030755) (w 0x1502751c3c115a9 0x25b45964ea58d46 0x300632a8c00965b 0x3a9e2dc85bb0c81)) (q (w 0x7bc15587870425 0x3aa622485da8f0f 0x240118ddb05b5 0x3a8e75185f29bb7) (w 0x209a755c14b1955 0x13c62d4ead8386 0x175465985f49d5f 0x1c1c39882fe9d63))))))) (q (q (q (q (q (q (w 0x1cc61b48c0085ff 0x6a2600c3891bfd 0x81c73e4eb381de 0x1b6c3878c969d6b) (w 0x3ae615c869a9d6f 0x3aee040807b0e85 0x19d434d82af05bd 0x367633c8d9c9d7b)) (q (w 0x1e4a75fce810759 0x24f4005800f0022 0x3b0e0fc8eb09d83 0x1aca762c6551225) (w 0x37d24f7cc7713de 0x39a2763c37706ea 0x22141a74e6997ba 0x22161ba81f3154a))) (q (q (w 0x3802552c0f71421 0x2c8c6914e018d4a 0x15f439b4d238c26 0x24f432a89409d93) (w 0x1e4c32a89f09283 0x2504005800f0022 0x3c00881e09283 0x3ac22dbc5b70016)) (q (w 0xa2c4204ecb8416 0x3b3e00881da9d9b 0x254a768c4af0cdd 0x155448f4ed38caa) (w 0x1c2c3a04ed59076 0x17c625c85f08e17 0x1d060b38e0d069d 0x3836353815b0a81)))) (q (q (q (w 0x10e02180530301 0x14e0e483b11091 0x6061be828b0695 0x1b2a76bc1530695) (w 0x19b43664ed98d4a 0x2c8e5918ed89db7 0x218a76ec59f10a1 0x38c476c4edf89e2)) (q (w 0x10d43364e318d4a 0x10d671886a51646 0x2c8e012802305c1 0xd2c36980a705bd) (w 0x3822770c291069a 0x3f45084ea39d46 0x19e410582dc9423 0xb841038ecc9dc7))) (q (q (w 0x1fea772c67905be 0x206c0e180530636 0xddc1ba8dff06f2 0x3b9e2f28e5680a7) (w 0x1914303844f1389 0x14c5408ee70c82 0xddc1ba8dff06ae 0xdec42f88510abe)) (q (w 0x316a029c3791036 0x2f6c34f4ee782ce 0xc7433885e9172e 0x1a941bf834e97b7) (w 0x13040808daa9dd3 0x3e407f87fc9b57 0x3c00887fc9dd7 0x3bb6407800b101e))))) (q (q (q (q (w 0x2e24777c6a30d99 0x2c3cb4b898d46 0x3bc649a8011001e 0x772779c23b1af5) (w 0x1e5a77ac0110016 0x2a465488ef78c52 0x250a77cc28d05b9 0x14477dc62b0c52)) (q (w 0x3bfe09a882c9dfb 0x234a780c1a1132e 0x3bc2781c8d50c4e 0x1a941a64f058c52) (w 0x3c1e2f0802c869b 0x3bc43148269185d 0x3c00581db03ba 0xe3433f8db90022))) (q (q (w 0x3bc2784c3ab0712 0xe343b28f0b8c4e 0x3a9c0054f0d8712 0x3c3e1d5838d0712) (w 0x19c47868ea7001d 0xeac1c683891e12 0x3a9c0084f099e1e 0xeac1c4838d1e12)) (q (w 0x3c363d787009e13 0x3c2277fc1491dfd 0x18a46234f099c72 0x3bc40ed81dd04d2) (w 0x184c00780110016 0x3c2418e83170b76 0x311e784868f0c82 0xd32787c9ff0b41)))) (q (q (q (w 0x18ac3b24f1186f6 0x3c5631589309e27 0xc7418b8f130016 0x3c540074f179e12) (w 0x3c2418b831d1e2e 0x3c5c78a80109e2f 0x3c1c7848317063a 0x16dc623830d04b6)) (q (w 0x311e7848317063a 0x30bc78acea71be9 0x3c2418e8317188e 0x7ec1198268985f) (w 0x3c5e313890c988f 0x2022617ca01185d 0x242a78cc0e101a2 0x178477d4f1b8c56))) (q (q (w 0x3c7e1818f049e3b 0x1e244f9854f10ed 0x3c8600780110016 0x27ca791c6291235) (w 0x3c9600780110016 0x3c9e0e381c30fad 0x3ca609f81491035 0x22c2795c1371049)) (q (w 0x3cb678c880101a6 0x1faa797c6bd0c81 0x4a798c1b3036e 0x248c7924f33801e) (w 0x3cd600587649e4b 0x3cde498800f0022 0x2532797cf2f075d 0x11ac3224f398c52)))))) (q (q (q (q (q (w 0x3cf607082ca9e77 0x6a279fc1351a35 0x9c41d24f418046 0xbb40da83a29e87) (w 0xcd402082389e8b 0x3d40ee4f478666 0x18844944f4981d6 0x1742c24f4b924e)) (q (w 0x36da2c2c193031e 0x15d47774db78906 0x3d3648989031056 0x3d3e201808d0075) (w 0x3d462de85b90d31 0x9cc4764f538da6 0x1ae467b4273966a 0x15f45cc46b98b42))) (q (q (w 0x2cd628289091056 0x27be1b7855513dd 0x67a5a5c1f31695 0x3cb46294cf78dfa) (w 0x18844874f559162 0x3d663098f57921a 0x307a7adc5570eb1 0x9546fd4c1f86d6)) (q (w 0x156c2ab875a9ebb 0x3d6e2ad8f5a9ebf 0xd3a138c271112d 0x78c1004f61851e) (w 0xa1c6d180171e8e 0x78e39a8a0915ee 0x1b827a3c0170401 0x2742174c2f105d2)))) (q (q (q (w 0x52c5244f6382a6 0x1b6c38982009493 0x3be473e4f65802e 0x3da620d8c2a9ecf) (w 0x15342ad87d50139 0x2b243a284f309ea 0x68204ec3a30e9e 0x51436b4f6b994e)) (q (w 0x3dbe2f08b969edb 0x39727b8c5170d39 0x9447044e5d840a 0x10843ad4f739c9a) (w 0x3dde02d88729eeb 0x78a7bcc4790c89 0x10436e87150e32 0x1b7623485a483c7))) (q (q (w 0x1c660dc80750fcd 0x38ea6b2cd650db9 0x3dee2d285a10af2 0x3df63f38d651055) (w 0x121a7bfc6271215 0x1934328876f0cb6 0x3743008149194e 0x2bdc199833501ae)) (q (w 0x1d1450487350faa 0x196e143835f0746 0x196c3b7cc431455 0x237c43888f30e32) (w 0x23244868f7f1162 0x3df44824719909a 0x24240de81b9035e 0x24327bec1b51012))))) (q (q (q (q (w 0x22c443888f30cb6 0x196e46f884d1efa 0x29b434f89a319c5 0x24343108627121e) (w 0x28ac17286d31212 0x232432d82ed1012 0x196e38c88b111be 0xccc04b801703c5)) (q (w 0x1cd457b8da3066a 0xa1c1d187451412 0x8043cf85de802f 0x78e0fd82cc812f) (w 0x21ca2efc0830cb5 0xc6c439465b8716 0x35841d783b10716 0x1e7e22d8a9c8e33))) (q (q (w 0x9a2593cb99164d 0x119c5c94f8183f6 0x3e16310890c9f07 0x331e1e38567198d) (w 0x3e0232dc3870cb5 0xb941cc82c7049e 0x296a7c3c3af0762 0x1aac4158f87026a)) (q (w 0x296e1d783571192 0x3cb470786e315ed 0xa1c52d87190cb6 0xebc1ab88c91162) (w 0x177c42683b105ca 0x1b8e3138a6c8bbf 0x3d122efc0830bbd 0x202479682ed161e)))) (q (q (q (w 0x37436b4a5b9162 0x3e1e22d8b98961f 0x2df27c4c7030341 0x3e361b48f8b826a) (w 0x21ca7c7c2a90755 0x6827c8c3910726 0x32842c04f938dfa 0x3e5e3098f958d9e)) (q (w 0x3a7c31382051215 0x24247ca8f99921a 0x102420186449f2b 0x3e765cc85a09f37) (w 0x4a4092802115d1 0x28ba010c2b1056e 0x946ba4f9f9942 0x3e8e78b890a9f43))) (q (q (w 0x5bc2cf4fa5840a 0x5c3b7890a9f4f 0x21c447986210c46 0x193200bc8b111be) (w 0x1284330476f8c02 0x171410f8f648cc3 0x28ac342899f15ee 0xa1c43889071222)) (q (w 0x237c1ac835b1162 0x3e5c33288728b8b 0x3e444878a2b1e9a 0x7ec7d280171b46) (w 0x8cc48182690d46 0x1cd47c983330292 0x244c12d89091412 0x5e0ba88b1050e)))))))))) (q (q (q (q (w 0x1b343648f991f21 0x243431086e29e9b 0x1a6e7a686d30d36 0x3e4436185ed0c81) (w 0x3e5c7ca88728d87 0x1b0e33289090d86 0x1adc4868e4d1efd 0x3e1448786c38d86)) (q (w 0xb94515869b0dc7 0x232400b87450746 0x5e46f85df1226 0x21cc17280c50579) (w 0x3a7c0fd8fa51b46 0x1a6e46486d11eb2 0x1a6c32986e30b89 0x1d143a48a0912da))) (q (q (w 0x22c42ef891304b6 0x265a2e2c3571192 0x1cb448186e38e06 0x2324366869b0d46) (w 0x178c23186448d37 0x19a431383cd1216 0x3e643088873121a 0x3d647ab8f4d9212)) (q (w 0x16627b2c5df1226 0x7944eb87590a96 0x25fc13c87c109ea 0x24143f3849b0d0a) (w 0x11ac43085dd074e 0x2444515844f08ce 0x243c36186430c82 0x1a8c48689030c42)))) (q (q (w 0x1a6c3298f650d9e 0x242448388f30b8a 0x22c42ef891310e2 0x5c1ac835b06ae) (w 0x171642688c911be 0x2df234dc61310e5 0xd7409a88b1050e 0x1b0e46488df1056)) (w 0x1b0a2e2c84d0b8a 0xbc84d002e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,36558110795165564813926584319629295648),(16,57128423454842468250599568),(22,74357498236005666428141736),(25,7969898747490334834823),(30,7674746346957826039948),(33,703177750375228977241928114187),(40,1425454),(41,8265010643666361106462),(75,277330306866150141094611181574),(78,1393961290849588103069511313695559298450915360),(100,66498742214450520209424524),(109,9335174032858675609781),(133,963870386419859607),(135,127008090284242),(144,66498926812511039862808716),(161,122407096840658888262115334),(182,981886983952629915),(183,125359426797777),(192,6899906541816393212058),(198,8301904128513366237320),(236,194620672491619),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,1396207697397170198),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(252,227),(256,10847144907794660253702),(260,968374537145409671),(264,819750800968704134),(265,1035923583082487942),(266,1035927981128999046),(267,1035927981531652230),(283,9150422825756194070571),(284,10994736874783114616842),(287,95669055742090),(288,102266125508746),(293,212523165492200682788326650029407069528578917757329434),(309,122105197422654854925770786),(312,7895990152011029422129),(313,8855301942176215605295),(315,123616834470152191827386402),(324,11289668611578937106450),(329,102266796671155),(330,100067639189650),(331,102266662445202),(332,102266796662930),(337,6715331001493094449206),(338,14020088496554242416693),(352,100067236446375),(359,1116998273120755879),(372,123617129618052973334986786),(383,2028399433919380983149711151349784),(403,1116998273120780440),(405,9150454358654328348824),(422,1139514072368562346),(460,9298010295746184970396),(478,17614339990117884059277381985326350368),(479,14794739153262386675778),(488,1468229558448218118),(519,9335178535360402260177),(521,1486246156249423882),(523,1026937276897755275),(524,8302021236950171861131),(527,1121528813870309581),(533,9076811512392046551190),(535,1026940026280878283),(538,76473708756653132450529452),(555,12987016787981636993041),(562,125358554357905),(569,1085492869623087313),(578,36574286124867380446691360),(579,12470404365078758055954),(585,981904030141407378),(593,37782510927659966457446429),(638,1121521666105204940),(656,14564114486),(666,27808651550416138681237526),(667,1139547610225058000),(668,1589820702147141702),(669,1126020867820175507),(688,2515266406971510306941989988876316),(704,1139536064882999453),(706,5111721883152100232445456947511441),(707,9335174030106943537182),(708,1135030266232520860),(709,1139544861244612796),(710,1135028616763613340),(714,3247018808625517027353),(725,1621353595046060072),(726,136355079839911),(729,13429734148749316948012),(731,124806650757288),(738,299484043633996306955797335811627772723232),(751,7896044233145682206806),(760,41875732796356714152737085205759328456),(761,1117020816129196200),(762,1117024664621220008),(766,8458680984928513353349666960007250),(772,9335178537559492624589),(775,1108003720128569491),(780,138554573168844),(781,138554573168812),(782,131957301805228),(783,138554371711148),(790,1819515829223211054),(813,7896075762190894997590),(816,13724936103172250427444),(821,138555110105268),(822,136355885252788),(823,138554908508340),(845,76473450488739594815995990),(860,9261369030620590309532),(875,14351864145614343323654),(876,1860017436120989718),(877,14315123789751604543522),(878,15101264017),(879,15089733908562725388294),(880,15089887040847405711394),(881,1932094271880691743),(882,37783396411922746716913696),(883,1697910392007295008),(884,3547451),(885,1860019085455581206),(890,3449113),(891,3514649),(892,3416349),(893,3547421),(894,3383583),(897,3514655),(898,3547423),(899,14499591230488700059682),(900,14647165183078376472610),(901,11695686131284848214050),(902,14499591248083033849922),(903,3187043),(904,16980558011),(905,3186983),(907,2150183021712667094620374800023562),(908,963876433666711638),(909,2711851),(910,3383599),(911,2271877479334687806636249575604240),(913,139104932913371),(915,1445687919737495574),(917,3449143),(919,3547447),(920,37783396411920545747279889),(922,3383611),(923,1026944424662982860),(926,13872496542762679066649),(928,9224358436236462350483),(929,711649014735487006),(934,3547457),(935,37783396371375504784556064),(936,2028448957264014187361744988487686),(937,14647165200672710262850),(938,3285347),(939,3318087),(940,14942313105852063088706),(941,15052993570294320398402),(942,3318091),(944,3318105),(946,1035908187906162790),(947,1121502422637977753),(950,3187027),(951,1666395640982552619),(952,2810177),(954,29319845736440270485192726),(955,3514711),(957,1080944184179867760),(958,3383643),(959,2842911),(961,3514715),(963,467996952189899595032875417734),(964,702641815480746012),(968,1013409981985161270),(969,1116972981198831736),(971,80273610948714),(972,9334921798841869369497),(975,1035951624051933389),(979,3579060201952221806617),(980,15101173958),(981,227056936566834),(982,3416435),(983,3449203),(987,1112491924579934355),(990,37783396384898949862441016),(991,132505111470283),(994,1292566082363998234),(995,76171477306276165937881288),(997,1878069771338743868),(998,76171477306276165937889480),(1002,3383667),(1006,132505111470278),(1007,3394610784962370650134),(1022,684627416971264024),(1039,1107986125593690247),(1040,981904029738696905),(1056,1026919683100868776),(1057,11678236702),(1072,132506453704913),(1073,1540281106246066198),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1081,963869287847886934),(1083,981864992377716826),(1084,8265010638717283434592),(1086,11806208973589243494429),(1088,132505983910093),(1090,75564985011400523086446766),(1092,69521167552049472674644102),(1094,1135006073687965820),(1095,9076843046387410395305),(1096,2066283061724913590297),(1100,14631510217),(1101,136903829151945),(1102,3357703786013250543638),(1103,72846340947973834312122568),(1104,3357703786013250543641),(1105,227808473500905415388657041433),(1106,609136323133355018987748180112),(1107,65894427130827613953769618),(1108,1121521666642092241),(1128,837768498281513018),(1184,9298276004824792498293),(1195,15435964432),(1196,1026940026280878284),(1197,16108011694),(1198,2629919),(1199,1445673074652561430),(1200,9150621011629736509529),(1201,9150593972441799458873),(1202,1292568831210160160),(1203,9150666047626010296409),(1204,10551947470165694996502),(1205,2398328957551801262102),(1206,3449209),(1207,3088705),(1208,1445722008624889912),(1209,11806425149669892161553),(1210,8264979067335235330075),(1211,1026940026482163865),(1212,3247018815222586794006),(1213,9187586561773535764649),(1214,1108013067185471623),(1215,36574286124865180886564896),(1216,12986944725439260139551),(1217,2892063),(1218,3088695),(1219,1896081971361808440),(1220,14057504466034205032536),(1221,614092617278932528298211213510),(1222,86441553801713007995387935),(1223,708131022280062442320593084447),(1224,8855139778499468304443),(1225,131956831289451),(1226,16108011627),(1227,1288079525166710815),(1228,10551974509357860085791),(1229,1008911880251637793),(1230,896295497529737232),(1231,11437526296992653131814),(1232,9224214307853307166858),(1233,16175136973),(1234,1108003719860527254),(1235,1085495068847669447),(1236,1288082823433150489),(1237,2629947),(1238,1445688469694595114),(1239,8154325639884241059904),(1240,9224398981279572533402),(1241,12876277769596593307714),(1242,9076843046387410460847),(1243,559606930624056423382736355374),(1244,16778977463),(1245,176473763995670),(1246,2398346971950310744086),(1247,851266649557827642),(1248,1540281106246066246),(1249,123709018415257),(1250,37782916796576829731733536),(1251,16175079640),(1252,1139513522008596634),(1253,16779108567),(1254,118208171557017),(1255,136905372598473),(1256,963850593868234838),(1257,37783396371375504717447200),(1258,4612208486567201177650),(1259,3514721),(1260,29319845722916825407619104),(1261,1445708812874547232),(1262,1031448022679232632),(1263,132506252411081),(1264,1896046233139855382),(1265,1292586425543950368),(1266,309520072027714081350872203293),(1267,707150362641645626),(1268,29319845736440270149648410),(1269,3416379),(1270,2580767),(1271,37783211917454912755327005),(1272,1134987379708313724),(1273,1008886590141939808),(1274,16617053857906804222948496783695994914),(1275,1026944424931451089),(1276,139103523578072),(1277,127008023118026),(1278,139103523578009),(1279,1139536065151606984),(1280,16980123821),(1281,139102919434394),(1282,29319845722916825407553568),(1283,1008893737504391264),(1284,3383607),(1285,36574286084320138514333728),(1286,2629943),(1287,19647073926779507122053142),(1288,968375087236792467),(1289,2810167),(1290,1292563883072208918),(1291,139105000005852),(1292,3449175),(1293,2810143),(1294,26599578080272879938953242),(1295,3383639),(1296,3088727),(1297,2547999),(1298,1292563332980850710),(1299,7896026205551691227270),(1300,8523377666084020863122),(1301,9150548936445525671993),(1302,9076838516396282732694),(1303,1139536064883155144),(1304,1396148323769171990),(1305,9150593984536427307062),(1306,12654903332112488210463),(1307,3416445),(1308,9187586568370538348697),(1309,11548112178695171801122),(1310,9334921798840996798588),(1311,14315123807345938333762),(1312,1126015917870137491),(1313,139105000005820),(1314,1121523315976634537),(1315,9334975834338937225364),(1316,87421711753363),(1317,102815008759955),(1318,106115422945453),(1319,9335178507319298637978),(1320,9076784491345178968211),(1321,7932924192900087103622),(1322,1121528813668958412),(1323,3394610782210772688922),(1324,18136064262251954405949466),(1325,529893348547132766998086696991),(1326,1414163272303042586),(1327,16980558043),(1328,120410952949907),(1329,120408805466259),(1330,9335137994166656278737),(1331,3416411),(1332,2842967),(1333,1558296054712688666),(1334,9187528005075795230806),(1335,139104395854029),(1336,9261107784999770939422),(1337,9076883578782177681577),(1338,12953510041),(1339,7674737343057508827270),(1340,8412728724089906725062),(1341,1112509519048122522),(1342,4464634531228745654297),(1343,10604126238),(1344,16107421726),(1345,1134992872366907451),(1346,8486340029205837258813),(1347,9261130318940826394688),(1348,12482723887),(1349,12483674170),(1350,1134992875118403645),(1351,1085491216999882918),(1352,95667310641286),(1353,121508115734677),(1354,116560246309013),(1355,8265123215508995563547),(1356,16175136967),(1357,9076770979996406825107),(1358,1035948325181456589),(1359,9150670557827942875304),(1360,1966183),(1361,8486340030308973068315),(1362,968375087236792473),(1363,136905708314808),(1364,9076640358562769608851),(1365,16175014089),(1366,1966254),(1367,1425521),(1368,132506252296263),(1369,15033172015),(1370,15033811040),(1371,1135030266030686301),(1372,11806208971939372072977),(1373,3039547),(1374,1135039609665061033),(1375,1116998273120780461),(1376,1711436585998450748),(1377,1139510765578272796),(1378,37783396389389903294038048),(1379,1715907196183052320),(1380,37783211921949166198521888),(1381,1139543211977171160),(1382,3039543),(1383,65289669010057027776749704),(1384,1855549573910167608),(1385,5111783788617578445619952887431335),(1386,138554371571884),(1387,1126002723596443802),(1388,1112491924714332314),(1389,3121529),(1390,19647258443769736931311642),(1391,27505460738705563997962269),(1392,9076811512942943707286),(1393,1693481561117065272),(1394,11806461178466844147744),(1395,1135043456143368222),(1396,977373487780929670),(1397,135797739929686),(1398,1116998267818156087),(1399,1666400589724663858),(1400,13651153631024446398519),(1401,1400686011545747512),(1402,4990044759108075033841701747089430),(1403,1396148323836420118),(1404,37781330205429911982964758),(1405,1441255788969918496),(1406,1116976274834137143),(1407,1121523315305160857),(1408,132505581207753),(1409,1589837195895308344),(1410,6957492967278382196123699555794976),(1411,7084261359569871495198),(1412,1112512261316673590),(1413,9335079442422691348680),(1414,136355885293748),(1415,963137299869344482792256454666),(1416,68916704763853643288092819),(1417,9187582063123053093072),(1418,1139548157295632477),(1419,990912328639144083),(1420,1139548160517701813),(1421,134704537428114),(1422,106115490046121),(1423,1085497268072218825),(1424,1040451375120122060),(1425,135252279746695),(1426,14905428604010761609222),(1427,1026944424797110425),(1428,132506252443864),(1429,10671505454),(1430,1896143544348508216),(1431,13873037025297109286968),(1432,9335178535359059861691),(1433,1080959577744744497),(1434,8302030247994227081244),(1435,9150449786876590481433),(1436,74357350635025433552846998),(1437,1108009217821319318),(1438,8412728729038447386839),(1439,7084252354570109820987),(1440,136904701657289),(1441,1026942225639637192),(1442,74357350617011035043405974),(1443,124528251687765581784162329),(1444,1121521666642092236),(1445,1116998273120706712),(1446,132504708784326),(1447,1026944424931451080),(1448,16510574779),(1449,13872496542762007986201),(1450,13872514559909296537625),(1451,616568497505117774933978185928),(1452,132506252296390),(1453,1896081970556502072),(1454,74357424232830200660017286),(1455,1581237),(1456,9298280544712330510548),(1457,15101264077),(1458,1117016417008984216),(1459,15101296841),(1460,1693422187489067096),(1461,119311374639250),(1462,1121531563521802409),(1463,1108003719927636118),(1464,1292586425544015904),(1465,29319845722898681519357974),(1466,1126020317460406426),(1467,10551929440923711389721),(1468,9076626847213997441171),(1469,27808651491856696322809878),(1471,37781330205426611837419537),(1472,123709823754385),(1473,1108012515953549478),(1474,1292566082363932698),(1475,9187586557925178097814),(1476,1139544860909068461),(1477,170976205856790),(1478,2066283061724913590294),(1479,11806479192865420607517),(1480,9224358428539813773471),(1481,136905372786896),(1482,29319698144468883111936022),(1483,1121530463204991160),(1484,1026944424662892697),(1485,16174096465),(1486,113647919311233919278915609),(1487,1085495068109471917),(1488,29319698112917294823981078),(1489,3579064711049474465818),(1490,10551803340134145040406),(1491,86441553801710807428620317),(1492,5756068777307792465944),(1493,127008023134358),(1494,12765709902292852490266),(1495,7674737343058112921744),(1496,4280086028447740739658),(1497,900821639964467334),(1498,9187586566722412142818),(1499,8892357580805304320145),(1500,1292563883072307222),(1501,16926990841650492131721238),(1502,9076883578784056795305),(1503,139101174431901),(1504,1121531563320598754),(1505,106115422945437),(1506,1130504673822105766),(1507,75264709168105747360973009),(1508,29319845736440270485192730),(1509,76171514222277364228300984),(1510,13556654151),(1511,13960298631),(1512,1108005369530622102),(1513,14631403723),(1514,1581113),(1515,15637946537),(1516,37783396411922746716946464),(1517,9298280536463375761577),(1518,76171514222283411609288884),(1519,1035945575999684808),(1520,1121520017039089872),(1521,10551929453568162258970),(1522,130307229155533),(1523,11437508292489815449622),(1524,10588976081698453446681),(1525,29319845722928921511723030),(1526,9076748444953826705555),(1527,119860727742662),(1528,9076843046387410460841),(1529,135255434215559),(1530,1121530463808970968),(1531,12765561280205473407007),(1532,16779255991),(1533,614092617278932528298211352774),(1534,36574286156395326617550880),(1535,37783211944479808718897181),(1536,76471679385112646035685406),(1537,619036216227430331883967365259),(1538,11437373169657520209951),(1539,1697892797673570336),(1540,15906381997),(1541,12765561280206010277917),(1542,12953518141),(1543,15101239504),(1544,9224241334399142174874),(1545,128106058186921),(1546,127008761372838),(1547,1121528814205984976),(1548,1121523865061097655),(1549,9335178535360402260172),(1550,1012721393541574235948188950538),(1551,123617277192009961460531234),(1552,1022417731398590602),(1553,12953428125),(1554,119861331779735),(1555,819754099772031030),(1556,123708816728209),(1557,116009685147786),(1558,36573843362462369216593952),(1559,139104932995265),(1560,132506654998697),(1561,1107986123713880115),(1562,12952510521),(1563,1932094273827299398),(1564,135254427492487),(1565,4612231004015582208029),(1566,27808651554922487624187926),(1567,36573400654127492019470361),(1568,1670886045396910106),(1569,16779256039),(1570,127008090284179),(1571,11744403495),(1572,1292583676697788442),(1573,1108004270018576519),(1574,20771337622126385414233940577956937760),(1575,8486484176286864998600),(1576,14020088496555785945139),(1577,17833722122367609568706582),(1578,9224218816400803971211),(1579,9335178535359059812509),(1580,12618009843415447429145),(1581,96218677207186),(1582,16779108535),(1583,2271889873848535090615370251567138),(1584,1666395640714379335),(1585,127008022683795),(1586,931024605758134528723592339478),(1587,10551929440373620023313),(1588,86749319824808420141703193),(1589,16175079644),(1590,9150404751430072582169),(1591,12953542829),(1592,626473226929687871399392805064),(1593,76473745632148873740386504),(1594,940909694565930950099722534969),(1595,12765709898993713274909),(1596,9335178537559157080276),(1597,3039579),(1598,106115490046105),(1599,1108012517093613607),(1600,931039717331005828323848421448),(1601,9076770979996205572249),(1602,9335178537559157080281),(1603,11806461196059701379097),(1604,16980123805),(1605,9076779987745552105670),(1606,9076883578784056942790),(1607,1085494518957662409),(1608,3394610777812726177821),(1609,64383048328715367900954771),(1610,9297978754048064987190),(1611,13652184952591946137650),(1612,14757656497436332810258),(1613,12214255663),(1614,14020088505352482938909),(1615,132506990485703),(1616,16175169737),(1617,1121523865061089449),(1618,1116992771535577142),(1619,123615100291544634567647238),(1620,11806479223652350337056),(1621,100615985512595),(1622,1715924790516842528),(1623,68915893012521213693763723),(1624,114859759342597481028821024),(1625,1108012517094400166),(1626,76473782304933148607332490),(1627,132506990739537),(1628,1040450275608019079),(1629,9224214310052061986962),(1630,29319845686869884500394006),(1631,9224218816400468451467),(1632,1288077325875019807),(1633,9224362949183683592394),(1634,1085492869623152852),(1635,1126023616599343309),(1636,1085492869623152855),(1637,1040451375187288265),(1638,132506654998729),(1639,65289816507438526236926088),(1640,127558852821207),(1641,1026942225773822109),(1642,5050916748228279694518374927663136),(1643,136902151209143),(1644,9335178535360469369037),(1645,9076635854412245549202),(1646,1040433780786192519),(1647,9187564044325960188108),(1648,117269494144196338226946082),(1649,1121521666105114777),(1650,1026944424931295389),(1651,16711688345),(1652,76171514199764864455123160),(1653,125359158403281),(1654,9298280544712934490313),(1655,11806479192865622130720),(1656,9187586568371612352713),(1657,11806208973589042167833),(1658,11806479192865622065184),(1659,1860004240370647062),(1660,9335178535359059812533),(1661,1139547609687875765),(1662,9224218816401273946282),(1663,76171514222281212519129289),(1664,16779256023),(1665,9076640358011872919699),(1666,16443482301),(1667,1126002723327918234),(1668,15436529718),(1669,76473745677191467822153941),(1670,12214657078),(1671,11585037204685372932122),(1672,9224218816399394660499),(1673,5050916748228279694518374927654944),(1674,132506655072457),(1675,1666400589724794962),(1676,9335178535360200933549),(1677,10551785325185745502233),(1678,1932097572362125344),(1679,75566276427615165891543194),(1680,9187586568370605449369),(1681,76473782579687361432944813),(1682,136904835448878),(1683,16107618358),(1684,1035947225669828810),(1685,103375185313602399407587400),(1686,76473782561670216829051089),(1687,1139540462862303419),(1688,9799082030),(1689,203421664428114),(1690,29319808829438021958082586),(1691,837765749502427274),(1692,15101296785),(1693,1112517216568729770),(1694,1126020867820273869),(1695,1108005369597845705),(1696,931027628072796158036596424736),(1697,111833571243067840584908898),(1698,15237947404190225203287),(1699,238046415151126),(1700,12987052816778589241376),(1701,1121528813870399703),(1702,990912328639242394),(1703,74357055460098656435388566),(1704,100067235995702),(1705,207260089573398),(1706,100059182383134),(1707,12953395353),(1708,13872496542762008059929),(1709,14020088509751536091179),(1710,123709823565878),(1711,106115490029721),(1712,106115020071065),(1713,123709018259510),(1714,1026944420635943057),(1715,990894734506696851),(1716,1112516116586635318),(1717,106115221594269),(1718,7121294492848293650486),(1719,9113741025488462733480),(1720,990895282651816076),(1721,1049453072588349580),(1722,1049465169229701254),(1723,100065357209654),(1724,127005338452137),(1725,1126003273486385299),(1726,66498447057536491931697290),(1727,1589820702147141654),(1728,869296444452053046),(1729,1288079523354763293),(1730,76473081513328474905436314),(1731,135255433986214),(1732,5829873742162616893457),(1733,9335079442422691332250),(1734,5829873757557927419934),(1735,8412701705241055772811),(1736,5050929127934261315144297748938774),(1737,9076770979995400331402),(1738,12013723786),(1739,1117025214578606253),(1740,98416425255046),(1741,1896081971361939512),(1742,1040432681274695830),(1743,8080619775119255486618),(1744,74357461319984127709397126),(1745,1396148323836420134),(1746,11806208973588706598929),(1747,8265082650124920168495),(1748,118210050646163),(1749,7932816107608877383704),(1750,8523413693779313803398),(1751,8523422700980582056135),(1752,131957301805227),(1753,74357424246343748321198226),(1754,626473226745148367570164220060),(1755,13651113082135461191735),(1756,135255299653752),(1757,135255299907686),(1758,74962477663656445375479958),(1759,986391685037899935),(1760,96718677547955175890878481),(1761,824246153117778006),(1762,121510397894802),(1763,9224358442834471370898),(1764,963870386017198219),(1765,37783396497499936803749944),(1766,9187586566722344992934),(1767,1026944424931369117),(1768,1139547610225058009),(1769,9335092958170382573767),(1770,135255433724039),(1771,121510666264714),(1772,1049465171377447046),(1773,6973707030560253460615),(1774,1035947225669755014),(1775,136905372827849),(1776,12617969311018801094687),(1777,8264843975289668640829),(1778,1008923974476701785),(1779,102815008792726),(1780,8855274911783164182555),(1781,12987070831177165439005),(1782,3209985700644520198175),(1783,851282595899818122),(1784,29319808829440772549115933),(1785,120407194804371),(1786,1026919682832433320),(1787,56826413423925238221193362),(1788,842269349062525062),(1789,1126003273486426282),(1790,1126003273486426285),(1791,810742502202261534),(1792,9335169523759611076788),(1793,864790096045736000),(1794,58035339234529919429312576),(1795,864787346394071104),(1796,138554640236716),(1797,7084391984856363483200),(1798,990912328102273181),(1799,101716571013289),(1800,76473782304935348033396906),(1801,1107986124788457619),(1802,1139547061341700269),(1803,1135026963334570077),(1804,8264857502583775559738),(1805,1878051628255993882),(1806,1085495068847775956),(1807,138004280434854),(1808,8264979100320718872634),(1809,118208171581587),(1810,96217938935824),(1811,9187519004480523149459),(1812,8412683687543608770707),(1813,9298172442927037055132),(1814,56826413423925238221193367),(1815,106115422945461),(1816,9335151511560124850348),(1817,9335178535360401997996),(1818,995390085313699978),(1819,1135030815786868892),(1820,16711688361),(1821,1026944424327389329),(1822,76473782525637020488368316),(1823,824250551633797150),(1824,75264709168105197135134887),(1825,12483657899),(1826,102266997956777),(1827,7969898747490334834833),(1828,139101174456504),(1829,1085494519091962057),(1830,136905372827879),(1831,1139547610761617589),(1832,990912328639144093),(1833,1117024664621359272),(1834,136905372598441),(1835,15436333086),(1836,76473782561672965943689425),(1837,131957033476281),(1838,9187586561224450891945),(1839,10603585566),(1840,9335174027362191507637),(1841,69521389070624137638641798),(1842,9335151509361906786461),(1843,1117024664621293736),(1844,623997044508945694709155029172),(1845,716156463526002742),(1846,1117015867252736089),(1847,1121514518809747640),(1848,12953510057),(1849,1558295504688332826),(1850,6752183951195412414550),(1851,1008889886528970839),(1852,139101174431917),(1853,11745411211),(1854,9076635854963142459558),(1855,74962293173675168007315629),(1856,7121294485151041167390),(1857,1085492869622997145),(1858,9187347845151808798750),(1859,9261116806499120087206),(1860,138555177181353),(1861,9187397382547679944840),(1862,463045192032731048486687162515),(1863,75564800543955386132258950),(1864,896308694488260742),(1865,1026944424864325847),(1866,1026944424528707788),(1867,9298167905236373741599),(1868,9335156008563756302517),(1869,139101174423733),(1870,74961998034774438123348116),(1871,130304611573926),(1872,68915893008023661850230952),(1873,76171477306280015704719528),(1874,1139531666702287002),(1875,1974501),(1876,1108012517094465702),(1877,100615985537171),(1878,7084252339176946802713),(1879,96217670500491),(1880,74962477695182193261084838),(1881,100615985512601),(1882,74357461139832446100340905),(1883,61479147827040502342054075154961858594),(1884,9187586561771723751605),(1885,96217871826974),(1886,9187523484988258820246),(1887,7121271967152904314910),(1888,1116991675178483832),(1889,9150693078025169600678),(1890,1135024761962668118),(1891,8412584596256037658792),(1892,8412728729038313152669),(1893,614092617278932527195813699752),(1894,8412557571359201657000),(1895,68915413320611904489603206),(1896,138554908500148),(1897,1135039055613829232),(1898,9150566931049000927325),(1899,6936818042713054355603),(1900,1139544861982556347),(1901,76473782579675818171531444),(1902,8117540284311528013854),(1903,12618117932005862875158),(1904,6936818046012461760659),(1905,1040432681274720431),(1906,69823878640316744065187990),(1907,986391134476779675),(1908,1139513522210095258),(1909,6752224486891466080280),(1910,810742502202212376),(1911,1139544860909068476),(1912,98967590600810),(1913,9224218816400804126867),(1914,8412526040113959207050),(1915,80273610948655),(1916,9076626847213997572243),(1917,1884207),(1918,1884334),(1919,981870484633411611),(1920,10552519480646496944159),(1921,15436562490),(1922,98967590600751),(1923,616568497394396775892963934376),(1924,1139547611097211064),(1925,98967590600807),(1926,3039519),(1927,1139536065151566024),(1928,1139516821147631786),(1929,1035908187906162735),(1930,1085466477988249768),(1931,14362140758),(1932,963853886832238615),(1933,126458199195695),(1934,136905372803119),(1935,7121276478999808507951),(1936,564568365803622983227350941789),(1937,14630469679),(1938,1008905284121591904),(1939,684626314707345437),(1940,711654509138894875),(1941,6862891406993494630427),(1942,963870386016215063),(1943,1139548710609158337),(1944,1008885483583037465),(1945,564555065922452710034360025104),(1946,569521333484595538356677460070),(1947,1035926881885814886),(1948,16643981359),(1949,16175136913),(1950,11437373169657520111647),(1951,10551803352778528759833),(1952,10671571079),(1953,11806425149670160719904),(1954,11806208974138932191257),(1955,10847144907794660253719),(1956,968367938397724810),(1957,16107962464),(1958,5132056293189647805938287833874518),(1959,114910240514182),(1960,136905708314840),(1961,138005421269208),(1962,4340886311298111600224528226312218),(1963,16107880534),(1964,1139541012215341142),(1965,122408351372412926619615298),(1966,9224439492782545281194),(1967,123315045737123898500644930),(1968,9224218816401206624403),(1969,64684431138816591129526358),(1971,9076635854963142344851),(1972,986404330495336599),(1973,1012721392766779459654996189190),(1974,963137300016918435382201303046),(1975,1121530463808970936),(1976,9187586568371209437337),(1977,9298280541963551563947),(1978,123314123327853821684154434),(1979,64684172933940255078326358),(1980,132506722246801),(1981,1026944424595398801),(1982,963817603619627039),(1984,11745443879),(1985,136905372786913),(1986,14362222678),(1987,1026944424662933657),(1988,235847391895578),(1989,2213875028713099485213),(1990,4611951758295341195293),(1991,106115490029747),(1993,227051298873370),(1997,16174882953),(1998,1026944424864219289),(1999,9335137998564904116443),(2000,128108541165735),(2001,15436791894),(2003,1026944424864317652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521488,get4 s2521488 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521488 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6405680a30325 0x5c1ab835d1056 0x5e46f88c90b8a 0xa6645882871191) (w 0x18722e2ca5b1099 0x4c42a184331e9a 0x240c3518f591eaa 0x244c396870312d2)) (q (w 0x194c327847d0bbe 0x3cb457b87290f5a 0x1b3436788c91162 0x1c0c4b489030d46) (w 0x17141ab8af70e5a 0x5c4048f2d05da 0x177c48988b11192 0x5e14c884d11be))) (q (q (w 0xcd42a1c6e30e75 0x21342ba89030292 0x1b0e09a81a08b8b 0x21342e28f8b1055) (w 0x296e7c987448b8b 0x120427c4b7d8292 0x299c3c5852b0b2e 0x1d844cb86ff0dfa)) (q (w 0x241c17782eb03ca 0xf9408988b110e2 0x1162240c8df0292 0x79413b876904f2) (w 0x10843ac875b0e1a 0x14ac2cb8599093a 0x1bf4533878b17ee 0x12041d389970dfe)))) (q (q (q (w 0xf94482814916fa 0x15d42c0857f1206 0xd6c1ae83591056 0x242448388f30b8a) (w 0x151c42688df10e2 0xd6c24e89f48903 0x108429582c50b2e 0x1e2c7a28cf3074e)) (q (w 0x2df465e8a670e56 0x2dec37f87010dfa 0xf94482814912d2 0x15d42c0857f1206) (w 0x21c4484890711e6 0x3cfa162c2ed0a8e 0x20ac1ae81350f8a 0x12044048f2d058a))) (q (q (w 0x22c44648299002e 0x213446f85df1226 0x5e46f884d1efa 0xa66662850d0b41) (w 0x38ea00bc083002d 0xb162d085a30a1e 0x12066d18c470665 0x13e63ca86e914b9)) (q (w 0x14363a2873514b9 0x171636a8f1715d5 0x1a6a286c50d0749 0x1b9c342469b9c8a) (w 0x17745798da28dcf 0x4d47aa476183f6 0xe3c41581ab1192 0x21cc6ab880905e6))))) (q (q (q (q (w 0x177c4898389071a 0x21344588911002e 0x1da60418017075e 0x244c3b48c2f1ead) (w 0x21ca00bc0170bbe 0x18a448645df871a 0x194c2708bf48ed3 0x181c22786b11302)) (q (w 0x243c5368e4d0c8a 0x12d45cf47c59216 0x29b47b78e090d3e 0x19fc575890b121e) (w 0x29b63b4889693eb 0x1cc3f34017802e 0x2aac21e83cc95e7 0x1c144cb4b7b8c86))) (q (q (w 0xbc40fe82c696fb 0x2e7e0a08f6c83fb 0xeb206bc0d7161d 0x15343594b0f862e) (w 0x33ce312890e97ef 0x15f40b78b490b49 0x15f45a44f178af2 0x7627a6c5a30b4a)) (q (w 0x198c4304f558e1e 0x193433086509eb3 0x1c3c3da81d90cc3 0x177a387c6db0dc2) (w 0x2e0c58f45df8712 0x3d9623c85a2963f 0x2dea7b6cf2d1099 0x13842cf4b7b8966)))) (q (q (q (w 0x3e2e23386449eff 0x1e6c2fb85c103b1 0x25b47ad86b10d0a 0x1d1c3a484f5146e) (w 0xe8c564874f013a 0x20c426409d837a 0x24141af809d0f37 0x29b447989071192)) (q (w 0x27648889131d8a 0xb740798e7b1b31 0x3e8c33c820b1b3a 0xbf44048a6d002e) (w 0x276488809d05ca 0x3e46183831110e5 0x190c322861519bd 0x2ede2388bb68c2b))) (q (q (w 0x189c3e24cdf8c2a 0x1d1c3a58a3713ae 0x27d23e2c35f120a 0x1f141d182e50c4e) (w 0x2324489835f121a 0x225c3cd862f013a 0x39ec6ca409d9eae 0x1e6e1058d9d05ba)) (q (w 0x27646f87690139 0x1f1672082af15a5 0x6f40e88af31099 0x241446f809d13eb) (w 0x2b4e2248642813b 0x354c3444af38c26 0xb8c7368d53819e 0x2bcc43982a9060a)))))) (q (q (q (q (q (w 0x82c4da85db0bba 0x7e472286271216 0x244400b82e5121a 0x1e6c4854d95909a) (w 0x3654720c90d0c4e 0x19e47d14d95802e 0x34da6cac0171b2a 0x36544874d379cf6)) (q (w 0x240a6cac09d0106 0x16642a3854f1712 0xd741d1874b13ae 0x1a4c2278e651056) (w 0x1a6c32086431942 0x232417283071f22 0x19d4720469b802e 0x3654487869b002e))) (q (q (w 0x27604e88df120a 0x27234dc0e913a1 0x2fc204ec8971f0a 0x4aa5f8c679045e) (w 0x11dc3224d95819e 0x19e45de4e418bc6 0x27d43b4809c977b 0x39f204ec8df120a)) (q (w 0xac416e49f58406 0x2a3c69b4f578556 0x274310890f151f 0x27648680170416) (w 0x242a7c8c6a90da9 0x225c4868627013a 0x19e478d409d8ed2 0x3e5e2f783cc9f2b)))) (q (q (q (w 0x3d327cccb490b41 0xeba7d2c57908e6 0x5c04e83090bbe 0x250a2efc09d0762) (w 0x26564ca8aa19542 0x208a7d4c2ef0745 0x120c5774fab85de 0x25542a6891e9f5b)) (q (w 0xe8c35686869f5f 0x189c4a34fb18f72 0x193e241864e9f67 0x3ed63b286270f2d) (w 0x3cf265fc23d197d 0x188441c4a239446 0x18a44a74fb7906e 0x3eee313894c9f73))) (q (q (w 0x2040284fbd928e 0xecc1db84cc9f7f 0x3f0e62d80509f83 0x1aba7e2c26900a1) (w 0x9e41d34fc78852 0x1427e5c2eb1f93 0x8ac7044fcd8c52 0x3845dc8be29f9f)) (q (w 0x386e70d86fe9fa3 0x1b663a280e10db1 0x1d621b8c70b06e1 0x954726470b88a6) (w 0x3f565b88cc09fa7 0x78a7ebc48318ed 0x9bc4de41e38e56 0x78e0f187009fb3))))) (q (q (q (q (w 0x360a7edc6211239 0x13a42cb49839306 0x3f7e204803a9fbb 0x17625b9c13716e5) (w 0x3f542904fe18bd2 0x18a44754fe389c2 0x3f9e05182949fcb 0xf327f4c54d0ee9)) (q (w 0x31b44004feb80ba 0x2cdc4024c6d95fa 0x3543fd4afd95fa 0x247a59bc4c11e5a) (w 0x3fbe2648fed8906 0x3b6277ac00f1de9 0x1a727f8c5bd0b76 0x2dc27f9c6650632))) (q (q (w 0x5aa5b8cba70a9e 0x386a0b5c011001e 0x184c3214e1b826e 0x3c927fbc46b1feb) (w 0x1427fcc38306fe 0x153c5b94f239e46 0x1fd417787e096e7 0xe941d1826f1ff7)) (q (w 0x3ffe2f786449ffb 0x2472800c1db05b9 0xd52801c839026e 0x1d6a802c8411dea) (w 0xce2803c55d0ab2 0x38414382cd04c6 0xcdc12f83a4a013 0x1bfc37e89eb0e8a)))) (q (q (q (w 0x27ac395900884bf 0x36da804c6ff0e02 0x276255dca5d1576 0x2f8a805c4e905de) (w 0xd7441b5009a012 0x97c4cb500d84be 0x1a0a807c35f0292 0x2f22808c5b50b62)) (q (w 0x178434f50138a9e 0x240c07088b2a02b 0x1c0413089e0a02f 0x3d8a4f0c1a312d6) (w 0x307c7af4f6382ae 0x2c0088f32a033 0x406e15788409e67 0x40762b780c70321))) (q (q (w 0x407e06283910325 0x1162800c1df2001 0xf9c2a587530ed6 0x13242658597093e) (w 0x28643c590111f82 0x2e8438086fd12da 0x11660a484e912d2 0x32da11bc2371299)) (q (w 0x54c4f947538bba 0x7443ec476b82ae 0x3a43a14cb78392 0xbbc2748688a043) (w 0x12cc25d8126a047 0x409e6758190a04b 0x20ea814c37d10e5 0xbbc7604fab9f56))))))) (q (q (q (q (q (q (w 0x13a44ec502b984e 0x2c008878893b3 0x443bd502d801e 0x1942817c00f0016) (w 0x2b02818c2870906 0x2cba819c7350f92 0x9547045035889e 0x153448d50378c82)) (q (w 0x94c0c85039929e 0x11ac321503b872e 0x40fe1438a58a07b 0x23a24dfc9bf104d) (w 0x28ec18050418c56 0x410e38281a49477 0x6c441350458f66 0x41262a78826a08f))) (q (q (w 0x190260bc611182d 0x1044297504b84aa 0x55c4374411828e 0x413e0d88824a09b) (w 0x3922828c38d1a45 0x265c42c47998f32 0x278c6c14e4991aa 0x6ec3ec49e38a9e)) (q (w 0xe2471950538362 0x3a5c42f505583e6 0x357e1c48d5e9d2f 0x36268298d890fb5) (w 0x20ba82bc1b11749 0x392448d5059835a 0x416e22e86429c93 0x1dea5b8c1b116e1)))) (q (q (q (w 0x153c40d505d8c4a 0x6f40db8804a0bf 0x6f40e787faa0c3 0x3c0058876a0c7) (w 0x6c43fc50658022 0x70c40d5067836e 0x2ab2833d0670ff6 0x24e4817506984b6)) (q (w 0x247c0a488d8a05f 0x419648b9064a0d7 0x236279ac00f1e69 0xc1c06d506d89ee) (w 0x3c4677a8f1081b7 0x1f9a837cff11d9a 0x3cca838c809039a 0x7343ec50738fda))) (q (q (w 0x200a793cf270ff2 0x7343fd506da0da 0x6dc3eb50758376 0x3bc283ad0750fb6) (w 0x13ac40850778c42 0x16541e788a4a0f3 0x19e477d48a584b6 0x20dc6118ef0a0f7)) (q (w 0xec4181855f0c52 0x1c1406981a2a0fb 0x397c83e85970f2a 0x6dc74083aea0fb) (w 0x3ee4089907d20ce 0x3c24556507d89d6 0x3c2612d830d20fa 0x414283fcd470f29))))) (q (q (q (q (w 0x286c4b4505183e6 0x317477d508190c6 0x1162842c6a32107 0x235433c88a5010e) (w 0x7e477d891b129a 0x41fc2cd8629089e 0x34c27581b70c5e 0x19e44ad4459a10a)) (q (w 0x116455650858daa 0x116612d8f0920fa 0x3c2622c86a72105 0x252443d88f91899) (w 0x40e43ba4c4d9232 0x6dc78486291236 0x3bd2784c0d309d6 0x4144766834d110a))) (q (q (w 0xdec7f886a5185e 0x116478486a5210a 0xeaa1a6ce7104b6 0x1efc4fd44598716) (w 0x2c8623587bf9642 0x294a784cbfb09b9 0xe2c657507d80d2 0x420e60a8768995f)) (q (w 0xb4c1a68efb03f2 0x18844a650858762 0x42260ac853ca10f 0x39a61868ebd1cd1) (w 0x2c414b82ab19ad 0x1da418682df09be 0x39a478e87c50ba2 0xc3455382df05c2)))) (q (q (q (w 0x137425588608f8b 0x2eac1ed8dbb175e 0x7e460a4aa78b7e 0x1116222853c9cd3) (w 0x36f436a86450d52 0xfe429184b31cd2 0x2b405884df09b6 0x191278eccdb05c6)) (q (w 0x96c55345d18ba2 0x2eac247907ca117 0x317410786a92116 0x3bec2c881131e3a) (w 0xd3484287c50ed2 0xf6c6dd8f088f8b 0x96c3e28aac9e13 0x3c7633d8f948f8b))) (q (q (w 0x27ea3e2c34d0f8a 0x399c0878ccb1ed2 0x36ec6688bfb1316 0x262e75885bf07b6) (w 0x3ad2733c5bf1e11 0x39f275ac1ef0cf2 0xc240f681ef1f9e 0x19ec78d4f098f8a)) (q (w 0xc2475a834d1e12 0x96c75a895b0f8a 0xec23e2c7c50612 0x30545908aa705a6) (w 0x7e43538629121a 0x1f141a6825b18ba 0xa2c44247c59df6 0x22162dc85d28517)))))) (q (q (q (q (q (w 0x256a3e2c7c520d1 0x3a1c62e4f0984b6 0xc241d581ef040e 0xd3478e87c49e37) (w 0x43c2578c8a8f8b 0xf6c26e4f6987b6 0x3c0058ece9f2b 0xeac1c48e871d9f)) (q (w 0x3cbc2dc8f1b1cf2 0xb4c8414e7998ba 0x2a9a73cc1f91cf2 0x39e43b48c151642) (w 0x7e412d8c5d0d46 0x3c741a687c51df6 0xfe4291434d869a 0x2ab23e2c4db09be))) (q (q (w 0x232a1a6c25b069a 0x19e43884aa79c42 0x7b42f28e089c43 0x2ebe5d78c149cf3) (w 0x1b221a6c34d1cbd 0x35847994e878da6 0x3c760dd90530fda 0x3c0441281371195)) (q (w 0x18a44094f338342 0x1fc439888369f9f 0x18a47dc88d5129a 0x89611282fe8e63) (w 0x3f3a17fc0e916f1 0x12c454a434d869a 0x3dc55284db0252 0xec4185834c952b)))) (q (q (q (w 0x2e944b4882c869b 0x2de6419902c954b 0x1cc2816c41b2001 0x13ac48747319cda) (w 0x39dc4865053902a 0x412e82583aea0fb 0x420e0248c6314a5 0x84e00482131c25)) (q (w 0x3bda398c5910e61 0x3aac66e8e1380f2 0x422e0a681a8a10b 0xec4185830d0e61) (w 0x40c84181a88e63 0x420c8428730a107 0x3cd2842c34d19ba 0x3aac611862b1262))) (q (q (w 0x42141848303069a 0x36ca398c7310762 0x1cc433d81030426 0xc241a6825b210a) (w 0x1cc1a642138762 0x19e45f942138426 0x1cc600e8f4e869b 0x9ca6d9c0831d75)) (q (w 0x3c46d5427384b6 0x3aee0778eea9b57 0x392a59bc2bf166d 0x30bc8284e4b878a) (w 0x3af61838ebc9dd7 0x1d026edc0251bb5 0x7bc5ed47418d4e 0x860f7802097b7))))) (q (q (q (q (w 0x33fa54fcea7153d 0x1a9465a4cff878a 0x1e1e1588786996b 0x3a32691c1f31a45) (w 0x19c47834e8d82ba 0x3cd60dc8fd89e0f 0x3e324d3cea7134d 0x7d430a4f4f8362)) (q (w 0x337e0fa8cde8c2b 0x26d254ac67b1529 0xf1474149b58cf2 0x1e6e33c879a9d07) (w 0x3da267fc3ff19fd 0x3a9c5bd4f698cee 0x2dce0d88b7296f7 0x278a251c1c90945))) (q (q (w 0x19dc73349e38362 0x262e33b898a9ccf 0xec46378f1b1e3d 0x294a109c2131e3f) (w 0x36a40d4834d02c2 0x84c77d4a538206 0x3f660268c028427 0x414621e84370c8d)) (q (w 0x421607f80f903b9 0x42361d989c111e5 0x25444878ed316a5 0x77c1aa508f902a) (w 0x32ac0118fd9210a 0xeba848c1650352 0x1a9c848509386f2 0x1fa42a787d8a123)))) (q (q (q (w 0x425e1288ef4a12b 0x3c12788c8411e21 0xec418483031402 0xeba109c2131e0b) (w 0x1eb42fe509986f6 0x84c55945fd94ce 0x204c23388a4a137 0x41ec31481f91df6)) (q (w 0x2296834862910b2 0x1da445284f11f9d 0x22960698ba48ed3 0x27ca83dc6231251) (w 0x303c28f509d80ca 0x174a850c5a5213f 0x17d485090a38892 0xec418490931c6e))) (q (q (w 0x4244784867903f2 0x3ac22fad09b14ea 0xc2433c81a905a6 0x42440b1905ca123) (w 0x3e4453183b119ba 0x17d4784867903f2 0x298e555909e8beb 0x17d453a89c708ce)) (q (w 0x159423945f5a136 0x1fa40d9880a9e13 0x6cc3ec505d909e 0x2ea65d487faa123) (w 0x427e42f81ab1079 0x429642d81ab1071 0x429e1bb83751d81 0x10be2d1842f1985)))))))) (q (q (q (q (q (q (q (w 0x1da2661cb990b49 0x1f6c740881b037e 0x42a673885f50ff6 0x42465d481ab2121) (w 0x1da685485f50ed2 0x1684854c50f1989 0x11e453185a4a157 0xfe40058a7694c7)) (q (w 0x271c23390a1078a 0x42b65318c23070e 0x298c85687691299 0x84c12d83af1566) (w 0x18a48348e710bea 0xc341d845f594ea 0x42822facf050bea 0x1da65b285a51042))) (q (q (w 0x204a410cfc111e5 0x168a531c90d09e2 0x19e44ca4f058ad2 0x42b614881dea143) (w 0x3b2a857d08712a1 0x13a44664ecb8cf2 0x1464c48c99192 0x42c63cd80509933)) (q (w 0x25264a786271291 0x2a7a71fce3f10b1 0x80c69b4ea39d46 0x3e6c01d50b39bea) (w 0x387c5eb8eb09f37 0x19e410586d503f2 0x2f5e2fa8051132a 0x36243f5905910a1)))) (q (q (q (w 0x1445af8f149c3f 0x39fc0284f159ce2 0x2f5c78a81f5075e 0x229442b4bd78bea) (w 0x242c4698811106a 0x24b42748912914b 0x37be73d8dee9cff 0x20da82cc22b1a6d)) (q (w 0x246a85ac8350c4e 0x205285bc9190c4e 0x6ac41750a5a14a 0x27d60f789f4a173) (w 0x3054733822b1315 0xc243cd498b99a2 0x26540fc8aad1d96 0x42ee09a83349ccf))) (q (q (w 0x337484150bd86d2 0x38ec39b8ae0a107 0x2d8c6d7446f88de 0x141454a4ae189ba) (w 0xc0c6b54daf8616 0x35ae84d80508607 0x7e41ed8467175d 0x420c0fc8a52975f)) (q (w 0x190c12b839894a7 0x390423c83b1007a 0x35ac6d78baf075e 0x3bf45298f1b1e3e) (w 0x29e201ece6717ae 0xf6c2338dbb09f6 0x3c942db8c8f138e 0x84c01e8c230606))))) (q (q (q (q (w 0x3bf478d85bf0cf6 0xf3201ecbd71cce 0xc0e2b285671c96 0x3c5201ec03d00a1) (w 0xf412d8e6718de 0x2ebe18489f494a7 0x2ebc54f8c091e29 0x96c5eb867b14a6)) (q (w 0x39a2529ce67007a 0x2f5c01e8a530416 0x348c145906e807b 0x2ab41bd8b1d0d4a) (w 0x3854750428b807a 0x3fc41458995163a 0x1f6a145c03d06f6 0x42445d4881b037e))) (q (q (w 0x3b042748f2494a7 0x13a44944b1d90e6 0x23625d4c951121e 0x3bfc4274baf9192) (w 0x3a6c8594bd79e52 0x265477e8e151d4e 0x3322145c03d0516 0x3a6c5008f2513fe)) (q (w 0x3c6c02882130bea 0x317479785e30b72 0x84e1458e67007a 0x3a6c6fa8af30bb5) (w 0x7e42dc82130416 0x399c62e8f2f1e36 0x84e01e828b0cf2 0x3a3a145c2911421)))) (q (q (q (w 0x39ea2fac109014e 0x170c5ad4af38406 0x3f45284b5b8e02 0x4184831884894a3) (w 0x35ae0e687e49813 0x36be474862311d9 0xa4407c8e8d05b5 0x381c0e88e249b77)) (q (w 0x23140e788029c0f 0xa4407e88889c4b 0x399e07b8e749c83 0x32b62a68cad17ed) (w 0x39a617180b119b5 0x39d64a286271295 0x4132746c54f0ee9 0x21240d8882702a6))) (q (q (w 0x280c1e64e0b9c16 0xa440ee4e9b87a6 0x1a6a750c351069e 0x3bc810469b81ee) (w 0x5740a787889e2b 0x11f42a38bea9e37 0x20125f5c5450a82 0x3acc0328f1f9ad6)) (q (w 0x1d0c78a81a89e5f 0x411c4244f158ffa 0x411e33d84daa043 0x413627084e9013a) (w 0x1a6e053869b0ff9 0x3502733ce670ff9 0x1e543c7874d12da 0x18e431a8c2c9a83)))))) (q (q (q (q (q (w 0xcb231acd410b36 0x40040f381eb0226 0x30b6260867b1cce 0x206a6a0d04911c1) (w 0x408681081c9037a 0x215a824c5750a7d 0x3c52837c8e9037a 0xe147504f15839e)) (q (w 0x2ba409250838d4a 0x6f43a14ae98252 0x408470581532123 0x4246848886ea137) (w 0x1e9e5bb8b5b0f4d 0x13142cd840d1799 0x299c50c878b0a5e 0x265c37f87010dfa))) (q (q (w 0x25dc69f83cc96b7 0x23aa5e6c67b0c1e 0x42d269fc8e90c4e 0x1ec77e50b38a9e) (w 0x43067208c2ca17f 0xef4841854f1069 0x23e448584e9189a 0x4304315862910f6)) (q (w 0x313685f821300a2 0x270432585c71285 0x1e3450f87d50bfa 0x195424185970f16) (w 0x43067d189490a9a 0x4304861c4e91f45 0x36ec41f8004a183 0xe8c07282e50de2)))) (q (q (q (w 0x3ed47508357190e 0x4f409b81390032 0x287c4f4908d1382 0x1e2c3ba84830e9a) (w 0x165c7d190b50f2a 0x34fc35290b3057e 0x84c62690bf2182 0x430c85f90c12106)) (q (w 0x25242a686e4800b 0x137424589a681cb 0x19ec07284e109b6 0x1c4414582e501fa) (w 0x3f468182031b7a 0x3134002867b185a 0x42dc85f89950426 0x4e617d8fc8800b))) (q (q (w 0x204a09eca6f0799 0x31364b086f18c4e 0x321e32a835f1959 0x2fba656cd3f1292) (w 0x27041e787dd8fba 0x28643c5859b089e 0x36ee4cb87010dfa 0x3bf4313808310b2)) (q (w 0x27478184e9132a 0x215a7e4c0050426 0x3c0c7e480831b76 0x27427489951dfa) (w 0x27c26ddc0050426 0x321e437886b190e 0x1a1c2e082e51a85 0x1e3c3ea896d0d06))))) (q (q (q (q (w 0x153432a85970f16 0x84c65688d311b6 0x117409e45c181fa 0x11246344cad878e) (w 0x204c245899909be 0x21646568bcd079a 0x189c49a808317a2 0x84c33d8d3f01fa)) (q (w 0x3cdc72289f4979b 0x136c25b80b3051a 0x2f4465683cd0916 0x38547818bcd1262) (w 0x19ec4ca80050b82 0x3bf485f8c2d01fa 0x2b222e0cdbb0426 0x34fc2a6865506be))) (q (q (w 0x2f3617282131292 0xc146a1cf0b1e6d 0x3c0c5e68e15189a 0x2c47348a110406) (w 0x3f42e084f7209a 0x84c6dd867b185a 0x3bf485f80050b22 0xbf43d34005932a)) (q (w 0xabc15586d08b83 0x80c1344297852e 0x1600290b68f4f 0x3a825e6c62b00a1) (w 0x84c69f4c5598aa 0x1a9c0068fd89b77 0xb6c1018ea29d43 0x1d3c1aa82e50476)))) (q (q (q (w 0x14fc7da82910156 0x31541ab89951b76 0x2f62785c0050d4e 0x31541ab8f0b0a8e) (w 0x3a844a480050d4e 0x3cda785c0051dfa 0x2f644a44fc98c4e 0x123c0268c2c9fb3)) (q (w 0x3f642a3853f0a82 0x84c77e8c5506ae 0x3c2e78580050d4e 0x11f42a3865513a9) (w 0xa0402685450a82 0x2756353823d06aa 0x2522528c67b14a1 0x3e8c5288c2d13aa))) (q (q (w 0x84c77e8c5506ae 0x13a427080050d4e 0x1b1c7cf49d59e16 0xf344308ffe9e17) (w 0x3ffe7538f0a9f3f 0x3ed42468f9f0021 0x3ffc29f8609142e 0xdfc52f867b1d42)) (q (w 0x275477e8e1518aa 0x27564ca80050d4e 0x191420484050255 0x123405283cd10c2) (w 0x106c3cb8ea18156 0x189c49a8813082a 0x106c7508fb49f3f 0x3e7c4988811082a))))))) (q (q (q (q (q (q (w 0xb9417e853f0a82 0xd7c7ec874f0a8e 0x3a8669f89491e06 0x40025f6c0b117d9) (w 0x1b4c29e8bed00f6 0x95c12a819697db 0xbfc7788f9f9b2e 0x189c409902d0172)) (q (w 0x3e7c00850b38da6 0x204481680b905fe 0x27d45f690b31262 0x157c17282fd216a) (w 0xd7c7ec874f0a8e 0x3a843698d3f1e06 0x265400289d51dfa 0x269a5f6c9490426))) (q (q (w 0x41346de84dd0912 0x30b45798c4d01ee 0x13dc04e867b14a2 0x3bf45f684e109d2) (w 0x144ca85910426 0x3dac3b149a793aa 0x234c42b87639a56 0x131400c83b310f6)) (q (w 0x82579c47d0992 0xb6c3d38ef100ea 0xb9440982410d9a 0x34c20d86530502) (w 0x216432586510d12 0x27431385c70b86 0x11f43518a5f0cf6 0xf943b14021819e)))) (q (q (q (w 0x106c7da848d079a 0x20c010887b10ae 0x132426283b30032 0x1c1450f87d512da) (w 0x2743ca878b0f1e 0x285c2a08a5f0cf6 0x3c0c351853f08fa 0x68409a85608033)) (q (w 0x192c3e184a50e0a 0x132426285c70042 0x19ec04e86ab0a4a 0x24cc781847d14be) (w 0x86313885911f6 0xff61fc83fd0255 0x1d45558f9b0255 0xb9417e88130ec7))) (q (q (w 0x2b463ea8ad097db 0x2c1426280210b86 0x1e9c1e683e517da 0x2ac24680a50106) (w 0x189c20d8fb50482 0x150452f867b013a 0x1a8c29f847d142e 0x129464040219a7e)) (q (w 0x1c0438687a312da 0x34ac579875f0eae 0x170e49788f908fa 0xb9417e87631021) (w 0xf341f285c3160a 0x123405280830f4e 0x106c7da82410156 0x165c2cd84270042))))) (q (q (q (q (w 0x13a43178d3f0032 0x14fc52f867b013a 0x18243518a170a82 0x385435189d50426) (w 0x144ca8efd134e 0x4d40418e3e8033 0x37d415e80b502fe 0x1b0474f820305b2)) (q (w 0xb947538a2f1942 0x42d47ff835d0746 0x15d452f8d3f1e06 0x165c3ca86fb0e9a) (w 0x27427480190a8e 0x3bf470a8a5f0cf6 0x265410989d5134e 0x21842264005800a))) (q (q (w 0x34fc1b790b48033 0x55c70b8fd91292 0x42da010c0050426 0x39485b417fa182) (w 0x5fc616828b05ca 0x3aba010c2130042 0x3bf400282d9801a 0x5fc34d90468b87)) (q (w 0x13a427080050b86 0x399a0bfc02109ee 0x5fc057849905b2 0x1401084e909ee) (w 0x321c43b40219dfa 0x43041728a1082ff 0x5fc05690b701ca 0x42fc01080050426)))) (q (q (q (w 0x1a6c057904c81cb 0x13a427b809d1cce 0x84c01090bf01ca 0x5a47da4021800a) (w 0x157c41340e582ce 0x3bec7e1417f91e2 0xb66006804f809e 0x42d432a8a8317fd)) (q (w 0x5544a48f031a7e 0xb6607282d91f6a 0x157c56482e51529 0x42d4626865506be) (w 0x5644a48f031a7e 0x13a404e84f70b22 0x29447da84e10426 0xb6427084e9013a))) (q (q (w 0x14109802101ca 0xb662748bd88043 0x1422e1c36917b1 0x42fc7da469b80f6) (w 0x27a42418fa28d83 0x42d436a854f0cf6 0x1b040a986a5216e 0x1b0601080050262)) (q (w 0x8435289b91f45 0x1407286c109d2 0x14027817081cb 0x5347da46c181ca) (w 0x5ca360c0050d82 0x39400286c1009e 0x2b40418888809f 0x37c485a4173814e)))))) (q (q (q (q (q (w 0x5cc04e90b71e06 0x29c057904d0296 0x84c0728005009e 0x1b066ec864482e7) (w 0x265c72b47578fba 0x113c2cd87950e0a 0x413485b8f030eae 0x84c0728173015e)) (q (w 0x2654002804f014e 0xb8c2d68a9882e7 0x2bc0b9867b09be 0x265402780ad014e) (w 0x68471f404f800a 0x165c3ca870504d2 0xc1474e864482e7 0x189c2e088128b5b))) (q (q (w 0x204463488a48b83 0x28404e85ad0b82 0x5cc2a38a170022 0x4c41098d3f02aa) (w 0x385412087a70d46 0x39477d80510042 0x3ed40af8e57132a 0x111c02780050092)) (q (w 0x57c0b985470a76 0x38540248fb50482 0x140988efb00a2 0x13c35180e5132a) (w 0x19ec52f40058042 0x13c010800502e7 0x13a40b9809c800b 0x13c0728213000a)))) (q (q (q (w 0x73c3eb40058042 0x3bc032802183a2 0x3c54437404f9e5e 0x66c65581a9009e) (w 0x396315906e809f 0x141098051009e 0x5840e48f1a82e7 0x1cc00945ad9c16)) (q (w 0x1706024886f03a2 0x7240e880730fb1 0x142e0814b2082 0x5ce0b980510426) (w 0x170681081572135 0x84c0b980e500a1 0x7243c440e5800a 0x1d5e351904882e7))) (q (q (w 0x395a3b1c4150a79 0x140278dbb037a 0x71c3f2404f8426 0x1c4444ccb7104e) (w 0x266a452ce070296 0x13c452859100ea 0x1607280050426 0x30cc19a404f9f7a)) (q (w 0x3963a5873b0746 0x3752452c4151691 0x1a8c304420f841e 0x340b48c02934f) (w 0x2cec7148b389373 0xb8c077832c93ab 0x79c0ed81df2002 0x140409e40ef83d6))))) (q (q (q (q (w 0x16e4322450189f6 0x1406233850094a3 0x3ba442c88517f5 0x78460a4a958cf2) (w 0x2a661ed8c451b26 0x3d5a579c48f162d 0x10e464247878f0e 0x3ad259cc5030e6e)) (q (w 0x34440d4b3b97e2 0x2b1e56386b097db 0x3db24dcc41b1371 0x17c45ab4b37966e) (w 0x2fee0e287d68be3 0x2ffe0e081cb0fb1 0x10725fdcbfb0ff1 0x32944614c03800e))) (q (q (w 0x76c0f38eb0985b 0x2b161b78ac49867 0x4a622c3d909b1 0x3a247834c4d8396) (w 0x32ae49c83cc990f 0x22b25fdcbff17f5 0xbcc4094cb795fa 0x36f674f86429b77)) (q (w 0x1f660dc81af0fb1 0x1dfc6eac1490a55 0x3cc44284df192d2 0x23aa705d075101a) (w 0x238270bc927037a 0x7443f84e29837a 0x38a6714884e9c7f 0x2c3a70bce1710b1)))) (q (q (q (w 0x6bc4164b0f870e 0x6ac4244e67909e 0x1fe274ec827100a 0xbcc57a4ea1836a) (w 0x3d14068895e9d5f 0x38fe71f89269d6b 0x8440681cb0fd5 0x38a671489148043)) (q (w 0x3c92440c4371101 0x17b46514f1596be 0x2d5e7a88b569947 0x35ce21b843f1ae5) (w 0x3c6e6ab8d611119 0x1692750c1af1d41 0x6bc4284f2f88ea 0x3cc681088e3105e))) (q (q (w 0x49a50aca15033d 0x238a7b5c0b901d6 0xcd278fc0211e3e 0x26444764f6d9e52) (w 0x3e7e63683a69323 0x7143fe80650fad 0x1945ff4fd98382 0x2ffe7ec87f90f12)) (q (w 0x3f663fd81c11035 0x36a45ff806b17f5 0x36366c6885e97ff 0x3a7674e8ea11fb1) (w 0x3a8641e81af11e1 0x316a7ecc1371a35 0x40860ab815303ba 0x1692816c14f1399))))))))) (q (q (q (q (q (q (q (q (w 0x8147f050478a0a 0xf8410685da9fc3 0xe8c1ab8dfa87c3 0x366e6cd8700a093) (w 0x413640d81c50fb5 0x41d649581bd10b9 0x426e45a81bd1089 0xcd23ecc7d92099)) (q (w 0x3f40ee5033a066 0x82633d82e30412 0xb8c172828115b9 0x2f4a56ec20b1b3a) (w 0x119c3218bdf0866 0x2f742f6897a97a7 0x30bc0f785ed063a 0x3cb459b884492f7))) (q (q (w 0x34a452888a4966f 0x190a452c50308ce 0x286c2664f2d84aa 0x215c6f688ba9437) (w 0x2d3c2cf504d9216 0x43060128214a167 0x22ec46982872099 0xc7418b8df491a7)) (q (w 0x3e867d08268a09b 0x3cae0cf89691e55 0x27ea0b5c16b2009 0x30e454c5005882a) (w 0x431611d8258a187 0x2b82708c6a51c21 0xad47684ae1895a 0x642768cbf5202a)))) (q (q (q (w 0x1a944e550c780aa 0xc8e15a8322a193 0x42c2236c46d182d 0x305e7a183a305ca) (w 0x369609a8a5b1b49 0x14142d08ae109b5 0xa345084ae181ee 0x2a6e07e8a9a9423)) (q (w 0x65a625c1051895 0xa4476b50cb84ae 0x1c00681089daf 0x110421e8198a19b) (w 0x26c3a850cf879a 0x24c3a8409b893e 0x123c5d54093894e 0x129e3318bf4893f))) (q (q (w 0x1d460938ceb011d 0x2a4e2d08a93024d 0x3ba2868c21b183d 0x207c5ae50d382ce) (w 0x2d7643188e0903f 0x435614880a706a9 0x176a86bc1b31009 0xe0476b50d98cf2)) (q (w 0x19545108b529daf 0x7e486c50db9dbe 0x437e10590d8a1bb 0x3f42870ca1b0349) (w 0x3f42871c287026a 0x4dc4df50e5850e 0xac436649bf8292 0x43a62c3885ca1cf))))) (q (q (q (q (w 0x34823bfc77f0a5d 0x374c5f74d218cea 0x1b4c31e8e3c9ba7 0x313a875c69d0d42) (w 0x2e4c32286110bd6 0x19c46784c4f8c86 0x13bc4d9856299e3 0x158e1fd8bee89df)) (q (w 0x13f46ee8c031a51 0x1a444d149b397de 0x35445649a38da2 0x91c19b4c03900a) (w 0x31b465b4247849a 0xcde2bd8608849b 0x1682304ce3b0b45 0x26d40284cb78afe))) (q (q (w 0x43b67978f0e9a53 0x1a62787c9df1e1d 0x7e45224e879d0e 0x39943318cdea1df) (w 0x1b4c8734cdf8c26 0x3bc433286990d42 0x3d4c50b50f18c7a 0x5243bf8996942f)) (q (w 0x1b343698bc6a1e7 0x1b4c72c50f58da2 0x21845c94e598d42 0x129e5fa84a70b7a) (w 0x44007800b1f69 0x184c72a8665001f 0x43de528863f0d32 0x17b45288613001d)))) (q (q (q (w 0x3bf2007c64321ee 0x17b410a87111b7a 0x3c332869d060e 0x3e8477e50f9a1ee) (w 0x1a7418390f721f7 0x7cc38882410cca 0x28bc777400f801e 0x43e4003800ea1ef)) (q (w 0x375e0268dd6801f 0x43e60078673189d 0x3ed287ec0831df9 0x129c87c50ff8022) (w 0x44066ef8c72a1f3 0xac412090fb0d41 0x3bbc528800b19f6 0x440e30986631caa))) (q (q (w 0xadc0f5848d097d 0x395488190ff056f 0x28bc20d86631dde 0x184c33a8bdf079a) (w 0x3c3398a9d2202 0x129c87c89cf14a2 0x20bc6c18850801f 0x1bf44eb8599122a)) (q (w 0x34fc1d187450e96 0x249a25fc3571336 0x1664777c9250c4e 0x34fa87cc74b13ae) (w 0x31cc25f50ff8746 0x1174231844f1ea2 0x129c007846b08ce 0x23844df8cbc897f)))))) (q (q (q (q (q (w 0x22b446f8c7301c2 0x1aac473884911c6 0x31cc77f8a5c937f 0x21445848923119a) (w 0x1cd44eb85991ff2 0x26fc1d187450e96 0x19fc25f86750ce6 0x266c22e8463089e)) (q (w 0xd5c007846b08ce 0x1b1c7e490f0897f 0x276c1d146c78c26 0x12fc1c98e031e4a) (w 0x266c3638357089e 0x129c007846708d6 0x248e1c98d42897f 0x1a947538c7302d5))) (q (q (w 0x5ae22e8463072a 0x19d47d08efb1a49 0x218432086630d3a 0x248c0b581f5049e) (w 0x3c25f82e50d8e 0x21f4417416b894e 0x42d21cac8e3119a 0x3c0c87f8d3f06ba)) (q (w 0x1a9487590f905ca 0x184c4308e3d0cc6 0x266c231844f03ea 0x12fe6a1846b08ce) (w 0x21842c0866321e9 0x3d4c52146c788c6 0x3c0b584bf0d8e 0x386c7d1416b894e)))) (q (q (q (w 0x43dc0d190b5216e 0x119c4cd84630d8e 0x2cdc0f6858708d6 0x19cc2f686a10642) (w 0x7c4430866316da 0x1bf40d144bf9946 0x34fc4dd83a2937f 0x12fc4edc3571377)) (q (w 0x19cc1728321166e 0x21843318b6d0d42 0x7c42f68ca30b0e 0x119c4cd816b03da) (w 0x5ae253800f08d6 0x232a25fce4321f5 0x19d425f45ed9e56 0xac41bf869d0d42))) (q (q (w 0x17b225fc1f30cca 0x2b645e345ed954a 0x32f409885ed1c9e 0x16643ca87050cca) (w 0x19cc5a246a1889e 0x3bba552c0cf166e 0xc641838aa50d42 0x43dc87a90eb095a)) (q (w 0x161c43084bf0d8e 0x5ac0f981f70cca 0x11ac233899b08c6 0x3d620b5c00f094e) (w 0x2a5c75a44bf8b7a 0x1a8647188b5101a 0x276a363ce590d39 0x43ec74349db85ca))))) (q (q (q (q (w 0x151c7908613049e 0x19cc59b49239246 0x276c4918b6d0642 0x417a491c2b11336) (w 0x43a4428884f0726 0x26ea491c67f1246 0x1446fa8321166e 0x161c33982e51df6)) (q (w 0x248c8808b89178e 0x11ac233899b08ba 0x43d436382b106ae 0x3502491c547097e) (w 0x3c024ddc3950746 0x153c42749db8dfa 0x276c40d8851154b 0xe4c55389bb0e8a))) (q (q (w 0x31cc36486a51a86 0x248c33a8ca3178e 0x119c4cd845d08c6 0xac4172835708d6) (w 0x151c25f90f50d8e 0x129c0b58547142e 0x20c028400f801e 0x129c87e800e82d7)) (q (w 0x36e33a80da894f 0x108c209871b0471 0x37542978245008a 0x1ba43c18339066a) (w 0x52432887b30f62 0x9160da8b768473 0x12fe4e88f631ec1 0x1b1e1d78d571d8d)))) (q (q (q (w 0x177c1d8830d0079 0x29d4404403d802e 0x6ac039884c8bbf 0x20241d783791056) (w 0x2d7c43983b10636 0x213201ec03d18de 0xf446f80731efa 0x71c38c882a807b)) (q (w 0x41c43f381d111be 0x5a38dc03d120a 0x740a7809d031a 0x7638d80ed0352) (w 0x5c1bc81211785 0x2cd42d1843b0426 0x1c6c48485171732 0x373c2d0412182ea))) (q (q (w 0x237c090818d8b4a 0x242400e884d0372 0x7638d803d0fce 0x20ac0d6807f1099) (w 0x7601e87e7003a 0x84a090c14f1e81 0x48400b871b99ae 0x72c46f81b3109a)) (q (w 0x7440481bf1056 0x376a491c03d0fce 0x5c491865b0612 0x237c415884d0242) (w 0x20240e581bf0366 0x7601e87e7003a 0x196c41581bf0bbd 0x1c6c01e87e71ce2))))))) (q (q (q (q (q (q (w 0x177e03c89d08243 0x196e42688091496 0xde441581ad037e 0x1f9c0908017075e) (w 0x42aa090c01d007a 0x196a38dce8319ca 0x27446f81cb0372 0xf43f3801d0242)) (q (w 0xf67598016803b 0x292c0d480ed0bbd 0xc2c6ed403d807a 0x27400b89d118fa) (w 0xf40a7814d0296 0x48638c809c807b 0xc84270874f1221 0x74092812705ca))) (q (q (w 0x21cc01880231226 0xe141be818511be 0x3d8c1ab83790702 0xc2e2a68596830b) (w 0x177e09080231ec5 0x1f9c4878a2b12e5 0x24146b2871b0a2e 0x7448484e10616)) (q (w 0x196e3c5874511be 0x13d42cc8c1f1ee9 0x2eb41d1891109e6 0xb94190830b0a9a) (w 0x196c549812d120a 0x1bf453387450f16 0x23cc43889070dfe 0x56c4818131003a)))) (q (q (q (w 0x3d8c018821903de 0x68446f85df0242 0x4c401e884d003a 0x248e18d8bc28e33) (w 0x21344b9c01d0341 0x3b6a4ddc03d0262 0x138409380c7030e 0x9241b882a70d0e)) (q (w 0x25b43a283a3074e 0x24444dd87010dfa 0x21c448382e50642 0x6141978175003a) (w 0x3d8c018821903de 0x244c35288df0bbe 0xa9e09089230e32 0x24143088457121d))) (q (q (w 0x74484851719c6 0x28ac343445789c2 0x1bc3f384571222 0x1c0437e896d0f16) (w 0x4c4426801d0342 0x1b34329812d09c2 0x4940c38d2f0d4a 0x3d8c01885df054e)) (q (w 0x61449187191226 0xc92018c121007a 0x23a153c695056a 0x60c439861712b2) (w 0x261a22bc909018a 0x146438089111456 0x49406790cf033e 0x194c25a82a708ae))))) (q (q (q (q (w 0x1384098801d1212 0x33ac0c4808e88af 0x242435284570d9a 0x196a0c4cf63005e) (w 0x62422bc9131f26 0x240c098884d003a 0xc401e818502b6 0x4c44b941898242)) (q (w 0x196e03680508a33 0x307c17583a704da 0x12741f684210eb6 0x14ac35a830b0b32) (w 0x49a136c54d0a5a 0x23c0c184218046 0x9c4487449d805e 0x31c5db806d04e3))) (q (q (w 0xad47bb46959212 0x1b3434a812f0332 0x127422785990a8e 0x127646f802f003a) (w 0xe9c17280230259 0x9b448986a5093a 0x299c51b87450f16 0x62428c86ff0dfa)) (q (w 0x23cc43889070c0e 0x240c098884d003a 0x22c401e818502b6 0x4847b1802f0062) (w 0x237c4848d65120a 0x9b652d83a68313 0x74011812d05ca 0x12767b1802f0262)))) (q (q (q (w 0x1d2c48989d70615 0xb9415383a71db2 0x146627088df003a 0x4940c38d2f08ad) (w 0x7424e85190bbe 0x56c4818131109a 0xbc018803d030a 0x359448281211ec6)) (q (w 0x61e0c488df1212 0x23c8628bb704e1 0x31c062818310e6 0x60e7b1802f1212) (w 0x4941538ed908ad 0x4c4426801d0bbe 0x3d8c017815b1206 0x237c0c481870306))) (q (q (w 0x48401e81850062 0x6240c381830842 0xbc018818511be 0x21ca090c1211ec6) (w 0xc40908c231ac2 0x4864848d648063 0x409a0c1c3812051 0x3f1c3ad408b8116)) (q (w 0x166427a84f30caa 0xdc437085470b2e 0xd5c14e82490326 0x28dc3a2878b0746) (w 0x2e344b586ff0dfa 0xc8406789110346 0x241c097812705ca 0x22c400e88f310e2)))))) (q (q (q (q (q (w 0x237c10c8175065e 0x61642680171246 0x225c0c3cbb719e5 0x79c02a8067011e) (w 0x61405c80c71212 0x48448280350062 0x23c2058fea8313 0x225c096822f030e)) (q (w 0x6240368023004e 0x24144848185018e 0x9e01880350242 0x101409280c70a35) (w 0x11c4047406d845e 0x31c5db418580ba 0x354c03641878116 0x28ac0c386450bba))) (q (q (w 0x24240c28ce31222 0x248c01a8121003a 0x9c2708031002e 0x7431a406d909a) (w 0x17467189111456 0x237c09089051212 0x9c27080171246 0x225a0c2c06d121e)) (q (w 0x79c3a680671e86 0x65405c879506ae 0x113c675808b1302 0x1b44878185011e) (w 0x484482801d1212 0x5c49188df006a 0x9c03784e10062 0x9fa013c03d109a)))) (q (q (q (w 0x1d64390845104c2 0x92410d81e50e12 0x13cc1d383a30596 0x28ac2cb859909ea) (w 0xa6c74588df1222 0x16c0448873075e 0x64c0c78547087e 0x2e439587450f16)) (q (w 0x3d8c08887010dfa 0x241c06780230346 0x21c00e88f310e2 0x213409089051162) (w 0x5c0138183007a 0x88c32a8370807b 0xe9c1d186890492 0x1e543c7874d12da))) (q (q (w 0x244446f8597090a 0x3a2c18a84e105ca 0x21cc09381250536 0x151c21f805b0112) (w 0x21c44838193031e 0x24140ba832f003a 0x5c01381830242 0x12c6fb403d807a)) (q (w 0x2e4062806f13a2 0x9c0c18031007a 0x12ec0654027802e 0xf61588eb88063) (w 0x19e11d83771bf5 0x1b61ba837710e5 0x21e34c83230d3d 0xa52065d0c104d1))))) (q (q (q (q (w 0x145479741218162 0x61e16289ff030b 0x21320c4c54f0a59 0x199471942718342) (w 0x574138427f83e6 0x175a138c01d0262 0x179410286450892 0x27fa153c873053b)) (q (w 0x426400b43219c96 0x1d47cd81268647 0x289c0b38db50966 0x243c04089d1097e) (w 0x1b340f7807b1f0a 0x20c00b837f0d4a 0xa9c56b82b50566 0x243c3528327157e))) (q (q (w 0xaf2193c0171f0a 0xdfc14786690186 0x19044308613054e 0x8342e789d10c8a) (w 0x261a205c07b1212 0x49438086531bca 0x289c0508271057a 0xdfc1478f9b069e)) (q (w 0x20415389d103de 0x9a403a823b0106 0x28ac35283270816 0x243c33f871100f6) (w 0x162a153c0171f0a 0xf345f784b506fe 0x34ec2e68b29212e 0xc843218c310bc6)))) (q (q (q (w 0xa9c19b84671f16 0x243c35289090e22 0xc8c33f80171f0a 0x88e1118c5e854f) (w 0x1a942e282a71f45 0x2bac5da42a7802e 0x243c48885e10b7e 0x3d7470443239f0a)) (q (w 0x32fc25f43278c82 0x25bc82441838306 0x177446f8a2b0d0a 0x37ec6bc832700da) (w 0x3e144878017003a 0x3d8c1a543278cfe 0xb1c41583570502 0x1d343978b8f0746))) (q (q (w 0x237c51586850f86 0x19fc458801d002e 0xd2c1388c5a8817 0x9a40fd82c70502) (w 0x1a143e187050e5e 0x102c03683ab05ca 0x7ec01289131162 0x1912205c01704d2)) (q (w 0x35e420585dd2146 0xc9c3698f85121e 0x28ac4b88b8e864f 0x102e33f801d11be) (w 0xd3c1728d9b04e1 0x5c205806d0756 0x39e40c1882b1226 0x2044e8828f0bba)))))))) (q (q (q (q (q (q (q (w 0x1b600b8f85121e 0x20243e187051fb1 0xeac17283150d0a 0x1c2a0c1c8b10816) (w 0x12142cc84f509e6 0x1c6c48242718a9a 0x1f9c7e581e504e2 0x23cc4388907004e)) (q (w 0x243c48488b1003a 0x2cdc0d140279f0a 0x275c1d1836d004e 0x1f0c3e0874d0e0a) (w 0x2d7c46f8a2b0d0a 0x20c42681831056 0x1b435383411206 0x8f4489867f003a))) (q (q (w 0x21cc14d8e090bba 0x8ec7c2890f1cf2 0xc8c7628327002e 0x29b40fc8fa3054e) (w 0x9e3aa8724802f 0x1b635a85f90a59 0x2f620c1cb031bd5 0x230445a8a330abe)) (q (w 0x37d2138c8231186 0x36da153c38106fa 0x3846f08af70d02 0x1ebc50c87850e5e) (w 0x158a191c4830f02 0x13443ee43278782 0x10866eb8bde8817 0x1d6a228c4310899)))) (q (q (q (w 0x2e7222bc4e309ce 0x1cdc594449d8f72 0x13ac6bf859a897f 0x62609f818889e7) (w 0x26c228ccb7b0b45 0x39ac0d4451b8da6 0x114c22a8a3e8ac7 0x2474801852c88a7)) (q (w 0x1bfc53385470ad2 0x171628985a48b17 0x21f22efc6791459 0x82c4ca4695835e) (w 0x54c0ab877a8d33 0x1c66040877a8e17 0x40ba390c07b0522 0x2652392c305061e))) (q (q (w 0x1dea390c7210bbe 0x1c8407c80ff00ee 0x243c27885948eab 0x383c2ec8209079e) (w 0x216c0da8e7b132a 0xc2411788ed0eaa 0xb4416982d5205e 0x254439288150e42)) (q (w 0xb5476189948613 0xc240f7872105a6 0xc1c188902e85ab 0x257c1d142d585aa) (w 0x1c8416982688613 0xd5216ac2d50476 0x165639090d518b6 0x1c842ca82d704d1))))) (q (q (q (q (w 0x3b8403d877a8b2b 0x1d56390802305aa 0x1d5419e869905b9 0x165616a85950da6) (w 0xd0434cd0a10da9 0x1b4c2fa47558b2a 0x1dec16e820901d2 0xb5413380231b32)) (q (w 0x1d54390823d210a 0x2f7460c42d58b2a 0x3f4082877a8b2b 0x17d62418be8820b) (w 0x213a390ce6711c1 0x1d564e084cb202e 0x1d6e46c82ef1189 0x1e0647781af1075))) (q (q (w 0x1ebe48e814911ad 0x4052404d06111c5 0x356c19948718ce2 0x42f2439c9eb146e) (w 0xa1c79f889793da 0x24165098af69163 0x242606a89078996 0x3442491c6a30839)) (q (w 0x19dc7ca4959814e 0x25be1c283ae92bf 0x25c617681b51121 0x49409484071685) (w 0x101e0a9818e824b 0x25ce0708a1b1981 0x16524c0cceb16f5 0x3dc408445958cea)))) (q (q (q (w 0x6d440449878a06 0x302440688511377 0x19d41688b2293b7 0x30a47cc42d1a15a) (w 0x37444fc4a1799ca 0x5bc4548d0a9437 0x28b65ae88de9457 0x7e46e690bf05a1)) (q (w 0x24a216bc2d70cea 0xb5c5564a5ba0a6 0xb4603d82d085af 0x238a4c3c9870d39) (w 0xb4416b4a6d9bc6 0xb5e311893085a3 0x236c41e86c310bd 0x120c2a68df094eb))) (q (q (w 0x2c0e2748dea95b3 0x12d455584730a39 0x3a9c7b788711726 0x13ac06a84ca88e7) (w 0x225e44b8ba48a3b 0x3c142d1889913fd 0x2c262338a5113f2 0xcd46ea864917ed)) (q (w 0x1bfc4f58a67146e 0x2c8e2a689970292 0x84e1d8830d0425 0x34f2168c2d105c1) (w 0x7cc708430d8ae2 0x2d0e7cb8e1c966b 0x2d166d88b350c39 0xb725aec96d2045)))))) (q (q (q (q (q (w 0x362a168c67505a2 0x39725b6c3c30912 0x19cc51c4b7b8ce2 0x12d459c842e9473) (w 0x129a217c5a11e0a 0x13a44a644b589fa 0x2e262dd90969673 0x3cc25cec06914ed)) (q (w 0x6b43f24bad8eae 0x2ed63ec88271092 0xf825e1c6711fc1 0x19ec62543e18cee) (w 0x2cc63528b30978f 0x17125eecc2f094d 0x44c4dd45c588c2 0x2e463538b909377))) (q (q (w 0x390217fc30505fd 0x15c44d34be98012 0x269e33d8a9a8ae3 0xc32193c401064d) (w 0x19c4768430d8d46 0x2a6e33b90c28803 0x2db24c0cea71301 0x290c71e4b6d8796)) (q (w 0x2b8633b8ae09487 0x36920eac1d50e2d 0x16c41114717835e 0x18665a286188447) (w 0x268a5a2c0071739 0xae415b49a38c22 0x26e1db809a856f 0x17c23aac4c10ea9)))) (q (q (q (w 0x19fc00245f19ea2 0x26e635389b8800b 0x2b7254cc6771531 0x25940d04add8cf2) (w 0x95456a496584de 0x30260a881a8973b 0x1212582cb050991 0x2c1c4224c1989d2)) (q (w 0x21244ec8850960f 0x312e5f98dac93b3 0x157c27b81c317b1 0x31ce09f882e98bf) (w 0x3c4263ec0d31015 0x2172651c37b1fe2 0x20b265ec84f1f5a 0x38944664cbf835a))) (q (q (w 0x419c85c880c99af 0x342e81d819299e7 0x23ba688cd190d91 0x2c1c42e4d19a0ea) (w 0x1d6e3ad88aa9a4b 0x22fc47682ef12a1 0x34f61778cee9a5f 0x2ca6a0c9771ed5)) (q (w 0xdbc46d4d4381d6 0x4382541ca83104a 0x356e5ac8d53879e 0x35fe0b1815f10dd) (w 0x13326cdc62111d9 0x177a6d2c2cd1426 0x294438d4db18502 0x22ec07088569b6b))))) (q (q (q (q (w 0x333e01c8cce9b9f 0x12ce2598ceb113d 0x27604e8213002d 0x20bc47181c50fd5) (w 0x142c26d48899112 0x10412181d4913f 0x92a6e8c3350666 0x134580424b87da)) (q (w 0x26c60ad89b087db 0x285e7a68475142d 0x3a52203c0b9080d 0x42ca6ebcc2908d2) (w 0x3a745c74ddb914a 0x33a26f1c8491036 0x2a04674c5e10966 0x378a6f2c85513fe))) (q (q (w 0x378e42487fb05fa 0xa22570c85515c1 0x2642ff81d9004e 0x30ec29585290c96) (w 0x21744278483197a 0x9c570884c804f 0x1df415f85bf05ee 0x217456087c90faa)) (q (w 0x9e109884906de 0x18dc3ec8f7910b5 0x1a141d083a30bba 0x1d344b68de3004e) (w 0x2b9c56087d30f9e 0x206c109884906de 0x151c6f2885d10be 0x215467289ff169e)))) (q (q (q (w 0x26628b86dc804f 0x2b9c34384e1138d 0x151c56087cf12da 0x217c5408ce910ba) (w 0x3492144c85513fe 0x29f231bc2e50762 0xebc42447cf8906 0x18dc144835706de)) (q (w 0x217c0138a8119d2 0x2154672881b13fe 0xc4c7b840279cae 0xb5c65542898cea) (w 0xb5e2bd857713fe 0x204231bc07512b5 0xfec7c546f18de2 0x26542338a5113fe))) (q (q (w 0x20d4648885694a3 0x119c5f74ae19232 0x324652885690af6 0x247442d858b1b05) (w 0x151c57086231072 0x256c04185690afe 0xb5c230844d081a 0x294a2c5cc9114a2)) (q (w 0xf14041858b13fa 0x32444ad82d70c6e 0x333c4ff42d78afe 0x7bc0f8831b1732) (w 0x7be2bd85770afe 0x162e46b862111a9 0x23ac45e8ae51299 0x4b415981268c6f))))))) (q (q (q (q (q (q (w 0x4dc79488248567 0x2b8647389fe94a3 0x2b962bf883313fd 0x294677f8a511195) (w 0x32463f881ad106d 0x2972624cc49033d 0x1bfc4f58af7186a 0x202a61ac7010e56)) (q (w 0x240c470891f1ab2 0x360c66088229207 0x216c0d78838999f 0x1b3c30986989ab3) (w 0xb5a34cc3830d4a 0x1a6634c86a518ba 0x40c2665c7371995 0x1eb419c852f0c0a))) (q (q (w 0x120c37f89eb14ce 0x206c4168a510bda 0x18164128287106e 0xdcc17786010cc1) (w 0x1b8438487b50e7e 0xb341508235043a 0x1cac7b6833915ee 0x1bfc38089eb0f5a)) (q (w 0x1aac40e88310bda 0x206c3518a51105a 0xdce4128287106e 0x30e44fd804d1531) (w 0xad487345ed8cee 0x16641258596856b 0x1d143c583a50746 0xd7437f86fd0df2)))) (q (q (q (w 0x218c5348c0a8497 0xc5c71746618906 0x28245f384c88df3 0x168c4cd4709943e) (w 0x1ed6662899a8e7f 0x214240ec1c1105d 0x24a418c8b51fa2 0x3d4437409387e2)) (q (w 0x33942d14a6981d6 0x378e0c28b4e97cf 0x216a6f2c2311fbd 0x37ae47687f30372) (w 0x239c3f2871b21ad 0x1f5c3f6871a9bef 0x37de6fb81b50372 0x375624183231ba9))) (q (q (w 0x3d02708c6551b6d 0x18844754e1b82a2 0x1bc4374e1d91da 0x5242974e258426) (w 0x34fc33c820e9c5f 0x83e109886f0426 0x1440fc834d1df5 0x12ac0934e338102)) (q (w 0x390627484c49c7b 0x1fa43fa8fad0fed 0x20d46da88109c9f 0x195460c4db588ce) (w 0x3c5c45485a09cb3 0xb8c1178ecc9cbb 0x2172170c5b905c2 0x2f3a171c817036a))))) (q (q (q (q (w 0x205221bc4370862 0x91642d87af048a 0x1f722dcc0811df9 0x10f40ca4e6790c2) (w 0x38f221ec05f04b2 0x35d473d4e3d8962 0x93c1208e09000e 0x35d61d58e890196)) (q (w 0x239c738c1af1065 0x16942d0846f004e 0x3a742828bb5030a 0x39c442a446f9e62) (w 0x3dc23748e791ce 0x39c61098e9d0cf6 0x2ed474e81851e61 0x29446204e878426))) (q (q (w 0x3106140829115de 0x84c745c5a51e61 0x2cc554816c9d67 0x120c08f81231882) (w 0x12443c08721011e 0x143c28b8b4f087e 0x747598e871732 0x3a8407484691ce2)) (q (w 0x3a744738f31030e 0x47e2a38213176a 0x6142d28ddd14f1 0x48e2348679181e) (w 0x24091811f0589 0x3cc473888e71d3a 0x1e2208fc213176a 0x1bc0348e25035e)))) (q (q (q (w 0x47e1098bb5023e 0x48e3ec8075155d 0x5b62ea822f1d61 0x1de450f874d1f61) (w 0xe8431d86b0887f 0x143e1ed85d88923 0x16822ecc1f91369 0x271231dc5a31f0e)) (q (w 0x23aa319c6330c72 0x373231cc7f104fa 0x30522dbcecf0b6e 0x140c2d247818582) (w 0xe1c1c5801091cf 0x29e683c8924938b 0x3e82607c6750f25 0x3822620c24f1fa6))) (q (q (w 0x2b9c2fe4ddd98de 0x17f6355885914e2 0x3052538c1fb1829 0x8bc6fa4e2584ce) (w 0x3a9c1d88b5f18de 0x39c63558ddd9bba 0x3a1e42e8083046d 0x189c134820b128d)) (q (w 0x33247848e949d67 0x293e3528a4e9993 0x34468d82f31771 0x1a9c0ad8c109773) (w 0x3a0c5a790aa9a37 0x3ae60a889cc9d6b 0x1b7228cc519138d 0xb2a761c2c51302)))))) (q (q (q (w 0xc6415e4ecd85e6 0x3b660f690589da3 0x88a76dc5e11ee5 0x19c45e04eff87de) (w 0x2d361ea8b4c9783 0x275c2ab84530b35 0x33d41af874b140a 0x155e2818e5288a7)) (q (w 0x277e4c089df19c9 0x2382502c67d0da9 0x2b4c86f47bd8f7a 0x19e43cd820b02da) (w 0x1e6e109889303f2 0x26de33f8621136d 0x23ac2df82bf0f36 0x82c74f821303f2))) (w 0x3cdc2131126 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1035928528602734689),(5,1026919682631073927),(7,9335174030109896605854),(8,1026919682631073939),(9,657604719695413264),(11,14362787926),(12,1085492868750590150),(14,14362001441),(16,1008889889078911009),(19,1013431425616298014),(22,74357498236005666428141736),(24,995394484165582994),(25,7969898747490334834823),(30,1121531562716274869),(33,703177750375228977241928114187),(39,1117019163707097185),(40,1425454),(41,8265010643666361106462),(51,1126006022265495725),(54,940939006552453628518105317402),(67,616568497062287809880083726488),(69,68916778546300497022845073),(73,136128400686889749762659555718424179056646),(75,277330306866150141094611181574),(76,136904298406033),(77,2028471242300489109506482273075206),(78,14362820694),(100,66498742214450520209424524),(101,1035927981598785704),(107,117570471175457090184601610),(109,1139547609419407541),(114,8681480432176133911903036615426074),(119,614092615507828886501460099206),(130,8855405529915917942896),(133,963870386419859607),(135,127008090284242),(143,824245603696648223),(144,116010692018355),(145,711654510615339041),(146,68916926097749931902288020),(156,11806461178465904492561),(158,9335137994165783757000),(161,122407096840658888262115334),(181,1302574),(182,74962477695182193261224102),(183,125359426797777),(185,47153494035810483368894497),(191,9298023790046486437952),(192,6899906541816393212058),(193,309521583664748076135027572765),(194,123708548259985),(195,1139536065151049873),(196,12765583798203610259485),(198,125359426830493),(234,262473513392659557448776220682),(236,194620672491619),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,1292624905967648790),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(247,9335065932722179743897),(252,227),(254,11437526291494759424041),(256,10847144907794660253702),(260,64986515114354248252702858),(263,100615112966208),(264,819750800968704134),(265,1581239),(266,1035927981128999046),(267,1035927981531652230),(273,277330306866150144393750085666),(274,2129900615736198756450881027457048),(283,1116994973847191595),(284,262472910368757925716926251039),(287,95669055742090),(288,102266125508746),(290,5801363423756554793225886947270721),(291,1414190210337841178),(293,390660774542806199975480254115423709274138),(294,1116998272919207993),(303,86742825904327641916506138),(309,122105197422654854925770786),(310,2398328957551801262106),(312,5111781306087448420074736876699680),(313,1080969473349263407),(315,123616834470152191827386402),(319,9335178538109181067445),(324,1121530462734835865),(325,968376736571383955),(329,102266796671155),(330,100067639189650),(331,9335115471767855325330),(332,1121528813669064924),(334,1085494518957334697),(337,6715331001493094449206),(338,14020088496554242416693),(339,8412566580757211185309),(345,972877035583225992),(346,1139548159443673269),(347,544759813944144032382082695302),(352,100067236446375),(354,1026944424863801489),(359,1116998273120755879),(360,1121499123901980838),(362,1080966727188471920),(363,139103657795805),(364,37783396411922746649837600),(368,74357534931311790071791766),(369,9150296712871999447073),(372,123617129618052973334986786),(383,1107986125795041427),(385,8892371100401353335003),(388,19647258430245742634549270),(389,12987070831177367224352),(390,139102919508173),(400,9335137995816125079773),(401,104878779373510317423648799),(403,15638151369),(405,9150454358654328348824),(411,9335178537559492665549),(422,127008761110663),(440,2515266397298923014271456770277404),(441,5132071131844474363955983365144598),(458,792349332072929274772731658272),(460,9298010295746184970396),(478,17614339990117884059277381985326350368),(479,14794739153262386675778),(488,1468229558448218118),(496,1040455773166362759),(502,132505581199499),(510,7416487435122425118868),(512,9298280541963484332243),(515,6936818031167041331340),(517,9113777059784046600400),(519,9335178535360402260177),(520,12765628834200420605963),(521,1486246156249423882),(523,1026937276897755275),(524,8302021236950171861131),(527,1121528813870309581),(528,8486497689285173051592),(533,9076811512392046551190),(535,76473782566169418208608475),(538,76473708756653132450529452),(539,14832738439),(542,7564011842070027411610),(543,849264650346164774728439889952),(546,8117553796213345149082),(552,121509995192518),(553,528139004677211781937263213393462801203217),(555,123314123386405015691821122),(556,106115221528733),(562,125358554357905),(566,9335174030110903509197),(567,74356870871029389695565857),(569,9187564043225508806808),(576,777520042878869620613026603058),(578,36574286124867380446691360),(579,12470404365078758055954),(584,7708107968795989421022639869624376),(585,981904030141407378),(590,124528251687765581851271193),(591,1040451924875460755),(593,4612122915974116999197),(595,1139547611097399488),(601,8892375604000712237256),(602,76473745654666871608803520),(607,8892357587952868188364),(631,168796671290074395025922142542957067337753),(633,29319808824933322819051542),(636,1589803657770491930),(638,1121521666105204940),(640,9335137994166656245975),(646,19647258443769187041280026),(647,1108013067185873062),(652,16175079632),(653,9113718516837315223706),(654,12618009843414642122777),(656,14564114486),(666,27808651550416138681237526),(667,1139547610225058000),(668,1589820702147141702),(669,1126020867820175507),(673,1418683914360455199),(683,8855486617803384610984),(688,2515266406971510306941989988876316),(689,716157013416034358),(696,1139547061341610189),(704,1139536064882999453),(706,5111721883152100232445456947511441),(707,9335174030106943537182),(708,1135030266232520860),(709,16107651130),(710,1135028616763613340),(714,9298280537012527620276),(725,1621353595046060072),(726,58035339139943329654644769),(729,13429734148749316948012),(731,616568497394396776992341328040),(732,1884295),(736,58035339135439730027274273),(737,309521583406471141105158324253),(738,16711950537),(744,1085494517749571751),(748,127558852468911),(751,1040432131183337622),(758,127008090284240),(760,623997044508981743849622405320),(761,1117020816129196200),(762,10588976083897812246553),(766,69291100779174039041737081870350999582),(770,4422025855049003964655019334270998),(772,1026944424864284817),(775,1108003720128569491),(778,1121528812595183789),(780,1080994216388550838),(781,138554573168812),(782,131957301805228),(783,138554371711148),(790,1819515829223211054),(793,37783101264017565484982304),(794,36574175444400737622622240),(795,96723216019022085041291296),(796,864770300876505137),(797,125359426863257),(807,1666395639909113906),(813,9731891246),(816,27808651554922486080708630),(821,138555110105268),(822,136355885252788),(823,138554908508340),(842,11806208973589243486237),(844,1139534413333717165),(845,1138734),(848,37222805922695227471906260298668179487),(860,9261369030620590309532),(864,8892366589104003539078),(865,1288061931168718877),(867,1026926830463344793),(875,14351864145614343323654),(876,11843201539279130345503),(877,14315123789751604543522),(878,15101264017),(879,15089733908562725388294),(880,15089887040847405711394),(881,1932094271880691743),(882,37783396411922746716913696),(883,299616552193190517850000261152),(884,3547451),(885,1860019085455581206),(888,15436283928),(890,3449113),(891,3514649),(892,136902151200949),(893,3547421),(894,3383583),(897,3514655),(898,3547423),(899,14499591230488700059682),(900,124825907809688310046449686),(901,8855279414832968810608),(902,14499591248083033849922),(903,503638508511075218679651362702857299361826),(904,16980558011),(905,3186983),(907,2398342468350616248337),(908,1080960127635374192),(909,1085492869622636697),(910,3383599),(911,2271877479334687806636249575604240),(912,8043645194137707954209),(913,139104932913371),(914,8855270421928506237040),(915,1445687919737495574),(917,3449143),(919,3547447),(920,14027128969),(922,3383611),(923,1026944424662982860),(926,13872496542762679066649),(927,8117504246718416420897),(928,986399381686542483),(929,711649014735487006),(934,3547457),(935,37783396371375504784556064),(936,564567456711046421488723918984),(937,132506989699153),(938,103371201177208931308200006),(939,1139531116342124698),(940,14942313105852063088706),(941,9150449853955188408377),(942,3318091),(944,70426090750056705800208439),(945,990912328639291546),(946,1035908187906162790),(947,1121502422637977753),(948,9150598490337226391704),(949,8264983604474263158880),(950,3187027),(951,1666395640982552619),(952,2810177),(954,29319845736440270485192726),(955,3514711),(957,1080944184179867760),(958,3383643),(959,1292583126337929242),(960,8523413693779313803432),(961,3514715),(963,74355911599817805744226438),(964,702641815480746012),(968,1013409981985161270),(969,1116972981198831736),(971,80273610948714),(972,1139516821147582617),(973,1040433780785414190),(975,1035951624051933389),(979,100617059385513),(980,15101173958),(981,227056936566834),(982,3416435),(983,8855419042361449373723),(986,596756015824793587481262030881),(987,1112491924579934355),(990,4422040700354546109833662127669304),(991,1085494518420791504),(994,614092616688564651548300476566),(995,76171477306276165937881288),(997,1878069771338743868),(998,76171477306276165937889480),(999,4464634533428104454169),(1002,3383667),(1004,711654512695713825),(1006,132505782583494),(1007,3394610784962370650134),(1022,684627416971264024),(1028,8265006119717513207839),(1038,8264843959344669401113),(1039,9076834012796655354006),(1040,188030850195478),(1048,4543710409148386094868209466605594),(1056,1026919683100868776),(1057,11678236702),(1072,132506453704913),(1073,1540281106246066198),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1080,1121528813870317752),(1081,126035128903319903525101618),(1083,981864992377716826),(1084,8265010638717283434592),(1086,11806208973589243494429),(1088,16175046861),(1090,74962477695182193261486278),(1092,1008911880117420065),(1094,1135006073687965820),(1095,9076843046387410395305),(1096,2066283061724913590297),(1099,37781108803955435071840278),(1100,14631510217),(1101,136903829151945),(1102,3357703786013250543638),(1103,9187586552427283947670),(1104,3357703786013250543641),(1105,227808473500905415388657041433),(1106,9187564042676491477209),(1107,65894427130827613953769618),(1108,1121521666642092241),(1112,4611951761044053139481),(1124,8265105217604838694970),(1128,837768498281513018),(1129,569517102465632846534842712096),(1139,136904298914000),(1153,931005870987166365753912754266),(1154,1544767111539646486),(1155,26599578080275080573018134),(1156,26599578080275080573018137),(1169,1139548708125892746),(1184,9298276004824792498293),(1188,16913318012),(1195,15435964432),(1196,1126003273486229651),(1197,16108011694),(1198,2629919),(1199,127008090284182),(1200,9150621011629736509529),(1201,9150593972441799458873),(1202,19647258389713345988214801),(1203,9150666047626010296409),(1204,10551947470165694996502),(1205,2398328957551801262102),(1206,3449209),(1207,139101174456477),(1208,292764215704543257),(1209,3210102802481504583711),(1210,8264979067335235330075),(1211,1026940026482163865),(1212,3247018815222586794006),(1213,1121531563320287401),(1214,1108013067185471623),(1215,36574286124865180886564896),(1216,16175046873),(1217,1589820698388586525),(1218,3088695),(1219,5050929131561371202732867884040326),(1220,14057504466034205032536),(1221,1117024664487215319),(1222,86441553801713007995387935),(1223,708131022280062442320593084447),(1224,8855301932278463569979),(1225,131956831289451),(1226,1966310),(1227,1288079525166710815),(1228,10551974509357860085791),(1229,1008911880251637793),(1230,896295497529737232),(1231,11437526296992653131814),(1232,9224214307853307166858),(1233,76473745654662473696518332),(1234,1108003719860527254),(1235,972895731307700371),(1236,1288082823433150489),(1237,2629947),(1238,1445688469694595114),(1239,8154325639884241059904),(1240,9224398981279572779165),(1241,75264118800225148891431116),(1242,1044962122311065775),(1243,616562450956959268992119652398),(1244,120410886070411),(1245,1008911871862104089),(1246,2398346971950310744086),(1247,227051298873366),(1248,1540281106246066246),(1249,123709018415257),(1250,8412584596254762442899),(1251,16175079640),(1252,1139513522008596634),(1253,16779108567),(1254,118208171557017),(1255,136905372598473),(1256,963850593868234838),(1257,37783396371375504717447200),(1258,74357350635025433149751443),(1259,3514721),(1260,37222278495847171376844260680000602142),(1261,1008911880251703329),(1262,1031448022679232632),(1263,1085492869623160989),(1264,19647110851797799735123990),(1265,436899197002965021),(1266,309520072027714081350872203293),(1267,707150362641645626),(1268,29319845736440270149648410),(1269,3416379),(1270,2580767),(1271,37783211917454912755327005),(1272,1134987379708313724),(1273,1008886590141939808),(1274,9076635854963142418601),(1275,1026944424931451089),(1276,139103523578072),(1277,127008023118026),(1278,139103523578009),(1279,1139536065151606984),(1280,16980123821),(1281,139102919434394),(1282,1126036261721260214),(1283,1008893737504391264),(1284,3383607),(1285,36574286084320138514333728),(1286,2629943),(1287,19647073926779507122053142),(1288,968375087236817043),(1289,2810167),(1290,16926990787607296603275286),(1291,1121521666641600657),(1292,3449175),(1293,139104932888801),(1294,26599578080272879938953242),(1295,3383639),(1296,3088727),(1297,10588822942266880737311),(1298,1292563332980850710),(1299,7896026205551691227270),(1300,8523377666084020863122),(1301,626472924587552504399890489553),(1302,103371201321342811081539606),(1303,1139536064883155144),(1304,1396148323769171990),(1305,9150593984536427307062),(1306,12654903332112488210463),(1307,3416445),(1308,1121530462063755417),(1309,2434136759790973803798492227059736),(1310,9334921798840996798588),(1311,14315123807345938333762),(1312,1126015917870137491),(1313,9335178530960275210428),(1314,1121523315976634537),(1315,9334975834338937225364),(1316,87421711753363),(1317,102815008759955),(1318,106115422945453),(1319,1139516821147631770),(1320,8043618172539943247899),(1321,711654513233231905),(1322,1121528813668958412),(1323,3394610782210772688922),(1324,18136064262251954405949466),(1325,8855446079355061403737),(1326,1414163272303042586),(1327,16980558043),(1328,120410952949907),(1329,963853891262038105),(1330,9335137994166656278737),(1331,3416411),(1332,7932964726946336424000),(1333,1558296054712688666),(1334,8265006121920630620221),(1335,139104395854029),(1336,127008761372711),(1337,9076883578782177681577),(1338,86447494099215538185011232),(1339,7674737343057508827270),(1340,8486511163792654278743),(1341,1112509519048122522),(1342,4464634531228745654297),(1343,10604126238),(1344,16107421726),(1345,1135009371148263485),(1346,8486340029205837258813),(1347,9261130318940826394688),(1348,12482723887),(1349,12483674170),(1350,1134992875118403645),(1351,1085491217738096806),(1352,95667310641286),(1353,68010047157495888950247560),(1354,614088082036005331642054951046),(1355,8265123215508995563547),(1356,1040450275607920774),(1357,127008090284170),(1358,1035948325181456589),(1359,1117025214578606248),(1360,16108011626),(1361,8486340030308973068315),(1362,8043492038211044360221),(1363,8265123232005697019962),(1364,9076640358562769608851),(1365,16175014089),(1366,1966254),(1367,1425521),(1368,132506252296263),(1369,15033172015),(1370,15033811040),(1371,1135030266030686301),(1372,11806208971939372072977),(1373,35062206468091818094813210),(1374,1135039609665061033),(1375,1116998273120780461),(1376,1711436585998450748),(1377,1139510765578272796),(1378,37783396389389903025405981),(1379,37783211994006760236449824),(1380,37783211921949166198521888),(1381,1139543211977171160),(1382,3039543),(1383,65289669010057027776749704),(1384,1670901989187977272),(1385,16175169735),(1386,138554371571884),(1387,1126002723596443802),(1388,309514329630169990502728065046),(1389,3121529),(1390,4685689757393953241241532473016346),(1391,27505460738705563997962269),(1392,9335065932722649694272),(1393,1693481561117065272),(1394,1139534415615557660),(1395,1135043456143368222),(1396,55616786497414924738887814),(1397,135797739929686),(1398,1116998267818156087),(1399,1666400589724663858),(1400,13651153631024446398519),(1401,990912328974688403),(1402,4990044759108075033841701747089430),(1403,1396148323836420118),(1404,37781330205429911982964758),(1405,1441255788969918496),(1406,1116998270905163831),(1407,1121523315305160857),(1408,132505581207753),(1409,106390084357094681826557981),(1410,344407298161287724538416036308078697906198),(1411,7084369466306188484638),(1412,16980517089),(1413,9335079442422691348680),(1414,136355885293748),(1415,136902151151773),(1416,68916704763853643288092819),(1417,9187582063123053093072),(1418,1139548157295632477),(1419,990912328639144083),(1420,1139548160517701813),(1421,134704537428114),(1422,74961665921321318558793817),(1423,9076883581533171556518),(1424,1085494518420791441),(1425,37782510941168016761815071),(1426,14905428604010761609222),(1427,1026944424797110425),(1428,132506252443864),(1429,10671505454),(1430,1896143544348508216),(1431,13873037025297109286968),(1432,1139544860908855483),(1433,1080959577744744497),(1434,1139513522277163178),(1435,963870386419859479),(1436,1116950988214444119),(1437,1040455771220271273),(1438,8412728729038447386839),(1439,7084252354570109820987),(1440,136904701657289),(1441,8892357587952331227305),(1442,936857585822449803),(1443,124528251687765581784162329),(1444,1121521666642092236),(1445,1116998273120706712),(1446,132506654949577),(1447,1026944424931451080),(1448,16510574779),(1449,13872496542762007986201),(1450,13872514559909296537625),(1451,75264709168105197135397064),(1452,132506252296390),(1453,1967619063240940104651189506007066),(1454,127243907094933251748798519),(1455,1581237),(1456,9298280544712330510548),(1457,15101264077),(1458,1117016417008984216),(1459,15101296841),(1460,1693422187489067096),(1461,119311374639250),(1462,1139531116678127770),(1463,1108003719927636118),(1464,29319808829440772280672285),(1465,3579078226246335963158),(1466,1126020317460406426),(1467,10551929440923711389721),(1468,810742502202245148),(1469,1121523315976298665),(1470,1950108670390173727),(1471,37781330205426611837419537),(1472,123709823754385),(1473,1108012515953549478),(1474,1292566082363932698),(1475,9187586557925178097814),(1476,130304208887976),(1477,170976205856790),(1478,2066283061724913590294),(1479,11806479192865420607517),(1480,986391685037965471),(1481,136905372786896),(1482,29319698144468883111936022),(1483,1121530463204991160),(1484,1026944424662892697),(1485,16174096465),(1486,138554371571901),(1487,117570471193471488694116358),(1488,29319698112917294823981078),(1489,3579064711049474465818),(1490,10551803340134145040406),(1491,86441553801710807428620317),(1492,9150666047630171045977),(1493,127008023134358),(1494,626465367804920604102992543777),(1495,9150593984536695742522),(1496,4280086028447740739658),(1497,900821639964467334),(1498,864778000343892001),(1499,1085492868750647441),(1500,36572035410387666330664985),(1501,16926990841650492131721238),(1502,1085494518957400233),(1503,139101174431901),(1504,136905372786914),(1505,1121523314097250473),(1506,1130504673822105766),(1507,118761685704839),(1508,29319845736440270485192730),(1509,76171514222277364228300984),(1510,1425511),(1511,13960298631),(1512,1108005369530622102),(1513,8892366595151988703432),(1514,1581113),(1515,981871590654828571),(1516,37783396411922746716946464),(1517,1135044010798751913),(1518,139104932995288),(1519,1035945575999684808),(1520,1121520017039089872),(1521,10551929453568162258970),(1522,130307229155533),(1523,1026944424058880157),(1524,8486470650642897944723),(1525,5071144679706560527158242707767318),(1526,5829873719072537124887),(1527,119860727742662),(1528,1040455771153162409),(1529,135255434215559),(1530,1121530463808970968),(1531,14020088509750865256508),(1532,16779255991),(1533,702645114417717281),(1534,36574286156395326617550880),(1535,64986662602727998372716577),(1536,76471679385112646035685406),(1537,7084369463005371957271),(1538,11437373169657520209951),(1539,1697892797673570336),(1540,120407194837142),(1541,12765561280206010277917),(1542,12953518141),(1543,9113515811417938247800),(1544,9224241334399142174874),(1545,128106058186921),(1546,127008761372838),(1547,96722588789153246367678496),(1548,36574286124867380379582496),(1549,9335178535360402260172),(1550,1012721393541574235948188950538),(1551,123617277192009961460531234),(1552,1022417731398590602),(1553,12953428125),(1554,119861331779735),(1555,819754099772031030),(1556,123708816728209),(1557,116009685147786),(1558,1135043457753980982),(1559,139104932995265),(1560,132506654998697),(1561,614092617278932527193330368646),(1562,10589300325476649353238),(1563,1932094273827299398),(1564,135254427492487),(1565,4612231004015582208029),(1566,27808651554922487624187926),(1567,36573400654127492019470361),(1568,75264524651096823370735789),(1569,16779256039),(1570,7969961829224621981831),(1571,11744403495),(1572,27808651527870649867649046),(1573,9076838540038265815214),(1574,44131105699797613446176793),(1575,9335174030110031003856),(1576,14020088496555785945139),(1577,17833722122367609568706582),(1578,75564800543959785588080774),(1579,9335178535359059812509),(1580,12618009843415447429145),(1581,96218677207186),(1582,16779108535),(1583,4612231007312640450585),(1584,1666395640714379335),(1585,127008022683795),(1586,931024605758134528723592339478),(1587,10551929440373620023313),(1588,86749319824808420141703193),(1589,16175079644),(1590,1116992773347090489),(1591,12953542829),(1592,626473226929687871399392805064),(1593,8264843959346414444571),(1594,940909694565930950099722534969),(1595,12765709898993713274909),(1596,9335178537559157080276),(1597,3039579),(1598,8043465012764586795031),(1599,1108012517093613607),(1600,931039717331005828323848421448),(1601,9076770979996205572249),(1602,9335178537559157080281),(1603,76171514199764864320585902),(1604,16980123805),(1605,9076779987745552105670),(1606,9076883578784056942790),(1607,1085494518957662409),(1608,702640713820807199),(1609,64383048328715367900954771),(1610,9297978754048064987190),(1611,13652184952591946137650),(1612,1338782651207984607975840436797446),(1613,12214255663),(1614,14020088505352482938909),(1615,132506990485703),(1616,16175169737),(1617,9334921798841533825192),(1618,1116992771535577142),(1619,123615100291544634567647238),(1620,11806479223652350337056),(1621,1080980472493310064),(1622,1139543212178383048),(1623,8412584596254762442891),(1624,114859759342597481028821024),(1625,1108012517094400166),(1626,9334894772295564476554),(1627,139103322177693),(1628,1040450275608019079),(1629,9224214310052061986962),(1630,916150590515489564037988368414),(1631,8043483027159472398353),(1632,1288077325875019807),(1633,1026944424058912921),(1634,1085492869623152852),(1635,1126023616599343309),(1636,8892357587952801079500),(1637,69823878811472223750684873),(1638,132506654998729),(1639,86444911419900391755874335),(1640,127558852821207),(1641,1026942225773822109),(1642,5050916748228279694518374927663136),(1643,8265006138415116664865),(1644,9335178535360469369037),(1645,9076635854412245549202),(1646,1040433780786192519),(1647,76473745654651475627057297),(1648,117269494144196338226946082),(1649,1121521666105114777),(1650,1026944424931295389),(1651,16711688345),(1652,76171514199764864455123144),(1653,125359158403281),(1654,9298280544712934490313),(1655,11806479192865622130720),(1656,1121530463137759433),(1657,8264852999535111446559),(1658,11806479192865622065184),(1659,1860004240370647062),(1660,9335178535359059812533),(1661,1139547609687875765),(1662,9224218816401273946282),(1663,1135044011805515977),(1664,16779256023),(1665,9076640358011872919699),(1666,16443482301),(1667,1126002723327918234),(1668,15436529718),(1669,623988277804297955955510034580),(1670,12214657078),(1671,11585037204685372932122),(1672,1139548161054572717),(1673,5050916748228279694518374927654944),(1674,132506655072457),(1675,1666400589724794962),(1676,9150593972440189042721),(1677,986394433817034909),(1678,1932097572362125344),(1679,75566276427615165891543194),(1680,1121530462130856089),(1681,9335178537559492362413),(1682,9150449851754554531870),(1683,16107618358),(1684,1044962122311065646),(1685,103375185313602399407587400),(1686,76473782561670216829051089),(1687,9150666030035837517881),(1688,9799082030),(1689,203421664428114),(1690,29319808829438021958082586),(1691,102266326843558),(1692,15101296785),(1693,1112517216568729770),(1694,96718677800160054364004384),(1695,15436611648),(1696,68916704736806203980669064),(1697,64987511238522682488291475),(1698,15237947404190225203287),(1699,238046415151126),(1700,12987052816778589241376),(1701,1121528813870399703),(1702,990912328639242394),(1703,74357055460098656435388566),(1704,100067235995702),(1705,7342195999586040102934),(1706,100059182383134),(1707,12953395353),(1708,8855148809891133005857),(1709,596755108465783079420752510998),(1710,123709823565878),(1711,139101174407321),(1712,106115020071065),(1713,123709018259510),(1714,1026944420635943057),(1715,990894734506696851),(1716,1112516116586635318),(1717,7084198295981418356761),(1718,7121294492848293650486),(1719,9113741025488462733480),(1720,990895282651816076),(1721,1049460222970757265),(1722,5111783787106052069563916271141039),(1723,100065357209654),(1724,127005338452137),(1725,1126003273486385299),(1726,66498447057536491931697290),(1727,8080538682834816122944),(1728,869296444452053046),(1729,1288079523354763293),(1730,76473081513328474905436314),(1731,135255433986214),(1732,711654512695975969),(1733,9335079442422691332250),(1734,9297870667657008095262),(1735,8412701705241055772811),(1736,5050929127934261315144297748938774),(1737,9076770979995400331402),(1738,7969822186296535220247),(1739,1117025214578606253),(1740,98416425255046),(1741,131954281111616),(1742,1040432681274695830),(1743,8080619775119255486618),(1744,74357461319984127709397126),(1745,1396148323836420134),(1746,26297162157928486757777430),(1747,8265082650124920168495),(1748,118210050646163),(1749,968361341193633816),(1750,8523413693779313803398),(1751,131956831944768),(1752,1040432130981806131),(1753,11745247262),(1754,8892366595144202551320),(1755,13651113082135461191735),(1756,135255299653752),(1757,684613670927802423),(1758,1085481871889260710),(1759,986391685037899935),(1760,96718677547955175890878481),(1761,824246153117778006),(1762,121510397894802),(1763,9224358442834471370898),(1764,963870386017198219),(1765,37783396497499936803749944),(1766,9187586566722344992934),(1767,8486322015906839584791),(1768,52174349017582079009859655311515041832),(1769,626467483757213892972176343244),(1770,36573400654127493898756127),(1771,1026944424528289937),(1772,1049465171377447046),(1773,616566985831280376638730797256),(1774,1135039610202054831),(1775,136905372827849),(1776,12617969311018801094687),(1777,8412728729038446862481),(1778,128102769434758),(1779,102815008792726),(1780,8855274911783164182555),(1781,8855301933380123099169),(1782,3209985700644520198175),(1783,103916332507302),(1784,27808651527885493341773846),(1785,120407194804371),(1786,1026919682832433320),(1787,72846082531392026856136735),(1788,842269349062525062),(1789,1126003273486426282),(1790,1126003273486426285),(1791,810742502202261534),(1792,9335169523759611076788),(1793,864790096045736000),(1794,58035339234529919429312576),(1795,7084337941660230754337),(1796,138554640236716),(1797,1008893188151312417),(1798,990912328102273181),(1799,101716571013289),(1800,111830250545357214578073655),(1801,87420973400111),(1802,1139547061341700269),(1803,1008911880251326497),(1804,8264857502583775559738),(1805,120407194837127),(1806,16107700288),(1807,1008893188419747873),(1808,139103724593335),(1809,118208171581587),(1810,1040455773166362795),(1811,9187519004480523149459),(1812,8265123235304366096417),(1813,9298172442927037055132),(1814,56826413423925238221193367),(1815,12765556771658043711519),(1816,9335151511560124850348),(1817,1499271),(1818,995390085313699978),(1819,1135030815786868892),(1820,16711688361),(1821,1026944424327389329),(1822,959382729375531144),(1823,1008885488482263073),(1824,12618117935304398225478),(1825,12483657899),(1826,102266997956777),(1827,7969898747490334834833),(1828,10552519497145815744544),(1829,132506655137993),(1830,136905372827879),(1831,916151800548384049512738865168),(1832,990912328639144093),(1834,136905372598441),(1835,15436333086),(1836,37783396411922746649804832),(1837,131957033476281),(1838,1121521666642026653),(1839,10603585566),(1840,9335174027362191507637),(1841,69521389070624137638641798),(1842,9335151509361906786461),(1843,1085492869153325254),(1844,9076748446053338235030),(1845,716156463526002742),(1846,1117015867252736089),(1847,1121514518809747640),(1848,1085473625619161213),(1849,1558295504688332826),(1850,16108011632),(1851,1008889886528970839),(1852,138554640228521),(1853,11745411211),(1854,9076635854963142459558),(1855,9298167937122211668057),(1856,7121294485151041167390),(1857,132506252288153),(1858,9187347845151808798750),(1859,1116994970222682142),(1860,138555177181353),(1861,7969930294128740106273),(1862,29319808829440770737152022),(1863,75564800543955386132258950),(1864,896308694488260742),(1865,1026944424864325847),(1866,1026944424528707788),(1867,9298167906338033598497),(1868,9335156008563756302517),(1869,76472970792329436978536602),(1870,864778000343957537),(1871,130304611573926),(1872,9298023790048297885727),(1873,9298276038363789492392),(1874,1139531666702287002),(1875,1974501),(1876,1108012517094465702),(1877,100615985537171),(1878,7084252339176946802713),(1879,4990044759108075033841701679734806),(1880,74962477695182193261084838),(1881,9150409315510423322731),(1882,1085492869623144601),(1883,61479147827040502342054075154961858594),(1884,986406526565720217),(1885,824246153117777944),(1886,1121523862846480534),(1887,7121271967152904314910),(1888,1116991675178483832),(1889,1085492869622603921),(1890,1135024761962668118),(1891,8412584596256037658792),(1892,8412728729038313152669),(1893,74962256293718160435437736),(1894,11437526291493953937430),(1895,1026919682631073959),(1896,75264635128894884081246356),(1897,1135039055613829232),(1898,9150566931049000927325),(1899,6899906537418346700947),(1900,128105588318377),(1901,1135044011470151851),(1902,8117540284311528013854),(1903,12618117932005862875158),(1904,6936818046012461760659),(1905,1040432681274720431),(1906,69823878640316744065187990),(1907,986391134476779675),(1908,1139513522210095258),(1909,1139548160853024941),(1910,810742502202212376),(1911,15436873824),(1912,98967590600810),(1913,9224218816400804126867),(1914,1026919682631098536),(1915,80273610948655),(1916,9076626847213997572243),(1917,1884207),(1918,1884334),(1919,277330306866190676790396420130),(1921,15436562490),(1922,139103322202320),(1923,75264524642109965081100456),(1925,9335137994166387826877),(1926,3039519),(1927,1139543212178546904),(1929,1035908187906162735),(1930,1008912430947172448),(1931,1121521666642124957),(1932,963853886832238615),(1933,9298028302446233854076),(1934,477896845173195353846318374943),(1935,1008911879848984609),(1937,14631157850),(1938,1008905284121591904),(1939,702645114417979425),(1941,86445058993852977741291542),(1942,132505111339181),(1943,123709555286161),(1944,1008911880251736097),(1945,10552519497145680920607),(1946,2398346971400487747601),(1947,1035926881885814886),(1948,16643981359),(1949,16175136913),(1950,11437373169657520111647),(1954,11806208974138932191257),(1955,10847144907794660253719),(1956,968367938397724810),(1957,16107962464),(1958,1121521666642018461),(1959,4612122900030191558685),(1962,213862125977699),(1963,1107989424464371878),(1965,122408351372412926619615298),(1967,123315045737123898500644930),(1968,9224218816401206624403),(1970,132506252443793),(1971,9076635854963142344851),(1972,1103508916930281687),(1973,7969961800084342595720),(1975,1121530463808970936),(1981,1026944424595398801),(1983,123709823778905),(1984,11745443879),(1985,136905372786913),(1988,235847391895578),(1989,16175136993),(1990,4611951758295341195293),(1991,106115490029747),(1992,138554975666362),(1998,1026944424864219289),(1999,96723215973969593341706272),(2000,1049465169229766826),(2001,15436791894),(2002,9187564041576979865757),(2003,1026944424864317652),(2004,11806461178467179749408),(2005,9150404801458388541468),(2007,9298276025712023183453),(2009,136354877866091),(2010,126453636219014),(2011,16107405340),(2012,16912449583),(2013,16643981415),(2014,16644882552),(2015,1105966),(2016,188022327369750),(2017,93468891430958),(2018,11409866798),(2021,11806208971389213605905),(2022,1425515),(2023,10200932376),(2024,26296202859679909463449626),(2025,1121528813870096557),(2026,29319845722928919699783711),(2027,12765709898994048819229),(2028,10551947467966604615705),(2029,131956025942106),(2030,12987052816778924843040),(2033,65590940765836210233147423),(2034,12885426223),(2035,100067639189653),(2036,37782510941183411803652118),(2038,1117012562409087059),(2039,103372308143962049745707030),(2041,9335174032858675585177),(2042,139104395853997),(2043,139104395567249),(2045,9150404794861318774800),(2046,792356585258722879859044245536),(2047,1139543211708735677),(2048,9076626847211648532614),(2049,8855419025868774957083),(2050,1040451924875935949),(2051,123314123386407213708361757),(2052,26296313540142702453317658),(2053,299610809352780439751368302624),(2054,710624734567775758370862268442),(2055,37782289463144991374442527),(2056,206716307021912),(2057,29319808829440770737152026),(2059,8043744286519219970071),(2060,20771215915288153484462613428554760226),(2061,1103507265045233832),(2062,8080633257327412322444),(2063,9335043392731394293913),(2064,842269348123074694),(2065,113643491624268673533354039),(2066,995412625906122888),(2069,74960116241692341310070841),(2070,968376734893449369),(2071,1080962878159519856),(2072,13651032017342168522807),(2073,37783396389387154447810586),(2074,13873036977466138828856),(2075,138554640236733),(2076,1135026959979126877),(2078,16175169681),(2079,2213875032013177929754),(2080,126456722620463),(2081,238046348001302),(2082,203961487540246),(2083,123709488234649),(2084,792357189906239797223871676448),(2085,132506721984685),(2086,9187505475537685831852),(2087,6862891410292029530143),(2088,132506722214093),(2090,9335178535360402038965),(2091,10551974491763392094230),(2093,16175169741),(2094,8043492068451037167649),(2097,711652310518341665),(2098,981883686357368922),(2099,711654513232846881),(2100,1966127),(2101,9150566947541339070491),(2102,9150422813660022513722),(2103,8486367051903113371681),(2105,810742502202146832),(2107,98967590600817),(2109,131956428562528),(2110,1008923974476578905),(2111,194065950040086),(2112,27506309415035391927640086),(2113,76471457997153916479946886),(2115,16643981425),(2116,8117553796212875042955),(2117,87421711728779),(2118,1540348726412509251),(2119,931007081019907730490600063032),(2120,58034269170230913495998497),(2121,12953542813),(2122,8043483056850581823504),(2124,16980123835),(2125,8264961087019841667105),(2126,8264857497636711743584),(2127,9297870667660967288857),(2129,1108013067185963217),(2130,8855148809893817745441),(2131,9150454359204419666040),(2132,8892357587952868204697),(2134,842273747645841542),(2135,16644964472),(2136,127005942538286),(2138,15436316700),(2139,15436824666),(2141,11584825526706189361181),(2142,11585118260681968443421),(2143,1884299),(2147,8117274542246028517515),(2148,139103724822715),(2149,71636972226331059042861204),(2150,963857191877664907),(2152,1012672734756945604285275889698),(2153,9335038892431912616083),(2156,1040455772025577638),(2157,37783396384898398025883670),(2158,127006882062502),(2159,1040455772025577647),(2160,3210102802479893921814),(2161,26296313544650700127199261),(2162,26296313544650700127199258),(2164,9335137963375833579550),(2166,1139536065151565969),(2167,136904701575337),(2169,3357676757270472687647),(2171,9335151504965135564988),(2174,1884319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521488 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ac2df82bf136d 0x3a3a4dbc21303f2 0xcec1a282e10046 0x19e43cd823b068e) (w 0x224c0fc89b50416 0x1ef447843458426 0x201477486a709e2 0x237c0538e8f11de)) (q (w 0x7ac7ab8307060a 0x84c11e8e050412 0x3a45a5479b85ca 0x1ef6109824103d2) (w 0xac5f8879b1cf6 0xf3c1a285df1dc6 0x224c10581f921be 0x9a44db82130cf2))) (q (q (w 0xd1610988930416 0x2b023cdc13f104d 0x262a0bbc17902ee 0x105428181f90f7e) (w 0x13ec0b786f113f6 0x38220bcc80f0e6e 0xcae10990370656 0x5e437884670bd9)) (q (w 0x237e31088129127 0x224e44989b7902a 0x2fc61af8c7519dd 0x15ec63acccb05ad) (w 0x1cbc37484809997 0x3f3c3ff4481850e 0x152c51f47ff80e2 0x1ffc83145498a92)))) (q (q (q (w 0x1ff23ffc021101a 0x3816032806b1c46 0xa1c6d1825d0665 0x1ffc1d7880484bb) (w 0x237c79d88149ca7 0xe1c1c58eed045e 0x1ffc4028e530762 0x298403c87fc91bf)) (q (w 0x237e46f8e0b1c36 0x1940358a610ff9 0x203446f90671e4e 0x203403990668ffb) (w 0x308c5878eec91bf 0x6ec4954b0f9c72 0x175270dc85d0fea 0x35445f4e538ce2))) (q (q (w 0x1c243c54e8f902a 0x374e2b48dd29e03 0x120c40584f1123d 0x24aa784c4cb099a) (w 0x1e2c2ee85970d12 0x1bf40fd85d712da 0x2f8c50a83cf0e02 0x3c3a50accf3143a)) (q (w 0x27fc8544f118a02 0x321a741ce831e1e 0x406a790c21303f2 0x34444945bd8b7a) (w 0xabe15782929e53 0xf043088a430c85 0x3cfe2b4853e9487 0x200a7a0c4670a31))))) (q (q (q (q (w 0x30d40cf4f4381a2 0xfec23187dc986b 0xfec7334f518be6 0xdca1fdc5f30786) (w 0xcd21b9c7f917da 0x40c21b0c361050a 0x17ce0708149208a 0x3c625f6ca251981)) (q (w 0x10cc5ac4e679e52 0x3ca603a87f49e33 0x24aa7a9c83b035a 0x3124206854f1ab6) (w 0x18844a884831ce6 0x2f8c37f8a67129a 0x177c48888c101c2 0x3d4c7dd894718c6))) (q (q (w 0x59c42e883b123e 0x29c056815d02a6 0x68c42e4d5b8262 0x314463b4f598106) (w 0x1a9c4aa891f1daa 0xb3414083550d4a 0xa9c134883b03f6 0x356c5338a370e56)) (q (w 0x1e4c42e86ff0e02 0x1ec04180811eb2 0x31461ab893d1182 0x31466288eb31299) (w 0x1e4c6ad82910695 0x31de628807b0102 0x1c043958f810599 0xa0463b88c11eb2)))) (q (q (q (w 0x316a628cc510696 0x3ef2628cc511ab6 0x1efa62dc269040a 0x244440b860f10c2) (w 0x254462880e101a2 0x1d43fa86210372 0xcf44778ee31182 0x1b4c62d893d214e)) (q (w 0x3eec4a3894d0d4e 0xb8c6b287f498ef 0x31440dc8f531a32 0x244452680e111de) (w 0x2c41478bab1d82 0x3b841a588c11b32 0x24f47dd894718ee 0x356c006800918b6))) (q (q (w 0x1b1c1944c778336 0x24f4148828f064a 0xac475983249dab 0x31dc76a834b214e) (w 0x31de4a68d5b18b6 0x31dc759c08310b9 0x3144070891098ef 0x21740658f531756)) (q (w 0x3b0446080830702 0x341c1488d990162 0x356c63b8d7b06aa 0x314662d8009001a) (w 0x1ec62dc0810f25 0xc1477a4c5198a2 0x205c14882db061e 0x24f407080d31182)))))) (q (q (q (q (q (w 0x30547d94305819e 0x21744a683051222 0x3144133823b0106 0x7e403d80810f26) (w 0x251c14e8950860b 0x3fb2187c6270c42 0xf3c36a84cd0d4e 0x31de2338b591ade)) (q (w 0x2fbc5cc8acb15a9 0x190c63b844b0866 0x31de49e84671f16 0x10cc5f790d315a9) (w 0xa3c22584470c86 0x1234440858e9ab7 0x151429d8ee9054e 0xa3c35381670e82))) (q (q (w 0x151c58c8fae8b1f 0x1b4c227863d0b32 0xf3c2ed844d0bae 0x244448f8483099a) (w 0x24ac2c78b19982a 0x356c60a891118ee 0x189c4a3862112a2 0x24f44a6830f1dea)) (q (w 0x1ec040879303f2 0x2864628823b04ce 0x3d6437e878b0e02 0x9345c7458f860a) (w 0x255416d883b11de 0x2b5c15390a70156 0x59c3a085451dd2 0xb6e147893d0d4e)))) (q (q (q (w 0x2c647848ab11255 0x1d143c5858f05b6 0x3d6438086fd1432 0x25446ad8c151222) (w 0x3bd431389470c42 0x24f44a68305061e 0x1ec040879303f2 0xb6e628823b04ce)) (q (w 0x3d4c70d89df1acd 0x2174310895105b6 0x1e4c0fc830f1dea 0x20c03a807b0102) (w 0x24f4628823b129a 0x63c71a8d6685b7 0x7cc0a9837d017e 0x2ed43638a52860b))) (q (q (w 0x374a182c1f7060a 0x1d45da430f8af6 0x28dc036458f80a2 0x308c679406d94ce) (w 0x300a363c19b1012 0x2012404c0d50ffe 0x3a1475f47ff8ffe 0x308c71c8b0f036e)) (q (w 0x3c746ff4911a0ce 0x91612288ec927b 0x1f5e3ed81b50fad 0x1f5c0e581b90ff5) (w 0x277e24189ee8faf 0x2ac60a4835f0669 0x88414382e71ba1 0x106c66990888443))))) (q (q (q (q (w 0x2c3e7fd87e495af 0xe9258ccde30589 0x264446b42438486 0x300e0e78d6a9323) (w 0x6a4039814b1111 0x2af60f68abc98ef 0x2052562c2ef1589 0x3e7c4098f6f0c42)) (q (w 0x184474c4a0f941e 0x356e0fb86cf0d9a 0x359e48a84e9123d 0x1f2a6b5c0bf032d) (w 0x360c69f86ff06de 0x252485a8e571ce2 0x2e246b58305156e 0x187c3038e5517c2))) (q (q (w 0xd240ee80750882 0xf8c85b80830682 0x1a9c11f83c1179e 0x6422e804b0482) (w 0x2b542dd83c70866 0x1b445e47cb84a2 0x360c562836f0dfe 0x395c69f8555026e)) (q (w 0x68a6bdc949216a 0x34fc29080d118d2 0x1f140bc84e11cae 0x29404f80b909b6) (w 0xeac3da8d7b032e 0x1f2c1fd82db045e 0x1b4c1f18209216e 0x6422083c10c3e)))) (q (q (q (w 0x99c03a85bb078e 0x1a9c1a48bcf03ba 0x20c12083470682 0x12c11f84331c12) (w 0x27e1288ad508ba 0x20ac06785df199d 0x22d21fdcd830346 0x138427485df0b3e)) (q (w 0x13344e08973019e 0x155435747b58906 0x1ed441589131d8a 0x1bfc3808a371432) (w 0x138476e43fb87f6 0x1eec3c686831606 0x206c42685550bfa 0xfee1fd885f15ce))) (q (q (w 0x17f606785df202d 0x28dc3578cc5156d 0x19542fe81a30dfe 0xc141fd8921109e) (w 0x39e416d8b891ad6 0x177404f8e251db6 0xd1c0418e0903f2 0x7741a486a70682)) (q (w 0x90411f83cf00ea 0x11040258019179e 0x2b541e3845d0866 0x94430385bb0c3e) (w 0xc164cf891e813f 0x153c27485391fb9 0xfee3528e42868f 0x186a04fc251013e))))))) (q (q (q (q (q (q (w 0x27e128809f07f6 0xb941898da3184d 0x291434e8ff311a2 0x36521fdc6a50da6) (w 0x368c01d82cd05ca 0xb045198075050e 0x3ac40f582ff0176 0x13841e086d3163a)) (q (w 0xbfe7ed891a8177 0x14e64cb83af0e7d 0x2ee27083fb0175 0x3bb473683071b39) (w 0x13842cf80bb166e 0x34c3958a191382 0x14e48708701019e 0x2a0417f84830292))) (q (q (w 0x162c04180751af2 0x26544fd809d155a 0x1af435186a5013e 0x185c0fc86b70d76) (w 0x10cc22683cf179e 0x9a455640bb8872 0x2ee04f80bb03f6 0x6921fdc6a305fd)) (q (w 0x155c23d4439944a 0x27ec4af8cd117a2 0x10e406780e1013a 0x2a040a48d27050e) (w 0x20c10581fb00ea 0x2ab44ca858b04d2 0x187449181ed07f6 0x1a9404f86d30176)))) (q (q (q (w 0x34da05dc1f90d46 0x1ef413444398d4a 0x8c35282d31cf6 0x11ee67586d085a7) (w 0x2f5a29ccbc51559 0x160429585578106 0x20c54045bb8a8e 0x2ab41fd8a5d0292)) (q (w 0x2ea2fec6a50b16 0x17f41ab86d100f6 0x2ab42c585210b76 0x14e41fd86a30d4a) (w 0x1de43b986e914ce 0x32cc34883cf1382 0x13840fc8e530bb6 0xfec352809d0906))) (q (q (w 0x265433f86d31b72 0x396c2ea89948177 0x2ee0fc86d30176 0x265229cc06b2139) (w 0x2ee0fc80bb182a 0x16ee41b81b110b1 0x219a2fac5f516ed 0x1f840358df300ca)) (q (w 0x1f822fec8451002 0x10ec0644617830e 0x22c6be443b879a 0xf1c27d84b71b92) (w 0x2d9c2d181a90876 0x1b42045c1510ad6 0x308c6c0461b9626 0xe3c35dc3ad0d6f))))) (q (q (q (q (w 0x208c0e188b48d7b 0x1cfe45c858113fe 0x1ed60e781c31585 0x6fc3f085211e5d) (w 0x1ed445a857f1046 0xec239fc8010e7e 0x1cfc3daca011b02 0x71430b88b48f7b)) (q (w 0x22b20e4c8b90392 0x185e39f81c90f7a 0x74435ec6bd1159 0x208c2bf88b50e7e) (w 0x19473547bd8c2e 0xa8c03285628f8b 0x426c35e456380d6 0x1ef43f085630d7b))) (q (q (w 0x1cfc30b88230afe 0x22e40c386bc8c2f 0x1ed445645638ac6 0x7262b188230392) (w 0x70c45a852121d9 0x72440088b91046 0x22d42908cb68ac7 0x322445681cf0d7b)) (q (w 0x7262b181c91002 0x322445681d10d79 0x22d22b1c1c90fc2 0x208c0e386bd9aba) (w 0x185c0e487e10ac6 0x158e2908b628393 0x6c430bc0731089 0x158c45a81c70fc2)))) (q (q (q (w 0x18940b545639046 0x1cfc23588be8e7f 0x190c39f88be8f6b 0xebc6c082550e7f) (w 0x1af23dac7b50762 0x208c3da88010386 0x20047ce88b48f6b 0x1ed43f081bf038e)) (q (w 0x158e2b188231172 0x200445a82c50fc1 0x21140d581b1035a 0xb1641188b90ac6) (w 0x70c0e381b10bf9 0xb140e488b50b12 0x158e6b181c39046 0x38ac81280791cd5))) (q (q (w 0x355c39881c90a4a 0x200445c856319d6 0x70c03987e1037e 0x22ca2fec823058a) (w 0x158c0e185fd13ee 0x1f82162c8b9058a 0x208c0e181ad0dba 0x70e29082c5108a)) (q (w 0x7143f081af0c2d 0x70e41181c3115a 0x194162c06b10cd 0x17f601188668ac7) (w 0x4ba30bc049014e 0x2e46bb47b58a42 0xb123dac1c30f6a 0x148473581270172)))))) (q (q (q (q (q (w 0x426a162c1c300aa 0x360445682c51aca 0x1ed40e188b900b6 0xe5c0ab85fc858b) (w 0x6440cc80a70562 0x22e450b8579157e 0x426a0ccc1c30392 0xb141ce81990f8a)) (q (w 0x63a0ccc7b50236 0x70c18d8d6d0c2e 0x38ec047411b8236 0x22e473585fda136) (w 0xb1408d88ad0332 0x17f208dc0690f6a 0x31c16288b90ac6 0x148408d81270172))) (q (q (w 0x1adc3da411b8386 0x46e0e1811b115a 0xf34433804b0879 0x22e40c780c70172) (w 0x1cfc84d41998386 0x66412a8d6d115a 0x1cc84d41998386 0x3140c78387115a)) (q (w 0x6660e18199184e 0x426c4568d6d0d75 0xdc0e181990546 0x2240468035005e) (w 0x70c45c8d650236 0x22608e83a8806f 0x70c1d68d571ad9 0x1af2046c1c30d6e)))) (q (q (q (w 0x1f8404688ad03a2 0x11844e1411b806e 0x22b40e888b519ca 0xdc3f081c31172) (w 0x63201bc08d0236 0x23629081c31172 0x7343f080711aa1 0x23445a81b7108a)) (q (w 0x22fa08dc0371002 0x35b4117811b1e76 0x22b43f083af0762 0x23445a81cf039a) (w 0xde01b88010386 0x3a52046ce930b41 0x234672857d08c2 0x339423085a4811b))) (q (q (w 0x46e6ae85211172 0x47669384671ac5 0x191a0ccce5d1e99 0x33ac5ee41c388ee) (w 0x7d451785eb0c7e 0x1a445ee42a38c26 0xa8c68882c58c82 0x3854151c6a30c26)) (q (w 0xbbc12e83a08753 0x1cbc3a68051046e 0x8de14386e90666 0x2c2444480711e61) (w 0xe8669d86d484bb 0xea43098641049e 0x10f635182a31a46 0xbbc68886530d09))))) (q (q (q (q (w 0x3f343e1894d1e16 0xd5c0fa843d046e 0x184c32085dd0706 0x8de35182a31a46) (w 0x23ac31483a100a1 0x19041278eeb046e 0xa8c69186130752 0x2ebc50542378d46)) (q (w 0x974233810f0ca6 0x3f346888c85095e 0x1d6c46a8f0b079a 0xafc11b88d9118a) (w 0xd5c2b88eeb03ea 0x184c65083930706 0xa8c69183a91fea 0x40f401d42378d46))) (q (q (w 0xc94094812f003e 0x7e0f682bf03e6 0x1ddc3dc88631205 0x202457b872d1412) (w 0x5c00f8cd71cda 0x184c650425d857e 0x8dc309825d0547 0x9760fa8f0f1402)) (q (w 0x399444484710c85 0x7d40f9866d079a 0x22221d0ca010c26 0x10f673283a9a07a) (w 0x97415183a1097a 0x7d47878a010c26 0x2804309843c84bb 0x97432981f51e1e)))) (q (q (q (w 0x399212ec6131942 0x7cc58686131556 0x10f67fb88888547 0xa8c7fa84671402) (w 0xe0c700425d84ba 0x184c12e846183e6 0x11c62bd83cc84bb 0x11de1c683930879)) (q (w 0x11da2b1c1c50025 0x3c4223bc1f51e22 0x3da22fec25d03ea 0x185e0f986d1161a) (w 0x185c4c084ad021d 0x184c6508e150742 0x185e3698d228743 0x97423b85fd0741))) (q (q (w 0x194444425d846e 0xe8650081e92116 0x52c52381250325 0x7d47fb88890172) (w 0x280412e8afd05ca 0x52c03f83a08297 0x160458f90408297 0x7440a68057032a)) (q (w 0x8440328b0f1112 0x39c0f4807700a2 0x7d40f6814b01da 0x9744b18afd0c26) (w 0x266a02bc2bf1402 0x52e5008613207a 0x3a0c0a5861700ad 0x9740fa8a0115fa)))))))) (q (q (q (q (q (q (q (w 0x7d474183a880af 0xe3457e83930c26 0x10f202bc05704ba 0x52e02b8393185e) (w 0x84614c8a650a6d 0x52e02b81f50296 0x184c02b8c2f0751 0x337c2f581c284bb)) (q (w 0x1f402841c38c26 0x6540a6862903d2 0x17c52a43a19ae2 0x1b443318e3f0742) (w 0x70c4cd861303ea 0x338c5ee405f985e 0x1ffc02fc05f0b06 0x9740a581f5039e))) (q (q (w 0x16021d0c057185e 0x393469f43a99bbe 0x15c61786130742 0x238c02f80208743) (w 0x7d412e81c30742 0x84402b814b185e 0x186a02bc1f500ae 0x1b4433181f510c2)) (q (w 0xea41c98bdd0c26 0xa8c02fc61303ea 0x70e64f8c8c8297 0x7e40e181f50b01) (w 0x17c1c98d230da6 0x2ebc4bf42118c26 0x190c38d844f119a 0x1a0a12ec75b1006)))) (q (q (q (w 0x275c274859b0ea6 0xa8e3ea87b90f62 0xa8c594801f1019 0xafc3e7825d1b6e) (w 0x2804230805703ea 0x1b4c0fc81c30296 0x19b425e86531a46 0x844368805f03e6)) (q (w 0x7e26086130726 0x2ca448a84e912fd 0x23841778643089e 0x280411b8057003e) (w 0x84436886530296 0x5a00fc6130726 0x52c15f801f021e 0x17c0f9866d095e))) (q (q (w 0x184c1c982110da2 0x1c144c68eb2803f 0x5c6db87b31f9a 0x247c46c894d021e) (w 0x194c33684af003e 0x7cc15f82110da2 0x184c230823700ae 0x38540a5805f0726)) (q (w 0x438c41d401f80be 0x213a02fc85d11b2 0x20c47e884e91792 0x52e15f828717ae) (w 0x23344648b71108d 0xafc00b88251196 0x3f44552881a8387 0xa1c5eb814b1062))))) (q (q (q (q (w 0xafc00b805f0386 0x3cf46d1884680bf 0x23ac30090308297 0x297419c835d11c2) (w 0x181437f89eb0f5a 0x2f5c14380e117c6 0x23ac56f88d48387 0x3f32108c91b106e)) (q (w 0x3f3212eca5d0aae 0xdce1b982a38106 0x1a94108825d06ba 0x8dc02b801f1402) (w 0x1d1443e837284bb 0x934108825d0e6a 0x7c50086a5057e 0x212212ec23700ae))) (q (q (w 0x2ee4314837382d6 0x23bc4138805027e 0x844143825d11c2 0x280435282bf049a) (w 0x97611b8057003e 0x165c3c78b2d0c81 0x2c2455388cd20da 0xafc126825d11b2)) (q (w 0x7c02b82370c26 0x1b4212ec6a51402 0x194c307812f0062 0x1a141ab801709c2) (w 0xec1d190230d12 0x1e3c5f9874d12da 0x21842ee85990f2a 0x190c320903d089e)))) (q (q (q (w 0x15c3098e151942 0x7cc19281f90da6 0x1d6c46288d903da 0x7c55382bf1402) (w 0x97474188cd046e 0x368201dc6a503ea 0x2f5c041807f0892 0x17c0e18d24825f)) (q (w 0x18412c8e25002e 0x17e0fc82bf0106 0x1cac6d18f331a49 0x1cec39c81fb0e06) (w 0xd5c1278a5d04d2 0x14403d808300be 0x119c22e812f0c52 0xec70a8643207a))) (q (q (w 0x15c11b8613057e 0x1a943698a01003e 0x2bb4108403b83f2 0x7c02b82370076) (w 0x268a01dc6a51402 0x32c6718981049e 0x204c77d805117ba 0x7b4475821105da)) (q (w 0x7c02b823703ea 0xec72686a51402 0x11ea02fc2bf0c26 0x7d46208bdd0d22) (w 0x190432182bf0076 0xee02f8fcd0c26 0x17e0f6823b0195 0xb143218d2d17b9)))))) (q (q (q (q (q (w 0xec30981f51b2e 0x4be3cd88e080c3 0x23320e1c6131c99 0x1b242a383210b32) (w 0x25b44eb86850ca6 0x23141d187490e96 0x19042ee88d90eb6 0x166463989148423)) (q (w 0x1d2c39a89d714ba 0x4fc27c42598e8a 0xe5447088270b32 0x247a12cc2590746) (w 0x4bc7d582ef027e 0x16643ca86e914ba 0xc8415f825912c6 0x3fd422782110a8e))) (q (q (w 0x70c2308d2306ae 0xec0308237003e 0x7d430980571402 0x301c3424259857e) (w 0xb162338ff484bb 0x247c4708b5d1229 0xc8652e8abb0e72 0xccc32782630609)) (q (w 0x1d1450487350faa 0x4bc04180511ffa 0x40f400b832117ae 0x344432982c51ed2) (w 0x8441438259190a 0x3fd4320844f0bba 0x70c691846106ae 0x184c0fa82bf00c2)))) (q (q (q (w 0x280400f8057046e 0xbbc12e401f8076 0x18630686b480af 0x1d7c386870706ce) (w 0x87c1f5801b07a2 0xb247a382c6825f 0x2494041906e8387 0x218453742119612)) (q (w 0x20445ee851119c6 0x24c417782ed128e 0x8461ce8210846f 0x13ca12cc61120b5) (w 0x26cc04e844f01a6 0x19d43888a5f1232 0x215c12c893109fa 0x2d24492425d8106))) (q (q (w 0x251c253825904ba 0x8441ce893105fa 0x204211bc2371176 0x2d244928ce304ba) (w 0x43da12ec93104b2 0x1e5448c874d15f6 0xb16498859b09e6 0x3cdc67d808311a5)) (q (w 0x354162844f1caa 0x8dc12e88bb003e 0x20444858663124a 0x338c27e8a551692) (w 0x24c412c89811556 0x2f742708fcd0422 0x265461788e91286 0x437c74f8ad28423))))) (q (q (q (q (w 0x7e435282378416 0x2f5c5838a5884bb 0x1b441ab83910712 0x10e443081fb0cd2) (w 0xa1c42a86a30c86 0x7c874829d1bfe 0x428a162c083108a 0x17445f743058c7a)) (q (w 0x1b4c3088e9f060a 0xb140fc86a30d4a 0x1a94041825d108e 0x3f343f8425d83f2) (w 0xc166ab8dfe858b 0x66c2bf8c8913b5 0x20946ea883a8643 0x19844054325905a))) (q (q (w 0x138419281ab1006 0x294c23a8f2f0a6e 0x33cc10981c91cce 0x66c74e9099003a) (w 0x33cc2b4854713fe 0x6ac41943258336 0x38ec74a4393901e 0x15dc2bd8393064a)) (q (w 0xc840cd8a5319e6 0xc9664487fe8643 0x276c47180730041 0x840398c028043) (w 0x15fc64489db064a 0x194035886e8043 0x73c40e43259c46 0xe4c75688e28727)))) (q (q (q (w 0x1cc3f243938ffe 0x3a744138805037e 0x1cc74e43958042 0xe56010839517f6) (w 0x35445181150cc1 0x6fc4054115827e 0x1f8a1d0c7e9105a 0x72400e9099022a)) (q (w 0x27fc63a81bf0426 0xe542a381bf0fda 0x842b483a10af6 0x20cc2b48cca8753) (w 0xf461d48ae50042 0x20ec36285e7172d 0x10f617282f3075a 0x20ec270865319e1))) (q (q (w 0x1eb476f88630c9e 0x2bdc39687290eee 0x209414382d7087a 0xf4400e909901aa) (w 0x84c0e483a915ca 0x15a403983a1072a 0x2c244db43a18042 0x45442343a18742)) (q (w 0x11d474a801d2132 0x1fec4278a531036 0x15ec1d0802710aa 0x8419085470ad2) (w 0x4561ca82130392 0x2bda1cad06710a1 0xe521d0c72f17aa 0xc84010811500e6))))))) (q (q (q (q (q (q (w 0x20340df882e8643 0x4541908f270fd6 0xc5443c40218042 0x4561d886ab0636) (w 0x71c5bc43218042 0xec444443a9a0e6 0x20940e387e287a3 0xc5450083a8887b)) (q (w 0x222419083d10636 0x41dc81743218042 0x19dc241801c87a3 0xb5c3c186d51816) (w 0xa1c09f83350e76 0x1afc8328b7911a2 0x151c1d78d5706ae 0x84c0e48d5f1402))) (q (q (w 0x28f401083210ad2 0x4fe01086ab1402 0x380c83981c516f1 0x11c428a89f888c3) (w 0x15dc010846103e2 0x27f209fc13f0642 0x84190813f03ee 0x4fc0fa89fc827f)) (q (w 0x1b7209fc3210042 0x375400e81f18a0a 0x277448b8ca311a2 0x7bc0c381f703ea) (w 0x84c0e485690a8e 0x61457281af15c2 0x840c280270042 0x120c61e4185827e)))) (q (q (q (w 0x4560d881148393 0x28046ab838916f1 0x300208ac115075e 0x7be1d78a011aae) (w 0x840c28f31022a 0x45679f8bac8043 0x3d6c65287a31901 0x25b446088af116e)) (q (w 0x64c1568fe683eb 0x381c4f941f7869e 0xa4a03bc07700fa 0x195453e42ad8556) (w 0x368c56690308643 0x5ce0b9886e88c3 0x4c4f981d110dd 0x11d63b88ab888e3))) (q (q (w 0x32aa043d0ef010d 0xf241e28ea70c42 0xf167678ef10796 0x249a1e4c3571721) (w 0xf2e310894f0c66 0x23c223bc65515c5 0x29aa23dca83167e 0x1cc454944f38aaa)) (q (w 0x24e4310893489f3 0x141464145119d4e 0x155e2b58e508a6f 0x122bbc4e10d05) (w 0x13a431a45838102 0x14440c345d185de 0x14446618a52830f 0x17f63158b2a8bd7))))) (q (q (q (q (w 0x17f479b8c151b8d 0x7a40f581e703c2 0x2ac01180791856 0x183684889f28c0b) (w 0x186e4cd861780d2 0x36ca319c9b90931 0x2884344463d8156 0x18f4421463f8992)) (q (w 0xfb420b80188c7b 0x2a6478943ed8a22 0x1a4323cd31082f 0x193e2678bc70156) (w 0x1ec61581dd04d1 0x2ab42678bc70156 0x2ad2330c5110032 0x3f3448d883713c6))) (q (q (w 0x2542348c44f0322 0x25ac17282fd130e 0x1a444498b5911da 0x84c0678625089a) (w 0x209a07bc05101ee 0x1a4647088e313c6 0x133c5e380ab01ed 0x12c4244863d09aa)) (q (w 0x1ec33084ad095e 0x2ed207bc0470092 0x42542cc44af8322 0x6443488da704de) (w 0x1e2c5ac844d089e 0x68c07b86fd04e6 0x1240238051095e 0x193c10980cf00f6)))) (q (q (q (w 0x12b425884890c7a 0x9a404240f78cc2 0x3dc139cc2b03ba 0x193c2678bc70156) (w 0x25a40a4877e81ef 0x13e0278eee895f 0x2f1c055804d04e5 0x191a07bc0f7099e)) (q (w 0x3dc2678bc70156 0x191e2d289da84e7 0x3de139806901ed 0x3dc05585b90211) (w 0x9cc0798fb484e7 0x3ce61590dd0156 0x9ce288856b0c75 0x1c109811f0c36))) (q (q (w 0x403446a464f8932 0x25e2330cfcd11d6 0x2ca455a869189d2 0x34847e68aad129a) (w 0x125458d84ab095a 0x4334327847d019e 0x18cc04e807b0c7a 0x3ce07b80ab01e6)) (q (w 0x266a07bc0cf0345 0x1a410980f70b42 0x12b426687790e0a 0x18cc04e84950956) (w 0xf3c31e847d019e 0x3de07984d30156 0x1262327c1bd11d9 0x1ade05580f309a6)))))) (q (q (q (q (q (w 0x27440f38b1d12f1 0x27cc0de81eb03d2 0xc4c80046bb841e 0x1aee23e86bb0cea) (w 0x14441ea8b4f0c75 0x3dc35b86bb1f6a 0x3cc269802b0212 0x3ce05580cf0c7a)) (q (w 0x3cc05580230221 0x42673f895481ef 0x11ee23d8a831189 0x2be231eca350991) (w 0x6dc40146b785da 0x8c7da46bb908e 0x1afe2678a9a8d7b 0x1b1645984af1155))) (q (q (w 0x1b260fc807b1b59 0x364c364807b042d 0x133c26980f30052 0x42fa014c0f709aa) (w 0x7e407b8029182a 0xa460a86bc81e7 0x2ac07980f703f2 0x12b425585a08053)) (q (w 0x3de28880f382de 0x16942d18b4f0925 0x1444055810d1386 0x85c26785a4842f) (w 0x167a07bc0f70046 0x3dc08180ab1b8a 0x40c0558b6b0052 0x370a07bc02901ee)))) (q (q (q (w 0x40c055809d0c66 0x3cc07b42178052 0x20c01440f38a22 0xb72249caad01ef) (w 0x12b617282fd181e 0x308422590d91df5 0xa4615808300a2 0x4c23a84c68c67)) (q (w 0x18cc2268073079e 0x20c028847d019e 0x12b40e7821709d6 0x30ac75d820f1b32) (w 0x11d6055802901fe 0x4c3ca874d1571 0x11d4227846b0b36 0x14427581cf095a))) (q (q (w 0x30ac75d820f1b32 0xa407f80ab0106 0xa403c8493042e 0xa405580ff140e) (w 0x1fc08640f381e6 0x3fe01480f30156 0x2ac20d86bf1f69 0x322a107c0290202)) (q (w 0x83c26984d5099e 0x1e420e421781fe 0xa41078217078e 0x3c424c40ff81fe) (w 0x83e055802901fe 0x83c20d80831521 0xa405580ff01da 0x3fc302802881ff))))) (q (q (q (q (w 0x3cc0118da081ff 0x2354578894e841f 0x1eb420088bd129a 0x13343b98aad1f9a) (w 0x11f4067820f079e 0x12ac079801703f2 0xa404180ab092a 0x3fc35386a30da6)) (q (w 0x4040418dac81ff 0x7e4079802901fe 0x3cc07b8efc81e7 0x3cc0d3802881e7) (w 0x40403c841681e7 0x309404180510932 0xa601480ab01e6 0x375a079c511195d))) (q (q (w 0x308c6fa40f78a22 0x195408440ff8a22 0x1902080c6850d12 0x14441e641098d1e) (w 0x83e28889fc834f 0x25da10bc51113fd 0x144451743cd8a22 0x105e2888b108803)) (q (w 0x1cda0b7c51102dd 0x14445a444758a22 0x12662888b988927 0x2a008c5110021) (w 0x144452a400b8a22 0x131e28884fc895b 0x33aa267c51118e1 0x144466944d38a22)))) (q (q (q (w 0x13f62888ce289ab 0x1602302c5111151 0x14446c745818a22 0x1a3e2888d1e8c67) (w 0x2c2a35ec5111081 0x14446c546bf8a22 0x1cc62888d848d93 0x27da39bc5111c75)) (q (w 0x144443047398a22 0x1d4e2888df48e7f 0x3b923b8c5111d8d 0x144478b477f8a22) (w 0x1ed62888b268f37 0x3bd23dec5111ac9 0x144409e47c58a22 0xc0e2888302827b))) (q (q (w 0x140200cc5110031 0x144465645018a22 0x1fb628889d48f97 0x2d3a404c5111d35) (w 0x1444764480f8a22 0x20ae2888ce4903b 0x43da419c511176d 0x14443a848418a22)) (q (w 0x2136288904c8ea3 0x182242ac5111365 0x144415346098a22 0x1c6e288871a854f) (w 0x146a42bc5111d29 0x1444092451b8a22 0x11962888464824b 0x28aa430c5111685))))))))) (q (q (q (q (q (q (q (q (w 0x144421748798a22 0x228e2888a1a885f 0x376a25ac5110969 0x14444d848a98a22) (w 0x12ce28884b29173 0x16da45dc51119d1 0x14447d345b78a22 0x234e28889c49193)) (q (w 0x3b0a481c51117cd 0x144431d49138a22 0x245e2888eb48c77 0xa6248cc5111991) (w 0x144458c42998a22 0x24c62888fa49247 0xc3a49ac51115ad 0x14446e9430f8a22))) (q (q (w 0x251e2888cc29273 0x22a21dc5110875 0x14447bd408b8a22 0x236288808c92d3) (w 0x6620c6c5110319 0x144425f41998a22 0x25ae2888d40897f 0x3b32288c5111679)) (q (w 0x39143a9497781aa 0x261e6118b5f0762 0x37724d1c0831569 0x40fa1bdc3af06f6) (w 0x22d407f882f026a 0xd5c4d188510426 0x9a40fd88cd05ca 0xdec7228f25049e)))) (q (q (q (w 0x3d2c1d78b5f0762 0x26c655e8ea29347 0x38434a895d1749 0x24c08c49b3835e) (w 0x1a12049c427022e 0xc12248c7b90922 0x2a02182cc231ac2 0x270e352885f1ce2)) (q (w 0x14c0338e850755 0x1f62029c8471386 0x38441047d980ea 0xedc1dc8d169387) (w 0x274612d8fcc938b 0x27464e8837b1129 0x138427489c71345 0x19443d88777098a))) (q (q (w 0x23cc338828711fe 0xee41d989cb0daa 0x261c41449c7876e 0x3f043bc870520ae) (w 0x268a4eac8c701c2 0x20c42589d51e82 0x190c21983cc93ab 0x257a2f6c5ed13f6)) (q (w 0x60a087c10f0052 0x412c48088ff0bba 0x1d4c414838d1fa6 0xec45af898705ca) (w 0x29cc7a089a3075e 0x43c27086d307b6 0x231c4e389d511e6 0x261c0d888288307))))) (q (q (q (q (w 0x212c0c18f411346 0x60e4e88fcd0106 0x107c1c6c4c7021d 0x212c3bb89c2883f) (w 0x23cc4e280830f62 0x25a4c3c67111fe 0xe1dd8003043e 0x2ca423383371271)) (q (w 0x1a2481184e111ee 0x1cbc3dc8f3d0006 0x3847e08779143e 0x261c480816b1096) (w 0x19c447988ff05de 0x16fc31786d51396 0xe12d818311ba 0x1c6c3568f45100d))) (q (q (w 0x1eb441488f70c96 0x1dcc2aa854d0e9a 0x3847e085350ef2 0xedc1dc83b50766) (w 0x25c0b5884a812f 0x240412d818311ba 0xc35388f50d4a 0xbbc56889c4812f)) (q (w 0x352c27085dd11fe 0x25c479810f19a2 0x237400186a51202 0xe7e681f90306) (w 0x38404bc0831095 0x19443d887771f82 0x231c1db83b9050e 0x23d210fc0031f9a)))) (q (q (q (w 0x11740de900521e6 0xed428283cd11ee 0x25c21ddc10f076e 0x23cc1dd8807050e) (w 0x237400188c7043e 0x23ec7e680970306 0x355c6b080fe8007 0x13540aa8192812f)) (q (w 0xedc1da8e2e81ff 0x87e270908c8307 0x1ee41ddd0350b35 0x131450f878b0a6b) (w 0x1ab61db83b309d2 0x20a647c862711f5 0x189444a40038006 0x140c08748f991fa))) (q (q (w 0xedc1d98e409273 0x23f431088fa930f 0xc3c2cf40038006 0x271e7e688fa9387) (w 0x21c447c49d18106 0x23fc40383131b3a 0x261c06784e109d6 0xecc4798821098a)) (q (w 0xece00188af076e 0x27ea262c35d2175 0x271a403c10f09a6 0x34cc771482184b6) (w 0x1ab43b982e50f5a 0x305447f88f30766 0x26d431088fd0bc2 0x6f41db83b903f2)))))) (q (q (q (q (q (w 0x84c46e89d11096 0x208444a820b11ee 0x23ec00188af1052 0x1ab64078b288767) (w 0x1ddc1ed821f1651 0x2ec43d888fd0a8e 0x437c32a89c50c42 0x23ec0fc88f51202)) (q (w 0xee41da8b510e22 0x19e447f83b3076e 0x20a44e38003115e 0x17742bb8b28843f) (w 0x7e431089b511fa 0x1f24359854711f6 0x27141af87d50f72 0xecc10988dd0caa))) (q (q (w 0xed600188af138e 0x1ec43c1818304b9 0x32cc10b86a311ea 0x271c105867903f2) (w 0x60e1d98003115e 0xa042ef82d31dc5 0x2cec76581830ca2 0x1b541da890103f2)) (q (w 0x20a433c821f118e 0x271c1db83b911fe 0x23f20c1c003115e 0x23ec0fc8dcd0c42) (w 0x22bc4e3820b0cea 0x33c6d840038006 0x20a40018182843f 0x60e1be8f608007)))) (q (q (q (w 0x88a12ec8330c85 0xb4e34486870cb2 0xece0d384890d7d 0x67a1dac48b1925) (w 0x6cc42443b7970a 0xee63eb88050fca 0x3c6a1dbc149076d 0x101466845779846)) (q (w 0x3f424f4405821e 0x19665c0847481fb 0x6cc49680f70fed 0x1ace42f909f036e) (w 0x39a235fc1cb1571 0x14ee29d853d0da6 0x1dce33a831113e9 0x166a3c1ca791215))) (q (q (w 0x157c2e144eb89d6 0x3a3c52d8bea8b87 0x24a23d8c9290982 0x1f5e2a385691fba) (w 0x24a2410c3db1109 0x216c6f581bd0f7a 0x142c4c5482991da 0x8b4094484b821e)) (q (w 0x8b605c85051ed6 0x6b449481870fe5 0x20e442d90a50362 0x225624f8994910b) (w 0x2ee44a9872312a1 0xa1c41c885b1162 0x38461a48af91ae 0x22144e5890f1163))))) (q (q (q (q (w 0x4c446b885b0d46 0x2f8c24f890e910b 0x1c0c49187f3035a 0x3d3c85e89290e76) (w 0x216c053888512a6 0x205446b82871072 0x57c0b38155115e 0x2bac44f48858262)) (q (w 0x1a547d4890f1a5e 0x1cd4381874517c6 0x26446ac84c50e76 0x22bc40a888511da) (w 0x216c05780a70262 0x16fc0aa883902be 0x22fc0b388d7050e 0x4c412f86c28d2b))) (q (q (w 0x264441c88d710b6 0x57c4768d5902ce 0x1fca442c05102aa 0x1a5244fc9291246) (w 0x265405680a70bbe 0x22fc804890e815b 0x1444428213093e 0x216c0538131015a)) (q (w 0x26540b388d702be 0x6c40d6889e814f 0x2b641c885b214a 0x29e0af8155014e) (w 0x121234ac2d51341 0x22164a8892912ce 0x2b40db856b1251 0x172c097489f90b6)))) (q (q (q (w 0x25b44bb84cb0d12 0x197c3978a1f146e 0x1e2c3c6878f0cba 0xbcc7ee8c190f2a) (w 0x151c49b8883113e 0x4be001885b01c2 0x172e60289850d0d 0x197641c80ad112d)) (q (w 0x240068d991129 0x1d5c82a89908cbf 0x227e314894a9107 0x4bc092c1251029) (w 0x2d044948ba912a2 0x4be48784d50ad6 0x4bc32ec65d10b5 0x38429f8b7511ae))) (q (q (w 0x243c62e88bf10b6 0x23b46978308825f 0x415444181151bd2 0x4bc4a9875704fe) (w 0x144041885b01c2 0xab414982a9113e 0xa0473a8c5d117e 0x240068d990146)) (q (w 0x243c05880a703f2 0x2b7445f412f8cbe 0x2b432e80e1132a 0x240068d991bd2) (w 0x23b41af862900a2 0x216c14088d71296 0xaa626a8d4c84ff 0x26d486f8ecb0bce))))))) (q (q (q (q (q (q (w 0x19764ca81f91676 0x18a4028808304fe 0x4bc1fd89531296 0x29c32f890f0a4a) (w 0x78c69b412f8162 0x38403a8deb1982 0x22fc14981f310b6 0x18a40288083025e)) (q (w 0x197c487894b0502 0xab47c78292825f 0x175a097c12f0426 0x2654102844b1826) (w 0xcec6bc899483c7 0x2ab4033902f03c6 0x4bc14786a70a8a 0x81605880a703f2))) (q (q (w 0x22fc70789710249 0x40bc041885b11da 0x2ea41e98416824b 0x13544948885090a) (w 0x2dd456288390aae 0x2c5c2a380a70d4e 0x24a213fc2ef0cfe 0x216c05681bd0aae)) (q (w 0x254c769827e8527 0x25445bd899484ff 0x49419d86cb04fe 0x2c5c0518281205e) (w 0x18640fc828f117e 0xa4c3538b750522 0x346cc80a70106 0x4bc10288ed0012)))) (q (q (q (w 0x310c4a840a38162 0x8ec59a827f0196 0x20c14980a303da 0x4bc14888bf0d4e) (w 0x2ab410288ed0162 0x6f468d88ec8147 0x24a4660885b015a 0x216c226816f024b)) (q (w 0x1a9c6218994840b 0x13341e7820484ff 0x29c2a2847d091a 0x38435387770e06) (w 0x23245d4420590b6 0x37840d384e11682 0xab623e848d0a62 0x330220bc415121e))) (q (q (w 0x49442d8557015a 0x69a092c85b0e06 0xa3c25c866d1682 0x2c5c092865f8146) (w 0x7e420a88bf121e 0x1ddc20a81f9055a 0x49648788bf10b6 0x4942a280b10409)) (q (w 0x1a9c45f890f014e 0x5bc2cc8928824b 0x20c4d04205889e 0x29c00685450162) (w 0x2902156c1250d4e 0x20c09246cb8106 0x220c32f89a09107 0x10540fc86cb162e))))) (q (q (q (q (w 0x343538125055a 0xa4434a4125814e 0x112c86f42ad801a 0x15144ca8aad0cbf) (w 0x113234ac0a703f2 0xb941fe812b0806 0x6ec6f687b11fc6 0x15ac49480750fe6)) (q (w 0x151c299853109aa 0xff615f808310b6 0x171c0fd85d71289 0x19441668de50b52) (w 0x13843d6872b0256 0x25e437f8701079e 0x14ce0708cc112e6 0x16a60dd863b1251))) (q (q (w 0x29423e80090a66 0x20c42d848f121e 0x296a299c7f30156 0x6cc4bc84e11192) (w 0x37b22ebc90f102a 0x175c29982e50b52 0x384246847d0fe6 0x123c487808310b6)) (q (w 0x1e2c102844c8a67 0x33044b986fd079e 0x151c29883fd015a 0x243c052847d0a66) (w 0x2ac041885b091e 0x816053848d00ea 0x2ac05885df1ce9 0x235c14382048157)))) (q (q (q (w 0x2b2102c0ab117e 0x2ea21fecdeb1a36 0x105c338844d02de 0x1c041e78a190bb6) (w 0xff4660897312f2 0x26541aa81f904ce 0x22fc07082050d4e 0x20c42d80750156)) (q (w 0x2c4246847d014e 0x2ae556848f121e 0x176a102c0831559 0x34bc3388b410552) (w 0xb3457b899503f6 0x29c05581f90e52 0x33c46b8287057e 0x105427e869c8553))) (q (q (w 0x2d0432984d50a7a 0x34bc4ca88730ce2 0xd7c15f894b05ca 0x235c3ab895311da) (w 0xff44148af887fb 0x254c476828703f2 0x1ada1fec8d70eae 0xaa41fe8815036a)) (q (w 0x23b4102885b019e 0x29c055875712a6 0x6d457c42a991ae 0xabc09743fd81a2) (w 0xabe17683fc825f 0xaa405980b9102a 0x81442d88d711da 0x1d5c4a982bf025e)))))) (q (q (q (q (q (w 0x45a154c0a70156 0x423c0d9819914b6 0x1d437b87b90fe6 0x2bdc3968a09112a) (w 0x2d43ab8aad11ae 0x2cc05c881501a2 0x29c05582bf025e 0x40ba05ac20510b6)) (q (w 0xbcc4a884591c72 0x2e440a80b505ca 0x2ac05380b3017e 0x2d615482bf025e) (w 0x1054263844b09ad 0x39bc33984d50a7a 0x205408582f312a2 0x81415f80a70156))) (q (q (w 0x234a097c2e5016a 0x4bc1fec3ad1aae 0x1a1a097c2a905ca 0x105e4a88ba91da6) (w 0x9cc20b831f07f9 0x29c055875701d6 0x13543b184c687fb 0x42c2028a991316)) (q (w 0x28244ca87b907fa 0x2d4067812f15ee 0x7e400680090552 0xafc46b80a70156) (w 0x22bc4ca40b5840a 0x1f5c4a8412f9bd2 0x1e2c35187230a7e 0x2f8c44b86fd12a6)))) (q (q (q (w 0x2654425890f01c2 0x20e446b828703f2 0x2b46f4812f102a 0x2ac102885b016a) (w 0xb9418440b5814e 0x82c06780a905ba 0x2b46f4899515ba 0x2ab4041885b0da6)) (q (w 0x1a541fd895306be 0x84c47685250156 0x197446b80b5117e 0x2ac55680b5117e) (w 0x28c68d40b5814e 0x60c476812f8cde 0x2b414987570ade 0x2c5c35380a70106))) (q (q (w 0x4ba056c0b50156 0x29c3ab856f0306 0x2ac05a8b170d4e 0x34140f185bc825f) (w 0x151458b81f90146 0x1a9c03380a70156 0x19dc4ca41e3816a 0x20c06680b30216)) (q (w 0x4bc15686d51aae 0xd3c1ba902f0156 0x1a9c03380a703c6 0x34044a840cd816a) (w 0x42e40a810b18be 0x2dec3e88ac112a1 0x252c3138945024a 0x2c5c2a382ad03f2))))) (q (q (q (q (w 0x293c4a983570156 0x78c1a78375205e 0x2d43538067014e 0x20c075810a8527) (w 0x12ec49480b30526 0xd5c4a980cd0aca 0x20e40f1834f149e 0x1a9c1568b17025e)) (q (w 0x33605a80a70156 0x49454c84c71315 0x241d189950e96 0x2dd415681f9001a) (w 0x2ac05380b50d4e 0x2b606688ed015a 0xd5c056827f1a5d 0x29c35382ad069e))) (q (q (w 0x264a056c0cd016a 0x12e433681a71682 0x252c05680a3051e 0x1a9c5ba8b1703f2) (w 0x2ab405380ab016a 0x415c4f684c48147 0x2ae393887c814f 0x1afa056c5151055)) (q (w 0xb5455640b585da 0x42e4ae8cc0819b 0x2b431d41259f52 0x19ec7c840ad831a) (w 0x1b8c072412f8146 0x2474102885b0f5e 0x23b446b835f0146 0x2b440a40e58426)))) (q (q (q (w 0x39433a89510bea 0x216c3d7812f121e 0x1aac051891d040a 0x1d1412181d481cb) (w 0x11430182f905ea 0xc2425788150dfa 0x33c074819f076e 0x4bc487848301ca)) (q (w 0xd7c80786ab126e 0x235c102885b0f5e 0x28c48e821311da 0x54c84140cd819a) (w 0x9b2072c00d0012 0xcb2074c85b1666 0x2c41468e45170e 0x23b417280e90bbe))) (q (q (w 0x81442d87af0426 0x19ec00681050146 0x3a46ce808481d3 0x3408282050012) (w 0x3344a980e5132a 0x132427284ee81d3 0x37c42578a190846 0x120c12280d30e02)) (q (w 0x235c42d891d126e 0x3a20f1c003102a 0x28c0f1890f01ee 0x84c0ba8591040a) (w 0x83c066895301ca 0x37aa066c0cd12a6 0x3340da88150f7a 0x84c476820510b6)))))))) (q (q (q (q (q (q (w 0x3963d68db6819b 0x3a607087af0349 0x3b4c1bc8d2f0d0d 0x3a40a9820f0326) (w 0x1de450f87050f72 0x25442be84831bc2 0x141428b8499121e 0x216c051891d09c2)) (q (w 0x2e406688bf040a 0x1e6c4a840e9831a 0x22fc2bf89530642 0x120c0748815019a) (w 0x28c48e808d121e 0x3060608d7c834b 0x319c22d816f0262 0x218c3bc87050b46))) (q (q (w 0x243c0d285a109c2 0x247400687f3011a 0x3a473388150146 0x33445f820510b6) (w 0x2474450885a834b 0x424c3d741e389c2 0x90e102885b0146 0x90c0e485471a71)) (q (w 0x13840f181b511da 0x694102885b1cce 0x3a440a80cd117e 0x69436e80a3123a) (w 0x33407b890e819b 0x43c4ca40cd834a 0x235c3d78c5281d3 0x17fc2e3862c834b)))) (q (q (q (w 0x194c3528c1a83c7 0x78c2f9864b11ae 0x116c234808504b6 0x13841f4859f0eb2) (w 0x254c2a385510aa6 0x29ac7398863099a 0x34004848309e6 0x299c41c891d126e)) (q (w 0x1c0450c86ff0f5a 0x28c0669003033e 0x216001820510b6 0x2f843398a9910f1) (w 0x78e00680090a06 0xd94301804503a9 0xd8452e82f10672 0x24dc46b81a5050e))) (q (q (w 0x67c37f89eb1072 0x43244ca4045a006 0x151c0f18951008a 0x299c48e8c490a5e) (w 0x334801819f0dfe 0x243c102885b0146 0x34ba022c25b010a 0x69452e82e5181a)) (q (w 0x19fc4ca90c911ae 0x67c37f89eb057e 0x216c05180cd2006 0x756042890f040a) (w 0x90e16b83d7042d 0x140c33981e309ae 0x11423e81d512a2 0x2a62022c085121e))))) (q (q (q (q (w 0x75600680090a06 0x26520f1c5f91295 0x1abc769895103aa 0x254c2aa852d03c6) (w 0x299c41c891d008a 0x400c0cf86ff146e 0x81442d80a3019a 0x1165568085121e)) (q (w 0x138428281c9121d 0x61c4a985550dba 0x11485281ad0fe6 0x3348018839123a) (w 0x116051820510b6 0x399c2828a991329 0x114070890f001a 0x116004820510b6))) (q (q (w 0x2fa40fc8e271315 0x22fc09782d50516 0xa244a84085808a 0x34c3298ed3102a) (w 0x243c2418c4913de 0x24744a98555010a 0x28c42d90031072 0x22fc10988ed1ab2)) (q (w 0x21610280cd008a 0x23b46ac8a5710b5 0x2652097c4830426 0x26444b2805115ba) (w 0x84c4768d5911ae 0x3348018045117e 0x61c3f980cf0146 0x81442d80d3102a)))) (q (q (q (w 0x1c943bf41c9810a 0x72416a869912b6 0x216c06780d3102a 0x2141028045117e) (w 0x218c27085a08393 0x7240cf87011432 0x400c48e812f0a8e 0x23b46ac80a310b6)) (q (w 0x33402288bf0426 0x20844ca40cd840a 0x243c33d850303f2 0x4be02288bf019a) (w 0x34082857b0fd9 0x22fc066890f0cf6 0x4bc2d08085008a 0x33600186de810b))) (q (q (w 0x1582082c0031839 0xc1df412f8006 0x75600187588393 0x1c320f1c003147d) (w 0xc36b42458006 0x50e001814284ff 0x329a144c0030779 0xc7ad428b8006)) (q (w 0xa4e0018f5e851b 0x2e7a06bc00301ad 0xc80342a98006 0xb560018456855b) (w 0x3262125c0030495 0xc22942dd8006 0xbd6001901885e3 0x24a17cc0030a91)))))) (q (q (q (q (w 0xcbc04e40038006 0xede0cd8cf28127 0x29421dec6711b99 0x1a8c79f43bf8336) (w 0xfa633b850e87af 0x129a1cac3b70729 0x1a9462b43fd8426 0x105e33885b6880b)) (q (w 0x170208fc19b023d 0x1b4c6c344238b5a 0x115e61784b488a7 0x3c8222cc6a71171) (w 0x24c414c445b985e 0x3be10980ee894f 0x45225ac46710f1 0x84c54a41158d46))) (q (q (w 0x13361db86a08973 0x35d2217c6a3085d 0xafc50744e58426 0x143e514810e89df) (w 0x2d1228ac1f91095 0x82c73d452d87aa 0x3f32298ca8b0a5f 0xc4c43845338a5e)) (q (w 0x130c3284549929a 0x249c13282f10662 0x336c38d81d903f6 0x41415488130f3a) (w 0x21fc04e80df01a6 0x1c5c41b89651266 0xd7c79a80cf04de 0x1d143ea871d0dfa)))) (q (w 0x84c47581b91b82 0x2eac24483ec820b 0x3cd4067810507b6 0x23ac1af807910b2) (w 0xfc0068533129e 0x14433c85bf0426 0x1a416285310a5e 0x3f8a5e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,25577393817150391245278141298661327990851740188678),(2,1035928528602734689),(5,98967590600839),(7,9335174030109896605854),(8,98967590600851),(9,657604719695413264),(11,14362787926),(12,132505379881158),(14,14362001441),(15,139104395567159),(16,1139532212364083233),(19,1013431425616298014),(20,1728663),(22,74357498236005666428141736),(24,995394484165582994),(25,7969898747490334834823),(27,12214255649),(29,1139548710608674871),(30,1121531562716274869),(31,76171219006817088939942027),(33,703177750375228977241928114187),(34,1080987615492964407),(39,1117019166458962054),(40,1425454),(41,75263897281646633958195230),(43,36574286156377732552253472),(47,1035930730847658157),(48,14020088496555383291949),(51,1126006022265495725),(54,126035128862779262621941786),(59,8265006132368273195041),(66,131956496031856),(67,616568497062355377069305020568),(68,869298092444393609),(69,68010158004608361229951128),(70,15101255837),(73,14362001467),(75,106114617417881),(76,136904298406033),(77,2028471242300489109506482273075206),(78,14362820694),(79,16846266539),(81,131956093378672),(83,29318849468124207614500886),(85,19647221536770239666298902),(86,15100780697),(90,11806208971389616201745),(93,9335183041708808675494),(96,544758000112440531846423511178),(100,66498742214450520209424524),(101,1035927981598785704),(102,1841990940500246534),(107,14351814606019314769930),(109,1139547609419407541),(114,15385107025064159043639),(116,16107897047),(119,74962477438437426713411718),(121,869298643206905995),(123,123709487816849),(126,1040451924875731091),(127,8080574727574888022163),(128,931007081019835672894481694776),(132,1121532113076453561),(133,1445703312832987167),(135,15503917271),(138,76472638710391065552306209),(141,123707273224246),(142,15100985398),(143,100615783194655),(144,116010692018355),(145,711654510615339041),(146,36573216069578322816008223),(151,307039356319764441765379637276),(156,11806461178465904492561),(158,1139543211104665800),(159,1139532212229767201),(161,14942272545964605792262),(165,93698613920545754631823398),(181,1302574),(182,74962477695182193261224102),(183,15101231313),(185,58034195383254618657792033),(187,14020088512495348850715),(188,1013429227599626264),(191,9298023790046486437952),(192,6899906541816393212058),(193,9224214309501433757843),(194,9335065932719830827041),(195,139103321661585),(196,12765583798203610259485),(198,15101264029),(204,16711950493),(210,4868318102952712262531781740453910),(211,14228750536),(225,767611684168065468537604784168),(228,1805998431794724936),(234,1824012830304206920),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,124804368777350),(241,1747451636638908488),(242,14905419600110310195234),(243,92918531571846),(244,95117554827398),(245,99515601338502),(247,1139516819201269790),(248,123709487784081),(250,573076715654437771592494741062041565986870),(251,75565981140086302119796890),(252,227),(254,11437526291494759424041),(256,10847144907794660253702),(258,1966239),(260,64986515114354248252702858),(263,16980385945),(264,139104932905062),(265,1581239),(266,1035927981128999046),(267,139103322218696),(271,1040432130980995095),(272,52174349017583590204059190791487496238),(273,277330306866150144393750085666),(274,2129900615736198756450881027457048),(278,68010010214469245141696659),(283,8892371099299224150191),(284,262472910368757925716926251039),(287,95669055742090),(288,102266125508746),(289,1139534415615680711),(290,1769969634775760968),(291,1414190210337841178),(293,47688082829932397421023843468236267546),(294,1116998272919207993),(300,16980517069),(302,132506990575761),(303,86742825904327641916506138),(309,122105197422654854925770786),(310,2398328957551801262106),(312,5111781306087448420074736876699680),(313,123709756252313),(315,123616834470152191827386402),(319,1751918947952836614),(324,2150187987074937018954758542868512),(325,15089702383366206349318),(326,14942425704640249831496),(329,15053106169082507141192),(330,100067639189650),(331,9335115471767855325330),(332,136905372737756),(334,1085494518957334697),(337,1302635),(338,14020088496554242416693),(339,851283145655648413),(340,14351832620417824284678),(342,15052993577442286829597),(343,4611978784842451247129),(345,972877035583225992),(346,1139548159443673269),(347,544759813944144032382082695302),(352,100067236446375),(359,1116998273120755879),(360,1121499123901980838),(361,62476170250782487533876831007606669346),(362,15052993577442018517068),(363,139103657795805),(364,37783396411922746649837600),(365,136351992635512),(366,143617366974359995321851920390),(368,74357534931311790071791766),(369,9150296712871999447073),(372,123617129618052973334986786),(376,64470093344386203849759068954793607185),(378,2535548817784198423395765091368994),(380,14315123814493904920648),(383,16107913306),(385,1085494518890602715),(386,869281600038445086),(388,19647258430245742634549270),(389,12987070831177367224352),(390,139102919508173),(391,1139537714419048656),(400,4612231001816558919705),(401,104878779373510317423648799),(402,7932964730245274017856),(403,15638151369),(405,9298276038363923882136),(411,9335178537559492665549),(418,127005874454574),(419,36573585121568231732281373),(422,127008761110663),(432,1414162722144362522),(440,2515266397298923014271456770277404),(441,105557411610654),(445,132504104689839),(454,136904701567180),(457,1008911880117485601),(458,1008893188419813409),(460,9298010295746184970396),(464,1950164745483378710),(468,54408008319310177917214753),(473,9335038907826619105480),(474,64987621918987124745617555),(475,1008892088638775327),(476,864778000075456545),(477,931037303906607686506651254816),(478,1121528813870399654),(479,981886983817388059),(482,98967590600871),(484,986391134678016061),(485,76170591286023999340290080),(486,119311441690777),(488,131953476337832),(491,1139534415481421978),(496,1040455773166362759),(500,127558852731046),(502,1085485721924976779),(509,139105067204698),(510,1139547611097399479),(512,139103053766856),(514,1139544860908806301),(515,6936818031167041331340),(517,9113777059784046600400),(519,9335178535360402260177),(520,12765628834200420605963),(521,1486246156249423882),(523,9187564043223227007144),(524,8302021236950171861131),(527,136905372786903),(528,8486497689285173051592),(529,7084391982655930638369),(533,9076811512392046551190),(535,1139545411000434907),(538,76473708756653132450529452),(539,14832738439),(540,1139548706179481766),(541,544757698065646726459652522136),(542,6862891436133170233377),(543,849264650346164774728439889952),(546,8117553796213345149082),(552,121509995192518),(553,138004213055654),(555,1139547611097391308),(556,123709756498077),(557,1121528813870129326),(560,29622040279825436851494950),(562,14228791441),(566,9335174030110903509197),(567,74356870871029389695565857),(568,67706930105748257946779681),(569,9187564043225508806808),(570,123709622509772),(571,1693481561385541688),(573,1135012671697158205),(576,15975668530756570251319),(578,36574286124867380446691360),(579,12470404365078758055954),(584,68462949890891963628448042178331508792),(585,136904298930380),(588,123709622419609),(590,124528251687765581851271193),(591,1040451924875460755),(593,4612122915974116999197),(595,136905372737693),(598,136905372631244),(599,27506087995559712257204246),(601,1085495068377948360),(602,9335174032859615469777),(604,74961924036115215426863238),(607,1085491220020125900),(610,11584848044704326213661),(611,136903762043084),(614,4543799551110257259754182165364767),(615,76473782584190413452181704),(617,14832836817),(618,121510733349021),(626,623997044324469246772938997935),(629,12986944724889504055321),(631,435601975798364899486815421310841001345046),(633,12765709898994048802842),(636,557138307384230076792939159702),(638,136903761952921),(640,1139543211977154775),(646,19647258443769187041280026),(647,1040451375119646866),(648,1013431426891849943),(650,131956899242137),(652,16175079632),(653,1112512817716764826),(654,12618009843414642122777),(656,14564114486),(662,8523332621288902738059),(663,127005875363979),(666,1020168986735155066299388198944),(667,9076811512392851906713),(668,1008893737504481376),(669,4462672391598191393412995985096851),(673,1418683914360455199),(676,72846304000421596683501674),(683,1013430326775996573),(689,44131105699797613446176797),(696,1139547061341610189),(699,1135013219506790524),(704,139103053611165),(705,1035928531354198113),(706,5111721883152100232445456947511441),(707,9335174030106943537182),(708,1135030266232520860),(709,16107651130),(710,1135028616763613340),(711,864778000343089185),(714,9298280537012527620276),(725,1621353595046060072),(729,13429734148749316948012),(732,1884295),(733,711654510145839137),(736,58035339135439730027274273),(737,37783396411920545747304477),(738,16711950537),(741,299616551602849651702133833759),(744,36574175444400187866800160),(748,127558852468911),(757,68009752117678750123032609),(758,1085494518219407513),(760,623997044508981743849622405320),(762,36573363742594709521121305),(766,10671505511),(770,136904298930385),(772,123709823811729),(774,67706930159792552986853409),(775,1108003720128569491),(778,1121528812595183789),(779,67706930159792553456615457),(780,1080994216388550838),(781,8265006123021551845409),(782,131957301805228),(783,138554371711148),(793,986407629500235915),(794,36574175444400737622622240),(795,96723216019022085041291296),(796,864770300876505137),(797,15101296793),(798,240186967199498103152007438358),(799,36573843362474465589395478),(803,7969930294128740073505),(807,8855301908088200896543),(812,1013430877001801873),(813,9731891246),(815,1040455772361121967),(816,710635617852122287512660213786),(821,138555110105268),(822,136355885252788),(839,9224358440085692678298),(840,36573585103551081893584918),(845,1138734),(854,1085491219953025224),(857,9298127373939239034905),(860,9261369030620590309532),(861,6862900447730471485473),(862,98968060395688),(864,8892366589104003539078),(865,1288061931168718877),(866,4422025862299828705672540457263126),(867,8264920551324593168415),(868,1139531116342476954),(876,11843201539279130345503),(877,14315123789751604543522),(878,15101264017),(880,15089887040847405711394),(882,37783396411922746716913696),(883,299616552193190517850000261152),(884,3547451),(885,1860019085455581206),(888,15436283928),(890,3449113),(891,3514649),(892,136902151200949),(893,3547421),(894,3383583),(897,3514655),(898,3547423),(899,14499591230488700059682),(900,124825907809688310046449686),(901,8855279414832968810608),(903,503638508511075218679651362702857299361826),(904,16980558011),(905,3186983),(908,1080960127635374192),(909,132506251927705),(911,2271877479334687806636249575604240),(912,8043645194137707954209),(917,3449143),(919,3547447),(920,9335092953221707653274),(922,3383611),(923,123709286916241),(924,123709890978001),(926,13872496542762679066649),(927,16174973137),(928,986399381686542483),(929,711649014735487006),(934,3547457),(935,37783396371375504784556064),(936,66798796913016134723272840),(937,98967791960232),(938,103371201177208931308200006),(939,1139531116342124698),(941,9150449853955188408377),(942,3318091),(944,70426090750056705800208439),(946,1035908187906162790),(947,1121502422637977753),(948,9150598490337226391704),(949,8264983604474263158880),(950,3187027),(951,1666395640982552619),(952,869298644482121896),(953,1121498574078992553),(954,29319845736440270485192726),(955,3514711),(957,1080944184179867760),(958,3383643),(960,8523413693779313803432),(961,8486511197880870289497),(963,74355911599817805744226438),(964,702641815480746012),(968,1013409981985161270),(969,1116972981198831736),(971,80273610948714),(972,1139516821147582617),(973,136904298963101),(975,1035951624051933389),(979,100617059385513),(980,15101173958),(981,227056936566834),(982,3416435),(983,8855419042361449373723),(986,123709756637337),(987,1112491924579934355),(990,123705595469969),(991,1085494518420791504),(994,98967590625448),(995,76171477306276165937881288),(997,139104395829448),(998,76171477306276165937889480),(999,4464634533428104454169),(1002,3383667),(1004,788216806677946401),(1006,132505782583494),(1007,3394610784962370650134),(1022,8265127751547974066200),(1023,1008911879848075288),(1027,127008425828554),(1028,9335038907827155951770),(1031,123709890977992),(1038,1013431426757615773),(1039,9076834012796655354006),(1040,74962477695182193261486295),(1045,123709890822301),(1048,4543710409148386094868209466605594),(1049,132505379938449),(1056,1139544860841803964),(1057,11678236702),(1061,1080990919330291865),(1062,1121502422503907500),(1066,9187514496482983674060),(1067,123709488234700),(1072,1085491219483164841),(1073,1540281106246066198),(1075,819735405792378934),(1077,837749804301860922),(1079,864771402066083904),(1080,1121528813870317752),(1081,126035128903319903525101618),(1083,981864992377716826),(1086,11806208973589243494429),(1088,16175046861),(1092,1008911880117420065),(1094,1135006073687965820),(1095,9076843046387410395305),(1096,2066283061724913590297),(1097,123709487775768),(1099,37781108803955435071840278),(1100,14631510217),(1101,136903829151945),(1102,3357703786013250543638),(1104,3357703786013250543641),(1105,16980582625),(1106,9187564042676491477209),(1107,65894427130827613953769618),(1108,75264524637605818181222600),(1112,58333880795617299873914906),(1117,9298280541963484373192),(1128,837768498281513018),(1129,869298643206906003),(1135,8264843990136363687960),(1139,136904298914000),(1153,123709018407069),(1154,1544767111539646486),(1155,26599578080275080573018134),(1156,26599578080275080573018137),(1160,9187347830307059146785),(1161,132506251894929),(1163,132506252435609),(1164,1085491219953017036),(1169,123709756219537),(1178,986403780538114187),(1180,136904701649111),(1182,3914950763908924189811467533164577),(1184,9298276004824792498293),(1187,123709018439833),(1188,16913318012),(1195,15435964432),(1196,1126003273486229651),(1197,16108011694),(1199,127008090284182),(1200,9150621011629736509529),(1201,9150593972441799458873),(1204,123709554925713),(1205,7933018772341022417032),(1206,3449209),(1207,139101174456477),(1208,292764215704543257),(1209,3210102802481504583711),(1210,8264979067335235330075),(1211,11437526309087280939033),(1212,3247018815222586794006),(1213,1121531563320287401),(1214,1108013067185471623),(1215,36574286124865180886564896),(1216,16175046873),(1217,1589820698388586525),(1220,14057504466034205032536),(1221,1117024664487215319),(1222,86441553801713007995387935),(1223,708131022280062442320593084447),(1226,1966310),(1227,1288079525166710815),(1228,10551974509357860085791),(1229,1008911880251637793),(1230,896295497529737232),(1231,11437526296992653131814),(1232,9224214307853307166858),(1233,123158255755360),(1234,1108003719860527254),(1235,972895731307700371),(1236,1288082823433150489),(1237,2629947),(1238,1445688469694595114),(1239,8154325639884241059904),(1240,9298276038363789598892),(1241,26296534919090934823247901),(1242,1044962122311065775),(1243,16107372568),(1244,120410886070411),(1245,1008911871862104089),(1246,2398346971950310744086),(1247,227051298873366),(1248,1540281106246066246),(1249,1139537714419007696),(1252,1139513522008596634),(1253,16779108567),(1254,118208171557017),(1255,136905372598473),(1257,37783396371375504717447200),(1259,3514721),(1260,37222278495847171376844260680000602142),(1261,1008911880251703329),(1263,37783211917457661534396445),(1264,19647110851797799735123990),(1265,436899197002965021),(1266,309520072027714081350872203293),(1267,707150362641645626),(1268,29319845736440270149648410),(1269,3416379),(1270,2580767),(1271,37783211917454912755327005),(1272,1134987379708313724),(1273,1008886590141939808),(1280,16980123821),(1281,139102919434394),(1282,1126036261721260214),(1284,3383607),(1285,36574286084320138514333728),(1286,2629943),(1288,968375087236817043),(1289,2810167),(1290,1520408451906820673887040109669524083173931992390272499734),(1292,3449175),(1294,26599578080272879938953242),(1295,3383639),(1297,10588822942266880737311),(1298,1292563332980850710),(1299,7896026205551691227270),(1302,103371201321342811081539606),(1304,1396148323769171990),(1305,9150593984536427307062),(1307,3416445),(1308,1121530462063755417),(1309,2434136759790973803798492227059736),(1312,1126015917870137491),(1313,1139548160853123260),(1316,87421711753363),(1317,102815008759955),(1318,106115422945453),(1321,711654513233231905),(1323,3394610782210772688922),(1325,8855446079355061403737),(1326,1414163272303042586),(1327,16980558043),(1328,120410952949907),(1329,963853891262038105),(1331,3416411),(1332,7932964726946336424000),(1333,1558296054712688666),(1334,8265006121920630620221),(1335,139104395854029),(1336,127008761372711),(1338,86447494099215538185011232),(1339,7674737343057508827270),(1340,8486511163792654278743),(1341,1112509519048122522),(1342,4464634531228745654297),(1343,10604126238),(1344,16107421726),(1346,8486340029205837258813),(1347,9261130318940826394688),(1348,12482723887),(1350,1134992875118403645),(1351,1085491217738096806),(1355,8265123215508995563547),(1358,1035948325181456589),(1359,1117025214578606248),(1360,16108011626),(1361,8486340030308973068315),(1364,9076640358562769608851),(1365,16175014089),(1366,1966254),(1367,1425521),(1368,94905288935630121780789279),(1369,15033172015),(1370,15033811040),(1371,1135030266030686301),(1373,35062206468091818094813210),(1376,1711436585998450748),(1378,37783396389389902958297117),(1379,37783211994006760236449824),(1380,37783211921949166198521888),(1381,1139543211977171160),(1382,3039543),(1383,65289669010057027776749704),(1386,138554371571884),(1388,309514329630169990502728065046),(1389,3121529),(1390,4685689757393953241241532473016346),(1395,1135043456143368222),(1396,55616786497414924738887814),(1398,1116998267818156087),(1399,1666400589724663858),(1401,990912328974688403),(1402,4990044759108075033841701747089430),(1403,1396148323836420118),(1404,37781330205429911982964758),(1407,1121523315305160857),(1408,132505581207753),(1409,106390084357094681826557981),(1410,344407298161287724538416036308078697906198),(1411,7084369466306188484638),(1412,16980517089),(1415,9150449851753615007760),(1418,1139548157295632477),(1419,990912328639144083),(1421,134704537428114),(1424,1085494518420791441),(1425,37782510941168016761815071),(1426,14905428604010761609222),(1428,132506252443864),(1431,13873037025297109286968),(1432,1139544860908855483),(1434,1139513522277163178),(1435,963870386419859479),(1436,1116950988214444119),(1437,1040455771220271273),(1440,136904701657289),(1443,124528251687765581784162329),(1445,1116998273120706712),(1446,132506654949577),(1448,16510574779),(1449,13872496542762007986201),(1450,13872514559909296537625),(1451,75264709168105197135397064),(1453,1967619063240940104651189506007066),(1455,1581237),(1456,9298280544712330510548),(1457,15101264077),(1458,1117016417008984216),(1459,15101296841),(1460,1693422187489067096),(1461,119311374639250),(1462,1139531116678127770),(1463,1108003719927636118),(1464,29319808829440772280672285),(1465,3579078226246335963158),(1467,10551929440923711389721),(1468,810742502202245148),(1469,1121523315976298665),(1470,1950108670390173727),(1471,37781330205426611837419537),(1473,1108012515953549478),(1476,130304208887976),(1477,170976205856790),(1478,2066283061724913590294),(1479,11806479192865420607517),(1481,136905372786896),(1482,29319698144468883111936022),(1485,16174096465),(1486,138554371571901),(1488,29319698112917294823981078),(1489,3579064711049474465818),(1490,10551803340134145040406),(1491,86441553801710807428620317),(1492,9150666047630171045977),(1493,127008023134358),(1495,9150593984536695742522),(1497,900821639964467334),(1498,864778000343892001),(1501,16926990841650492131721238),(1502,1085494518957400233),(1503,139101174431901),(1504,136905372786914),(1505,1121523314097250473),(1509,76171514222277364228300984),(1510,1425511),(1513,8892366595151988703432),(1515,981871590654828571),(1516,37783396411922746716946464),(1517,1135044010798751913),(1518,139104932995288),(1519,1035945575999684808),(1520,1121520017039089872),(1521,10551929453568162258970),(1522,130307229155533),(1526,26296165943667166837727254),(1527,119860727742662),(1528,63144820787425168969048615455581233184),(1529,135255434215559),(1530,1121530463808970968),(1531,14020088509750865256508),(1532,16779255991),(1533,702645114417717281),(1534,36574286156395326617550880),(1535,64986662602727998372716577),(1538,11437373169657520209951),(1540,120407194837142),(1542,12953518141),(1544,9224241334399142174874),(1546,127008761372838),(1547,96722588789153246367678496),(1548,36574286124867380379582496),(1551,123617277192009961460531234),(1553,12953428125),(1556,123708816728209),(1558,1135043457753980982),(1559,139104932995265),(1560,132506654998697),(1561,614092617278932527193330368646),(1562,58332847759922129178673174),(1563,1932094273827299398),(1564,135254427492487),(1565,4612231004015582208029),(1567,36573400654127492019470361),(1569,16779256039),(1570,7969961829224621981831),(1571,11744403495),(1572,27808651527870649867649046),(1573,9076838540038265815214),(1574,44131105699797613446176793),(1575,9335174030110031003856),(1576,1116995523670524024),(1578,75564800543959785588080774),(1580,12618009843415447429145),(1581,1116988924654338168),(1582,16779108535),(1584,1666395640714379335),(1585,127008022683795),(1586,931024605758134528723592339478),(1588,86749319824808420141703193),(1589,16175079644),(1590,1116992773347090489),(1591,12953542829),(1595,8265006123571576201249),(1596,9335178537559157080276),(1597,3039579),(1598,8043465012764586795031),(1599,1108012517093613607),(1601,9076770979996205572249),(1603,76171514199764864320585902),(1604,16980123805),(1606,9076883578784056942790),(1607,1085494518957662409),(1608,702640713820807199),(1610,9297978754048064987190),(1611,13652184952591946137650),(1613,12214255663),(1614,14020088505352482938909),(1618,1116992771535577142),(1620,11806479223652350337056),(1624,114859759342597481028821024),(1625,1108012517094400166),(1626,9334894772295564476554),(1627,139103322177693),(1628,1040450275608019079),(1629,9224214310052061986962),(1630,916150590515489564037988368414),(1631,8043483027159472398353),(1632,1288077325875019807),(1635,1126023616599343309),(1638,132506654998729),(1640,127558852821207),(1642,5050916748228279694518374927663136),(1644,9335178535360469369037),(1646,1040433780786192519),(1648,117269494144196338226946082),(1651,16711688345),(1654,9298280544712934490313),(1655,11806479192865622130720),(1658,11806479192865622065184),(1659,1860004240370647062),(1660,9335178535359059812533),(1662,9224218816401273946282),(1663,1135044011805515977),(1664,16779256023),(1665,9076640358011872919699),(1667,1126002723327918234),(1668,15436529718),(1669,623988277804297955955510034580),(1670,12214657078),(1671,11585037204685372932122),(1673,5050916748228279694518374927654944),(1674,132506655072457),(1676,9150593972440189042721),(1678,1932097572362125344),(1681,9335178537559492362413),(1682,9150449851754554531870),(1683,16107618358),(1684,1044962122311065646),(1685,103375185313602399407587400),(1687,9150666030035837517881),(1690,29319808829438021958082586),(1691,102266326843558),(1692,15101296785),(1693,1112517216568729770),(1694,96718677800160054364004384),(1695,15436611648),(1697,64987511238522682488291475),(1698,15237947404190225203287),(1699,238046415151126),(1700,12987052816778589241376),(1701,1121528813870399703),(1703,74357055460098656435388566),(1705,7342195999586040102934),(1706,100059182383134),(1707,12953395353),(1708,8855148809891133005857),(1709,76473782548150619974631605),(1711,139101174407321),(1712,106115020071065),(1715,9150593986729276547159),(1716,1112516116586635318),(1719,9113741025488462733480),(1721,1049460222970757265),(1724,127005338452137),(1726,66498447057536491931697290),(1727,8080538682834816122944),(1729,1288079523354763293),(1732,711654512695975969),(1734,9297870667657008095262),(1736,5050929127934261315144297748938774),(1740,98416425255046),(1741,131954281111616),(1743,8080619775119255486618),(1744,74357461319984127709397126),(1745,1396148323836420134),(1746,26297162157928486757777430),(1748,118210050646163),(1749,968361341193633816),(1750,8523413693779313803398),(1751,131956831944768),(1754,8892366595144202551320),(1757,684613670927802423),(1758,1085481871889260710),(1759,986391685037899935),(1763,9224358442834471370898),(1764,963870386017198219),(1765,37783396497499936803749944),(1767,8486322015906839584791),(1770,36573400654127493898756127),(1772,1049465171377447046),(1779,102815008792726),(1781,8855301933380123099169),(1782,3209985700644520198175),(1783,103916332507302),(1784,27808651527885493341773846),(1785,120407194804371),(1787,72846082531392026856136735),(1788,842269349062525062),(1789,1126003273486426282),(1790,1126003273486426285),(1791,810742502202261534),(1794,7932816110357723619352),(1796,138554640236716),(1797,1008893188151312417),(1798,990912328102273181),(1800,111830250545357214578073655),(1801,87420973400111),(1802,1139547061341700269),(1803,1008911880251326497),(1804,8264857502583775559738),(1806,16107700288),(1807,1008893188419747873),(1808,139103724593335),(1809,118208171581587),(1811,9187519004480523149459),(1812,8265123235304366096417),(1814,56826413423925238221193367),(1816,9335151511560124850348),(1817,1499271),(1819,1135030815786868892),(1820,16711688361),(1822,959382729375531144),(1823,1008885488482263073),(1826,102266997956777),(1827,7969898747490334834833),(1828,10552519497145815744544),(1829,132506655137993),(1830,136905372827879),(1831,916151800548384049512738865168),(1833,1121523866068074662),(1834,136905372598441),(1835,15436333086),(1836,37783396411922746649804832),(1839,10603585566),(1840,9335174027362191507637),(1841,69521389070624137638641798),(1842,9335151509361906786461),(1843,1013393482733314071),(1846,1117015867252736089),(1848,1085473625619161213),(1849,1558295504688332826),(1851,1008889886528970839),(1852,138554640228521),(1854,9076635854963142459558),(1856,7121294485151041167390),(1858,9187347845151808798750),(1859,1116994970222682142),(1860,138555177181353),(1861,7969930294128740106273),(1862,29319808829440770737152022),(1864,896308694488260742),(1867,9298167906338033598497),(1870,864778000343957537),(1871,130304611573926),(1872,9298023790048297885727),(1873,9298276038363789492392),(1874,1139531666702287002),(1876,1108012517094465702),(1877,100615985537171),(1879,4990044759108075033841701679734806),(1880,74962477695182193261084838),(1883,61479147827040502342054075154961858594),(1884,986406526565720217),(1886,1121523862846480534),(1888,1116991675178483832),(1893,74962256293718160435437736),(1896,75264635128894884081246356),(1899,6899906537418346700947),(1900,128105588318377),(1905,1040432681274720431),(1907,986391134476779675),(1908,1139513522210095258),(1910,810742502202212376),(1911,15436873824),(1912,98967590600810),(1913,9224218816400804126867),(1915,80273610948655),(1916,9076626847213997572243),(1917,1884207),(1918,1884334),(1919,277330306866190676790396420130),(1920,106692020515468872425857046),(1921,15436562490),(1922,139103322202320),(1923,75264524642109965081100456),(1926,3039519),(1929,1035908187906162735),(1930,1008912430947172448),(1932,1085497817425354950),(1935,1008911879848984609),(1937,14631157850),(1938,1008905284121591904),(1939,702645114417979425),(1940,136351186878480),(1941,86445058993852977741291542),(1942,132505111339181),(1944,1008911880251736097),(1947,1035926881885814886),(1948,16643981359),(1950,11437373169657520111647),(1952,1974497),(1953,6862873374452841963543),(1956,968367938397724810),(1957,16107962464),(1959,4612122900030191558685),(1960,9150670556178675351720),(1961,9150373276264687738911),(1962,213862125977699),(1963,1107989424464371878),(1970,132506252443793),(1971,9076635854963142344851),(1973,7969961800084342595720),(1975,1121530463808970936),(1983,123709823778905),(1985,136905372786913),(1988,235847391895578),(1989,16175136993),(1990,4611951758295341195293),(1992,138554975666362),(2000,1049465169229766826),(2001,15436791894),(2004,11806461178467179749408),(2005,9150404801458388541468),(2010,126453636219014),(2011,16107405340),(2012,16912449583),(2014,16644882552),(2015,1105966),(2017,93468891430958),(2018,11409866798),(2021,11806208971389213605905),(2022,1425515),(2023,10200932376),(2024,26296202859679909463449626),(2025,1121528813870096557),(2026,29319845722928919699783711),(2027,12765709898994048819229),(2028,10551947467966604615705),(2030,12987052816778924843040),(2034,12885426223),(2036,37782510941183411803652118),(2039,103372308143962049745707030),(2047,1139543211708735677),(2048,9076626847211648532614),(2050,1040451924875935949),(2053,299610809352780439751368302624),(2056,206716307021912),(2057,29319808829440770737152026),(2062,8080633257327412322444),(2063,9335043392731394293913),(2064,842269348123074694),(2065,113643491624268673533354039),(2069,74960116241692341310070841),(2070,968376734893449369),(2073,37783396389387154447810586),(2074,13873036977466138828856),(2075,138554640236733),(2076,1135026959979126877),(2078,16175169681),(2081,238046348001302),(2083,123709488234649),(2084,792357189906239797223871676448),(2085,132506721984685),(2087,6862891410292029530143),(2088,132506722214093),(2091,10551974491763392094230),(2094,8043492068451037167649),(2099,711654513232846881),(2100,1966127),(2101,9150566947541339070491),(2103,8486367051903113371681),(2105,810742502202146832),(2109,131956428562528),(2110,1008923974476578905),(2111,194065950040086),(2112,27506309415035391927640086),(2115,16643981425),(2117,87421711728779),(2121,12953542813),(2124,16980123835),(2126,8264857497636711743584),(2130,8855148809893817745441),(2134,842273747645841542),(2135,16644964472),(2136,127005942538286),(2138,15436316700),(2139,15436824666),(2143,1884299),(2147,8117274542246028517515),(2149,71636972226331059042861204),(2152,1012672734756945604285275889698),(2157,37783396384898398025883670),(2159,1040455772025577647),(2161,26296313544650700127199261),(2162,26296313544650700127199258),(2167,136904701575337),(2174,1884319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521488 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c1f684ab0c65 0x26e401f410587b6 0x37dc5da403f820a 0xfc85f41059336) (w 0x2ab42978994807f 0x2694226403f807e 0x2db401484011012 0x371c2a285410cf6)) (q (w 0xfc351841b001a 0xc34267403f8092 0x38f45d9812883b3 0x2172132c4ab0962) (w 0x349a137cd2513b2 0x2532162ca8101c2 0x22f447588d51a7a 0xa1c7c64331929e))) (q (q (w 0x22f446a8859106e 0x63a1f6cfcd129e 0xe601c80f30112 0x22600684951269) (w 0x1ec40787390a59 0x14f45b585a08803 0x1e420d800d0802 0x2e0c3698dc68803)) (q (w 0xffc096831b0582 0x2241ea844d0072 0x186c7058e1f203a 0x1c08890bf0802) (w 0x1ec01f841b001a 0xe603c804700d2 0xfc00381f91b59 0x1ec0288efb00f6)))) (q (q (q (w 0x17aa01cc039008f 0x2262b587390ace 0x24d4088c47d12e5 0x3f341f688bd10b2) (w 0x42fc6d083d5079e 0x1b4c35186a703f2 0xe403c807b000e 0x371c01f8047002e)) (q (w 0x12420d800d008e 0x20642bb88f0800f 0x217c0db81bd1d2e 0x14145b14039925a) (w 0xe601c86b31032 0xf3436e85771d2d 0x25a4496403f8072 0xfc4788ea1037a))) (q (q (w 0x1acc40c83cd10be 0x3dac453403f8072 0x20ac2bc840307ee 0x24b42d089470ad6) (w 0x1fdc0d681bb107a 0x1acc40c83cd007e 0x169201cc85f0072 0x319201fc5a10e72)) (q (w 0x33c4bc404785de 0xb064d68cf48377 0x10619980410669 0x6d449487bd1029) (w 0x216c6ac8deb037a 0x3440d2433591da 0x27ac68741a585da 0x120c1f6c6ff095e))))) (q (q (q (q (w 0x212c00b80e117c6 0xa1c15f894b03f2 0x7e4425899487ef 0x3f4404e81a5102a) (w 0x69646b82870f5e 0x91e1b382470d69 0x26a21ffc1b71121 0x19244f444018e06)) (q (w 0x9fc0e481470a96 0x12a405b86ed0dde 0x45c1fa8015012a 0x25614f81b70232) (w 0x25437986fd1351 0x1cb439e86890596 0x3441ff84010f82 0x1d4705409589ee))) (q (q (w 0x2de08985910106 0x6dc05b80731085 0x73405b8fcd0fe2 0x204c5248796816f) (w 0x1fc7e68079016e 0x355c49e41478106 0x51c7058c231ac2 0xa8c3f841478b22)) (q (w 0xccc1318050839b 0x1cbc37484811b46 0x195434287c304c7 0x71c41d883d050e) (w 0x177421e8357039a 0x28048258c6f075e 0xb9418a831f0752 0x3c9c6ab8213006e)))) (q (q (q (w 0x7361d881471b12 0x7343f986210fe1 0xa7c0e38fb6853f 0x31da0a3c147039a) (w 0x1e403f801301ce 0x51c05b87ff1336 0x31dc43741cd8b22 0xa7e4cd807900fe)) (q (w 0x3b4073807910dd 0x266c0e681d1053e 0x2dc2c881470ffe 0x746327885a839b) (w 0xa7e46281bd108d 0xea642f81bd11e1 0x1ee44bb8c7f0d11 0x132c3bc8a1f0e5e))) (q (q (w 0x3540fc8eaf079e 0xf6c75743f585e6 0x7e410983f5002e 0x1a242ee8cd087ff) (w 0x10060fc8a090f72 0x1ec60a849f03b5 0x7e41f083ff019e 0x1ee10983f5002e)) (q (w 0xa1c17980d11775 0x29744d58fa887ff 0x267c62383388837 0xb1a21ec72d0e76) (w 0xeac13482e503f6 0x297419c83570466 0x12a6143872d0e76 0xe461c885811ab5)))))) (q (q (q (q (q (w 0x2312135c26b2161 0xaca257c8e10292 0x211a261c0f5005e 0x153481944cfa09e) (w 0x200c40c8149050e 0xebc1ab8379071e 0x1ff440587fb102e 0x419c4888213006e)) (q (w 0x3c9a296c591016e 0x51a297c59111be 0x14b405b852f1c0a 0x14be449880c8a5b) (w 0x27ca298ce230a71 0x14b4711807900fe 0x1ac6d4909c8a67 0x6fc03987ea8a73))) (q (q (w 0x14b42978533105e 0x13ec40e80c88a67 0x119c3d488568193 0x20dc0df87f3133a) (w 0x18947e6862b011a 0x14b4297825b0982 0x13060b580730a66 0x130403a808d14a5)) (q (w 0x3c52299c52d1346 0x24922a5c52d1846 0x8bc114862b07d2 0x144296854b0762) (w 0x16821f4c0f70a66 0x14cc557452d8cb2 0x215c6b990508a67 0x14b429990a508f2)))) (q (q (q (w 0xfa626083e9072a 0xfa4529808d1c15 0x188464843e98982 0x3edc0d684798fe6) (w 0x16840c2858d004e 0x2241f4808d0a0a 0x3d041f485050b42 0xfa2044c3e903e2)) (q (w 0xe2c44641859aae 0x21cc3cb44c1870e 0x3b044a086870f76 0x2c1ab82e5063e) (w 0x3c9414385930762 0x3cc46984c111a2 0xebc1c783870716 0x2241f48213006e))) (q (q (w 0x6741d040f3830a 0x3b0456090330fa6 0x1304468828719ce 0xe3c1c3838b1d02) (w 0x84c01b83e906ae 0x424c1d780f3030a 0x37fc0d88f2481e7 0x98c3e9419d96f2)) (q (w 0x133c2af82871582 0x21745008c6f1d2e 0xb9418d831f033a 0xd5c1f48213006e) (w 0x206c0448851075e 0x672131c3b101e6 0x61604480f3030a 0xebc0c282552079))))) (q (q (q (q (w 0x3cc0d88fb6830b 0x6147a5818504c6 0x3ada0c2cb5f0112 0x3d401941fd83fa) (w 0x3cc70f40338a12 0x3c4a044c089030a 0x14410981e11b5a 0x6166ab801081e7)) (q (w 0x2734024807f01e5 0x2246af8a01030a 0x3ce044808307d2 0x256a0c2c5fd0ec9) (w 0x9541278269153e 0x8540c28011075e 0xc6c4e680490cee 0x2245af83b1063e))) (q (q (w 0x110a0c2c3e90426 0x954129844b0892 0x2d7c1d8831b0022 0x2dbc30781a709be) (w 0x2bc29b858901e2 0xfa45248185139a 0xebc0448a6101e6 0x14ac63d8aee842b)) (q (w 0x2fdc56d868684a7 0x14dc26d89f309c2 0x1cc132426381e2 0x21dc13184970786) (w 0x98e32a804901e2 0x98c0b281510731 0x1e4c0f483af06ae 0xc7c0c2821513e2)))) (q (q (q (w 0x273402483b105ca 0x1fc07983e90112 0x6fc41340898112 0x266a079cbfb0fca) (w 0xf64567418580de 0x17402d81a70016 0x23e017808e8017 0x22404785a51335)) (q (w 0x1fc044864700fe 0x1fc0448646811f 0x20ac0c58032842b 0x31c00540338b4e) (w 0xbc261812d024e 0x85407a80331336 0x3a2c03f8089011e 0x2492005c07f0112))) (q (q (w 0xa7c4664033a0de 0x2242828184811f 0xee2005c00b00fe 0x61674e812d81ee) (w 0x224005818b93b6 0x20ac2d0400b80fe 0xee44cd8bb50a0a 0x2c201807f0112)) (q (w 0x276c07b8e9c842b 0x22410a802f01ef 0x2240c2402f80fe 0x125c622421580fe) (w 0x31c2d0856b1056 0x141407a81270012 0x1682131c02f042a 0xacc09382630062))))))) (q (q (q (q (q (q (w 0x2410a80f50a0a 0x188470b4009805e 0x31c41983350063 0x276c01780f5024e) (w 0x2244cd800b1e62 0x1192017c07f0012 0x276c4cd802f09fe 0x22403f800b0012)) (q (w 0x123c0aa853c8013 0x97431083348017 0x654062839704aa 0x56470b90c7203a) (w 0x24005860d00aa 0x2244cd8f3113b6 0x1c306402f8d56 0x49e044800901eb))) (q (q (w 0x2e426a83cd1c8d 0x15cc093821581d6 0x266c79889db005e 0x45401c402f8112) (w 0x276c075848f02aa 0x24b201cc0891e62 0x15d475241158752 0xe43068159022a)) (q (w 0x2247988009005e 0x2401c80f4805f 0x15cc10a40398112 0x64c1558d0a81eb) (w 0x2e42478d4301ea 0x276c004804d0c1a 0x1aac044899b1e62 0x5640aa860c809b)))) (q (q (q (w 0x3cc40178039009a 0x1682017c0090112 0x4b4017856b0a0a 0x2ed201cc02f0112) (w 0xe40448e9d1246 0x22c2d0402f805e 0x2fec70e40398ad6 0x16942b289190e6e)) (q (w 0x13604485a116c6 0x182420c8bfb10dd 0x13427d84750a22 0x40c01c8a610012) (w 0xe604481a901e2 0x70400981f11125 0x5446bf8789038a 0x24044803902c6))) (q (q (w 0x1cc839403994c2 0x7ac0f481e7038a 0x58c0a88d7f0f12 0x13653080090112) (w 0x1e240e08dab0351 0x2fea045ca610012 0x22e04589cd00ca 0x224c0df80650fc9)) (q (w 0x22c413886f139a 0x22e53080090112 0x15ac5b3843b1205 0x1224026808b139a) (w 0x36ac60440398072 0x2244f9886f039e 0xbc01c8a610012 0x3ae40328f1e809b))))) (q (q (q (q (w 0xbc01c8089009a 0x1940b989f2809b 0x24044804d1112 0xbe017803914c2) (w 0x22401cc0731111 0x196270810e809b 0x11c2045c2e5058d 0x422c04480091c46)) (q (w 0x1cc0448f1f01e2 0x3cc449404d809a 0x53402c80c881eb 0x313443740598a0a) (w 0x169c282817900b2 0x24044857d1c46 0x1414079817880b3 0x22407a40c98112))) (q (q (w 0x49e06485a481eb 0x166093805910ad 0x36ac28284f91399 0x7ac0f381cb1126) (w 0x24044886f0026 0x4e02c80791c46 0x5c4057844909b1 0x3d407881a90092)) (q (w 0xbc02c80130192 0x1dea009c073009a 0x87451d402f808a 0xcc31181d0808b) (w 0xcc83d8089021e 0x117c23583cd021e 0x4c04489db1336 0xee40568bb4809b)))) (q (q (q (w 0x4c044804d08d2 0xee4823899a809b 0x1342d240598112 0x3d603a80508193) (w 0xcc02680590c56 0x32604480130192 0x14140448bcd0065 0x16403a80130192)) (q (w 0x385a064c013009a 0x32407b41278c4e 0x134009808900b2 0x16617188ee809b) (w 0x201a064c1270065 0x19dc30781a70862 0x142472340f7809a 0x1746318190824f))) (q (q (w 0x3ac09381a701ee 0x2e402686770c1e 0x10ac7488f6a81ef 0x3dc4cd8505045a) (w 0x19dc00980090112 0x3ac23780eb009a 0x13433b80130112 0x136087804c81ef)) (q (w 0x141400480f70c35 0x62c0448013009a 0x63a009c0890026 0x185a026c0c506fa) (w 0x2402d8381080e 0x266c79889db0026 0x3430d405b8112 0x1d42062c0890012)))))) (q (q (q (q (q (w 0x1340c88011006a 0x18340a980eb0172 0x276c0098009018a 0x16c044899b1e62) (w 0x4414783b4809b 0x2e47238035034e 0xf344b5815301d6 0x13402a805d0c1a)) (q (w 0x276c798899b00b6 0xd600980090112 0x22401a81130309 0x1348238892809b) (w 0x15601a8469006a 0x141402a818d1769 0xd4044804d1126 0x2c3c0dc8d24806b))) (q (q (w 0x1cc6268daa809b 0x36a403c886f1bce 0x240448013006a 0x1e240f8856280ab) (w 0x1e4437805517fe 0xd46d480090112 0x108c0d440558026 0xe4c44480f10a72)) (q (w 0x4c01a80090112 0x73c192400980aa 0x40b43ff8f1f0a62 0x4c01a80550012) (w 0x1cc71f40098112 0x4e2c888eb1c2e 0xe2c1c38d571de1 0xd600983af0026)))) (q (q (q (w 0xd601a80b71025 0x16ec0e380730fe1 0x3bc201ac035106e 0x84c45e8d5f003e) (w 0x1c3cb40559aae 0x17603c879680b7 0x1d743d2408980fe 0x10c21284130b66)) (q (w 0xda464e8189048e 0x29240d488370262 0x39c03987f1006a 0x1df451b8df31236) (w 0x1e2c3c686fb0dd2 0x246c81c830b0f2a 0xd431780891be6 0x10e1028055129e))) (q (q (w 0x1a7471c82b91de1 0x2ce44864055875a 0x1e5a044c6770ce2 0x273465c8049015e) (w 0x2532057c0f11906 0x243427480c599ce 0x43f42708089015e 0x292c02e40438086)) (q (w 0x10e02188d500fe 0x3d3a02ece7100a1 0x253c1bd88d5050e 0x10c42c8213117a) (w 0x12a2057c097106e 0x3c609a80e79f12 0x216401a80f791aa 0x14404b88370086))))) (q (q (q (q (w 0x84c45e86771df6 0x144057801f0f32 0x22f433b8efb132a 0x39c44a740af8426) (w 0x20dc07b81278e22 0x3bec4ca8051012e 0x216410988bd006a 0x43c05780f78086)) (q (w 0x25c0788836815f 0x216410988bd006a 0x7e41098c4b0086 0x23540938c4a81e3) (w 0x7e4109851501e2 0x1f1c00c40f181ee 0x134455087cb08ba 0x142427f80f10cee))) (q (q (w 0x2be67380af079a 0x20da078c09f153d 0x13a409b894d0ece 0x426481c87751892) (w 0x84c45e80e1006a 0x246c241804310b2 0x20da07bc0af121a 0x40e42a782e5177e)) (q (w 0xa1c0a48df11fa2 0x246c24180f711aa 0x2bc48680e1006a 0x10c42c8213117a) (w 0x27ac6068a5c81ef 0x2f8c7e886ff05ca 0x2164057890d006a 0x22f446a82870086)))) (q (q (q (w 0x30bc30e412d8426 0x31c12b84410cda 0x64c0ca86cf0d9a 0x4d441b838f203e) (w 0x10c42c812d0262 0x31e07b86a311aa 0xb347ee83650089 0x1cac3c58a5d06c2)) (q (w 0x1bfc38086fd13d6 0x20dc09a905721c6 0x21fc06385470aea 0x44c1ce80351266) (w 0x2164057890d01c2 0x235414380f70086 0x722022c213117a 0x28ec399836700c2))) (q (q (w 0xa8415240618602 0x87427184e700c2 0x2bdc1668fdd0b2e 0x1bf451b872b0f16) (w 0x330414386ff0e02 0x1144a7839d0226 0x2bc48680e111aa 0x84c45e804310b2)) (q (w 0x18643f8933006a 0xd4063c2871bd9 0x216410988bd11aa 0x44e057890d0086) (w 0xb5426583e70b35 0x152096c55b0526 0x13a4044894d1846 0x7fc265894309c2)))))))) (q (q (q (q (q (q (q (w 0x2bc48680e10036 0x10c42c8213117a 0xd9c1b186e080ab 0x4b402a828b14ba) (w 0x28643c582cd043a 0x1c0437e89eb0e56 0x44c1728cc10dfe 0x253c7a7883700c2)) (q (w 0x21fc46a8287008a 0x243407080351266 0x216410988bd015e 0x151c7ee40458086) (w 0xde40ad894d03ee 0x243410980350ece 0x3dc02286a7015e 0x20dc58180c480ab))) (q (q (w 0x2f8c37e878b00aa 0x84c45e890d006a 0x42644a7804310b2 0x2532021c0af008a) (w 0xd4172831f1cb2 0x11484c894f121a 0x30345ec4055815e 0x253c486803509d2)) (q (w 0x15405780452132 0xde40fb4055818a 0x1542a3855f106e 0x1a9c4a780430262) (w 0x3dc10980452132 0x123c07d84da8087 0x1644680907c808b 0x10c40984f7129a)))) (q (q (q (w 0x1354225800a80ab 0x16c24784d707a6 0x253c42c8f4f106e 0x22f446a82870d46) (w 0x1543538c390426 0x204c27b894d0ce6 0x13842c8804320fa 0x2c022805a8017)) (q (w 0x13dc4a686731872 0x204c2c884e120fa 0x275c275400b8086 0xb24321872d089e) (w 0x139406582e5013e 0x354109899512f6 0x7ec51289a8808b 0x354041826910b2))) (q (q (w 0x22f40218813121a 0x99c22940558426 0xeac1728907079e 0x2c02a8241049e) (w 0x204c48680d5000e 0x1a9c46a82870086 0x11410988bd0daa 0x297c35388d5050e)) (q (w 0x204c48680350daa 0x11610988bd0086 0x19c3b8884d0755 0x94408483aa80ab) (w 0x1540658241049e 0x19c44ca8c2f1d12 0x1c10980450da6 0x123c6318d9e808b))))) (q (q (q (q (w 0xe343cb9005082a 0x19cc003899517e6 0x135a02ac04503f2 0x1a5c39f84890892) (w 0x32c04f86410c86 0x1a8c1098d4b09ca 0x19cc4bd81f90d4e 0x1160228d0100aa)) (q (w 0x4c459884a911a9 0x15b45b689d70ca6 0x113c39f859b12fe 0x188c4a5832b0c8a) (w 0x10c40982f31286 0x1144a68213117a 0x216202ac0350016 0x1c1402dc0831352))) (q (q (w 0x1542ee86890f86 0x10c409894d05e6 0x2c0228213117a 0x15433b807a80ab) (w 0x204c022894d0016 0x15610988bd0086 0x57c46a83ff10b1 0x18629f8b170262)) (q (w 0x2cc43978af711a9 0xc843298779129e 0x3541798a7d18b2 0x84c45e80431026) (w 0xffc03e88588113 0x20da03ec13111aa 0x253c42c8a150abe 0x1f484c816502b6)))) (q (q (q (w 0x14fc03081310f2e 0xd42c8808908fa 0x243406a82f3000e 0x1ec36981f900aa) (w 0x204c0058045129a 0x18610988bd0086 0x151c2cb8f011831 0xbcc005803500c2)) (q (w 0x243406a8045129a 0x22f4021881300aa 0x3b64078400b8426 0x297c093832b1f42) (w 0x252c33e82130daa 0x15400589430c46 0x2e1098043008a 0x1160058c892071))) (q (q (w 0x204c109805b1179 0x165c3ca87050086 0x2162022c035008a 0x1e543828fd90106) (w 0x11441b854f0b2e 0x204c10988bd006a 0x116005891b0086 0x30bc36a81270d51)) (q (w 0x13dc074894d0ce6 0x164402284e120fa 0x2e00580431026 0x137424783dd0f2d) (w 0x3bea022c00709b6 0x2c0288aad08b6 0x308c73c8ef080ab 0x1446448aad1df6)))))) (q (q (q (q (q (w 0xa02dc8370016 0xb2c2cd8597002a 0x1bd4395878b0232 0x13dc17987010dfa) (w 0x563d185aa8007 0x109c252822703aa 0x165c39e868907e2 0x1e2c3dc81190b36)) (q (w 0x1bac27b82f30de6 0x2c02880351266 0x204c02a894d05e6 0x18610988bd0086) (w 0x25bc4a790390dc9 0x84c45e82f3006a 0x204c02a894d09ee 0x1ee46a88370086))) (q (q (w 0x56c1a88007047d 0x18446a807b0d4e 0x16c1c381f30016 0x1fc3cb405b906e) (w 0x216471181a9029a 0x33c06a80d1121a 0x84c45e883700b6 0x148a02dc0431026)) (q (w 0x257c5d584ab1a2a 0x16440288aad1df6 0x243406780550016 0x204c10988bd01aa) (w 0x29c448640618086 0x1e2c39787090596 0x165c2428efb0f2a 0x13dc179800b00a2)))) (q (q (q (w 0x204c02a894d00c2 0xd410988bd0086 0x5f452e400b83f2 0x1bdc4f5811702f6) (w 0x1ee57b872d0e52 0x253c03d909911a9 0x16c030800b0abe 0x1544a682f309ee)) (q (w 0x84c45e80431026 0xd5c7d4400b806a 0x194c3a680438d9a 0x16e2cd897f0f2a) (w 0x194c32a8405129d 0x1c7c22a828c80c3 0x98410d81e506e2 0xb2416582490506))) (q (q (w 0x1f0c3a6872f0c6e 0x184505868712fe 0xafc499887f11aa 0xd431a867f0a8e) (w 0x18641b800b11d6 0x1cb450489d70a69 0x18d44a58af700f7 0x1f600588eb006a)) (q (w 0x3ea2044c7b9165d 0x68c3a688590792 0x19142ee86890f86 0x1bf400588eb006a) (w 0x22450482c90502 0x246c352805b089e 0x184251854f129e 0x252c2a3807d11aa))))) (q (q (q (q (w 0x2c47580350c6a 0x2be3528cf880c3 0x1d2c4b689d70775 0xd431a894b0e92) (w 0x142062c00b11d6 0x7ec13080e99d3e 0x1ee01a807a81e3 0x194c2e487ab0111)) (q (w 0x16c36681c3089e 0x14436d84390e26 0x368c0fd82610436 0x1ec499887f050e) (w 0x23ac01a86351296 0x22614d81f30016 0x20c40980d110b1 0x102477d812b00a2))) (q (q (w 0x113c55586450bc6 0x16c15a8d5b0576 0x22446a86a5015e 0x23ac01a86351296) (w 0x1502044c0cf0016 0x113c3218ad50866 0x19540ad86a712fe 0x253c81c8a8d0662)) (q (w 0x252c2a381f30112 0x9241ab80610c6a 0x31431b88eb1f52 0x2c01a867f057e) (w 0x2e2414083528113 0x1f54321862b03fa 0x37f43dc844f00a2 0x56c353868712fe)))) (q (q (q (w 0x2a34198865506d6 0x3bc400f894f2072 0x9241ab893310fe 0x19fc06286371f52) (w 0xd431a894b00f6 0x22415f800b11d6 0xcc43e38e0c8113 0x23ac01a9039151a)) (q (w 0x4aa057c5470016 0x10e41e686cd097a 0x24340578611027a 0x216406880e11026) (w 0x8bc77d80510106 0x30c411585ef0462 0x33c2a386450c86 0x3ea41ab867f057e))) (q (q (w 0x7b400588eb006a 0x3c46d188d4815f 0x253c02d86d10d4a 0x113c4bf86530caa) (w 0x151c03d8089015e 0x18dc03086351296 0x3ea41ab867f057e 0x2c4758035018a)) (q (w 0x16fc16b8b2880c3 0x19e033805080f7 0x3842044c23b00a1 0x142057c98d1e1a) (w 0x287c5a340c59786 0x238425785f481e3 0x1b14434809481ef 0x18fc29381490b62))))))) (q (q (q (q (q (q (w 0x120c3ba8e8d0bea 0x22cc06388ca8213 0x241443141098212 0x45e82480508227) (w 0x47207bc0f71091 0x248207bc0f70426 0x1de43e1886316aa 0xa2463089c08233)) (q (w 0x287c2a684830caa 0x49e185878b0faa 0x1cac50c80470991 0x3fa446d404792da) (w 0x1c0c0d1413d9196 0xbb45c58af6829b 0x228447088b31196 0x4f4466415981a6))) (q (q (w 0x15602a892682b7 0x8820afc9751229 0x59657b8163873e 0x5c613b810b19e9) (w 0x31220adcbaf02b5 0x11c7f74173826e 0x5e650c8a2d1432 0x5ee5d484e9210d)) (q (w 0x7e40becb3b1d95 0x24ec17c8c48830b 0x139c07084830292 0x24c5198d6709d2) (w 0x1ba40b28cf48127 0x60a0b2c74d0e5e 0x384518418382a6 0x62e051877a8313)))) (q (q (q (w 0x2174692863510b5 0x384840418f9092 0x65612c84fc8323 0x395c6e780e11a19) (w 0xd7c20d811c837f 0x71632a8aba8383 0x20b448f82ef1365 0x33c67b41c79166)) (q (w 0xd7460b8add0e8a 0x253a0e4c82f1252 0x9ba0e5c9530c42 0x2144424835d0a9e) (w 0x7961e78af4839f 0x24ea0f6ca231981 0xd7c52e41f1a022 0x7de47788c112aa))) (q (q (w 0x1c840da871b1015 0x106a0fec8e10336 0x3be414b41ff86be 0x82c33c8ee31cfa) (w 0x66c0fe8e28842b 0x86e23387be83fb 0x1a22032c0650139 0x16043dc821505ca)) (q (w 0xd1c4e08825143e 0x3a7c2ee809d175e 0x26d460a8cb3079e 0x23347e6820b21be) (w 0x7e433c88d911aa 0x113c5908a76842b 0xf6c0a4819b1746 0x437c55a810f09c2))))) (q (q (q (q (w 0x8da110c34d07b6 0x5245ad422783f2 0x2534274822d8906 0x2741138ab51f9a) (w 0x8560fc82150442 0x886233820b1b79 0x204c38d86611c91 0x253404e81490bea)) (q (w 0x1447e6821b11aa 0x8560cd82150442 0x200a110c71b1e55 0x1efc068845d079a) (w 0x43c1ed84e115ea 0x8de45588d90cee 0x2ebc31e8b9b0c7d 0x27407088d9119a))) (q (q (w 0x1c0411088028477 0x270c270804702b2 0x120c070823b08ce 0x22ac3ad8237013a) (w 0x7e410a88c511b2 0xf34068881682b3 0x886270892b1742 0x20344028d1d0879)) (q (w 0x8841ff84e1079a 0x113c233845d0f02 0x14843df85e5050e 0x8860fc810f19a2) (w 0x263c14380e107d9 0x24ac47788c1129a 0x20c211dc4830292 0x28cc274828705de)))) (q (q (q (w 0x64411688b4849f 0x93e0a4819b049e 0x238c128c4e90321 0x8ee11d824f115a) (w 0x270c27081910a41 0x88404e823b08ce 0x56610a81590292 0x56a10ac6791f22)) (q (w 0x27bc40188250e36 0x27424187cf01c2 0x236c32a81f9046e 0x231446c88ab0eb6) (w 0x7da0adc21502b2 0x3f420fbc1490a86 0x704461828705de 0x23c20e0c149049e))) (q (q (w 0x2740e088ad015e 0xbbc200899e815f 0x1a0c5be87c28383 0x17740e088f10caa) (w 0xa1c60a8cd103f6 0x43c270852103f2 0x8540ad81f7015e 0x76c60a40af82b2)) (q (w 0x56e2288bee82b3 0x70605782271e45 0x190c30389890d61 0x1d8210ac65506be) (w 0x43c60a8cd109c2 0x35241f782d28443 0x21d448a8d672046 0x202a113c91f05de)))))) (q (q (q (q (q (w 0x89c233871b168e 0x1ee47d483a706b6 0x1cb450489d70e8a 0x88404e81c7180a) (w 0xbbc31785bf03f2 0x22cc14388e1123e 0x2be05788cb0382 0x1da20e0c0751569)) (q (w 0x6f40e081c78e36 0x66c082846b0012 0x4a113c0af023e 0x14458488e30c52) (w 0x91c112401380ea 0xa1437486870d06 0x94c3c287b90f92 0x15342748a6b1a8a))) (q (q (w 0x7424189bb11c6 0x1954472886d0012 0x20142a38c3e844b 0x23c4112871b0b46) (w 0x12bc46288ef0026 0x7f4004801d044e 0xafc0cd810508d6 0x702009c0af023e)) (q (w 0x6f40cd81051612 0xd7c0e2411f815e 0x23c68c811502be 0x6f4004801d0336) (w 0x200c2a38dd4811f 0x23c48985a300b2 0x2400e81b5023e 0x66c082846b03fa)))) (q (q (q (w 0x1660578013006e 0x39cc2068d530899 0x12bc46288ef0646 0x11ac0fe848300b2) (w 0xdc070819b020a 0x2bc004801d0026 0x13840878bae8027 0x23e009858a80b3)) (q (w 0x272057c1851559 0x45627084e9021e 0x47e312818500a1 0x692057c013015d) (w 0x2bc00988bf1a5e 0x1d6c31a88cc830b 0x1eca0d2c05911b2 0x706143870f16fa))) (q (q (w 0xd640e082eb04d9 0x16fc13e850d06b6 0x3d5404941c18292 0x27424181910472) (w 0x24e46082871256 0x8b20e2d0870309 0x1484087809d1466 0x7f60d282ef12c6)) (q (w 0x1744032c0650c69 0x9b2112c7e10fd6 0x5240fe822504fa 0x1440e28075034a) (w 0x69605781850c4a 0x22cc2e882ef00c9 0x69448f891d122a 0x702032c0af0026))))) (q (q (q (q (w 0x2364443893b0c42 0x399c5dd41a59182 0x1fd40c3824d038b 0x52414386ab034a) (w 0x61e46c88c103ee 0x61e0c382ef1a4d 0x148428282870389 0x439408e41a5821e)) (q (w 0x5240c381a5013a 0x2bc0098185011e 0x19600982ff00ca 0x6f4494819b0061) (w 0x1dea018c0650026 0x37ac042806f00d2 0xc4009819b023e 0x1a4017408f80ca))) (q (q (w 0x200a034cdeb00de 0x393a037c7e30f7a 0x1341078af7159a 0xa1c004801d0772) (w 0x18940288075006e 0x384034812300de 0x4c0cd808f006e 0x240da81b9003a)) (q (w 0x392018c03100ca 0x26347e886ff0d02 0x3872026c09d0322 0x43a009c0130062) (w 0x1b8416a40319042 0x68c10f833280cb 0xe8c3a286fd0e6a 0xbd411186e680df)))) (q (q (q (w 0x23e4bf84f506d6 0x1c0c057c0d70345 0x58c173873b0db6 0xa4a072c27904ea) (w 0x402c46140cd819a 0x2be208fc4e917b2 0x616496812381c2 0x20f20c3c0e1008d)) (q (w 0x48e4118fab0246 0x15ac4d78897104d 0x4120d2c5910a4a 0x23320e2c19b1eca) (w 0x1420fbc8d91fba 0x33c5d241fda1be 0x4d42af8add0496 0x21fc066421f86be))) (q (q (w 0x3f40ed40cd9266 0x3f61a68007182a 0x43c29082ef0441 0x1d3409c82f4844b) (w 0x1d3c60c87c308aa 0x1954172868317fa 0x1f8c2ee88db1ece 0x1d44da820b14be)) (q (w 0x235402c886b1f9a 0x233c43488d9119a 0x7e41a68679000e 0x14f4014853a8273) (w 0x87c41d815509aa 0x297c32f83d512aa 0x1e4c7e690df0416 0x24ec443892b129a))))))))) (q (q (q (q (q (q (q (q (w 0x4e41a68679000e 0xa60fc80fd013a 0x19e41058f672001 0x1a0c1f285aa843f) (w 0x3bc432987a10722 0x348c3668707106e 0x89e1ab835b06ba 0x126c0d387311919)) (q (w 0x149441b812f02aa 0x1bf436142378d56 0x75413583a50e8a 0x1e5c33c82370ab2) (w 0x68211bc007069a 0x1234364813104be 0x89c11b83e5034e 0x3f746a48547084e))) (q (q (w 0x13a45de87950f86 0x1c0fc834d0f2e 0xaa2113c5710d46 0x33840d081a301be) (w 0x5542ba901e846f 0xd7469188371de2 0x1c1411b83a506ae 0x2ef435182270e9a)) (q (w 0x1c0fc834d0f2e 0xfbc1468014844f 0x1e543e18d490d06 0x8dc67a401589d2) (w 0x2f6400a874d0e0a 0x89c4a7835f0caa 0x87c0288fcd1026 0xb9417d82fd05ee)))) (q (q (q (w 0x274274834d000e 0x14ea00ac1f901fa 0x29d4067815509aa 0x4043e187051a8e) (w 0x197c1ea85dd13e2 0x437c4da820b14be 0x3f41a68679000e 0x3522113c1f90336)) (q (w 0x13a43ca87c3206a 0xe9c1ac82368473 0x8e43a687050746 0x544e9822700a2) (w 0x3f404e84e90272 0x274a00ac02903f2 0x87c49f822785ca 0x19e44998fcd14be))) (q (q (w 0x87c113888a846f 0x5443f8fcd14be 0x19e400384e9046e 0x3f404e8139069a) (w 0x1ba00ac02903f2 0xd7c32a8dcb0bf6 0x87c2ee892d05ca 0x249c55a89b514be)) (q (w 0x27409c8029002a 0xd3433c800701fa 0x5f4556401583f2 0x560fc80150053) (w 0x1b241268af912a9 0x123c63180cf01d6 0x30541f081db093e 0x1be4608007191e))))) (q (q (q (q (w 0x123439f8ccd034d 0x316c075c1550eae 0xe9209cc0070ae2 0x182c032410b8216) (w 0x1e542cc86b50852 0x9d479440658fa6 0x4b4032859682fb 0x1bf43828a190f16)) (q (w 0x5f437081a30e02 0x3844a688871276 0xb9c175895506be 0xd7c460810b1182) (w 0x4e44aa8af912aa 0x27407080a71076 0x23047e6828700de 0x7e446c892b129a))) (q (q (w 0x2bd2037c013002a 0x43c1ed83cd1e86 0xd5c58a41398cee 0x1f0c7d481f70d0e) (w 0x61c6a387490f1e 0x15c409c809d01c2 0x5f602c81f90d46 0x4b209cd0050271)) (q (w 0x2740708f3d21a2 0x1cbc4eb83a70272 0x1f04227843f0e9a 0x1a1c4bf84850f86) (w 0x5f446d86550e9e 0x233402c88ab0eb6 0x540fc88cf10d2 0x219a0bec06f0026)))) (q (q (q (w 0xd7441180eb0102 0x356a0fbc571000e 0x178c81581a7056e 0x30c432186450c26) (w 0x3f746a48547089e 0x1b0a113c6a3000e 0x208c11387950e0a 0xbbc003886701d6)) (q (w 0x22f42908fcd0102 0x89404e896305de 0x7e4037801502fa 0x1f2113c0130ae2) (w 0x249c45e84e901c2 0x1d7c3248d2a846f 0x109c0978245098a 0x1a247ee8d4907de))) (q (q (w 0x1cd450f896d13ae 0x1d143a4874b0cae 0x22dc0fb83a31416 0x13a435585250b7e) (w 0x31c0fc8225013a 0x4be0fc8225013a 0x1d5c3a28b1b0085 0x4c4504857501d6)) (q (w 0x438c4188c05105e 0x8940cd88b5050e 0x4bc7e640438d46 0x15c411382370086) (w 0x540be8225013a 0x10e0fc806f0026 0x2ff43c783eb03e9 0x8542278d49172a)))))) (q (q (q (q (q (w 0x4be27486550c5e 0x2e409780cf0251 0x148400385bf10ce 0x170c411835f023e) (w 0x3f3404084e91186 0x31b44b182ef117a 0x5f4112809d05ca 0x7e40378013002a)) (q (w 0x31c46141298086 0x22d2097c4e913a6 0x10c094812f030a 0x1bc0be8225013a) (w 0x10e009801503f2 0x8dc037c6210315 0x27404090af05de 0x349c4c5858b155a))) (q (q (w 0x1c0fc80150086 0x1d47e640158026 0x4a64cd8e170087 0x4a2021c0431335) (w 0xd1200ac0150336 0x932097c8eb0c52 0x1c110849f14d2 0xab20bec8ad11de)) (q (w 0x29747ee836505d2 0x1bf41f389eb0f16 0x415c50e8ba10dfe 0x384274813521c6) (w 0x3ae2b880ea830b 0xd5c7ea85470325 0x209c05c815509d2 0x62e43688e5030a)))) (q (q (q (w 0xa1c43986ff1981 0xf3c08841f58caa 0x10542b980190a7a 0x62c1264019878e) (w 0x7d42e588ad11de 0x209c07588f10caa 0x5f404e84e9030a 0xa1c7e6808110de)) (q (w 0x1c0fc812f115a 0x2314472886d0026 0x5447188eb11de 0x54475819b0086) (w 0x5600a88eb1b36 0x2c24217840f1e09 0x712021c6a30ad2 0x203c63541118606))) (q (q (w 0xa400a80131c96 0x10c009402983f2 0x1c04660412f802a 0x1d6c09c809d030e) (w 0x138423381f911b2 0x392c4078b290a42 0x4e601480150026 0x399c1648a0d0745)) (q (w 0x4d450e4185849a 0x2742268123079e 0x61424c8505082a 0xa1c270846708f6) (w 0x203c59485210272 0x54009812f1c96 0x127440c41238052 0xb2457c8a0912aa))))) (q (q (q (q (w 0x48c38d824d1cce 0x13842908139050e 0x119c725880f1652 0xa409780150026) (w 0x48c0148d268247 0x616091858a8273 0x62e69782ef210d 0x6140c58af90395)) (q (w 0x262c04e813901c2 0x4bc01481f90246 0x2741268dec8247 0x15c456584bf0932) (w 0x48c45688c5050e 0x4c00a85690052 0x4be09188eb1b36 0x93453d81e5120d))) (q (q (w 0x1c6c00c81a709c2 0x3840fc8e4b1652 0x225c41381551b36 0x5f404e80e1034a) (w 0x18a4028808110de 0x7e4143812f11e2 0x23140098007002a 0x48c45688eb11de)) (q (w 0x1d1424841238052 0x282432a835f146e 0x162c57b81cb0e52 0x66c0c58069210e) (w 0xdc004801d01c2 0x48c02181110052 0x44470e8013002a 0x4e09180150026)))) (q (q (q (w 0x560568d390771 0x3c0a014cb010765 0x4c7de40438026 0x162dc800480d3) (w 0x3bbc684801300d2 0x1c0c21e41118026 0x1441438149132e 0x4c03490b71df6)) (q (w 0x3ed2088c0430222 0x42d43ab848f0102 0x3bf40038131026a 0x4be22386448247) (w 0x8dc04e80291f42 0xa668482ef1dfa 0x27ac3d6876f0671 0x1a1427a82228273))) (q (q (w 0x1d1c3dd83a70d0e 0x15d436686530272 0xd5c1ac835b150a 0xbbc14386a30836) (w 0x2c1209cc62710f6 0x15d423e80e109d2 0x48c5518757013a 0xa431381390262)) (q (w 0x9042c18d0905de 0x4c0cd8efd1c2a 0x1c2b886a30c5e 0x3bbc021811100d2) (w 0x252400989950026 0x21cc06640298026 0x5140a083f301ba 0x274c57c8ac90e8e))))))) (q (q (q (q (q (q (w 0xbbc69e81ff00ae 0x19540028d09050e 0x3c0c014835f00d2 0x160098eef0026) (w 0x132485b847d07ad 0x34c50f81310292 0x119c24e8c6916ee 0x1bc416b8b2909c2)) (q (w 0x29bc2808499013a 0x3c0c16b84671652 0x252403480050026 0xa600989950026) (w 0x852021c607158d 0x1b0c85a40cd9efe 0x1c1476c8f510ad6 0x151c3228ac10fa6))) (q (q (w 0x3bec2338051019a 0x4c0348f0306be 0x4c4ca8029000a 0x140098d3e800b) (w 0xa612581a0800b 0x14009819b0191 0x36d44ab894480d3 0x4460da81af0372)) (q (w 0x205409cc4690a31 0x244c08241418772 0x5044ca817d8336 0x66c03481110c46) (w 0x1a600281b50026 0x36bc31580f50209 0x4c002806911d2 0x198c0d340058336)))) (q (q (q (w 0x3a7c3498e6480d3 0x19c410581c91cfa 0x17a479288cd0bce 0xbac13d83a68223) (w 0x6161838a108283 0x190a0c5c78d0b31 0x2a8c01441a5813e 0x66c497887b106a)) (q (w 0xa42af88348053 0x6d62838cec8053 0xb9432980431c99 0x230c4388bf506be) (w 0x194c51c40438a42 0x716310887e8373 0x5620e4c9a300a1 0x138401f415983c2))) (q (q (w 0x2cdc04b882283cb 0x66c10981a30d86 0x1a0c52f8c2c83eb 0x19146de85dd0b9e) (w 0x25b43c5859b089e 0x3f340fa87010dfa 0x28cc46088bd1a4e 0x2c920fac5910426)) (q (w 0xf9c00d842703aa 0x132c2cd859708fe 0xeaa0eac97903e2 0x7ec0058fcd1bde) (w 0x1c04172872b0312 0xa1c04e8cc11bda 0x392c35641f183ea 0x84c45a85211a4e))))) (q (q (q (q (w 0x7de4d18ab483eb 0xba0ffcdbb1299 0x3f343108081151e 0x114c66387b503fe) (w 0x18840174215800e 0x138431d8b2903fe 0xf7c1ea84cb101e 0x6240fd8215079e)) (q (w 0x37b4380872b1432 0xa1c07080071982 0x7c40fb809d03ea 0x2c0f2892683e3) (w 0xb34324868283cb 0x36f432281fb0bba 0x1cac3c58d49089e 0x25e438086fd12da))) (q (q (w 0x22ac27480e11982 0x23547e6858b0426 0x7de7a088cc83eb 0x236404e858b03ea) (w 0x127c0ac41f183e2 0x2da446d4159800e 0x1cb4166828711b2 0x564067814d0f82)) (q (w 0x8ac3c083e114be 0x305466881fb0bba 0x1484270867703f2 0x53610981f1021e) (w 0x1e2c0c4821d03a9 0x1bf44b6872b1432 0x3846608b8d0e02 0x25b45a94159850e)))) (q (q (q (w 0x25e45c687010c92 0x75617980e11982 0x25420f8c2131a4d 0x24a0fac91d04a2) (w 0x18940ac8d6709d2 0x2740f881f50c42 0x262a049c5910426 0x5342df809303f2)) (q (w 0x8b445940938b16 0x164410988ab1466 0xbcc08441f1813a 0x52427480971016) (w 0x84c61a906b077e 0x3f34005410981c2 0x5340f8810903eb 0x16444e4109813a))) (q (q (w 0x7c407081091196 0x1662c8814d013a 0xe24397808b0755 0xec2cd83c50f2a) (w 0x7ec4e5844f0d52 0x334460a822b0f7e 0x43c29084e103f2 0x17b4291403b8426)) (q (w 0x2aac5d584ab0e7e 0xa1c01d408b821e 0x43c2908093029a 0x25201dc21300b2) (w 0x209404b880305e6 0x7d404580cf16e6 0x233c43488d91196 0x43c27085210076)))))) (q (q (q (q (q (w 0x16440a6821300b2 0x119c0e3403b8126 0x200461d879080b3 0x27407b88230906) (w 0x22d4459810f0236 0xe7429088ab1182 0xa1c02640938426 0x162c85781491316)) (q (w 0x462026c2ff03f2 0x13c41798af70e5e 0x225c41680ad1016 0x25607082871242) (w 0x53401d804d0125 0x2c2404a404d8336 0x30d4835815f0292 0x86c48a409581c2))) (q (q (w 0x22c215852e81ef 0x52461a80cf01a2 0x27433b83db01ee 0x53401d8093012a) (w 0x1340fb804d0336 0x204037403b8076 0x1c01d8aad00aa 0x18ec7338896809b)) (q (w 0xa1c0cc880f1f6e 0x297c2c58d270396 0x19c4109804d0b8a 0x34461a404d8076) (w 0x52431083f7102a 0xbfc02a858b1a4e 0x15601d8213009a 0xbfc69381491161)))) (q (q (q (w 0x24e404e804d0426 0x1362c5803b00aa 0x13402ac1f91781 0x18142d1403b8076) (w 0x51a01fc03f101e 0x2ab401d89a300ea 0xfe5a0803e809b 0x55428d83f51025)) (q (w 0x248c409406f84e6 0x1bc7db8c910356 0xbc310879703ca 0x2400e90af0102) (w 0x1c5568213006e 0x7e401f803b009a 0x6b47db402f809a 0x66c82e87e9015a))) (q (q (w 0x218c8218778807f 0x2400e80e109c2 0x3d4a037c149006e 0x16840c685471baa) (w 0xdc004801d00de 0x2b441240938426 0x1f8c0d981ad1006 0xbc049803e812b)) (q (w 0x1345568075012a 0x66465f403f8076 0xc7c5e540938fd2 0x16840c6813f14a6) (w 0xfc338809300de 0xbc0268075012a 0xec109819b155a 0x3f3401a8ab4805f))))) (q (q (q (q (w 0x20ea026c03b007f 0x3f4c1c585dd0202 0x35e43a9801f2096 0x297419981350466) (w 0x120439487c313d6 0x2d7c172835715ee 0xa1c02683b1075e 0x74109803701c2)) (q (w 0x76017803b0012 0x133c35d8097007d 0xec0cd801d119a 0x747a0802e803b) (w 0xbe01a8926803b 0x121a005c00b124d 0xd6328864d0942 0x3bb201dc01d1329))) (q (q (w 0xc7c18e83170d8e 0x3ef2026c3b1073a 0x2e3400182e509ca 0x7443d892f0346) (w 0xa1c04e812301a2 0x20440a490b7028a 0x7409a90b5012e 0xeac4698fb48007)) (q (w 0x5641728e890102 0x344143825b171a 0x56461780971022 0x25c003800314f2) (w 0x52431390b5216e 0xec12d800b026a 0x84c68480e7003a 0xe0058fcd003a)))) (q (q (q (w 0xe001801d1ddd 0x391485a838b0ea5 0x741d883af16be 0xc0d88003007e) (w 0x3c0a001c01d1dde 0x682001c003003a 0x99c7d0406f8266 0x741098dbd1f16)) (q (w 0x162001c00308ce 0x3bf202cc4a7011a 0xe01d801d0006 0x9045af8d790ea5) (w 0x395c5408fcd003e 0x7600380030016 0xee0418fcd0015 0x1e54581401d803a))) (q (q (w 0x884240881b013a 0xb941ab8e8110ba 0xec41d781f900aa 0x395c5408fcd1cf2) (w 0x217c42888470016 0x7601d801d0006 0x62a03ac4e9024d 0x217c321806d089e)) (q (w 0x206c00f82550a9e 0xd5c7408dff17ae 0xec45af83af1c8a 0x211c0058a811f9a) (w 0xc00e884f10a2 0xec422401d8076 0x74109803b8006 0x13840878960803b)))))))) (q (q (q (q (q (w 0x2060018a8080db 0x22a2036c06d1cd9 0x30ca041c467139e 0x80c028408d83c2) (w 0x25610680508127 0x14204bc25b047d 0x82c02840e7847a 0x1c6038805081ef)) (q (w 0x2902080c26700a1 0x96c016410984b6 0x46669d8050805b 0x368208dc25b1969) (w 0x96c6d6412784b6 0x4fe6fd80508267 0x1420a3c75300a1 0x3bcc028414d8ee2))) (q (q (w 0x57e12d8f0682b3 0x1420c5cee700a1 0x3154028419b8f4e 0x6c612d87868357) (w 0x1420d9c25b190d 0x36f402841c7a042 0x7965bd805083c3 0x1420f8c25b1341)) (q (w 0x82402841f587c2 0x7fe7d0805083ef 0x142101c25b103d 0x32c0284209854e) (w 0x82e6bc80508197 0x142106c88f00a1 0xb6c0284215853a 0x8866288050843b)))) (q (q (q (w 0x142113c48100a1 0x10e4028422b9bf2 0x17e02f8050845b 0x14203bc07700a1) (w 0x34dc028423386f6 0x14e0298050846f 0x14211cc7d900a1 0x96c01f423b8bb2)) (q (w 0x8f63b98050807f 0x14210fc21f00a1 0x444028423f8e32 0x5dc2af903280a3) (w 0x89c40d885f0fa6 0x1fec1ab830503de 0x2de14380b7075e 0xc7c7428c230729))) (q (q (w 0xec417280b710ba 0x74001884710a2 0x2de3e186868007 0x72400180710399) (w 0x1a434e4003803a 0xfc00140698bce 0xe109803b003a 0xa00ec2050101)) (q (w 0x2222001c01d1e82 0x842d0401d9492 0x16bc3264021996e 0x30a474e403b8b6a) (w 0x8428b84930772 0x168467f85f08043 0x206281867311ce 0x2382088c79b0029))))) (q (q (q (q (w 0x2ac20bbc8e315b2 0x5da0f7c98d13da 0x2be20bbc84901c2 0xe8a102c2ed01aa) (w 0x38444b42278db2 0x2144274818e8483 0x284c165418f90ba 0x5060a0870e848b)) (q (w 0x19c427e80690d3d 0x91e285810e80d3 0x25ca10bc2170b3d 0x1534689424f8906) (w 0x2bfc18c841684a3 0x163a129c4fd10e2 0x123c7da42558222 0x96e0018e1c84af))) (q (q (w 0x97631085d1124d 0xc009816b1501 0x25c44db4013932a 0x7e4425816b1502) (w 0x1eb43a2814084bf 0x1ca4504835906b6 0x5061438c05044e 0xbfc0e080f50fe1)) (q (w 0x2a0433f86ab061a 0x162c143801304be 0x21fc499899504b6 0x1a440941c18c42) (w 0x50417281c105da 0x16fc310893310fe 0x97c00b867f0d56 0x96c2c582870026)))) (q (w 0x50654082bf132a 0x296a0e0c6a303b1 0xbfc3d7819107ee 0x29c7db85810382) (w 0x2a0416281411252 0x97c00b81f91682 0x96c2c582870026 0xa0c2bf132a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1581242),(2,136352328269855),(3,1794187),(4,1761313),(5,15033966698),(7,9335174030109896605854),(8,98967590600851),(9,136355549495342),(10,8302025730651040489505),(11,14362787926),(12,4888602994180500795222758441353247),(14,67706930164300001508982817),(15,139104395567159),(16,9335174021312192692257),(19,1013431425616298014),(20,38219077793277685509157586040726487071),(22,74357498236005666428092463),(23,15033253921),(24,9150693078025170075863),(25,8486511185786645037089),(26,111838108754749273594544146),(27,12214255649),(28,1008911880318844961),(29,24831107122),(30,1121531562716274869),(31,15032770593),(32,1414163272303001611),(33,5111783787106088913445938946031648),(34,9076784491345178968170),(35,127243907022870158676254742),(38,9187487461128974622744),(39,1117019166458962054),(40,1551071833202142478047184925309772252627324895307564834842),(41,75263897281637281398374430),(42,16712081639),(43,36574286156377732552253472),(44,132506252427421),(45,344407298161287727258536014921942505545760),(46,1085473625618751534),(47,1035930730847641646),(48,36573917189986456011472951),(50,39461938150166757315176349699717342854711643226144),(51,1126006022265479214),(52,9335174024611533095065),(54,1117015863091576921),(55,1288047087694618635),(56,10671497262),(58,309521583738535054081213612064),(59,8265006123571306938401),(61,1139543211977146471),(62,299613529620346513704930959382),(64,9298280541413661483223),(65,1121528813803282651),(66,131956496031856),(67,616568497062355377069305020568),(68,102815948431406),(69,9150670555078761046166),(70,74962477695182187892129926),(71,6277843550040196747335671491891840759009088443953099540021280),(73,100616656707630),(74,127004801294382),(75,94569476735023),(76,136904298406033),(77,2028471242300489109506482273075206),(78,14362820694),(79,16846266539),(81,131956093378672),(83,29318849468124207614500886),(85,19647221536770239666298902),(86,15100780697),(87,117578587742849522454487050),(90,11806208971389616201745),(91,1945621567262883896),(93,9335183041708808675494),(96,544758000112440531846423511178),(98,1121523314097201198),(99,3209999211993493667871),(100,1035951072483721249),(101,1035927981263224878),(102,596755109130410825274748313659),(107,14351814606019314769930),(109,1139547609419407541),(114,9683563473060377976402938681204220801827647660042),(115,102815813951534),(116,130304611500078),(117,76473708761180373725192339),(119,74962477438437426713411718),(120,103674281299413228520480793),(121,7084252369418885275673),(122,1187886),(123,127005875298350),(126,1040455773435125943),(127,8080574727574888022163),(128,11476983854),(130,8892195421527541555231),(132,1126015917869916207),(133,26296534923593984225050655),(135,15503917271),(136,9187491964187235819553),(137,27506309415035393538449430),(138,1040433776624935001),(139,792357189906217221500770304032),(140,1112517216568688686),(141,9334894772294222168111),(142,15100985398),(143,5111617866868105951326601629630496),(144,116010692018355),(145,76473044579305721547710491),(146,36573216069578322816008223),(147,74357461319984127709069359),(148,123158188507169),(150,67797768039999964398932169738355474454),(151,16175136971),(153,8523413693779313475631),(156,16175079569),(158,5111707018195979049429719476076566),(159,1126003273486385198),(160,626470203692558398267119222816),(161,14942272545964605792262),(163,98967590600750),(165,93698613920545754631823398),(166,869298644482064430),(172,9224218816400669696046),(173,121510666305734),(175,75264524642109965081051183),(177,6368939089060496846576744915148846),(178,71947000835532541952055006751979995158),(181,1302574),(182,74962477695182193261224102),(183,15101231313),(184,4560672553060346798519302003057408087020535839),(185,27808651527870649867673622),(187,37222805922687972772997688385595695136),(188,8539508527291192037298493272285206),(189,74962256262186360202010711),(190,8892344059007546433567),(191,9298023790046486437952),(192,6899906541816393212058),(193,1126002723327811731),(194,1121514516997644435),(195,127243907022870158676254751),(196,11437373171306787553311),(197,986391134141112366),(198,15101264029),(199,5030631860631401515556407588683806),(202,1139547611097407641),(204,16711950493),(205,100616723832878),(206,67706487500997274711064609),(210,138004884226219),(211,14228750536),(213,75564800543959784178630702),(216,74355911599817804133482543),(217,76171514199764864320585775),(218,9298280544712934482121),(220,1121514517064523893),(221,5571313074861752188959),(223,1035927980457254935),(225,767611684168065468537604784168),(226,925731),(227,842259452384034862),(228,123158255108142),(229,16913399932),(230,9664471073),(231,337597330264126235231457091032810304815133),(232,8855301933377975492641),(234,36573253062142911714680857),(237,91819019944070),(238,94018043199622),(239,98416089710726),(240,1085481871889186862),(241,1747451636638908488),(242,1121523315976249390),(243,92918531571846),(244,95117554827398),(245,99515601338502),(246,3209985700643714891807),(247,2535526531840143661293822783258655),(248,9224214307851964858415),(250,1040455773166034990),(251,64986515114352048893673518),(252,227),(254,1040455772025577518),(255,1049465169229725742),(256,10847144907794660253702),(257,9076834012796655157295),(258,37782141889192402234900505),(260,851283145185796142),(261,127005002899502),(262,9076843046387410346030),(263,16980385945),(264,139104932905062),(265,1581239),(266,1085494518957285422),(267,1139534415280079048),(269,1085494518890578135),(270,136351992184878),(271,69822329100303200804716590),(272,1116995523334570030),(273,277330306866150144393750085666),(274,69823804979440135120101435),(275,215421214094086426220741001247),(277,842267148361449518),(278,1139548705978105902),(281,132504104689710),(283,102266125467694),(284,711654507393957921),(285,127558852468782),(286,1121498574078943278),(287,1080944184179687470),(288,309511306134885213076501815325),(289,1139534415615680711),(290,1544765462204956694),(291,136904701567129),(293,47688082829932397421023843468236267546),(294,1116998272919207993),(295,3357699273069317849119),(296,5050916748228279694517825171841056),(297,9187564043224837619865),(298,9187491964187234910241),(299,8486488680436448968838),(300,16980517069),(301,16107651136),(302,67704310519439662506237984),(303,72544072540949461999173678),(311,41210611604507597074156980532410581022),(312,5111781306087448420074736876699680),(319,1751918947952836614),(324,2150187987074937018954758542868512),(330,100067639189650),(332,136905372737756),(337,1302635),(340,14351832620417824284678),(343,4611978784842451247129),(346,1139548159443673269),(352,309504657079788835163043348512),(354,1080963976730959895),(359,1116998273120755879),(360,1121499123901980838),(363,139103657795805),(364,37783396411922746649837600),(366,143617366974359995321851920390),(368,74357534931311790071791766),(376,64470093344386203849759068954793607185),(383,16107913306),(385,1085494518890602715),(388,19647258430245742634549270),(389,12987070831177367224352),(391,1139537714419048656),(400,4612231001816558919705),(403,15638151369),(411,9335178537559492665549),(418,127005874454574),(440,2515266397298923014271456770277404),(441,105557411610654),(456,9335178533708450144413),(475,1008892088638775327),(476,864778000075456545),(478,1121528813870399654),(482,98967590600871),(485,76170591286023999340290080),(486,119311441690777),(488,131953476337832),(491,1139534415481421978),(509,139105067204698),(510,1139547611097399479),(514,1139544860908806301),(517,9113777059784046600400),(520,12765628834200420605963),(523,9187564043223227007144),(525,36572404390320531703070746),(527,136905372786903),(528,8486497689285173051592),(529,7084391982655930638369),(538,76473708756653132450529452),(539,14832738439),(546,8117553796213345149082),(555,1139547611097391308),(556,123709756498077),(560,29622040279825436851494950),(566,9335174030110903509197),(568,67706930105748257946779681),(569,9187564043225508806808),(571,1693481561385541688),(572,8855139796089506619408),(573,1135012671697158205),(578,36574286124867380446691360),(585,136904298930380),(588,123709622419609),(590,124528251687765581851271193),(598,136905372631244),(601,1085495068377948360),(602,9335174032859615469777),(604,74961924036115215426863238),(607,1085491220020125900),(610,11584848044704326213661),(611,136903762043084),(614,4543799551110257259754182165364767),(617,14832836817),(618,121510733349021),(631,435601975798364899486815421310841001345046),(633,12765709898994048802842),(638,136903761952921),(646,19647258443769187041280026),(647,1040451375119646866),(654,12618009843414642122777),(656,14564114486),(676,72846304000421596683501674),(683,1013430326775996573),(704,139103053611165),(706,5111721883152100232445456947511441),(707,9335174030106943537182),(709,16107651130),(711,864778000343089185),(714,9298280537012527620276),(736,58035339135439730027274273),(737,37783396411920545747304477),(778,1121528812595183789),(780,1080994216388550838),(783,138554371711148),(796,864770300876505137),(797,15101296793),(813,9731891246),(821,138555110105268),(839,9224358440085692678298),(840,36573585103551081893584918),(845,1138734),(860,9261369030620590309532),(862,98968060395688),(864,8892366589104003539078),(865,1288061931168718877),(877,14315123789751604543522),(880,15089887040847405711394),(885,1860019085455581206),(892,136902151200949),(894,3383583),(897,3514655),(898,3547423),(901,8855279414832968810608),(904,16980558011),(905,3186983),(909,132506251927705),(919,3547447),(922,3383611),(924,123709890978001),(927,16174973137),(928,986399381686542483),(929,711649014735487006),(934,3547457),(935,37783396371375504784556064),(938,103371201177208931308200006),(939,1139531116342124698),(948,9150598490337226391704),(949,8264983604474263158880),(950,3187027),(954,29319845736440270485192726),(955,3514711),(957,1080944184179867760),(958,3383643),(961,8486511197880870289497),(971,80273610948714),(975,1035951624051933389),(980,15101173958),(982,3416435),(986,123709756637337),(987,1112491924579934355),(991,1085494518420791504),(994,98967590625448),(998,76171477306276165937889480),(999,4464634533428104454169),(1002,3383667),(1006,132505782583494),(1007,3394610784962370650134),(1031,123709890977992),(1056,1139544860841803964),(1061,1080990919330291865),(1066,9187514496482983674060),(1072,1085491219483164841),(1077,837749804301860922),(1080,1121528813870317752),(1086,11806208973589243494429),(1088,16175046861),(1092,1008911880117420065),(1100,14631510217),(1101,136903829151945),(1104,3357703786013250543641),(1105,16980582625),(1106,9187564042676491477209),(1108,75264524637605818181222600),(1117,9298280541963484373192),(1139,136904298914000),(1156,26599578080275080573018137),(1163,132506252435609),(1180,136904701649111),(1188,16913318012),(1196,1126003273486229651),(1206,3449209),(1214,1108013067185471623),(1216,16175046873),(1217,1589820698388586525),(1221,1117024664487215319),(1226,1966310),(1227,1288079525166710815),(1228,10551974509357860085791),(1229,1008911880251637793),(1235,972895731307700371),(1236,1288082823433150489),(1240,9298276038363789598892),(1246,2398346971950310744086),(1247,227051298873366),(1248,1540281106246066246),(1249,1139537714419007696),(1252,1139513522008596634),(1257,37783396371375504717447200),(1259,3514721),(1261,1008911880251703329),(1263,37783211917457661534396445),(1264,19647110851797799735123990),(1265,436899197002965021),(1266,309520072027714081350872203293),(1267,707150362641645626),(1269,3416379),(1271,37783211917454912755327005),(1281,139102919434394),(1282,1126036261721260214),(1284,3383607),(1285,36574286084320138514333728),(1292,3449175),(1299,7896026205551691227270),(1305,9150593984536427307062),(1307,3416445),(1313,1139548160853123260),(1316,87421711753363),(1317,102815008759955),(1318,106115422945453),(1321,711654513233231905),(1323,3394610782210772688922),(1326,1414163272303042586),(1327,16980558043),(1329,963853891262038105),(1331,3416411),(1333,1558296054712688666),(1334,8265006121920630620221),(1341,1112509519048122522),(1343,10604126238),(1344,16107421726),(1347,9261130318940826394688),(1348,12482723887),(1355,8265123215508995563547),(1358,1035948325181456589),(1364,9076640358562769608851),(1368,94905288935630121780789279),(1369,15033172015),(1371,1135030266030686301),(1376,1711436585998450748),(1378,37783396389389902958297117),(1379,37783211994006760236449824),(1380,37783211921949166198521888),(1386,138554371571884),(1395,1135043456143368222),(1396,55616786497414924738887814),(1398,1116998267818156087),(1399,1666400589724663858),(1401,990912328974688403),(1402,4990044759108075033841701747089430),(1403,1396148323836420118),(1404,37781330205429911982964758),(1408,132505581207753),(1409,106390084357094681826557981),(1410,344407298161287724538416036308078697906198),(1411,7084369466306188484638),(1412,16980517089),(1419,990912328639144083),(1425,37782510941168016761815071),(1428,132506252443864),(1434,1139513522277163178),(1435,963870386419859479),(1440,136904701657289),(1445,1116998273120706712),(1446,132506654949577),(1448,16510574779),(1451,75264709168105197135397064),(1455,1581237),(1456,9298280544712330510548),(1458,1117016417008984216),(1464,29319808829440772280672285),(1471,37781330205426611837419537),(1477,170976205856790),(1478,2066283061724913590294),(1479,11806479192865420607517),(1481,136905372786896),(1486,138554371571901),(1491,86441553801710807428620317),(1492,9150666047630171045977),(1493,127008023134358),(1498,864778000343892001),(1502,1085494518957400233),(1504,136905372786914),(1509,76171514222277364228300984),(1513,8892366595151988703432),(1517,1135044010798751913),(1518,139104932995288),(1519,1035945575999684808),(1520,1121520017039089872),(1521,10551929453568162258970),(1522,130307229155533),(1526,26296165943667166837727254),(1527,119860727742662),(1528,63144820787425168969048615455581233184),(1529,135255434215559),(1530,1121530463808970968),(1532,16779255991),(1533,702645114417717281),(1538,11437373169657520209951),(1540,120407194837142),(1544,9224241334399142174874),(1546,127008761372838),(1548,36574286124867380379582496),(1551,123617277192009961460531234),(1559,139104932995265),(1563,1932094273827299398),(1569,16779256039),(1575,9335174030110031003856),(1582,16779108535),(1585,127008022683795),(1591,12953542829),(1596,9335178537559157080276),(1598,8043465012764586795031),(1610,9297978754048064987190),(1611,13652184952591946137650),(1613,12214255663),(1618,1116992771535577142),(1620,11806479223652350337056),(1624,114859759342597481028821024),(1625,1108012517094400166),(1629,9224214310052061986962),(1630,916150590515489564037988368414),(1632,1288077325875019807),(1635,1126023616599343309),(1640,127558852821207),(1642,5050916748228279694518374927663136),(1644,9335178535360469369037),(1646,1040433780786192519),(1654,9298280544712934490313),(1655,11806479192865622130720),(1658,11806479192865622065184),(1662,9224218816401273946282),(1664,16779256023),(1665,9076640358011872919699),(1667,1126002723327918234),(1668,15436529718),(1673,5050916748228279694518374927654944),(1682,9150449851754554531870),(1683,16107618358),(1684,1044962122311065646),(1690,29319808829438021958082586),(1695,15436611648),(1699,238046415151126),(1703,74357055460098656435388566),(1706,100059182383134),(1707,12953395353),(1709,76473782548150619974631605),(1715,9150593986729276547159),(1716,1112516116586635318),(1719,9113741025488462733480),(1726,66498447057536491931697290),(1729,1288079523354763293),(1732,711654512695975969),(1734,9297870667657008095262),(1736,5050929127934261315144297748938774),(1740,98416425255046),(1745,1396148323836420134),(1746,26297162157928486757777430),(1759,986391685037899935),(1764,963870386017198219),(1772,1049465171377447046),(1791,810742502202261534),(1796,138554640236716),(1801,87420973400111),(1804,8264857502583775559738),(1806,16107700288),(1808,139103724593335),(1811,9187519004480523149459),(1814,56826413423925238221193367),(1816,9335151511560124850348),(1817,1499271),(1819,1135030815786868892),(1820,16711688361),(1829,132506655137993),(1830,136905372827879),(1831,916151800548384049512738865168),(1833,1121523866068074662),(1834,136905372598441),(1835,15436333086),(1839,10603585566),(1840,9335174027362191507637),(1841,69521389070624137638641798),(1842,9335151509361906786461),(1851,1008889886528970839),(1854,9076635854963142459558),(1859,1116994970222682142),(1860,138555177181353),(1870,864778000343957537),(1873,9298276038363789492392),(1876,1108012517094465702),(1877,100615985537171),(1880,74962477695182193261084838),(1886,1121523862846480534),(1896,75264635128894884081246356),(1899,6899906537418346700947),(1908,1139513522210095258),(1911,15436873824),(1912,98967590600810),(1915,80273610948655),(1917,1884207),(1919,277330306866190676790396420130),(1921,15436562490),(1932,1085497817425354950),(1935,1008911879848984609),(1942,132505111339181),(1944,1008911880251736097),(1947,1035926881885814886),(1948,16643981359),(1950,11437373169657520111647),(1952,1974497),(1956,968367938397724810),(1957,16107962464),(1959,4612122900030191558685),(1960,9150670556178675351720),(1963,1107989424464371878),(1975,1121530463808970936),(1985,136905372786913),(1988,235847391895578),(1989,16175136993),(1990,4611951758295341195293),(2001,15436791894),(2004,11806461178467179749408),(2010,126453636219014),(2011,16107405340),(2012,16912449583),(2014,16644882552),(2015,1105966),(2017,93468891430958),(2018,11409866798),(2021,11806208971389213605905),(2023,10200932376),(2027,12765709898994048819229),(2034,12885426223),(2036,37782510941183411803652118),(2047,1139543211708735677),(2048,9076626847211648532614),(2053,299610809352780439751368302624),(2057,29319808829440770737152026),(2075,138554640236733),(2076,1135026959979126877),(2100,1966127),(2103,8486367051903113371681),(2110,1008923974476578905),(2111,194065950040086),(2121,12953542813),(2124,16980123835),(2134,842273747645841542),(2135,16644964472),(2136,127005942538286),(2138,15436316700),(2139,15436824666),(2149,71636972226331059042861204),(2157,37783396384898398025883670),(2167,136904701575337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521488 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44e17680d50225 0x4c451816b0281 0x1dc00e8f1e8283 0x847a5401d80e2) (w 0xc5408005037a 0x8612d814102d6 0x1e54085812d0795 0x249c0b281710ef2)) (q (w 0xb9c0e286211266 0x1de143835f044e 0x42e00380a3047d 0x1dc0a0c0ad1025) (w 0x3edc17f810b0c42 0x5c162824103de 0xafc540825f055e 0xa1c01081cb132a))) (q (q (w 0x5ac0018e1d0b16 0x24a40b581d08043 0x1203bc02f0c42 0xc03b8a8104aa) (w 0x1252010c02102d6 0x1d5c0c984b10172 0x41a401041658aea 0x76001801c8043)) (q (w 0x18a4001800506e5 0x211a0b8c00311d6 0x646001800502d6 0x9fc34483ef03c5) (w 0x129409d896d00b6 0x1d2407185470aba 0x2ac805841b1416 0x3ac40d835d10fa)))) (q (q (q (w 0x1c7df87430122 0x20fc69280210d46 0x89400b811510a6 0x1442e817103f2) (w 0x16e15f81910006 0x37fc32284630721 0x8dc36a82150b9e 0x140fc8021003e)) (q (w 0xd6c11140918006 0xccc1d3868907ce 0x1d143dc87550b36 0x18043bb89d713d6) (w 0xa6c39687291412 0x7ec6ff814b08c2 0x18bc048822d042a 0x34941438021003e))) (q (q (w 0x45442c8627107e 0x5c40fc8225002e 0x213c15f819110ba 0xc0028e5700b6) (w 0x16c42781cf1036 0x89400b80f51336 0xafc428885d1cae 0x7e40b88003000a)) (q (w 0x127202dc16b0322 0x12643fd8b370dd6 0x270c27086430c22 0x5c472b8467044a) (w 0x16c0c881f90042 0x1442e82bf1a4a 0x397a02dc16b0006 0x24602d8003000a))))) (q (q (q (q (w 0xd5c48d815102c9 0x35480582891026 0x1f40308225002e 0x2bb443f82bf03f2) (w 0x1842cb407d929a 0x20dc43e874b13ae 0x2bb44a6811500fa 0x18a43158ab311aa)) (q (w 0x16c0b880031df6 0x2c2402d803f0122 0x131c239405b8042 0x1844877822900d2) (w 0x17847298e4d02be 0x368c1728f6e80d3 0x394c20b81fb0cca 0x178400f81f903ca))) (q (q (w 0x5c285881280fb 0xafc57b8c0501a2 0x48c85b4091850e 0x31c0d08999002e) (w 0x34fc048872d0e06 0x189c5ee8f030006 0xafc010805b0422 0x2440b585868123)) (q (w 0x8402d8efb003e 0xbb40ca88128123 0x3bbc3138bdd0122 0x840018d3f0422) (w 0x91428e409180b6 0x2ae466880301aa 0x24243968c371015 0x131c00b80ab00fa)))) (q (q (q (w 0x21042598e610c22 0x13841fc82e50632 0x199401e8bf51ede 0x8340fd83cf082e) (w 0x7e472980690ba6 0x1784338801f057e 0x24401ec02100b6 0x5c089881280fb)) (q (w 0x22942818517216e 0x3c0c313807b09c2 0xafc0018d3f0422 0x1ee03e805b0042) (w 0x11b42498253010d 0x1f403d86710bc2 0x8400f82bf0006 0x189c108407b80b6))) (q (q (w 0x1ee03d805b005e 0x8403d82d70531 0x2c2401e405b80b6 0x336201ec02100b6) (w 0x395a02dc3c10966 0xc002807b82d6 0x353a043cefb00fb 0x4c4003825709aa)) (q (w 0x42dc33981b51f7e 0x2ac400b8a5d216a 0x395c0df8735098a 0x2be40b58745019e) (w 0x3bec01082bf19de 0x34fc01e894906be 0x21c78182870006 0x138433980448123)))))) (q (q (q (q (q (w 0xb341788017019e 0x282405790b70312 0x1d140a281490dfa 0xd7c15f8cf50a1a) (w 0x11643f8933050e 0x39439d81451f11 0xb0c4df40ab82c6 0x2ac67a80450e8a)) (q (w 0x3bec499887f0fe2 0x1ac40dc8016808b 0x1cd438187c91982 0x17dc30083330e76) (w 0x132a055c287057e 0x2c8c01a812d00ca 0x6c3d68a190f16 0x1c0437e87050002))) (q (q (w 0x1db40d182010dfe 0x636d86e10e26 0xd7c11a82750581 0xa1c16180008037) (w 0x3741548b7e8003 0xd45c582cc806b 0x2ac00d86db0002 0x21ec49788110fde)) (q (w 0xd7c77d80450c4e 0xbb417382e5050e 0x3d4048807b05d6 0x34fc77d8f03010e) (w 0xf400189491dde 0x734038906e8003 0xbc01f8eef0c4e 0x2fc2000c0030002)))) (q (q (q (w 0x19cc2818be10a8e 0x1cd400b87450f92 0x1ec15f8ab103de 0x25240438083216e) (w 0x3bec0018d3f007a 0x42338f03050e 0x41472b40018042 0x3bec07a800102d6)) (q (w 0x32a000c0210006 0x12b200dce55034a 0x2ed201ac73f153a 0x7e40d940458e36) (w 0x2354151884680cb 0x217a038c003000a 0x11dc2ea407b82d6 0x368c19981fb1d0e))) (q (q (w 0x1d24504873512da 0x140008cef0e8a 0xd7c14381f90006 0x2460b58d24810f) (w 0x415f8677010e 0x26a043c003000a 0x2bbc563842d09da 0x3a1c32a8ac113a6)) (q (w 0xccc020803b03a6 0x1f5451b8da314ba 0x1d1c0718a090e6a 0x146778af90e8a) (w 0x2441af82870006 0xafc03d8087002e 0x5c40018005007a 0x4544e9403b80e2))))) (q (q (q (q (w 0x2acc4a7894d15da 0x5c4038803b0c52 0xee000803d0006 0x4a2020c0f51335) (w 0xec01f801d803a 0xee0108f410006 0x369423e84450c89 0xf3c45d882702aa)) (q (w 0x3d3c00381fb03b6 0xef45f985d31682 0x19c40fc828702ee 0x38447188f10bc2) (w 0xafc20f80171092 0x1ee04a897c80e3 0xf400180711189 0x1c600080210076))) (q (q (w 0x1914043c48d0889 0x279c4358019095a 0x107c00b8525000e 0x178433885d3057e) (w 0xf40fc8b411176 0x6600080210076 0x120c3ef85ff1b21 0x4f446584e10a9a)) (q (w 0x233442380e10032 0x5c01e88d511b6 0xef40fd82bf083e 0x19c40fc85d3079e) (w 0x84000803b0bc2 0x382481b90ca8033 0x2fd45b084bd1c9a 0x2f8c265813109c2)))) (q (q (q (w 0x62439687030eee 0xf3c1de81fb01c2 0x178433881f90ba6 0x554043873e8123) (w 0x94442780070e86 0x64048885110be 0x1c403d841f002e 0x22ec2f086710ba6)) (q (w 0xec0fc8b931682 0xafc010803d0002 0x20942af8cd48033 0x401088db119a) (w 0xc01e847b0076 0x20f407080a680f7 0x21c2043c92d10be 0x89c3fc82e509fa))) (q (q (w 0x157c68940918482 0x81404888511036 0x11ec03d8287010e 0xc5c9845d0032) (w 0xec20f8017007a 0x1c415f80010042 0x5ac4cd401982d6 0x19400c800301ea)) (q (w 0x8401d803d057e 0x7e41de40198002 0x47c1803a807b 0x349c000c0190042) (w 0x3a47328fb68033 0x295c028854f028e 0x1a4c11e83450292 0x19c411d80f71cfa))))))) (q (q (q (q (q (q (w 0x120c06d858b1502 0x30541fd80bb013a 0x4c0fc8c5d1682 0x864ca801901ee) (w 0x18e440980d31379 0x42c0e5862106be 0x87c1898c5d0d52 0x3d434d8a810b16)) (q (w 0x840fc8c15013a 0x6471980f7068a 0x5ac00989950006 0xee00180408043) (w 0x76001801d0041 0x140c44d84b5042d 0x68c4cb8c7c8043 0x19634b85a480a3))) (q (q (w 0x34a434d8449043e 0x647df81f903fa 0x4e4ca801d0026 0x10a00cc0011a11) (w 0x355200ec52117ba 0x22b4009801d000a 0x6400088ab0006 0x131c4d381a68033)) (q (w 0x395a00ec675036a 0x3bba021c003000a 0x1c637e878b0b36 0x113c03880511cad) (w 0x115c42a84fd013a 0x3c0c270867514be 0x10c0098003001e 0x14600982590032)))) (q (q (q (w 0x1442338021189d 0x10c33a801314be 0x3efc7da40218032 0x2fe401086a9000e) (w 0x302028c0190086 0x1ee1e1815509aa 0x189c0eb89330495 0x4d42af86c31f1a)) (q (w 0x34fc77790b50052 0x3c0c72b80031292 0xa600384ad00f6 0xd430a81850021) (w 0x14401483c708ba 0x84354823d01ea 0x64009804317f2 0x2fe401086a90106))) (q (q (w 0x5ac00c80130086 0x3dc0f080128043 0x8400c81fd0892 0x9c2d1401983f2) (w 0x32cc0b584490076 0x19e407b81f903fa 0xdc001800500fa 0x322010c0010032)) (q (w 0x84001816b04aa 0x3dc01e40278032 0xdc0098021004e 0x3bec009c0010032) (w 0x1472f80128033 0x18a400940058006 0x4a010c001117a 0xc7f24027a0d2))))) (q (q (q (q (w 0x302441b40298026 0x1e5c4a780f90b86 0x45452f862911aa 0x6466e86790026) (w 0x3ce40038021000a 0x40c045403b8026 0x1e475580ee807b 0x274144854f106e)) (q (w 0x337433c85bf007a 0x840138115000a 0xec48d887f0032 0x4c79c80130c52) (w 0x4a01dc0131566 0x3347dc403d9512 0x119c0098a5f0606 0xf401480190cf2))) (q (q (w 0xf601d8021004e 0x246c40980f11381 0xf1c5f783cf0c52 0x226410d809d0a3e) (w 0x1aa410789c309c2 0x119c36a8029007a 0x19e401d8013004e 0x4c79c80190042)) (q (w 0x3aac03c84b88027 0x1aa2010c07f0072 0x392c36a85a3101e 0x8401384671612) (w 0x1400980370cf2 0x600080030032 0x229445483fd19d9 0x62001c4670cea)))) (q (q (q (w 0x401381f91782 0x2fec07988048003 0x4e1978000800b 0x13200cc0f51b11) (w 0xa3c0004021836e 0xa61ba8000804f 0x201bc37f0001 0x5a4000403986fa)) (q (w 0xf60b380008077 0x2021c1610001 0x55c000404d8686 0x1ee0a7800080a3) (w 0x203ec3490001 0xde4000408382ba 0x2460a98000810f 0x204ac3510001))) (q (q (w 0x1a94000409b869e 0x29e1c28000813b 0x2055c3550001 0x1a9c00040af8696) (w 0x3061a080008177 0x2044c0890001 0xddc00040c781ce 0x32e14880008193)) (q (w 0x2066c33b0001 0xe0c00040d1867a 0x36e1c0800081a7 0x2071c33f0001) (w 0x2a1c00040e59552 0x3a63db800081cf 0x2075ca4b0001 0x31bc00040ef8e22)))))) (q (q (q (q (q (w 0x3ce084800081e3 0x2084cb170001 0x36fc000410b8236 0x4560098e188227) (w 0x208dc13f0001 0x340c00041239c5a 0x4b652680008253 0x209ac1810001)) (q (w 0x1d04000413b829a 0x4fe21a8000827b 0x20a2cee90001 0x56400041499c62) (w 0x5360c580008297 0x20a7c01306e1 0x6ac00041518ed6 0x5562e0800082a7))) (q (q (w 0x20abc1c70001 0x7c40004117822e 0x576710800082b3 0x20afccfd0001) (w 0x3b5c000416196a2 0x596104800082c7 0x20b3cc110001 0x256400041698e16)) (q (w 0x19e033800082e3 0x20bbc6190001 0xb44000418195e6 0x62e65d80008313) (w 0x20c8cb350001 0x1014000419388b2 0x17602e8000832b 0xb720d1c2e10001)))) (q (q (q (w 0x426400041a58026 0x6d637c80008357 0x20dbcd070001 0x88400041b9843a) (w 0x6fe2118000837b 0x20e0c22b0001 0x155c000405f80be 0x71e8498000838b)) (q (w 0x14a0e6c2330001 0x42b400040138026 0x60e0c1800080a7 0x62000c9c90001) (w 0x840e4401982ea 0x24c0c440138026 0x3ffc0c040218622 0x3e8a049c0ef0cfa))) (q (q (w 0x2b2427485470302 0x252417786550e9e 0x24c6848d3f1f7a 0xd5c4ca81c1039a) (w 0x3bbc7df80bb0136 0x5d67df81dc8127 0x24e0638093007a 0x28144c0844b09b1)) (q (w 0x3664058813d0212 0x31c4ca80bb0382 0x24e7df8093019a 0x2c42a281ff025d) (w 0x2c605d818b0156 0x24e4ca8093029a 0xbc0e686270065 0x12b2019c9950126))))) (q (q (q (q (w 0x30bc501800f14f6 0x1a3a007c0bb0daa 0x2b5405d8643088e 0x3c01a83c3078e) (w 0xcc05d8d0100be 0x1c0ba400f932a 0x5340078033807a 0x4c4cd400f801e)) (q (w 0xd6719804e8027 0x3e00780bb17f2 0x13e18a831b0f89 0x65a049c1cd1329) (w 0x1c146c188370b02 0x42409881a08213 0x1c141ab8813017a 0x3740a181a08213))) (q (q (w 0xbbc0e182c90e2a 0x67a06ec72f0e0a 0x1b6c098806f01ae 0xa0414180b3029e) (w 0x1fbc05e827901ba 0x189c43d892f1022 0x5c412486ab0212 0x26a4382809d06ae)) (q (w 0x189c036406f8e0a 0x12ec09580b39026 0x8c434286530d9a 0x19142ee8f51045e) (w 0x165c22784e109ee 0x65a05ec09d0b32 0x1b3485a84bd02ae 0x2f605e85470a9e)))) (q (q (q (w 0x122c03787950f86 0x7045808171034e 0x290c7df841d00c6 0x2747d483a706ae) (w 0x360c85a406f85de 0x2f40d340a7814e 0x107403181711602 0x2747df8a430382)) (q (w 0x1bf44b689d7014e 0x1bc3a287490e96 0x3d434d8d3f05de 0x42dc077867d00be) (w 0x29c08d40639f7a 0xbbc08b87450dfa 0x42dc03181bd1a7e 0x3c72b8d09013a))) (q (q (w 0x42d2031c9950126 0x113c03890b7174e 0x16c00b819510aa 0x2264345868d0966) (w 0x2f7433984e10a42 0x3bba037c09d0b0e 0x3c077806f00c6 0x4aa031c99500be)) (q (w 0x26c40e082310172 0x3d247df8e091d46 0x17c0ff8e0880df 0x13dc059806f00e3) (w 0x121485a8fa309c2 0x34fc1778ac51832 0x252402e86550a9a 0x1a6c02f8fbd216e)))))))) (q (q (q (q (q (q (q (w 0x34240078063132a 0x1b546b7844c80df 0x190c00d8ad50866 0x6e72a805f1c12) (w 0x60c7d186d309b9 0x351c85a8cc1019e 0x11243ca89e30e0a 0x6c7da844f0b32)) (q (w 0x1a6c7448fbf028e 0x25242a6805f1a12 0x59485a4093a16e 0x199c06182bd13c6) (w 0x3ed4013844f0e7e 0x3a247df81470036 0x29e85b869b00be 0x382405386970125))) (q (q (w 0x26540378e5700be 0x17e777800f00c6 0x3d402f81cd1335 0xd601a805f932a) (w 0x18e028809103d5 0x102037c67501dd 0x117430a40938426 0x7477880a7878e)) (q (w 0x2ce0378021030a 0x2cc05cc69b1f69 0xc1c0c440b39c66 0x8404481010f8a) (w 0x58c09a8ef0817b 0x4c409b90b5017a 0x120c34d8a570f2e 0x246c81c80b3121a)))) (q (q (q (w 0x1bc719802110b2 0x17c01a8093132a 0x38cc05c40b3801e 0x740538f368173) (w 0x8431380b9030a 0x194200ec99500de 0x104429481a50bfe 0x28dc06c80df1962)) (q (w 0x41fc3a6877d0faa 0x120c3ca878b0f1a 0x1a6c07290008043 0x8418587830626) (w 0x189c7d1854d10f6 0x395c85b89491a7e 0x84c15f80b3003a 0x24c0378e330cea))) (q (q (w 0x3bbc007805f006a 0x44069814a801f 0x6fc08a401d813a 0x3e0b5800e806b) (w 0x1ce430f86431329 0x3c247818107ae 0x2ec0e08a050112 0x17c058899480bf)) (q (w 0x33409f405f9f7e 0x12fc1218bee8127 0x29e04e8467066e 0x17c36a867d132a) (w 0x2f92058c00f013a 0x27c56a86d50816 0x3efc70486431bb2 0x17c4ca84670fba))))) (q (q (q (q (w 0x2c60588089001e 0x3c07780a70cf9 0x2c4038c99500e2 0x22043e6405f80be) (w 0x1f7420583d31652 0x3efc0e0803d014e 0x265436a84670cfa 0x29e02f807d001e)) (q (w 0x1c202fc05f029a 0x57a02fc05f014e 0x2e3c40d40718da6 0x2174583884910be) (w 0x1f146ab8a52814f 0x2b42ce87688163 0x560048015031a 0x11609c80450771))) (q (q (w 0x2240da8e390f89 0x2e66c688488167 0x124c346868b00b5 0x17c0778bdd013a) (w 0x191202dc995001e 0x1912061c421064e 0x119c0618b290d1a 0x2f7c21b841c8187)) (q (w 0x119c6768b291cc6 0x16c00d40c38186 0x2654007846700be 0xf5c2468c788037) (w 0x218202dc0bb0ad2 0xf5c01b801d091a 0x745ce8642803b 0x19ec055879f0382)))) (q (q (q (w 0x1c0b0815300a6 0x119c00d8e330176 0x4040fb401d801e 0x6c71980c700a6) (w 0x1f7400d8e330d82 0x191202fc00f08ce 0x17c0cd80d39ea2 0x3c233801b003a)) (q (w 0x3c23388e6803b 0x30c2898bd281af 0x6c007800300de 0x74001c0d70d36) (w 0x393c3f3401d932a 0xf471981c08187 0x265402f801b003a 0x3ed401e80d280bf))) (q (q (w 0x7471984670092 0x3c4ca805f0336 0xe4ca80030036 0x974310800b1c39) (w 0x262c00b8d27215e 0xba007c1f90006 0x3e051800f0c42 0xbfc0e5817b1fd1)) (q (w 0x5c0d581c9058a 0x72a00dc1f91316 0x1dd47db854d0002 0x9744948ba916e2) (w 0x42bc16282ff1c3a 0x5c00d818f1a4e 0x3eda00dc1f91316 0x1dc0e48019038e)))))) (q (q (q (q (q (w 0x3e001800f0036 0x188453181d51025 0x1ed469381b914fe 0x262c00b80bb198e) (w 0x3c001808503f2 0xeb401487c48033 0xc84409804f1aae 0xbfc31081cb0906)) (q (w 0x6ac00c8d27215e 0xc4c580170112 0x66007808503f2 0x1954563863100ad) (w 0x387485781cb05de 0xd5c0bb805b1a4e 0x262c05d809b198e 0x6e04281f90006))) (q (q (w 0x38745d38fa9123d 0x2e9c470401d9a4e 0x2e9c490402f915a 0x74017836f1186) (w 0xc2200ecfb7014e 0x26c7db8357026e 0x3eda000c09d0002 0x19544f790db0282)) (q (w 0xbbc24180010396 0xb1417f8e1d0c42 0x6c69390af1502 0xc4c580170032) (w 0x6007808503f2 0x26c0b380290161 0x3041d740198112 0x163a00cc0f50032)))) (q (q (q (w 0x3d46be401b8326 0x8e42b581c5014a 0x262c05d8cc71c3a 0x163a017c1f90006) (w 0x640178049802a 0x6063800f0002 0x4007cfbf0381 0xa406483c48003)) (q (w 0x282479e8a808033 0x3ea417780170e8a 0x3ac40fd81bd0062 0xe41e2402f8416) (w 0x3874017823901b6 0x82c6938eb10032 0x2bc36981f906ae 0x600180010156))) (q (q (w 0xbe00080cd075d 0xc617f824f1a4d 0x400780270125 0x351c05b405b8112) (w 0x97417786551752 0x42bc1628e1d0396 0x262c00b818f1a4e 0x1e7464b405f83f2)) (q (w 0x89c6a38c1f0f66 0xbbc32a887f1266 0xb1470e81cb0c42 0x21469390af1502) (w 0x1f1410c805b00be 0x262c0078017004e 0x22414080030b7e 0x3e0fc802f0002))))) (q (q (q (q (w 0x10400dc01b0091 0x42007c02f001e 0x82c0db818b00ce 0x3fa417f402f8006) (w 0x12627482c50396 0x3c01780d1075d 0x5e4380402f8002 0x349c0928e1c80b7)) (q (w 0x2541ab805f9502 0x1a6c0464067837a 0x97445a40938006 0x13ba051c8e31252) (w 0x30c70e80ad04fa 0x1c0c3d68745003a 0xb3439687291412 0x2a0402480a301c2))) (q (q (w 0x4740fc898b002e 0x3d402480a3010a 0xb3c04980270cd6 0x2ec1058eb103f6) (w 0x5c03386d3013a 0xc7df81bd1316 0xbc00780010502 0x6dc35e400183f2)) (q (w 0x1da007c09d0322 0x6000802f0036 0x1e2c581401d839a 0x1bf4478882711c6) (w 0x15a017ccc1024a 0x6e4017884915ce 0xbe1ab90370bba 0x23c4471817f05b1)))) (q (q (q (w 0x1f140c1802e8093 0x9c404481f9042a 0x7e410a87c50306 0xbe00b83570112) (w 0xc2202bc1011829 0x12408f82ef152e 0xba024c0e1156e 0x2e72017c1f900ae)) (q (w 0x3e2c32185cd1e32 0xbc033c6d508ce 0x3efc0e0801d0136 0xc10a87c5028a) (w 0xbe044800103f2 0x27c32181011d51 0x7e401786d300ef 0x70401380030002))) (q (q (w 0xc10a87c51f7e 0xbe0fc80890002 0x1060e680450081 0x2aa017c001005e) (w 0x2bd2007c09d001e 0x22c1e680cf049a 0x148400c846708ba 0x43c60a87bf09c2)) (q (w 0x7e410581bd07b6 0x12413840198006 0x15540b94049802e 0x23c441388e101ce) (w 0x38409280858176 0x208c65289de8127 0x24c45688c31166 0x279440d40938176))))))) (q (q (q (q (q (q (w 0x3494427885f15ce 0x24c0de409b9092 0x6400b81650136 0x1b4c05d83570276) (w 0x82c00780ab015e 0x6601780030002 0x1af42a284471e59 0x2ec04a81b70242)) (q (w 0x46481b409f8416 0x82c00780950daa 0x119c6cc808a812b 0xc0fa87bf0d36) (w 0xbc00c809f03f2 0x1a42045c0030002 0x22b447180e701c2 0x29617781ec8147))) (q (q (w 0x22d4185854d0041 0x230c45980219466 0x28c0528865117a 0x9340f640a3802e) (w 0x7ec051871b023a 0x28e0de80171f8a 0x864328021002d 0x23a052c69b03d5)) (q (w 0x1a14428836d1dfe 0x32a47d483a71f96 0x1fec3a687b90e36 0x32f43e787b30faa) (w 0x213c42f8ae70fb6 0x214c42288491a4a 0xc2df80a3107e 0x6f400b82810c5e)))) (q (q (q (w 0x384042408f81ea 0xbbc5c64085915a 0x24c0428c9501c2 0x206c1b7809a8127) (w 0x24c051c84910be 0x5c14081bd011e 0x7404f80950116 0x4105800f0032)) (q (w 0x4020802f0006 0x61c12e8ba88003 0x349c5f187011c3a 0x16c5f1400f802e) (w 0x270c270852101c2 0x3c0a4866902de 0x2a040fc898b002e 0x38c0448131001f))) (q (q (w 0x47df81c1007a 0x13ca00cc0030356 0x72c17f801d94ce 0x349c017cbe30dfe) (w 0x64020cfb71502 0x3efc0e08091007a 0xc4c58017215e 0x66000813103f2)) (q (w 0x24400c813f0081 0x5c7df81c1007a 0x22409880031316 0x660fc800101c6) (w 0x3d41d6804f14a5 0x2a040d78e1d0112 0x3efc0e080911f6e 0x66000801901c6))))) (q (q (q (q (w 0xad2019c0330001 0x2ba4241852b0a8e 0x5e4533806d1ace 0x2f8c07086ff0e02) (w 0x35a480988b4809f 0x16fc02788b31046 0x2d346ad404f802e 0xcdc233841d061e)) (q (w 0x120c2748d3480b7 0x2174427881b10a2 0x6ac077805b009e 0x1f407180c70262) (w 0x22410a87c501ea 0xcc02b8017144e 0x3efc0e080a10122 0x4001801903f2))) (q (q (w 0x299c5358d66809f 0x38437f870102f2 0x84456405b97c6 0x16c45e88c31166) (w 0x1912010c017156e 0x1b542d1815b0b9a 0x2e4137405b88ce 0x73402d8ab70042)) (q (w 0x70400b8091009e 0x4c40018fbf00ae 0x640fc800100fa 0x196c0e040338066) (w 0x114798899b0122 0x400c8033039a 0x1e5c310877a8033 0xf401d80339f7e)))) (q (q (q (w 0x6ac02f403b8002 0x7e44c58017037a 0x144019404f86ae 0x13c02040338122) (w 0x13e0fc898b002e 0x6ac0c8800f027d 0xec019804f037a 0xc00081310032)) (q (w 0x262c00b80330082 0x7e400081310006 0x144046400f8076 0x51a019c0030122) (w 0x64404e811b006e 0x12201bc0030416 0xd5c09d809b00ce 0xdc0a6820b0236))) (q (q (w 0x3efc0ab800f037a 0xc00c8fc318c6 0x74411403b8002 0x7b437f88c31166) (w 0x17442f401d8342 0x1261d582e5003a 0x8404282ef0239 0x28c00b81bd003a)) (q (w 0x5c01d804d0092 0x3f0c0ab81fb18c6 0xc7df81311f8a 0x640078037029a) (w 0x18843cb400f8002 0x18c0438070803b 0x3d423c40218066 0x847db8a81035a)))))) (q (q (q (q (q (w 0x400780191f7e 0x55400d81508043 0x47df80210b1e 0x2447e1401b801e) (w 0x6c0e680451e62 0x600c8001001e 0x3dc33c816d2161 0x3e001800103f2)) (q (w 0x3d5c0f5807702e1 0x7f43e281a30056 0x31c0fc8bbd0baa 0x19e400780f70112) (w 0x3dc7e280030002 0x2a02000c0030002 0x4042ed83cf0062 0x1b5405d8057002e))) (q (q (w 0x400181f90ce2 0x2a0409b802e801f 0x6669382ff1f6e 0x2fca00dc09d1885) (w 0x7e400180010ce2 0x16143338ed08043 0x266c05f803901fe 0x9545a08f3113b6)) (q (w 0x9c00180010036 0x840e0800f0166 0x40fc81e50f8a 0x310a007c0890006) (w 0x4001800f00fa 0x8605d8c42801f 0x41a015c0030002 0x7a2017c50f1096)))) (q (q (q (w 0x3c10583d10d36 0x2eaa018c0a50006 0x36c05781230242 0xce1ed80c50022) (w 0x7ec69382c517d9 0x2bc1408a811f8a 0xcc00b820b02ca 0xc400780030002)) (q (w 0xbfc4c18fb68067 0x29b426640378b2e 0x4b45408037125a 0x91c7138ab709c2) (w 0x400d8939021e 0x5a01dc1f90006 0x4401d80198032 0x400d800f0416))) (q (q (w 0xc401580330006 0x2a0401b84cc8023 0x6c49c8247156e 0x138400c80030002) (w 0xa415882b90d3a 0x9c05783570072 0x6c33880310022 0xac00780030002)) (q (w 0x460108002801f 0x244028801d02d1 0x318c0174019801e 0x740208016803b) (w 0x6c0fc80110032 0x3c09880030002 0x19c40fc8bf2801f 0x18ec28b8bca8023))))) (q (q (q (q (w 0x9540cc8a53063e 0x6c33880f50026 0x4400780030002 0xa007c0030002) (w 0x3e000800f00aa 0x3c07b80bd1f89 0x60b580030002 0x41a400040039df6)) (q (w 0x30540128132801f 0x278407080170023 0x6ac31488eb15da 0xc000800f00d2) (w 0x326c0008e5f03f2 0x2bb44f040138002 0x3c0d9862911d6 0x4400b80e10026))) (q (q (w 0x66000800303f2 0x2532005c6290015 0x13843148fcf03aa 0x392c48b880f1652) (w 0x5c00981b30016 0x400181f90022 0x20da00dc00f0032 0x299c4a7891b1fae)) (q (w 0x16466086ff0c52 0x5c00c801b0016 0x400781f90022 0x472f80030026) (w 0x2282001c0011936 0xc4c4098f8320fa 0x3af2009c41f121a 0x21c42ca84e10376)))) (q (q (q (w 0x243424185e10026 0x3c0b0891b083e 0x1bc00086290cea 0x4e0008efb0006) (w 0x2ec003805302b1 0x86c55940198002 0x1a0c3e089d70616 0x195448d85dd09c2)) (q (w 0x253c07e8cd1021e 0x3bc0fc8efb129a 0x18a400980030cf6 0x1e5a00dc00f0002) (w 0x760038019007a 0x1c6c4098a631141 0x1d44f78ab3106e 0x195400e891b0906))) (q (q (w 0x23ac486815d129e 0x38cc77d894d10fe 0x4c314800f0036 0x397c00182130002) (w 0x3c40ce40038002 0x71c1db8d5716be 0xc01f80008027 0x3a7404c8bb48037)) (q (w 0x15ac00a401d8222 0x5f400e85a31d3a 0xc082846b0036 0x3d040094015801e) (w 0x397c001800f002a 0x7cc04b40038002 0x4e0ac818b052a 0x560ee81df015d))))))))) (q (q (q (q (q (w 0x6e00080690365 0x42a00ec1b1015d 0x562010c0011b32 0x405d80071b32) (w 0x7e40998efa804b 0x7c04b40278002 0x19540898007129e 0xa2460c83571236)) (q (w 0x253427480612016 0x21fc475801b15da 0x7e477d8ab3117a 0x3c0018027002e) (w 0x1e00086290c56 0x39da00fc1030351 0xa2403a84e10a92 0x246c0ae9039129e))) (q (q (w 0x2acc00c887f121a 0xc003801f1df6 0x4314862b001e 0x1e5a003c00300fe) (w 0x1fc00180830086 0xc0008629000e 0x3e025818a800f 0x222478f8a4908e1)) (q (w 0x1e40d4802300e6 0x222403580348033 0xc003801900f6 0x1c0058000800f) (w 0x2e0078012800f 0x7e400080111df5 0xc7098000801f 0x25342708b048023)))) (q (q (q (w 0x35417689c3061e 0x22f4233801b0906 0x3bec47588131236 0x3cc1eb862920d2) (w 0x7e40038001013a 0x4600780170022 0x25343a48a63008d 0x22f40d980d5016a)) (q (w 0x3bec47588130fe2 0x5c008862920d2 0x1cc0fc8001001e 0x3e0c77d400f8006) (w 0x46003800120d2 0x2d2c19680970039 0x4a416f8203040e 0x3406580f901d2))) (q (q (w 0x400780111c26 0x1fc001400d8006 0x3b4709400d801a 0x400680eb0352) (w 0xca41d8400d8006 0x3d040f381eb0102 0x2c04e80790266 0x8c109800101f6)) (q (w 0x7e400380030352 0xec422480648017 0x84c5ed8127005a 0x124c35c8b56801f) (w 0x400783e30f52 0x1b4c00381ab1c6e 0x3e0fc80071e82 0x3c3b4846720d1))))) (q (q (q (w 0x2a40e3802502b2 0x4005810d1b92 0xc0d480230426 0x3ac709400b800e) (w 0x40d480230016 0x1cc001400b8006 0x35f425b816e801f 0x6345b2876909a6)) (q (w 0x2400380050332 0x6a40118025001e 0xc005800d00f2 0x7ac1cd8014800b) (w 0x1407580ad03d2 0x6a401180790042 0x1600380030016 0x10c000807f1ded))) (w 0x180050106 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h57 h59 h61 h71 h80 h88 h95 h97 h103 h111 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521488 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3923,(R u1 Z9 1),(R u1 Z9 1)⟩,Z940,(R u98 Z1837 98),(R u55 Z2713 55)⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R Z4008 u117 117),(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,Z1235,(R u57 Z2070 57),Z3087⟩,⟨⟨Z556,Z4101,Z556,Z556⟩,Z1420,Z2254,Z3463⟩,⟨Z695,Z1534,Z2374,Z3737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3943,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z981 18),(R u34 Z1906 34),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u65 Z437 65),Z4028,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R Z3123 u128 128)⟩,⟨⟨Z607,Z4132,Z607,Z607⟩,Z1440,Z2274,Z3547⟩,⟨(R (R (R Z748 u7 7) u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3794⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3962,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1074 u117 117),(R u98 Z1950 98),(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨Z492,Z4048,Z492,Z492⟩,Z1344,Z2170,Z3220⟩,⟨⟨Z630,Z4152,Z630,Z630⟩,Z1482,(R Z2326 u111 111),Z3602⟩,⟨Z789,(R u98 Z1735 98),(R u55 Z2595 55),Z3863⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3981,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u55 Z1136 55),(R u103 Z2042 103),Z2991⟩,⟨⟨Z531,Z4069,Z531,Z531⟩,(R Z1392 u95 95),Z2223,Z3328⟩,⟨Z658,Z1506,Z2354,Z3649⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,Z2678,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,(R u98 Z1841 98),Z2761⟩,⟨⟨(R u71 Z380 71),Z4014,(R u71 Z380 71),(R u71 Z380 71)⟩,Z1256,Z2091,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z560,Z4117,Z560,Z560⟩,Z1425,Z2258,Z3489⟩,⟨Z706,Z1539,Z2378,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z998 82),(R u34 Z1917 34),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨(R u65 Z446 65),Z4033,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),(R u34 Z2137 34),(R (R Z3175 u117 117) u121 121)⟩,⟨⟨(R Z614 u80 80),Z4137,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1444,(R (R Z2297 u47 47) u61 61),Z3574⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R (R (R Z1653 u80 80) u88 88) u95 95),Z2488,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3966,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u18 Z1087 18),(R u103 (R u71 Z1991 71) 103),(R u57 Z2922 57)⟩,⟨⟨(R Z509 u66 66),Z4054,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2193 u47 47) u59 59),(R Z3224 u128 128)⟩,⟨⟨Z634,Z4157,Z634,Z634⟩,Z1493,Z2330,Z3616⟩,⟨Z793,(R u98 Z1740 98),(R u55 Z2607 55),Z3873⟩⟩,⟨⟨⟨(R u103 (R u71 Z330 71) 103),Z3985,(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),(R u103 Z2046 103),Z3010⟩,⟨⟨Z541,Z4073,Z541,Z541⟩,Z1398,Z2229,Z3339⟩,⟨Z664,Z1510,Z2358,Z3690⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2682,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3934,(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,Z1872,Z2793⟩,⟨⟨Z406,Z4018,Z406,Z406⟩,Z1273,(R (R Z2111 u97 97) u121 121),Z3111⟩,⟨⟨Z564,Z4122,Z564,Z564⟩,Z1429,Z2265,Z3496⟩,⟨(R Z719 u80 80),Z1545,Z2435,Z3762⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,(R u82 Z1012 82),(R u98 Z1936 98),(R u55 Z2860 55)⟩,⟨⟨(R u65 Z452 65),Z4039,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),(R u98 Z2152 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,Z1464,Z2307,Z3582⟩,⟨Z781,(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R u34 (R u18 Z2557 18) 34),Z3840⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3972,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2025,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z518,Z4058,Z518,Z518⟩,Z1370,Z2204,(R Z3229 u128 128)⟩,⟨⟨Z648,Z4163,Z648,Z648⟩,(R Z1497 u95 95),Z2336,Z3632⟩,⟨Z797,(R Z1769 u39 39),Z2630,Z3878⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3995,(R u71 Z334 71),(R u71 Z334 71)⟩,Z1191,Z2053,(R u127 Z3049 127)⟩,⟨⟨Z545,Z4078,Z545,Z545⟩,Z1403,Z2233,Z3427⟩,⟨Z669,Z1525,Z2363,Z3716⟩,⟨(R u82 Z909 82),(R u34 Z1812 34),Z2696,(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3939,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,Z1887,(R Z2800 u117 117)⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1287 u121 121),(R (R Z2116 u97 97) u121 121),(R Z3118 u128 128)⟩,⟨⟨Z590,Z4127,Z590,Z590⟩,Z1436,Z2269,Z3524⟩,⟨(R Z723 u80 80),Z1551,(R (R Z2459 u47 47) u64 64),Z3771⟩⟩,⟨⟨⟨Z187,Z3957,Z187,Z187⟩,Z1046,(R u98 Z1943 98),(R u55 Z2869 55)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,(R u82 Z1332 82),(R u98 Z2160 98),Z3209⟩,⟨⟨Z625,Z4146,Z625,Z625⟩,(R (R Z1473 u31 31) u61 61),Z2322,Z3593⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3858⟩⟩,⟨⟨⟨Z282,(R Z3976 u117 117),Z282,Z282⟩,(R Z1126 u88 88),(R Z2034 u39 39),(R u57 Z2969 57)⟩,⟨⟨Z525,Z4063,Z525,Z525⟩,Z1382,(R Z2218 u111 111),Z3318⟩,⟨Z653,Z1501,Z2342,Z3639⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,(R Z2645 u119 119),Z3896⟩⟩,⟨⟨⟨(R u103 (R u71 Z341 71) 103),Z4000,(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,Z1199,Z2057,(R u127 Z3062 127)⟩,⟨⟨Z550,Z4091,Z550,Z550⟩,Z1411,Z2247,Z3452⟩,⟨Z675,Z1529,Z2368,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R u55 Z2703 55),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3924,(R u1 Z11 1),(R u1 Z11 1)⟩,Z948,(R u98 Z1838 98),(R u55 Z2716 55)⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z4009,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,(R u57 Z1239 57),(R u57 Z2076 57),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,Z1421,Z2255,Z3465⟩,⟨Z702,Z1535,Z2375,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u18 Z983 18),(R u34 Z1910 34),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4029 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1302 18),(R u34 Z2132 34),(R u127 Z3153 127)⟩,⟨⟨Z611,Z4134,Z611,Z611⟩,Z1441,Z2275,Z3553⟩,⟨(R (R (R Z749 u7 7) u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3799⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3963,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z1955,(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z495,Z4049,Z495,Z495⟩,Z1349,Z2174,Z3221⟩,⟨⟨Z631,(R Z4153 u117 117),Z631,Z631⟩,Z1483,Z2327,Z3613⟩,⟨Z790,(R u98 Z1736 98),(R u55 Z2600 55),Z3864⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3982,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u55 Z1142 55),(R u103 Z2043 103),Z3003⟩,⟨⟨Z532,Z4070,Z532,Z532⟩,(R Z1393 u95 95),Z2224,Z3331⟩,⟨Z659,Z1507,Z2355,Z3651⟩,⟨(R u18 Z890 18),(R Z1796 u97 97),Z2679,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,Z1850,Z2762⟩,⟨⟨(R u71 Z383 71),Z4015,(R u71 Z383 71),(R u71 Z383 71)⟩,Z1262,Z2094,Z3100⟩,⟨⟨Z561,Z4118,Z561,Z561⟩,Z1426,Z2259,Z3491⟩,⟨Z715,Z1540,Z2379,Z3758⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3950,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u34 Z1918 34),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨(R u65 Z447 65),Z4034,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1319 82),(R u98 Z2145 98),Z3177⟩,⟨⟨Z615,Z4139,Z615,Z615⟩,Z1445,(R (R Z2299 u47 47) u61 61),Z3575⟩,⟨Z778,(R (R (R Z1654 u88 88) u95 95) u128 128),Z2511,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3967,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u18 Z1088 18),(R u103 (R u71 Z1997 71) 103),(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4055,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2195 u47 47) u59 59),(R Z3225 u128 128)⟩,⟨⟨Z645,(R Z4158 u117 117),Z645,Z645⟩,(R Z1494 u95 95),Z2331,Z3618⟩,⟨Z794,(R u98 Z1742 98),(R u55 Z2613 55),Z3874⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3986,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1184,(R u103 Z2047 103),(R Z3013 u121 121)⟩,⟨⟨Z542,(R Z4074 u117 117),Z542,Z542⟩,Z1399,Z2230,Z3341⟩,⟨Z666,Z1513,Z2359,Z3691⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),Z2690,Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3935 u117 117),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z966,(R Z1875 u39 39),Z2794⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1283 u121 121),(R Z2112 u97 97),Z3112⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,Z1430,Z2266,Z3498⟩,⟨(R Z720 u80 80),Z1546,Z2448,Z3763⟩⟩,⟨⟨⟨Z176,Z3954,Z176,Z176⟩,Z1023,(R u98 Z1937 98),(R u55 Z2863 55)⟩,⟨⟨Z455,Z4040,Z455,Z455⟩,(R u82 Z1328 82),(R u98 Z2154 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z620,(R Z4143 u117 117),Z620,Z620⟩,(R (R Z1469 u31 31) u61 61),Z2308,Z3585⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3841⟩⟩,⟨⟨⟨Z249,Z3973,Z249,Z249⟩,(R u82 Z1119 82),Z2026,Z2965⟩,⟨⟨Z519,Z4059,Z519,Z519⟩,Z1375,Z2211,(R u127 Z3253 127)⟩,⟨⟨Z650,Z4164,Z650,Z650⟩,Z1498,Z2338,Z3633⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z1777 103),(R Z2641 u119 119),Z3879⟩⟩,⟨⟨⟨(R u103 (R u71 Z335 71) 103),Z3996,(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,Z1192,Z2054,(R u127 Z3050 127)⟩,⟨⟨Z546,Z4081,Z546,Z546⟩,Z1404,Z2235,Z3432⟩,⟨Z670,Z1526,Z2364,Z3718⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2697,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3940,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u103 Z1893 103),(R Z2801 u117 117)⟩,⟨⟨(R u1 Z424 1),Z4025,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1288,Z2117,(R Z3119 u128 128)⟩,⟨⟨Z594,(R Z4128 u117 117),Z594,Z594⟩,Z1437,Z2270,Z3525⟩,⟨Z724,Z1552,(R (R Z2460 u47 47) u64 64),Z3773⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3959,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1051,(R u98 Z1944 98),Z2872⟩,⟨⟨Z488,Z4044,Z488,Z488⟩,(R u82 Z1334 82),(R u98 Z2161 98),Z3211⟩,⟨⟨Z626,Z4149,Z626,Z626⟩,Z1478,(R Z2323 u111 111),Z3595⟩,⟨Z786,(R u34 Z1714 34),(R u98 (R u82 Z2586 82) 98),Z3859⟩⟩,⟨⟨⟨Z287,Z3977,Z287,Z287⟩,Z1129,(R u103 Z2039 103),(R u57 Z2971 57)⟩,⟨⟨Z528,Z4064,Z528,Z528⟩,(R Z1388 u95 95),(R Z2219 u111 111),Z3323⟩,⟨Z654,Z1502,Z2343,Z3641⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z1789 103),(R Z2646 u119 119),Z3897⟩⟩,⟨⟨⟨(R u103 (R u71 Z342 71) 103),Z4005,(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,Z1200,Z2063,(R u127 Z3063 127)⟩,⟨⟨Z551,(R Z4093 u117 117),Z551,Z551⟩,Z1412,Z2250,Z3458⟩,⟨Z678,Z1530,Z2369,Z3730⟩,⟨Z917,(R u98 Z1828 98),(R u55 Z2704 55),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3925,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u98 Z1839 98),Z2719⟩,⟨⟨(R u71 Z347 71),Z4010,(R u71 Z347 71),(R u71 Z347 71)⟩,(R u57 Z1242 57),(R u57 Z2080 57),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z558,Z4115,Z558,Z558⟩,Z1423,Z2256,Z3467⟩,⟨Z703,Z1536,Z2376,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3945,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u18 Z985 18),(R u34 Z1911 34),(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R u127 Z3154 127)⟩,⟨⟨(R Z612 u80 80),Z4135,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1442,Z2276,Z3559⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R (R Z1630 u31 31) u64 64),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3816⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3964,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1081 18),(R u103 Z1985 103),(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,(R Z1362 u31 31),(R (R Z2191 u47 47) u59 59),Z3222⟩,⟨⟨Z632,Z4154,Z632,Z632⟩,Z1490,(R Z2328 u111 111),Z3614⟩,⟨Z791,(R u98 Z1737 98),(R u55 Z2601 55),Z3866⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3983,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R Z1150 u7 7) u31 31),(R u103 Z2044 103),Z3004⟩,⟨⟨Z533,Z4071,Z533,Z533⟩,Z1394,Z2227,Z3333⟩,⟨Z660,Z1508,Z2356,Z3668⟩,⟨(R u18 (R Z900 u2 2) 18),Z1799,Z2680,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3931,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,Z1852,Z2773⟩,⟨⟨(R u71 Z386 71),Z4016,(R u71 Z386 71),(R u71 Z386 71)⟩,Z1264,Z2097,Z3105⟩,⟨⟨Z562,(R Z4119 u117 117),Z562,Z562⟩,Z1427,Z2261,Z3493⟩,⟨Z716,Z1541,Z2380,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R u34 Z1922 34),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨(R u65 Z449 65),Z4035,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R u98 Z2148 98),Z3196⟩,⟨⟨(R Z616 u80 80),Z4140,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1446,(R (R Z2300 u47 47) u61 61),Z3578⟩,⟨Z779,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3970,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u18 Z1094 18),(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨(R Z511 u66 66),Z4056,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2196 u47 47) u59 59),(R Z3226 u128 128)⟩,⟨⟨Z646,(R Z4160 u117 117),Z646,Z646⟩,(R Z1495 u95 95),Z2332,Z3619⟩,⟨Z795,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2628,Z3875⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3987,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1187,Z2051,(R Z3015 u121 121)⟩,⟨⟨Z543,Z4075,Z543,Z543⟩,Z1400,Z2231,Z3412⟩,⟨Z667,Z1515,Z2361,Z3697⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2691,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3936,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u103 Z1880 103),Z2795⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1285 u121 121),(R (R Z2114 u97 97) u121 121),Z3113⟩,⟨⟨Z584,Z4124,Z584,Z584⟩,Z1432,Z2267,Z3505⟩,⟨(R Z721 u80 80),Z1547,(R (R Z2456 u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1032,(R u98 Z1938 98),(R u55 Z2865 55)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R u82 Z1329 82),(R u98 Z2157 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z621,(R Z4144 u117 117),Z621,Z621⟩,(R (R Z1470 u31 31) u61 61),Z2319,Z3589⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3849⟩⟩,⟨⟨⟨Z275,Z3974,Z275,Z275⟩,(R u82 Z1120 82),Z2029,(R u57 Z2966 57)⟩,⟨⟨Z522,(R Z4060 u117 117),Z522,Z522⟩,Z1377,Z2212,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨⟨Z651,Z4167,Z651,Z651⟩,(R Z1499 u95 95),Z2339,Z3635⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1778 103),(R Z2642 u119 119),Z3881⟩⟩,⟨⟨⟨(R u103 (R u71 Z336 71) 103),Z3997,(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,Z1196,Z2055,(R u127 Z3051 127)⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,Z1406,Z2240,Z3434⟩,⟨Z671,Z1527,Z2365,Z3719⟩,⟨(R u82 Z912 82),(R u34 Z1815 34),Z2699,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u18 Z972 18),(R (R Z1903 u97 97) u117 117),(R Z2802 u117 117)⟩,⟨⟨(R u1 Z426 1),Z4026,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R Z3120 u128 128)⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,Z1438,Z2271,Z3536⟩,⟨Z725,Z1606,Z2472,Z3774⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3960,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1063,(R u98 Z1948 98),Z2897⟩,⟨⟨Z489,(R Z4045 u117 117),Z489,Z489⟩,Z1337,(R u98 Z2163 98),Z3212⟩,⟨⟨Z627,Z4150,Z627,Z627⟩,Z1480,(R Z2324 u111 111),Z3596⟩,⟨Z787,(R u34 Z1719 34),(R u98 (R u82 Z2587 82) 98),Z3860⟩⟩,⟨⟨⟨Z288,Z3979,Z288,Z288⟩,Z1130,(R u103 Z2040 103),Z2977⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,(R Z1389 u95 95),(R Z2221 u111 111),Z3325⟩,⟨Z656,Z1503,Z2344,Z3642⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1790 103),Z2647,Z3899⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4006,(R u71 Z343 71),(R u71 Z343 71)⟩,Z1202,Z2064,(R Z3068 u121 121)⟩,⟨⟨Z554,Z4095,Z554,Z554⟩,Z1413,Z2252,Z3460⟩,⟨Z690,Z1532,Z2370,Z3733⟩,⟨Z922,(R u98 Z1829 98),Z2706,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3926,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,(R u98 Z1840 98),Z2753⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,(R u57 Z1248 57),Z2086,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z559,Z4116,Z559,Z559⟩,Z1424,Z2257,Z3488⟩,⟨Z704,Z1538,Z2377,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z986 18),(R u34 Z1916 34),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1306 18),(R u34 Z2135 34),(R u127 Z3166 127)⟩,⟨⟨(R Z613 u80 80),(R Z4136 u117 117),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1443,Z2285,Z3572⟩,⟨(R u71 Z761 71),(R (R Z1631 u31 31) u64 64),(R (R Z2487 u80 80) u128 128),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3965,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u18 Z1083 18),(R u103 (R u71 Z1988 71) 103),(R (R Z2911 u88 88) u128 128)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,(R (R Z1363 u31 31) u59 59),(R Z2192 u47 47),Z3223⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1491,Z2329,Z3615⟩,⟨Z792,(R u98 Z1739 98),(R u55 Z2606 55),Z3868⟩⟩,⟨⟨⟨(R u71 Z329 71),Z3984,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u71 Z1167 71),(R u103 Z2045 103),Z3007⟩,⟨⟨Z539,Z4072,Z539,Z539⟩,Z1395,Z2228,Z3337⟩,⟨Z663,Z1509,Z2357,Z3670⟩,⟨(R u82 Z901 82),(R u34 Z1800 34),Z2681,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3933,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,Z1860,Z2776⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4017,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1267,Z2103,Z3106⟩,⟨⟨Z563,Z4120,Z563,Z563⟩,Z1428,Z2262,Z3495⟩,⟨(R Z718 u80 80),Z1542,Z2381,Z3760⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,(R u82 Z1011 82),(R u98 Z1932 98),Z2859⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),(R u98 Z2151 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z617 u80 80),Z4141,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1447,(R (R Z2302 u47 47) u61 61),Z3579⟩,⟨Z780,(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R u34 (R u18 Z2551 18) 34),Z3837⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3971,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1107 82),Z2011,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1369,Z2200,(R Z3227 u128 128)⟩,⟨⟨Z647,(R Z4161 u117 117),Z647,Z647⟩,(R Z1496 u95 95),Z2333,Z3620⟩,⟨Z796,Z1746,Z2629,Z3876⟩⟩,⟨⟨⟨(R u103 (R u71 Z333 71) 103),Z3988,(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,Z1190,Z2052,(R Z3016 u121 121)⟩,⟨⟨Z544,Z4077,Z544,Z544⟩,Z1401,Z2232,Z3417⟩,⟨Z668,Z1516,Z2362,Z3706⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),Z2692,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R u103 Z1882 103),Z2799⟩,⟨⟨(R u1 Z417 1),Z4023,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1286 u121 121),(R (R Z2115 u97 97) u121 121),Z3117⟩,⟨⟨Z588,Z4126,Z588,Z588⟩,Z1433,Z2268,Z3521⟩,⟨Z722,Z1548,(R (R Z2458 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨Z185,(R Z3956 u117 117),Z185,Z185⟩,Z1038,(R u98 Z1942 98),(R u55 Z2866 55)⟩,⟨⟨(R Z484 u2 2),Z4042,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1331 82),(R u98 Z2158 98),Z3208⟩,⟨⟨Z622,Z4145,Z622,Z622⟩,(R (R Z1471 u31 31) u61 61),Z2320,Z3591⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3854⟩⟩,⟨⟨⟨Z281,Z3975,Z281,Z281⟩,(R u82 Z1121 82),Z2031,(R u57 Z2968 57)⟩,⟨⟨Z524,Z4061,Z524,Z524⟩,Z1381,(R Z2217 u111 111),Z3317⟩,⟨Z652,Z1500,Z2341,Z3637⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,(R Z2643 u119 119),Z3895⟩⟩,⟨⟨⟨(R u71 Z340 71),Z3998,(R u71 Z340 71),(R u71 Z340 71)⟩,Z1197,Z2056,(R u127 Z3061 127)⟩,⟨⟨Z548,Z4085,Z548,Z548⟩,Z1407,Z2242,Z3437⟩,⟨Z674,Z1528,Z2367,Z3722⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R u55 Z2701 55),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3942,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z974 18),Z1905,(R Z2804 u117 117)⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R Z3122 u128 128)⟩,⟨⟨Z606,Z4131,Z606,Z606⟩,Z1439,Z2273,Z3546⟩,⟨(R (R Z747 u31 31) u47 47),Z1617,(R (R Z2482 u111 111) u128 128),Z3793⟩⟩,⟨⟨⟨Z194,Z3961,Z194,Z194⟩,(R Z1072 u117 117),(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,Z1341,Z2166,Z3213⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,Z1481,(R Z2325 u111 111),Z3601⟩,⟨Z788,(R u34 (R Z1729 u2 2) 34),Z2594,Z3861⟩⟩,⟨⟨⟨Z293,Z3980,Z293,Z293⟩,(R u55 Z1133 55),(R u103 Z2041 103),Z2978⟩,⟨⟨Z530,Z4068,Z530,Z530⟩,(R Z1390 u95 95),(R Z2222 u111 111),Z3327⟩,⟨Z657,Z1504,Z2345,Z3644⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1791 103),Z2670,Z3900⟩⟩,⟨⟨⟨(R u103 (R u71 Z344 71) 103),(R Z4007 u117 117),(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,Z1205,(R u57 Z2067 57),Z3071⟩,⟨⟨Z555,Z4099,Z555,Z555⟩,Z1415,Z2253,Z3462⟩,⟨Z694,Z1533,Z2371,Z3735⟩,⟨Z937,(R u98 Z1836 98),(R u55 Z2712 55),Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
