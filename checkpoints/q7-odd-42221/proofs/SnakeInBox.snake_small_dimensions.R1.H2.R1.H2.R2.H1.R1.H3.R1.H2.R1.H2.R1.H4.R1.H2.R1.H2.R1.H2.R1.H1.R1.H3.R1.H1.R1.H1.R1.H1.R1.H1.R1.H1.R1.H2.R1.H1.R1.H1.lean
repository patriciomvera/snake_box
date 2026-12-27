import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (lf 286725) (lf 8560262138234951729288) (lf 3260687) (lf 286725)) (node (lf 99516339658901) (lf 68725987057749) (lf 3490135) (lf 99516339658901)) (node (lf 1400995) (lf 7047274597) (lf 136349911810076) (lf 1400995)) (node (lf 12617859226) (lf 8523849851) (lf 12617859226) (lf 12617859226))) (node (node (lf 7231862348606289805445) (lf 15906480325) (lf 3457321) (lf 7231862348606289805445)) (node (lf 153933775577096) (lf 123709890863261) (lf 3359079) (lf 153933775577096)) (node (lf 1892515) (lf 7315742763) (lf 1572928) (lf 1892515)) (node (lf 12685058205) (lf 1153060608667254972) (lf 12685058205) (lf 12685058205))) (node (node (lf 148437157003280) (lf 14564368581) (lf 3350935) (lf 148437157003280)) (node (lf 6375858207) (lf 53332690051105) (lf 3473785) (lf 6375858207)) (node (lf 11068532865974057336844) (lf 1957999) (lf 138552693194836) (lf 11068532865974057336844)) (node (lf 1441187618913386528) (lf 141304358969569) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 1220629) (lf 123709622395033) (lf 3195211) (lf 1220629)) (node (lf 87045020344130017658339344) (lf 13134568226422339960868) (lf 98966247473176) (lf 87045020344130017658339344)) (node (lf 11879694480) (lf 991351) (lf 2031736) (lf 11879694480)) (node (lf 125908377182341) (lf 3326211) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 872488965) (lf 1925325) (lf 3375385) (lf 872488965)) (node (lf 117110136316053) (lf 68725987057693) (lf 3318163) (lf 117110136316053)) (node (lf 6778298403) (lf 66527500738633) (lf 109963242962996) (lf 6778298403)) (node (lf 35738221977629) (lf 8523833435) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 4899086345) (lf 1513262256791060496) (lf 3391789) (lf 4899086345)) (node (lf 14563877001) (lf 9298167940976811278492) (lf 3539303) (lf 14563877001)) (node (lf 162734700625956) (lf 1941613) (lf 116561655005256) (lf 162734700625956)) (node (lf 139101174472885) (lf 14093884496544902529118) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 11678236816) (lf 990910679573102740) (lf 3506497) (lf 11678236816)) (node (lf 1318945) (lf 1585320401323032608) (lf 3219847) (lf 1318945)) (node (lf 1450159) (lf 140203773485287) (lf 1835104) (lf 1450159)) (node (lf 140750441906336) (lf 141304224751809) (lf 140750441906336) (lf 140750441906336))) (node (node (lf 46731190509587) (lf 1008925627771322520) (lf 3457357) (lf 46731190509587)) (node (lf 123705863954585) (lf 129757943210148) (lf 126454038577176) (lf 123705863954585)) (node (lf 1387141674136125476) (lf 2039929) (lf 139654620758136) (lf 1387141674136125476)) (node (lf 179227241021511) (lf 3482023) (lf 179227241021511) (lf 179227241021511)))) (node (node (node (lf 4630618117) (lf 6241787981) (lf 3490073) (lf 4630618117)) (node (lf 810733705035423876) (lf 105180088500219139439820828) (lf 3490145) (lf 810733705035423876)) (node (lf 827429) (lf 136904835916005) (lf 126455917625396) (lf 827429)) (node (lf 68723839311901) (lf 1711436586065559612) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 110511187370117) (lf 1794261) (lf 3375413) (lf 110511187370117)) (node (lf 14698127515) (lf 8523620447) (lf 3342703) (lf 14698127515)) (node (lf 1400875) (lf 68726792429645) (lf 136352864600136) (lf 1400875)) (node (lf 69823350956063) (lf 14093884494345342271550) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 5436088337) (lf 188024407965766) (lf 3227973) (lf 5436088337)) (node (lf 35736342732825) (lf 6913040483) (lf 3441021) (lf 35736342732825)) (node (lf 1958063) (lf 974947) (lf 1867876) (lf 1958063)) (node (lf 55531042054213) (lf 1157564759124213952) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 29138736029701) (lf 1794203) (lf 3424597) (lf 29138736029701)) (node (lf 106113677893777) (lf 108203214782563847118798918) (lf 98966515908636) (lf 106113677893777)) (node (lf 1387141674136010772) (lf 206716307161192) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 44535120453701) (lf 3178761) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 13221568645) (lf 7315628109) (lf 3178785) (lf 13221568645)) (node (lf 18143619751945) (lf 139103053766813) (lf 3424613) (lf 18143619751945)) (node (lf 6778429477) (lf 128108541542600) (lf 139650057355316) (lf 6778429477)) (node (lf 8389107741) (lf 139104127525053) (lf 8389107741) (lf 8389107741))) (node (node (lf 1155085) (lf 1531274456545656852) (lf 3506485) (lf 1155085)) (node (lf 85837127663781805736280076) (lf 140202833862815) (lf 3375481) (lf 85837127663781805736280076)) (node (lf 3288637453) (lf 139104127639781) (lf 125358553464916) (lf 3288637453)) (node (lf 35738356260897) (lf 17114710238) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 11879456905) (lf 136903762026697) (lf 3457353) (lf 11879456905)) (node (lf 53330676293661) (lf 13134568226422340206660) (lf 3359103) (lf 53330676293661)) (node (lf 532529) (lf 811059) (lf 1884262) (lf 532529)) (node (lf 11953940561512800755716) (lf 3195139) (lf 11953940561512800755716) (lf 11953940561512800755716))) (node (node (lf 46732801187861) (lf 53332555816989) (lf 3359063) (lf 46732801187861)) (node (lf 123708011454617) (lf 16040927463) (lf 123155772080156) (lf 123708011454617)) (node (lf 12148048020) (lf 17181909224) (lf 12148048020) (lf 12148048020)) (node (lf 119310502125765) (lf 3326221) (lf 119310502125765) (lf 119310502125765))))) (node (node (node (node (lf 141839281831940) (lf 8560262142083443753096) (lf 3293455) (lf 141839281831940)) (node (lf 117108525703317) (lf 53332555767837) (lf 3539287) (lf 117108525703317)) (node (lf 1351717) (lf 66527500755017) (lf 138548935098396) (lf 1351717)) (node (lf 1392794) (lf 8389615723) (lf 1392794) (lf 1392794))) (node (node (lf 1677795333) (lf 15906611405) (lf 3522857) (lf 1677795333)) (node (lf 1261025489527668744) (lf 139103322218653) (lf 3408231) (lf 1261025489527668744)) (node (lf 1892527) (lf 16040960235) (lf 136352327729216) (lf 1892527)) (node (lf 16980091061) (lf 139104060407996) (lf 16980091061) (lf 16980091061))) (node (node (lf 1302673) (lf 14832803989) (lf 3375425) (lf 1302673)) (node (lf 1319071) (lf 1585320401457348688) (lf 3506553) (lf 1319071)) (node (lf 4228259887) (lf 69826438324327) (lf 139652204838996) (lf 4228259887)) (node (lf 141300197728417) (lf 141304358969537) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 29138736029715) (lf 136904298930329) (lf 3244363) (lf 29138736029715)) (node (lf 87046200935750735069642768) (lf 130307766132933) (lf 109961363914776) (lf 87046200935750735069642768)) (node (lf 3557187619) (lf 8523800679) (lf 2064508) (lf 3557187619)) (node (lf 954875284611965060) (lf 3350935) (lf 954875284611965060) (lf 954875284611965060)))) (node (node (node (lf 1409359877) (lf 1925339) (lf 3408153) (lf 1409359877)) (node (lf 99516339626117) (lf 68725718556749) (lf 3375457) (lf 99516339626117)) (node (lf 3557072931) (lf 8121032805) (lf 116560312827956) (lf 3557072931)) (node (lf 68723839311925) (lf 2072701) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 4899151881) (lf 123709085556937) (lf 3440941) (lf 4899151881)) (node (lf 972865490711117960) (lf 1826911) (lf 3211631) (lf 972865490711117960)) (node (lf 162734700527624) (lf 68726792478821) (lf 123158724870216) (lf 162734700527624)) (node (lf 139101174472861) (lf 14093884496544902529086) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 2214731789) (lf 188024407965766) (lf 3522881) (lf 2214731789)) (node (lf 35736342749213) (lf 141302345375905) (lf 3375485) (lf 35736342749213)) (node (lf 16040468655) (lf 131407344877742) (lf 136354475212896) (lf 16040468655)) (node (lf 140750441808032) (lf 141304224555201) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 46732801122323) (lf 6376104027) (lf 3178833) (lf 46732801122323)) (node (lf 123708011454623) (lf 127558718357668) (lf 1245208) (lf 123708011454623)) (node (lf 1387141674136125460) (lf 206716307161192) (lf 139654889193596) (lf 1387141674136125460)) (node (lf 1638599) (lf 3514795) (lf 1638599) (lf 1638599)))) (node (node (node (lf 4630683653) (lf 6241755205) (lf 3522841) (lf 4630683653)) (node (lf 1302681) (lf 105181121531399715726917660) (lf 3514795) (lf 1302681)) (node (lf 3557072901) (lf 128108608659657) (lf 1474612) (lf 3557072901)) (node (lf 4094074909) (lf 14020088513050138345532) (lf 4094074909) (lf 4094074909))) (node (node (lf 110511187435657) (lf 1786068) (lf 3391797) (lf 110511187435657)) (node (lf 119857371906203) (lf 6510338079) (lf 3482023) (lf 119857371906203)) (node (lf 1342130966160039970) (lf 8389501029) (lf 138551887888456) (lf 1342130966160039970)) (node (lf 1432179870104141854) (lf 140754603065566) (lf 1432179870104141854) (lf 1432179870104141854))) (node (node (lf 5436219409) (lf 123709622493385) (lf 3227975) (lf 5436219409)) (node (lf 53328528777241) (lf 7181475939) (lf 3473789) (lf 53328528777241)) (node (lf 1450033) (lf 974899) (lf 136354743648356) (lf 1450033)) (node (lf 55531042086981) (lf 1157564758855778496) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 46730922074117) (lf 1810525) (lf 3473749) (lf 46730922074117)) (node (lf 123708011454621) (lf 13208400242012188368994) (lf 105563585773596) (lf 123708011454621)) (node (lf 103366241058964) (lf 25233924200) (lf 103366241058964) (lf 103366241058964)) (node (lf 12101532526851584983048) (lf 3227913) (lf 12101532526851584983048) (lf 12101532526851584983048)))) (node (node (node (lf 11074117765) (lf 7315496973) (lf 3375401) (lf 11074117765)) (node (lf 1261025489527668744) (lf 139103322218709) (lf 3457381) (lf 1261025489527668744)) (node (lf 125906229436579) (lf 136355080093896) (lf 116561118134336) (lf 125906229436579)) (node (lf 12953559221) (lf 140754468831452) (lf 12953559221) (lf 12953559221))) (node (node (lf 1946296333) (lf 186923151433748) (lf 3522869) (lf 1946296333)) (node (lf 8117414157133615890572) (lf 123160269373598) (lf 3408249) (lf 8117414157133615890572)) (node (lf 7315267621) (lf 139104127590605) (lf 126458065109076) (lf 7315267621)) (node (lf 1441187619047702576) (lf 141304359002361) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 14026940553) (lf 119311307448473) (lf 3490121) (lf 14026940553)) (node (lf 35736342700049) (lf 13134568226422340206628) (lf 3383707) (lf 35736342700049)) (node (lf 401425) (lf 1666398940256026674) (lf 136354877866086) (lf 401425)) (node (lf 125908377215173) (lf 3227907) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 46732801122309) (lf 68725718605909) (lf 3408215) (lf 46732801122309)) (node (lf 123708011454609) (lf 130857454854342) (lf 125354795368476) (lf 123708011454609)) (node (lf 103366241058964) (lf 17181909208) (lf 103366241058964) (lf 103366241058964)) (node (lf 128106595131529) (lf 3162383) (lf 128106595131529) (lf 128106595131529))))) (node (node (node (node (lf 1327236) (lf 181426532859980) (lf 3326223) (lf 1327236)) (node (lf 99516071190661) (lf 68725987057741) (lf 3244381) (lf 99516071190661)) (node (lf 303139) (lf 8121032807) (lf 139648446742556) (lf 303139)) (node (lf 1548349) (lf 8389615707) (lf 1548349) (lf 1548349))) (node (node (lf 4899020805) (lf 53331750395977) (lf 3195179) (lf 4899020805)) (node (lf 14563877013) (lf 139103053717661) (lf 3424615) (lf 14563877013)) (node (lf 15436464290) (lf 15906726059) (lf 138551351017536) (lf 15436464290)) (node (lf 16980091037) (lf 2089087) (lf 16980091037) (lf 16980091037))) (node (node (lf 1433745) (lf 14295802005) (lf 3408193) (lf 1433745)) (node (lf 14966595743) (lf 1585320401457348640) (lf 3539321) (lf 14966595743)) (node (lf 4228243499) (lf 69826438291503) (lf 125359358771296) (lf 4228243499)) (node (lf 106115489988768) (lf 141304358772929) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 46730922074131) (lf 136903761928345) (lf 3260747) (lf 46730922074131)) (node (lf 106113677910173) (lf 130307766132901) (lf 116558433779736) (lf 106113677910173)) (node (lf 3557187603) (lf 1040503) (lf 2080894) (lf 3557187603)) (node (lf 1630279) (lf 3416479) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4630585349) (lf 15705260236) (lf 3424537) (lf 4630585349)) (node (lf 117110136348821) (lf 68725718556701) (lf 3408225) (lf 117110136348821)) (node (lf 434213) (lf 7047258185) (lf 123157382692916) (lf 434213)) (node (lf 4362575901) (lf 1711436586065690716) (lf 4362575901) (lf 4362575901))) (node (node (lf 9740205143287027277828) (lf 123709085524113) (lf 3457325) (lf 9740205143287027277828)) (node (lf 1270064574955216914) (lf 6510338139) (lf 3244399) (lf 1270064574955216914)) (node (lf 162734700625928) (lf 7315742821) (lf 126457259802696) (lf 162734700625928)) (node (lf 139100905971869) (lf 14093884496544902398014) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 2214731785) (lf 22952198238) (lf 3547567) (lf 2214731785)) (node (lf 35736342749209) (lf 9445746397716005191840) (lf 3391869) (lf 35736342749209)) (node (lf 1433771) (lf 139654017663150) (lf 138553498501216) (lf 1433771)) (node (lf 1613893) (lf 141303956119745) (lf 1613893) (lf 1613893))) (node (node (lf 29139004497941) (lf 14967087323) (lf 3375445) (lf 29139004497941)) (node (lf 106113677893785) (lf 129757741613220) (lf 136349643374616) (lf 106113677893785)) (node (lf 1387137825643986964) (lf 206716307161192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1884359) (lf 3547567) (lf 1884359) (lf 1884359)))) (node (node (node (lf 4630814725) (lf 7315497029) (lf 3277083) (lf 4630814725)) (node (lf 1294488) (lf 139103322218715) (lf 3539297) (lf 1294488)) (node (lf 6778429477) (lf 136904835915977) (lf 136351522422836) (lf 6778429477)) (node (lf 8389107765) (lf 1711436585126035516) (lf 8389107765) (lf 8389107765))) (node (node (lf 83572548509828) (lf 1744981) (lf 3424565) (lf 83572548509828)) (node (lf 1286173) (lf 69825498701855) (lf 3359091) (lf 1286173)) (node (lf 128654538793122) (lf 7315693645) (lf 139651399532616) (lf 128654538793122)) (node (lf 1432213954964602910) (lf 17181958382) (lf 1432213954964602910) (lf 1432213954964602910))) (node (node (lf 11879456909) (lf 136904298930389) (lf 3375433) (lf 11879456909)) (node (lf 35736342732817) (lf 7181492323) (lf 3506557) (lf 35736342732817)) (node (lf 4362477615) (lf 1007715) (lf 138553766936676) (lf 4362477615)) (node (lf 55531042021381) (lf 3162371) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 46732801155093) (lf 53332555817045) (lf 3490133) (lf 46732801155093)) (node (lf 106113677861009) (lf 13208400238713586335814) (lf 109961632350236) (lf 106113677861009)) (node (lf 12617949348) (lf 141303956185305) (lf 12617949348) (lf 12617949348)) (node (lf 12101532530700077023240) (lf 3178765) (lf 12101532530700077023240) (lf 12101532530700077023240)))) (node (node (node (lf 11074183301) (lf 100344827939109294114897932) (lf 3408169) (lf 11074183301)) (node (lf 153933775577108) (lf 123709890928797) (lf 3506533) (lf 153933775577108)) (node (lf 125906229436549) (lf 7449976939) (lf 123158187999296) (lf 125906229436549)) (node (lf 12953559197) (lf 140754468831420) (lf 12953559197) (lf 12953559197))) (node (node (lf 5167620109) (lf 186922681532436) (lf 3244351) (lf 5167620109)) (node (lf 4228128799) (lf 139652943790238) (lf 3424633) (lf 4228128799)) (node (lf 11068316686594471133196) (lf 130307833233612) (lf 1736788) (lf 11068316686594471133196)) (node (lf 1441187619047702560) (lf 141304359002337) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 11879587985) (lf 136903762026649) (lf 3539273) (lf 11879587985)) (node (lf 53330676293657) (lf 13134550210374361710628) (lf 3441023) (lf 53330676293657)) (node (lf 4362477585) (lf 8523817079) (lf 138553901154406) (lf 4362477585)) (node (lf 117111478853765) (lf 3252619) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 83418980732527781374738436) (lf 68725718605853) (lf 3424599) (lf 83418980732527781374738436)) (node (lf 1351843) (lf 1908841) (lf 126454307012636) (lf 1351843)) (node (lf 1540266) (lf 16712007896) (lf 1540266) (lf 1540266)) (node (lf 8560262142083443769540) (lf 3211535) (lf 8560262142083443769540) (lf 8560262142083443769540))))) (node (node (node (node (lf 1089541) (lf 1794253) (lf 3178773) (lf 1089541)) (node (lf 117108257235077) (lf 53332555702301) (lf 3277149) (lf 117108257235077)) (node (lf 3557072931) (lf 7047274569) (lf 105565196386356) (lf 3557072931)) (node (lf 4362575925) (lf 8523833451) (lf 4362575925) (lf 4362575925))) (node (node (lf 1677860873) (lf 53331750363153) (lf 3309867) (lf 1677860873)) (node (lf 14563942553) (lf 8265136760400524181660) (lf 3506535) (lf 14563942553)) (node (lf 162730942431240) (lf 16040943787) (lf 139650862661696) (lf 162730942431240)) (node (lf 106115557138589) (lf 69826975096895) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1433759) (lf 121510599237781) (lf 3440961) (lf 1433759)) (node (lf 1302683) (lf 1585320401457250336) (lf 3187075) (lf 1302683)) (node (lf 7449600047) (lf 1648378493627318318) (lf 126458870415456) (lf 7449600047)) (node (lf 140750441906352) (lf 141304224751841) (lf 140750441906352) (lf 140750441906352))) (node (node (lf 29139004465171) (lf 1117015867454554312) (lf 3342667) (lf 29139004465171)) (node (lf 106113677910169) (lf 129757943210180) (lf 123155503644696) (lf 106113677910169)) (node (lf 1482805) (lf 974951) (lf 138555109113976) (lf 1482805)) (node (lf 6912811079) (lf 3449251) (lf 6912811079) (lf 6912811079)))) (node (node (node (lf 1409392645) (lf 1679437) (lf 3473689) (lf 1409392645)) (node (lf 117110136283269) (lf 68725718491165) (lf 3440993) (lf 117110136283269)) (node (lf 303109) (lf 8121032777) (lf 125356405981236) (lf 303109)) (node (lf 8389140541) (lf 1711436586065690684) (lf 8389140541) (lf 8389140541))) (node (node (lf 84122371432581) (lf 114912656949392) (lf 3522861) (lf 84122371432581)) (node (lf 10671595675) (lf 69825498701915) (lf 3285391) (lf 10671595675)) (node (lf 1333122667527831560) (lf 8389501035) (lf 1638472) (lf 1333122667527831560)) (node (lf 69823350956079) (lf 14093884496544365527102) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 3288473609) (lf 22952198214) (lf 3178821) (lf 3288473609)) (node (lf 53330676293663) (lf 9445746396616225063072) (lf 3416479) (lf 53330676293663)) (node (lf 16040452267) (lf 1007735) (lf 139653010145376) (lf 16040452267)) (node (lf 55530505183301) (lf 1157564759124410560) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 46731190542357) (lf 1810651) (lf 3391829) (lf 46731190542357)) (node (lf 123705863938201) (lf 1892455) (lf 138548666662936) (lf 123705863938201)) (node (lf 11363464594523139899412) (lf 25233924214) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1646665) (lf 3383707) (lf 1646665) (lf 1646665)))) (node (node (node (lf 11074084997) (lf 5167947789) (lf 3522845) (lf 11074084997)) (node (lf 1253401) (lf 123709890977949) (lf 3391845) (lf 1253401)) (node (lf 3557072901) (lf 136904835899593) (lf 138550545711156) (lf 3557072901)) (node (lf 68723570810909) (lf 141304224653501) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 109960827576452) (lf 186923151433796) (lf 3473717) (lf 109960827576452)) (node (lf 18143888187405) (lf 140202833862875) (lf 3252619) (lf 18143888187405)) (node (lf 4094042149) (lf 8389501005) (lf 123159530176596) (lf 4094042149)) (node (lf 1581121) (lf 17181958366) (lf 1581121) (lf 1581121))) (node (node (lf 10805715081) (lf 123709622493337) (lf 3424585) (lf 10805715081)) (node (lf 53328528777233) (lf 1876069) (lf 3539325) (lf 53328528777233)) (node (lf 4362477615) (lf 1007667) (lf 139653278580836) (lf 4362477615)) (node (lf 11953868503918762827780) (lf 3187075) (lf 11953868503918762827780) (lf 11953868503918762827780))) (node (node (lf 29139004465157) (lf 68725987057755) (lf 3539285) (lf 29139004465157)) (node (lf 123705863905425) (lf 13208400242012188368966) (lf 116558702215196) (lf 123705863905425)) (node (lf 12617949332) (lf 140754200363224) (lf 12617949332) (lf 12617949332)) (node (lf 12101532530700077006856) (lf 3244301) (lf 12101532530700077006856) (lf 12101532530700077006856)))) (node (node (node (lf 13221798021) (lf 15906513101) (lf 3424553) (lf 13221798021)) (node (lf 153933305774088) (lf 139103322218701) (lf 3539301) (lf 153933305774088)) (node (lf 125355399856260) (lf 7315742819) (lf 125357211287616) (lf 125355399856260)) (node (lf 16980123837) (lf 140754468700348) (lf 16980123837) (lf 16980123837))) (node (node (lf 9887797112474236461060) (lf 14832836821) (lf 3277119) (lf 9887797112474236461060)) (node (lf 6375612447) (lf 1843297) (lf 3449251) (lf 6375612447)) (node (lf 11068532865974057386020) (lf 138554371817676) (lf 136353669906516) (lf 11068532865974057386020)) (node (lf 11806208975238779502624) (lf 141304359002305) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 3422724115) (lf 136904298930377) (lf 3162443) (lf 3422724115)) (node (lf 53330676293649) (lf 13134568224772871192612) (lf 3539327) (lf 53330676293649)) (node (lf 4362477585) (lf 8121147495) (lf 139653412798566) (lf 4362477585)) (node (lf 125908377247941) (lf 3285391) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 86321931657349) (lf 53332555767885) (lf 3473751) (lf 86321931657349)) (node (lf 11476967587) (lf 66527500755045) (lf 1277980) (lf 11476967587)) (node (lf 1540250) (lf 140754200363224) (lf 1540250) (lf 1540250)) (node (lf 7969930299079227113608) (lf 3244303) (lf 7969930299079227113608) (lf 7969930299079227113608))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ec2b6c4cf0865 0x15c626784ba8adf 0xe3c1b68573899a 0x15de1f384348aeb) (w 0xe6a2bcc1a90739 0x12dc231457b8536 0x15f6001820507b6 0x11ba2bfc06102f5)) (q (w 0xc142964581899e 0x16161f6844a8b07 0x10dc2c3c4b30935 0xf6a2c5c2db0b13) (w 0x111a1edc00307ba 0x163625e83dd897e 0x12822c7c371037a 0x9741bd44a189b6))) (q (q (w 0x164e26784cc8b23 0x6f41c88595888a 0xfac23a459781ba 0x11d62bb84d087d7) (w 0x13122ccc11502d1 0x4340b4459b87da 0x167e14482c48b3b 0xf8e02083e30809)) (q (w 0x1221adc4b506b5 0xa341c840f781ee 0x12d61f58438880b 0x168621984cf0815) (w 0x83221dc3ed0875 0x12fc23e45a38676 0xe8a2d3c4dd0b4b 0x47400245a9854a)))) (q (q (q (w 0xac416245ab8236 0xfbc23c824c8b5b 0x12f625f84bc87df 0x13722d7c01d0009) (w 0x932252c4a5097e 0x16c626e83e708fa 0x2540d180c702fd 0x136c26c45b3812e)) (q (w 0x16d60d1817689b3 0x16ac0ba45b78112 0x16ee2d581788b73 0x36416245bd8112) (w 0x6a40bb45bf8506 0x5d22e1c0890b83 0x91417645c58346 0x1334267848c848b))) (q (q (w 0xdf22e4c2c50b8f 0x124c24845cb84ba 0x17362ca81c08923 0xe7a2e7c31106f1) (w 0x90417545d1854a 0xaa610582a88ba7 0x8141fe84c908c1 0x3f42d745d58082)) (q (w 0x5d42ecc1770baf 0x177618883768bb7 0x14fa2efc3390b45 0x178629b85430782) (w 0x14fa24cc4bf0931 0x12ea2f1c26504b6 0x132421245e58b02 0x179e2b68444884b))))) (q (q (q (q (w 0x10aa2f4c31706f9 0x10a2215c435097e 0xa341c94429899e 0x166c1b645eb832e) (w 0xf9c247444b8896 0x166e0d4817487cf 0xbaa2f6c4cf092d 0x15c424b45ef83b6)) (q (w 0x10b6259842c892f 0xfb420b45f189a6 0x17ce1f48436882f 0x11ca2fac49309a9) (w 0x134a2fbc49b0966 0x17c41c745f98966 0x112c0e045f18282 0xe04199838e8897))) (q (q (w 0x16362c681c08bf7 0xdb42fec3e90981 0x179c0b845ff8936 0x9941bf46018382) (w 0x180e25a823c86ff 0x4f40a083210265 0xc860d2839e8267 0xdba302c2b10759)) (q (w 0x11bc11e46078b1a 0xeec1cf43e587ca 0x182e23082048c13 0x5fa306c1db05cd) (w 0xd5c1c840af815e 0x184625f84708c1f 0xc3c1b9461389a2 0xb742c481688c2b)))) (q (q (q (w 0x185e1aa83570b13 0x18661a983570759 0xebe1d8834f075d 0x13421d8c0750479) (w 0xe041c7461b897e 0x187e16882da8c3b 0xf5e1eb845f0409 0x76422f84c7089d)) (q (w 0x1740a5804883b3 0x117e1ae836c8297 0x122310c19f073d 0xd741b746238126) (w 0x189e1b0836e8c4b 0xe7a314c3130bdd 0x131c203462b8352 0x1f6001807d07aa))) (q (q (w 0x101e20084af087d 0x5d221fc041036a 0x6540b4462d8336 0x11e626d84788c5f) (w 0x5a2318c07502e1 0x17341c746338ade 0x31c059463581ba 0xe3a31bc1830462)) (q (w 0x5aa31cc2db06aa 0x3a407b463b8ade 0xe4c1aa82da81d3 0x18f61ee840c81ef) (w 0x130c31fc4930821 0xdcc321c09d0c83 0x1906320809e8c8b 0x121c10283df08c9)))))) (q (q (q (q (q (w 0x119631d836e87bf 0x2ea243c30306e1 0x98c1bd463b81da 0x192601580a28c8f) (w 0x1922325c31706ed 0x74411c464d81a6 0x194606e809c8c9f 0x812329c26506f9)) (q (w 0xf7422b446388c6 0xf761ee841e88af 0x193220fc3c70a9d 0x163430a465580de) (w 0x19661ee812e8caf 0x8ea32dc0610475 0x197e1b8865d8bca 0xf241bc466186c2))) (q (q (w 0xdac24b861e8cc7 0x16362c683728c3f 0xfa4210466581b2 0x199e132837a87d3) (w 0xdda2fec5fd0841 0x2340bb4669862a 0x18ce31983708cd7 0x195a336c08902ed)) (q (w 0x1684051465782b2 0xff61fe80408cdf 0xdca1f6c3ed0825 0x12fc20644138ade) (w 0x10462fa8410881b 0xb6224dc5f90935 0x184c11d456f8932 0x10822fcc3930beb)))) (q (q (q (w 0x11e420d44218be6 0x19c6237823a8be7 0x28a339c49b05b5 0x15c41b7467580ea) (w 0x89c0fa44cd899a 0x28c2d0816a8ae3 0x28431e81c08b43 0x19e61e8837a8cef)) (q (w 0x149a233c4670409 0xa241c8467b8316 0x19fe03c823a8cfb 0xdbc25d84cf08de) (w 0x12d625a823a8d03 0xf9c23e468382d6 0x8da23ec2c507cf 0x12dc1f945e58bca))) (q (q (w 0x11be237823687e7 0xa228c4b708a1 0xdaa1eac4c707aa 0xe041d6468586c2) (w 0x1a26156824a8d0f 0x183a345c3270269 0xe42346c353099a 0x5ac1a784350c36)) (q (w 0xe4230dc68d08ca 0xe041ae84cd899a 0xdbc1a783908d1f 0x133c25f84bb09a2) (w 0x1a342ce8433086a 0x15cc1ca4433832a 0x1a361998550886b 0x11ba348c4bb06e5))))) (q (q (q (q (w 0x6740bf446f899e 0x12fc23882368d27 0xc3c2c1447189a2 0x160e25d836e897f) (w 0x1002210c4210251 0x101c0204401895e 0x7660ec8204880f 0x1062257c3810721)) (q (w 0x38434ac3fb098e 0x1a5402040e18082 0x1a5e0e882368d2b 0x154234cc0b302fd) (w 0x133c338469b822a 0x19c62b9838c899f 0x186a34ec5f50721 0x11d40b8469f80f2))) (q (q (w 0x1a8e13683b68d43 0x12aa352c4d90971 0x8141a384610992 0xd6e26d835a840b) (w 0x1a7a230c30f06e1 0xb6a255c197051a 0x161c17044db86b2 0xd04179469f8982)) (q (w 0x1a9e185855085e7 0x6ca1ecc3d90005 0x44c1ed41b3880e 0x102203c16502c6) (w 0x53c34544018802 0xe1f080028d17 0x1021f0c3ff0081 0x100c02043fb87f6)))) (q (q (q (w 0x876234821c8083 0x8721ffc4b308b1 0x124c22d421d8966 0x116624984808807) (w 0x108a217c44d085d 0x131c1fd4423889a 0xf6626483d887f7 0x114a226c4c90c15)) (q (w 0x12240204453896e 0xfe622083f88083 0xf6a001c4410005 0x1a4a220c16302ca) (w 0x444097445b8162 0x1206021816088d3 0x15fa244c63d0145 0xe40a044938206))) (q (q (w 0x12de15582cc8967 0x502263c07502d5 0x7a201dc15b0076 0x18120adc3e108a6) (w 0x74416e41e986ca 0x13262d3824a88a7 0x1ec2be457f8752 0x18160e682dc8b4f)) (q (w 0xd3617d81510699 0x1022305c31105d1 0x1944126869388f2 0x1aae1ee81288d53) (w 0x1ab606e80d109f1 0x4b2357c11105b5 0x160432746b18846 0x1bc14186550816))))))) (q (q (q (q (q (q (w 0x6bc0d883e08c9f 0x1ace08686008cab 0x1ad60f2834105f5 0xec40088217007d) (w 0x12741f583b0842f 0x6b41cf43b185ba 0x1ade13a823a893b 0x192a35cc31506f9)) (q (w 0x97c35c46bb84be 0x2f405f83ac8d73 0x1afe1df85648d7b 0x8f21e5c3cb0a91) (w 0x1522109c23b0426 0x1b0e2b286c1877a 0xb120bdc18502f5 0xac095427584ea))) (q (q (w 0x1b1e1ed86548d8b 0x1b260b181650226 0x1542365c3610499 0x3740de45a38b46) (w 0x1b3e06d83e08d9b 0xa42368c479049d 0x36c0e0429187be 0x6bc0dd43df82be)) (q (w 0xb4c35746d382ae 0x18d60ac86348dab 0x1a3a36bc2810999 0x17341c846d9851a) (w 0x165e14085968db7 0x93236ec3c306f1 0x1b861b286df8562 0xdf2371c3ff08e5)))) (q (q (q (w 0x5da372c31704be 0xccc35746e7834e 0x134430886968dd3 0xea2375c2810722) (w 0x11e426c824b0d6a 0x11d40b446b586ca 0xd9415883a88ddb 0x161c269838e8ddf)) (q (w 0xbc2378c6e90666 0x17341ca46f38682 0x1b5619686d48b9b 0x272311c1230c45) (w 0x1bd611d847707da 0x5b21d8c1150761 0x4541d883590c06 0x53408081348763))) (q (q (w 0x1be62ca838e8def 0x2ca37dc0cf0379 0x1bf60c1817d033a 0x4b232cc6590381) (w 0x1bcc1d943dd87ba 0x1bce1dd837a8767 0x27237fc0d30139 0x1bd2349c24d0d26)) (q (w 0x1d41d846f581a2 0x17de2fb82368763 0x8ec125858108f5 0x129c22c824a8e03) (w 0x964334445985e2 0x1c0e2f3816a894f 0x78a325c2650c95 0x1b432641e3803e))))) (q (q (q (q (w 0x1c1625082f08c9b 0x5da383c145087d 0xe242ea47098102 0xfd401f4389870e) (w 0x78c173470b87f6 0x1b32386c60b03c7 0x63c0dd47038e06 0xac4159843e8e1f)) (q (w 0x1c4624d83948567 0xd441aa867106d5 0xf9e1f3824a8ce3 0x123217bc4a505ed) (w 0x1b8c0fb44a5899e 0x6f431e80a08dc7 0x1a1e26c86868e27 0x5aa2e4c5c90721))) (q (q (w 0xdf238ac171080e 0x6c42ea471784b2 0x180c0b84719835e 0xec60e883b08c07) (w 0x118a1adc44106b5 0x12d4263471b8656 0x1d42fa80750c1e 0x1c761aa838c8beb)) (q (w 0x110226dc4db02d1 0x1c7e0b8816900e2 0x344337c66f02e1 0xaac1d9472180da) (w 0x1c8e2c9847a8767 0x1642392c3c306f5 0x37c0e047278786 0xdf2395c15f0e53)))) (q (q (q (w 0x185c375472d8622 0x185e186811503a2 0xe3c10c827708c5 0xe141c846eb8722) (w 0x1cc61e086468e5f 0xe1434487230721 0x1c8e04182488d13 0x42619581090af9)) (q (w 0x1cce05083ed09bd 0x1cd606e82810589 0xbaa39bc5850905 0x11e412847398206) (w 0x1cf60f382508e77 0xe3a39fc0dd0381 0xdb23a0c383065e 0x52a3a1c35f060a))) (q (q (w 0x1d160e481c70186 0x1d1e07880e50091 0x1d260b4835905b9 0x18ca3a5c06702d5) (w 0xd441ac830b022a 0x14c06083e08c67 0x1d360a182c9058a 0xdba027c04f087d)) (q (w 0x15b425e816b06a6 0x1a023a7c445088e 0x125c16d47518506 0x1d4e3078168892f) (w 0x75a2b9c5730c39 0xdc2227c3d5089e 0xe3a2fec1290bfa 0xa3c38d475586ae)))))) (q (q (q (q (q (w 0x183c1ed838f04fa 0x19c03b835702c6 0x1c6e0cb817102d2 0x17ea13ec27d0e5d) (w 0x1b430d472f8ce6 0xb123abc289032e 0xdc23acc279055e 0xd4c1ac8497892e)) (q (w 0xe0c195838e8eb7 0x1d7e08d81748ebb 0xac422c83550afd 0x1222cc1e706ca) (w 0x182c173857f803e 0xd3417d81210646 0xe0433e47618622 0x65c0c485248ec7))) (q (q (w 0x1d9e14485c88ecb 0x1da603c806d09c9 0x8ea1d8c30d0761 0x96c124476b851a) (w 0x31c04a476d8106 0x192606e86488edf 0x159204dc4110135 0x129416247718786)) (q (w 0x1dce1dd8378894b 0x5ba3bac3ef0915 0xf34290416f896a 0x1dde3b88520896b) (w 0x1de629083c90ac5 0x1d1e0ce87470389 0x15923bdc7750589 0x1dfe2b1877d8776)))) (q (q (q (w 0x5fa3c0c18f0bf5 0xa3434e47838346 0x1e1e0d081768f0b 0x129606c82830949) (w 0xd8c0d783450755 0x1e2e19482e68f13 0x60a3c6c10302f1 0x171c1ca478f8ede)) (q (w 0x171e06982890592 0xea2238c4710725 0xac412547918702 0x1e5611382c68f27) (w 0x1e5e11380df0591 0x67c3ccc76f02fd 0x1b8e37182368f37 0x1c32120c24105cd))) (q (q (w 0xbec1a682090646 0x1e7619c839c8e1b 0x1bf2368c1e70da1 0x17d23cfc183018e) (w 0xe7a3d0c2810316 0x18f404e47a38346 0xe4e24d83928c7b 0x4923d2c28d0de9)) (q (w 0x12d42a441258202 0x1c860c48720896b 0x1b823d3c3650f25 0xe041c884cb08f2) (w 0x1bc3d246e18502 0xa0c03c86828f4b 0x8f424982dc8f53 0x11a2249c477093e))))) (q (q (q (q (w 0x3f40024469861a 0x1a5634a80e2893f 0x1eae089810707b5 0x123d6c0810f0d) (w 0x9dc2ea47af8242 0x1d7430e83910662 0x56439f47b18702 0x1c7e0c5871e8f67)) (q (w 0x1a1e36686870885 0x5fa192c32502f9 0x51c1d447b58162 0x11043754147875a) (w 0x1ede151839e875b 0x11023dcc0750475 0x82415447bb80ee 0x164c307816a8553))) (q (q (w 0xa42b847bd8ada 0x149c1e0851c8ae3 0x1f061a7838e8f7f 0x1f0e1ce8223073d) (w 0x9940f547c58776 0x1b406886008f8f 0x1544186852e8f93 0x154418085588f97)) (q (w 0x1f3e1c081e88f9b 0x80c0ff831503d9 0x1a6e34d85128407 0x14fa3e8c57308bd) (w 0x1b823e9c5390616 0x134431c47d58316 0x1f5e21b85770b0e 0x15223ecc061099d)))) (q (q (q (w 0x14f428984eb0f42 0x143c18585148f43 0x1f7635385608fb7 0x63c38785950bf5) (w 0x1f7e12f81ea8b2b 0x123f0c71703d5 0x43409f47e3811e 0x34430347e582b2)) (q (w 0x1fa60ae85d48fcf 0x92a3f5c18b0c39 0xd7c30f47378e6e 0x3b40e4461f8616) (w 0x1fbe04686e68fdb 0x1fc60cb82890d1d 0xdb425d85930f01 0x9409747f386ba))) (q (q (w 0x1fde0ac81288feb 0x4340b847f9821a 0x101e20386308ff7 0x1c223fec18f0de1) (w 0x184c1c647ff835a 0x22c24f4613846e 0x200e373880182ea 0x1292402c0fd023d)) (q (w 0x9cc25748078562 0x202e3d584629013 0x5c2406c6f702f9 0x2d405947bb8f76) (w 0x203e04b87988167 0x2012408c0ed0389 0x20160ba801d0b56 0xdea409c2810be9)))))))) (q (q (q (q (q (q (q (w 0x67c1ce4815878e 0x1ce240cc3c9102f 0x8441634739839a 0x76c1244211858a) (w 0xec61d8853c9037 0xd240ec3150a5d 0xec4297405780ae 0xfa409543b18aa2)) (q (w 0x15aa410c437103f 0x62c279467b8cf6 0x1492411c7650a06 0x5a2412c187032a) (w 0xd3c33e458b8b16 0x1f0420880a08cfb 0x5a2208c60b0652 0x1f060b383530d36))) (q (q (w 0x158a3aec75d0ba9 0x209e04b81670f42 0x151a414c3670ab9 0xd9c2ac482b86ce) (w 0x20be0158676905b 0x5a421c863f0141 0x40c208483186a6 0x1502208c0dd1062)) (q (w 0x157a418c5430776 0x20a2419c36506ce 0x1c5c18a88330776 0x146a414c3651062) (w 0x1c5c2a186dd104e 0x20c61c582bf06ca 0x20a441883151059 0x20c61b2877e9053)))) (q (q (q (w 0x1a7241ac1850f31 0x1d44188281032a 0x1532414c34f1052 0x20aa41bc3bb0782) (w 0x1c5c18a88330782 0x17861b483650bc2 0x107e41b841f0ad5 0xf0c1e088270f7d)) (q (w 0x8d420f838b0aca 0x17861b288290bc2 0x1f2c3e0869b1041 0x20b4297802b0822) (w 0x20c441a85e102ce 0x10461b28777012e 0x15222f0c3650ac9 0x10442f087bf8782))) (q (q (w 0x1f0617c83b48823 0x20b420883790bc2 0x1d163a283b48823 0x1582410c0971069) (w 0x14ba208c3610822 0xd9c2ad4827861e 0x7760ee82489053 0x27e21c863f013d)) (q (w 0x832415c7d702d1 0xa641cf41df83be 0x20d60d2817e9063 0x20a241bc2310bbd) (w 0x62c2a0482986c2 0xefc3a248398a36 0x7441868588877f 0x15042aa8533022a))))) (q (q (q (q (w 0x114a3a2c35106a6 0x8da229c351061a 0x10ec30881690e72 0xa041c884d709a2) (w 0x1ce620884ea846f 0x8dc29e483b8ca6 0xd3c1a9877f0a92 0x1ce42e58379104a)) (q (w 0x14ba11bc773074a 0x1d142a8853d0c2e 0x172c41286178a92 0x1dcc41d82370e72) (w 0xbc05542378bc2 0x2c60588232805f 0x16261a883530b11 0x8dc2f083bb0f81))) (q (q (w 0x13fc13987228e8b 0x15dc268867d0722 0x1a6c2c48169039a 0xd3c1a9877f0aa2) (w 0xc4417e854902ce 0xe94412861706ea 0x1d1439c83150bc2 0x17843e082370622)) (q (w 0xd9c2744237846e 0x8de11b882c86a7 0x178411b87310e71 0xa9439142378ac2) (w 0x16261b2856a89d3 0x1dc230bc3650a9d 0x178233ec23706ca 0x1b762f087c10dba)))) (q (q (q (w 0xd2a1a9c41106a6 0x24c0a882bb0416 0xd4c41983b5076e 0x191c11b867d0dba) (w 0x8de11b867d06a6 0xd4e07a80e70091 0x1582208c673071d 0x10ca11bc361046e)) (q (w 0x104c0b446738502 0x129603c84a48827 0x19f611b83650a31 0x172236ec3650a85) (w 0xd3c1408597074e 0xe0434e43a781ba 0x1aca34ec0790b2f 0x9422046b382b2))) (q (q (w 0xccc1ac882a804b 0x2ea391c18b0ffa 0xe42f84731847e 0x78417680210652) (w 0x43418687228043 0x8400d87308be3 0x56408685f10aa6 0x1405380a90316)) (q (w 0x14fc29883810242 0x6e0c586e10bc6 0x17c0b1807b0d8d 0x110c2ce81710376) (w 0x1ca408681590862 0x93424184790b0a 0x14fc158802182b2 0x152c2918569030e)))))) (q (q (q (q (q (w 0xf4c2e8405f8a2a 0x6c2b3805f014f 0x145429185690a96 0x129429f401b814a) (w 0xe043b3405f8a2a 0x110411386548153 0x12442ce82c70c32 0x112403b84d90ada)) (q (w 0x7043008443088a 0x3640c48159021a 0x14c4224c2b1058f 0x17e280805f04b6) (w 0xac428a85230036 0xd1a00dc54b0ad2 0x136426887910e82 0x110431784310aee))) (q (q (w 0x37c1f183e10962 0x1b4c38781c10362 0xeb2258c10d02b2 0x15b42c9859d0e82) (w 0xe0400384b1088a 0x6940908567000a 0xac428a818505de 0x15a4158801b00be)) (q (w 0x6e28a854b0a46 0x14e402fc3110e19 0xe0437085290be2 0x12c612e87c704ca) (w 0x110a058c0b11069 0x842a043ef87de 0x12c405880218562 0x144c290818704ba)))) (q (q (q (w 0x51c10283a88963 0x12c625885488753 0x15922a9c05f0aad 0xac425244b18962) (w 0x112622484fe8ba3 0x99422485d109e9 0x180a224c25d0a7a 0x15122e8c11503a2)) (q (w 0x62403c85d100be 0x1124295853709f2 0x112612e87c704ca 0x62403c85d10aa5) (w 0x112429a85430a0a 0x148412e87c704ca 0xa0c3bd44498962 0xac42e8c0d90aa7))) (q (q (w 0x141c28c850b09e2 0x97425884490a1a 0x1b842b1401b8036 0x126e24d82e08893) (w 0x5dc2da81850891 0x159412e853d014a 0x21400244498a92 0xa240c885c88963)) (q (w 0x180615880d90702 0x614301c0a502ed 0x1c3611a82668d8f 0x204394c18502ed) (w 0x1ce63d6801a8e63 0x159c3a2c7750b3d 0x2240bb82b10346 0x3642b4870d0a7e))))) (q (q (q (q (w 0x152c29187390a02 0x154a3b3c01b0892 0x3643b385e30562 0x148c2b487390a02) (w 0x6e00d84490a96 0x145a224c1530bf9 0x1c322a9c187031e 0x1c3600d85fd86d2)) (q (w 0x4f410d800f0e15 0x37c0be81310fca 0x4343038171019e 0x161405a86d302b2) (w 0xdbc262842f0876 0x1c2e00d800f830e 0xda438580a70a15 0x1fe2053c70d0036))) (q (q (w 0xdbc385c4c50846 0x1ce629a830f0e1b 0x69400d80a70a32 0x1d9e1b48266814f) (w 0xe40998041084d 0x32406780df0176 0x4342ce81c102c6 0x1d9c041823f02b2)) (q (w 0x10ec2c285530da6 0x1ce41b784c5085e 0xc741d440418036 0x1060538040884f) (w 0x187413b8285084d 0xac437785530d1e 0x12e425d84d90b26 0x146428b836f0702)))) (q (q (q (w 0x29c00d82ef0082 0x109e23c86de8083 0x118a39cc36f0972 0x4bc13b8285004a) (w 0x1d040ac810d0b3a 0x14d42b5830f0866 0x10ec21185930e72 0x6141b784c50976)) (q (w 0x37c0a385d48ecf 0xb0426c832f019e 0x15d432b8277050a 0xdbc1c0868f0972) (w 0x14642848517061e 0x29c02081850ece 0x36432b40418036 0xb0629484f7014f))) (q (q (w 0x8fc1e9c3d3073d 0xda42fe81870582 0xb060ac8664847f 0x13c41878767831a) (w 0x10400d823f0a12 0xc3c3fa807c847f 0x58c0b280d909ea 0x4342ce81c102e2)) (q (w 0x1eec0b4477382b2 0x10ec2c287728eeb 0x17f41b784c50846 0x10400d8185012e) (w 0x29c27845fd847e 0x8fc0c285fd0a12 0x812053c0410036 0x9dc1428205863a))))))) (q (q (q (q (q (q (w 0xe0434787eb0dde 0x195c299423f8a06 0x1b4c11f87f101b2 0x161425c84d905de) (w 0xdbc25d8593098a 0x1e5c0ab843e847f 0xa2433281bd0182 0x15ac18780d90b3e)) (q (w 0x124411f85350a0a 0xdbc26284c30b0a 0x644347423f9046 0x146428b84f10512) (w 0x6c02080a7047e 0x29e15886ca8083 0x3a11fc1b10df5 0x49a007c01b034a))) (q (q (w 0x1ec1ea83f1005a 0x16740b8816302ca 0x25c06f8159021a 0x181a1eac54303de) (w 0x3c1ea83f182b2 0x10ec020825b030e 0x6c1b784c50846 0x6c053867a801f)) (q (w 0x12e423c80a687ab 0x8544058168814f 0xe541c1838500d6 0x1b5c30d85e50c1e) (w 0x1ce42b585430502 0x10412d800f07aa 0x131421d84b908f2 0x6c1b784bb0b26)))) (q (q (q (w 0x14143a88542801f 0x96c00d800f0e72 0x11e4365400f8082 0xf561b780418972) (w 0x6c00787390a31 0x17960c3850c801f 0xd1c03587ab0959 0x18641c3846502d2)) (q (w 0x6c405f86bd075e 0x1b4c21d84b909b2 0x2fe1b784c50b0a 0x5f4098810d0279) (w 0x5942d34347834a 0x16743a0817102c6 0x1a3c145827b021a 0x57c02583470a9a))) (q (q (w 0xbbc04b80bf0d2a 0x12ec2c9842f0876 0xdbc26285850da6 0x56c127404b816a) (w 0x181c0de815f0362 0xbbc13381ef0096 0x8d425c847906d2 0xdbc26285850da6)) (q (w 0x1e43fd404b8a1a 0x10ec2f2804b09f2 0x153c286836f098a 0x43419484b28097) (w 0xa941d180bb02b2 0xbb42a240bf834a 0x7dc0818115039a 0x57c0148051025e))))) (q (q (q (q (w 0x1fac35e83290d2a 0x32405f854d0702 0x108c21784b909b2 0x130c20184bb0b26) (w 0x1614369852b061e 0x2d42a7836f098a 0x20c29580970cae 0x59403384648053)) (q (w 0x56e3d58774817f 0x7de06580d507c1 0x6f4133c15f0ca9 0x56c1a3c1f70c0e) (w 0x1b4c01484f9017e 0x12c29b825b030e 0xdbc26285850876 0x6c007850d0a9e))) (q (q (w 0xa6141867e801f 0x12e28e87390a4d 0x1e52007c01b001e 0x1eb400740d781ae) (w 0x68c2588176870f 0x12b60ac81ba875f 0x16d2258c1590381 0x1ce400d44b3814a)) (q (w 0x5dc0c284b08b4f 0x141406c80a50bcb 0x169c31384c50b0a 0x169e1c3800f0036) (w 0x119c06580d507c5 0x64413e87410962 0x1b4c06ac2190197 0xe040c8838f0722)))) (q (q (q (w 0x16142c985b50a9a 0x3c05284c50976 0x153c27c86250a9e 0xe1e1c3801b0b4e) (w 0xe1c28e86df0a4d 0xdaa1f1c4b908f2 0x2942dd45a78616 0xe1c1f185a70a3e)) (q (w 0x12b2007c00f0036 0x61c3f2401b830e 0xf8e18287f8870f 0x6c4097804d0d29) (w 0x6c08684b10da6 0xd1a256c18702b2 0x62405f815b0da6 0x1041b9434789f2))) (q (q (w 0xac402086248a3f 0x131421183e28083 0x1ce428c855f06de 0x2d425643e3801e) (w 0x16142a38305012e 0xd1c31284c50846 0x189426285850876 0x3c1f1850d0a9e)) (q (w 0x79c3d3404b8096 0x1af402880e0868f 0x3860a382c50586 0x5f4092c14d0249) (w 0x9321f1c1a5029b 0xf8a2fec2b108f6 0x12342d64619801e 0xa0c03c85ad899e)))))) (q (q (q (q (q (w 0xac425284fe8c37 0x140412e84f68caf 0x56439b81c08cf7 0x79c158818901b2) (w 0x178c2ad85310d2b 0x14ec34a85288d97 0x178c33d86cb04ba 0x12c00786190cae)) (q (w 0xd6425182f48c33 0xa0c03c87a9099e 0x79c1f185050312 0x14d42a1855f060e) (w 0x18642b4826504ba 0x82251c04b001e 0x8611a85530dc2 0x9442f9c5f30251))) (q (q (w 0xac41838159021a 0x1baa30cc55b03ce 0x164c2ce812f004a 0x120c23d843b0846) (w 0x62c0ac824b021a 0x14c2012c2b10702 0xb0a097c5e30c32 0x37c24885d5044a)) (q (w 0x172434484d5019e 0x18661c082b1095e 0xc1c22c83430049 0x14ec2a0852903ce) (w 0x842f1812f04ba 0x4342f9824e8043 0x79c183802582b2 0x157c1328535025f)))) (q (q (q (w 0x3c25180210ad2 0x92010c5130096 0x4bc295402583ce 0x4be2a5854704ca) (w 0x1432251c28d0d39 0x12c0078021025e 0x12e25980218a42 0x1b840c887310a01)) (q (w 0x8402580410ace 0x64438484f6825f 0x61433681850a82 0x57c06f858c8be7) (w 0xd0c14282770baa 0x150418287910d1e 0x15c42ea46958a76 0x79c1a1828504ee))) (q (q (w 0x13f427a87910d1e 0x12c234ec2b10a06 0x5dc0d0869d01b2 0x1a5412d8089097e) (w 0x100c2f986d3047e 0x131426184d90b0a 0x12fe15886250972 0xf9e06c83e70b3d)) (q (w 0x79c0bb81a10cf6 0x178c29f85310112 0xac425f855b0ace 0x84007812f0966) (w 0xa0c23e8792825f 0x14cc28181e701b2 0x1eb436386e10aba 0x11f613284b30562))))) (q (q (q (q (w 0x15043d683e709ed 0x14ec15881e70346 0x97423e86030a52 0x84007812f04ca) (w 0x6443d684f8825f 0x1c2427c43e78a9a 0x6842c984af051a 0xf9c257828d09f2)) (q (w 0x12cc2a684bb0b26 0x152c2a3830506e6 0x12bc14780ca87cf 0x1eb40bb84f9030a) (w 0x1e241f385370112 0x164c259854d0702 0x131425d84d90b0a 0x152c18283730972))) (q (q (w 0x4bc00785470042 0x7442fb82dc851f 0x16ac2a243e785a2 0x93c23d85930bf6) (w 0x151c132852b03ce 0xa3c3018185001e 0x4bc025854d0042 0x2043c284f888fb)) (q (w 0xe0423e817900c2 0x180c02581850a9a 0x4bc147825d0a6e 0x29c1b5404b8042) (w 0x12c29040a7860a 0x8ec03085e48097 0x1ffc28280d90506 0xa3e0d0814c825f)))) (q (q (q (w 0x7040a1815f0565 0x3640c8859f0b1e 0x4bc2b5828f0a0a 0x160426285850042) (w 0xdcc26184910976 0x15a418285270a9e 0x4be007804b0abe 0x6143ff82c10a09)) (q (w 0x6f40ab82b2851f 0x141406c86650b3e 0x15c4147856b0f5a 0x5dc29a818503ce) (w 0x4bc2a1825b0112 0x130c2c284030922 0x15a41828373098a 0x157c293854f0042))) (q (q (w 0x155a097c00f0096 0x5e408183e70b56 0xa04052855f060e 0x14d42a184b30ad6) (w 0x153c097826504ba 0x3e00780210096 0x1bba010c74f0375 0x6bc2ea83890686)) (q (w 0x8fc3ac80d70422 0x11e42c2848b037a 0x94406c82b10906 0x79c26482b103ce) (w 0x1b842b3404b8562 0x130a06bc7ff0e62 0x61c258412f8922 0x94615782748423))))))))) (q (q (q (q (q (q (q (q (w 0x84213ac215089d 0xa1413b85d501be 0x8fe11f86d3095e 0x1582147c1870ff5) (w 0xc0437440a7814e 0x1ce429142c185a2 0xf9e14487bc8713 0x7dc0de82670381)) (q (w 0x5943a542678da6 0x624133815b82b6 0x10ec21184ad08fb 0x25c3a184c50b0a) (w 0x35425744b3860a 0x1eb427c87290aea 0x13642c285930f12 0xdb425c84c50976))) (q (q (w 0x14342da854d0702 0xf4a06ac3050966 0x9cc146854d0346 0x22427c85370cc2) (w 0xc14259850d0102 0x14742a580d500c2 0x161423e40a7814e 0x11042ce40d58876)) (q (w 0x17f406f856d0caa 0x61c1f7801b0422 0x156c3d782b1000e 0x1e39c8515014e) (w 0x60406fc2710465 0xebc0d1817501fe 0x35c2e885008303 0x18da06bc2b10a7e)))) (q (q (q (w 0x7c12482a9026a 0x1eb40918121000a 0x2240bb81a302f2 0x1ce42ad800701ae) (w 0x15241c480a7001e 0x29e118820c800f 0x14f206bc1910db1 0x4d628980b10cae)) (q (w 0x19e2154c3810be1 0x4d60078007026a 0xa9427482e30745 0x6140c484ff05c7) (w 0xb8e0d282e28713 0x14bc2ac804b09fd 0x172c18c838905c6 0x56435582108097))) (q (q (w 0xf8c34d84ff01b2 0x172c025831705fa 0xc94106404b8a26 0xe8c118822105c7) (w 0x8860d282a509d2 0x88427f82c71039 0x172c007804b0562 0xf442898007026a)) (q (w 0x12e00381350b22 0x3c1bd838b0ef1 0x38209ac04b000e 0x11e42d2848b09ba) (w 0xac43708765049a 0xa041c08507012e 0x12c09a85250a36 0x12c1e885908097))))) (q (q (q (q (w 0x602025c007026a 0x12e02580e18b6e 0xf4209ac2d10de1 0x1c007837b0096) (w 0xd5c1aa858a800f 0x1e0038548801f 0x12e2025c2d10ff9 0xc0c0f3836b0e76)) (q (w 0x88608c81708303 0xe72003c0070ac9 0x564387424d85ca 0x5640c681ba858f) (w 0xe26035868285cb 0x105405681390171 0x1d3402987750802 0x4740b940538592))) (q (q (w 0x1d7c0028085015b 0x4e60b283888173 0x13aa0b9c40b0ca1 0x74c11c42c9800e) (w 0xe8c19286f683a7 0x5f403a84cf04e6 0xb2403a81730592 0x133c14184fe8473)) (q (w 0x8e40d2817300ea 0x14f42a482c900ea 0x139c3ea84ee82e7 0xac43544239800e) (w 0x8e60b9823900ea 0x1132011c0230145 0xff410c831d04f6 0xf7c3f584af019a)))) (q (q (q (w 0x13441d581bd0da6 0x10c42bb84d9088e 0x1522164c18b0702 0x18c38142398472) (w 0x42c08b80030882 0x86423384630e3e 0xeac3f584af063a 0xabc26c856d0b26)) (q (w 0x1b343438443088a 0x1d0437540038702 0x19541ef84450b26 0xd6a10cc3810e3e) (w 0x195418f809d00e2 0x134439587eb047e 0x10e42bb863f088e 0xe0406e82190862))) (q (q (w 0x1d043f4431f8a82 0x150418f800286b7 0x43427285371072 0xe00381730472) (w 0x14820b9c1d50881 0x20142da40038006 0xc27081d58346 0x18404e4239800e)) (q (w 0xe26192880c863f 0x201a1d7c0070f31 0x69427883d380de 0x8e4001850d075e) (w 0xebe037809c8473 0x8e40d185db0471 0xf8e0e886128473 0x145c1f7c2b10e69)))))) (q (q (q (q (q (w 0x1004213848a8803 0x5da200c00709c2 0x1b8220ac1a11002 0x8e400384ef031e) (w 0x8e0398022884f 0x12bc39480610ca1 0x125424683ed0b26 0x8e420083ef0502)) (q (w 0xe940db82350006 0xe940db8235084e 0x10541e9850280e7 0x1004039800709de) (w 0x6dc11a80030472 0xa3436d4073874a 0x68427c86ad02b2 0x15341c085db030a))) (q (q (w 0x143400384e70472 0x6dc11a800300e6 0x7542774073874a 0xc6400f82028473) (w 0xc04357401f823e 0x48c00f420385a2 0x5c05582cb01d2 0x3f40028085023a)) (q (w 0x7e131864706fa 0xb2e37b820b0d31 0x4842e285af0b69 0xfbe13d839087a7) (w 0x1e12200c1910809 0x44424d44058322 0x4fa213c7810666 0xf1c32344438222)))) (q (q (q (w 0x11f6131872c889b 0x2aa24ac31906f9 0x484074811f002e 0xe04202449b8246) (w 0x158c040806109fe 0x4d42a8440589d6 0x5dc2ac8381030a 0x16ac20285630f9a)) (q (w 0x100209ac40502f2 0x10161c080d509ae 0x144c2a8869b0e45 0x158c1c087cd026a) (w 0x43421081708967 0x94297442182b2 0x98c1be82fd062e 0x4d403984eb0a26))) (q (q (w 0x1082012c5590966 0x6842dc4135830e 0x1f3402585508843 0x12fe21084fe8967) (w 0x1ac426b84018802 0x1b9429783070056 0x13261c081590966 0xf7c1c8827b0ba9)) (q (w 0xcac19881af0362 0x1f5c164844709a2 0x154434d81710aee 0x62c03a83810f9a) (w 0x1d409a43318a26 0xcc4372852f060e 0x1cc2b184c90a26 0x18c2012c559004a))))) (q (q (q (q (w 0x10ec1ef84c70d92 0xcc600a8440826b 0x36c1ef80270911 0x101e20384c68913) (w 0x1cb437287df00bd 0x1f2c0e884268993 0x132435c85510a5e 0x1cc264c3a5046a)) (q (w 0x13441ef875c89cf 0x1a6c3188577088e 0x13a6289818b0aa2 0x9209ac5850269) (w 0x1b3a012c56309ce 0x1b4c20384e7819a 0x27c3184407837a 0x141e1518320813f))) (q (q (w 0x9362e281a30499 0x941e3864709d5 0xf4c18c451580e6 0x1cc28983c706f2) (w 0x9341bc43d3804a 0x941e98513078e 0x434390424d80e6 0xf1c28384ff0056)) (q (w 0x1cc012824d0a2a 0x61c03a86b287a7 0x13d40688515049a 0x9428a83c70a0e) (w 0x144a126c3d300e6 0xc9419e43d38346 0xf1c1e9839d0f86 0x10dc1f487f887a7)))) (q (q (q (w 0x4340c3807902e2 0xf1c28383d309fe 0x93412f86690f9a 0x1aec0128073078e) (w 0x9403983c7049a 0xe0417784b2804b 0x10021e9c563049b 0x144c3a184bb0b26)) (q (w 0xf4c01283810ac2 0x35c27f43d38ac6 0x942b084eb0f5a 0xfa6197871881af) (w 0x9ec1f482050755 0x1a3c369861d0516 0x16142c9818f07be 0x12e426284bb09b2))) (q (q (w 0x158428980d706de 0x158c1e980250702 0x161421184ac81af 0x1ad2102c36d098a) (w 0x1a3c25c8273096e 0x209c2ac826106de 0x3bc10282fd060a 0xe0403982bf09d6)) (q (w 0x158420284ff0316 0x940db83cf01ae 0x13141b74205874a 0x15840c58205026a) (w 0x101a09ac02501ae 0x81403a82c90e9e 0x940c58561026a 0xeba06bc56301ae))))))) (q (q (q (q (q (q (w 0x5940b5413581a2 0x1d42035c06b02d7 0xd9c39e4205846e 0xebe11b84648593) (w 0x1f221e7c3670da1 0x61c35943d38312 0x2fe11b80be87d3 0x1f9a200c2370d01)) (q (w 0x65c054440586c2 0x101e13b86888153 0x8fa1adc18f06b5 0xd9430c423f8316) (w 0x14e0a1805288cb 0xd6a256c28d0cfd 0x11f41e8415582aa 0x37c3c1435b8b9e))) (q (q (w 0x190c1b744b7846a 0xd9401285608a2b 0x14761ae80d68a37 0x4443fb45258a36) (w 0x149e1b684c50846 0x4740bc45318616 0x6843354085810a 0x14d6044853c823b)) (q (w 0x146c29a85bb0499 0xc04025424d89d6 0x5e424d85588097 0x14d629e82630112) (w 0x22412b849b02f1 0x146c29a853f0ab6 0x14ea29ac4eb049a 0x14fa1adc35b0b7a)))) (q (q (q (w 0x6dc29a835b0b7a 0x9341c5851b074a 0xd94003424d89d6 0x13ac1d281b7049a) (w 0x5e211cc239049b 0x11342a08089003e 0xe940db8363000e 0x5e424d83d0803f)) (q (w 0x2242c8825d0b7a 0xe940db85410aba 0x146c1268239003e 0x1c2db86dc803f) (w 0xe940db801f089a 0x159a00fc2390a36 0x8e400f853f0b6e 0x165200fc51b049a))) (q (q (w 0x115c395423982b2 0x101c1a187190ae2 0x1192126c1e708b2 0x11641268343050a) (w 0x6be0d7830703ce 0x936131867d000d 0xd6e00f851b0a15 0x8dc203c0250a79)) (q (w 0xf1c2c8435b86b6 0x12e1c0804a889b 0x12422bc087005d 0x484091800501d2) (w 0x1c12685590126 0x144c11b83a5036e 0x7c275835b0096 0xf1c2b140e98aa2))))) (q (q (q (q (w 0xe940db80070b22 0x13ac1ad8513046e 0x51a074c0e9003e 0xbdc1d5424d89b2) (w 0xbd41ac816885ef 0x106c20e84a10ada 0x8dc0ac810d0252 0x79c17e82f58316)) (q (w 0x1c37285cb0a5e 0x144c11b83a5036e 0x7c275835b01d2 0x6dc003844d0ac6) (w 0xd6c2898237074a 0x15621adc01f09d6 0xe940db800708fa 0x13ac1ad8513046e))) (q (q (w 0x158400fc0e9003e 0x21e04381dc81d3 0x14f42ac84c90ac5 0x1cba0eec40706c6) (w 0xccc31a435b8666 0x14dc1c0841b831e 0x77401285410a72 0xc34213444d81d2)) (q (w 0x106c295442783a2 0xe9a213c34f084e 0x3a42138545031e 0x5643588492884f) (w 0xc3432785030342 0x14cc2a6802b03a2 0xd4407484270aaa 0x14e420d8536884f)))) (q (q (q (w 0x3a4213854108cb 0x1940844427869e 0x8c22982d904a2 0xfb42c3848f0c92) (w 0x11dc2398611044a 0xa0406e86970dc6 0x143401581d1061a 0x142c28785170a12)) (q (w 0x3a42268351084e 0xaa4294402383ba 0x150411b80250a72 0x8e0118237004a) (w 0x92a032c4090141 0xac4343410984d6 0x6be1b181af03bb 0xac050881f081d))) (q (q (w 0x3a408880d1061a 0x5e42bf82488497 0x13fc090808d053a 0x1ec2128c255092a) (w 0x2840d8840b0b26 0xac40ab815f0d0e 0xac35684f90cb2 0x94408e8365061a)) (q (w 0x48427e415f81d2 0x5e4047808d000a 0x92c289815f0206 0x12e297804b0046) (w 0x1ca40ba808f093d 0x1cec032415f830a 0x63c025406586ca 0x1962025c5630aa2)))))) (q (q (q (q (q (w 0xaa402541b182b2 0x111c133424b8a5e 0x1c4a128c40d0882 0x1faa133c18b0056) (w 0xaa637783a9063a 0x772125c24b0aa1 0x9220eec18b046e 0x5a403083590c0a)) (q (w 0x10742b685ed02e2 0x59c2a9815908d2 0x140c14e830d022a 0x3a401581150e42) (w 0x79c03242d984aa 0x20940d840658562 0x14cc1868115036e 0xb642a680dd0aaa))) (q (q (w 0x14cc07480230056 0x8e025824b0aaa 0x101a025c4bf0a25 0x44c128424b86ca) (w 0x1b439085a10146 0x18c38a411381a2 0x1954128c71f0f56 0x62c2c2843b07be)) (q (w 0xea62c2801a85b3 0xf7e0c285b90aa5 0x101e286842109f1 0x3440ac83dd0381) (w 0xac297404b8096 0xdf417e80e90096 0x92c01183df04aa 0xc1c0f382f48097)))) (q (q (q (w 0x1cb42ac82f58a5e 0x12c125802304aa 0x14ac3b184f48097 0x19dc222802b0b26) (w 0xf760ac86ad0382 0xf721efc73b0811 0x57c1ee41918322 0xf760c8815f89e2)) (q (w 0x144406e802b00c9 0x2d408e84070a12 0x2d40c8406587ba 0xac39986ee8323) (w 0x3740af811d0a12 0xd041c08191080e 0x7ac032831105f6 0x14ac015811282bf))) (q (q (w 0xbc20c8c18b0c02 0x424148831d05aa 0x7cc3f584af042a 0x117424184a909ae) (w 0xb64015830703ce 0x8dc0c5852b0a8e 0x135c26f82a885ab 0x8dc1c082d9035e)) (q (w 0x9dc14282b10316 0xe0406e82b10b92 0x179c10c41af8316 0x1bbc1a1810d047e) (w 0x14b416c84d709be 0x6441c082d5035e 0xca412041918316 0xc4416c84d70fd6))))) (q (q (q (q (w 0x9420d7c2350322 0x85411442198316 0x13440f981f50fd6 0x86421c85770806) (w 0xac27383fb08d6 0xbda0f9c0db019a 0xc1c13381f3068a 0xe04295854703ce)) (q (w 0x139a0eec1dd046e 0x10ec36981bd0432 0xd041d584df0b0a 0x6bc0ee831105f6) (w 0xe040af82370316 0x92c01180e903d6 0x47427f415f8096 0x1940c881dc823b))) (q (q (w 0xf442ee4065846a 0x57c1d281b700ca 0x12c125802301d2 0x12e2c480248047) (w 0x6c2011c0230ac5 0x4641ad40658222 0x8e011856082bf 0x64619b832f08cd)) (q (w 0xf1c28341af84ee 0xac089800309ee 0x941d281b70a16 0x141c06884f08227) (w 0xc3401583c700ca 0xfa20d8c50f0a1a 0x7ce06881dd80da 0xaf410f8043045d)))) (q (q (q (w 0x19406482cd059e 0x8c40f984fb0056 0x141c2bd837705fa 0x44c1e382550536) (w 0x10e0ea83a50cfa 0x192064c76f1069 0x1514186802b0d5a 0x75406481b10086)) (q (w 0xac0324043812e 0x13ea032c50f061a 0x5643908659061a 0x374032810d0056) (w 0x25c0ea80c90086 0x3241e984f48087 0x10c2848159021a 0x10e41081d5012e))) (q (q (w 0xf1c28381f309ed 0xe940db850b0006 0x20dc2bd4065804a 0xf7c0514113878e) (w 0xac15881e700da 0x14bc2ac84ff0a92 0x1ab40f583a50ec2 0x144c04b80c90226)) (q (w 0x7541d2867d00ca 0x8e07480230086 0x142a021c06d0cdd 0xe7a001c3a50006) (w 0x1960d185b5048e 0x1562011c0230ac1 0x158c1c086b90966 0x32601186e50046)))))))) (q (q (q (q (q (q (q (w 0x8c064825f1029 0x941d386168193 0xe042328113874a 0x6c6064818501d2) (w 0x6c41d2804b0a81 0x3240db83d08097 0x9641bd41b1874a 0x12e0d8804b0046)) (q (w 0x1a820d8c5e70421 0x13da0eac76300da 0xac406e81a10e8a 0x44c36e85370006) (w 0x61407483a5036e 0x9642f440038192 0xc02580230227 0x8e0d180038ac6))) (q (q (w 0x144a025c0c90a91 0x77427f40238046 0xc07480dd034a 0x3a2001c0230096) (w 0x252001c003101e 0x5c2f74023815e 0x8040fe805b006a 0x5e12c831703b6)) (q (w 0x6f2001c0030ac1 0xe8a01ac06f0c7a 0x1c1425c404b8346 0xccc184857480b7) (w 0x14742a040af8702 0x18cc16e40c98006 0xda43e940e9822a 0x7ce199857483bb)))) (q (q (q (w 0xc1ae852503ba 0x3240c780c90702 0x32429285388193 0x1c03984e48193) (w 0xc1ae83a5036e 0xc1ae8526800f 0x7f6001830b03eb 0xc1b487db03e9)) (q (w 0x15b42c141f581c2 0x1e40c4810d02e2 0x7d6001835d03ea 0x195401c815d0279) (w 0x18403d83db0176 0x5a40b8806b02c6 0x61c08c843b085e 0xdb40be84c50262))) (q (q (w 0x1a9c07782a3034a 0x144c001835d09fe 0x32427580e103ea 0x131201cc551000e) (w 0xd740ee836d01aa 0x32427280e10a16 0xe601c853c8177 0x3263ff82e509fd)) (q (w 0x161406483a90a25 0x1494275836f098a 0x32601c800306ba 0x150205dc0030176) (w 0x32429c80390472 0x6c3ff850a81df 0x2ec27b84e50072 0xc2c1b684c50b0a))))) (q (q (q (q (w 0xc064853906ba 0x42c317401b81de 0x5c201cc3db0882 0xe403d80bb822e) (w 0xe8c3da85de80f7 0x1c27f82a3034a 0x144a003c01b0a4a 0xdbc26280d501c2)) (q (w 0x13ac292800706ba 0x78c17440078006 0xfb409a84be8193 0xc1ae836f098a) (w 0x155206ac1870a26 0x7f42a840ef83fa 0x34425840d581aa 0xd741b784c50b0a))) (q (q (w 0x110a085c0d50006 0x1ed40be85a30262 0xa8c0258329064a 0x42c0d184ff02b2) (w 0xdbc262842f00e6 0x12e06a800306ba 0x144c039c10d0c61 0xdbc262843b0096)) (q (w 0x12e06a800306ba 0x356001835d07e1 0xc1ae804b01ad 0x35e19886308097) (w 0x252085c38507dd 0x1bc2674135812e 0xd841ea415d851a 0x78e19b839483bb)))) (q (q (q (w 0x7d63d2841509fd 0x60c0fec3270ded 0x8663b783b50403 0x2b20f1c28b03c5) (w 0x37c0bf40ad8116 0x1a4a117c1a10453 0x7d42894239817a 0xedc15c813483eb)) (q (w 0x8fe05e809c826b 0xc9c123c0df0305 0x30606082388497 0x4341c3842b0c61) (w 0x94611f843e8473 0x8e406680db0e0d 0x36e03a804b07d2 0xfac21682170279))) (q (q (w 0x18c41fc8439086e 0x122408680db0322 0x17d4146827b00ea 0x10fc0a181450316) (w 0x3040c5804b0912 0x36e0fa823700ea 0x158a0c8c3bb0431 0x6b43db41f581b6)) (q (w 0xc9c0a7834a842f 0x99e191820c8433 0x12743e1839d0532 0xe72154c1ad076a) (w 0xe7c35187c304ce 0x12dc2894267876a 0x13c33a42bd83ea 0x50c1f6823f009f)))))) (q (q (q (q (q (w 0x9ac0ee423f898a 0xfb402741dd8526 0xdbc20284c50286 0x8dc06080d10096) (w 0x8fc0e0404f80ea 0x8dc025836f0e9e 0x1d404e423f80ea 0x10f40da409d857a)) (q (w 0x8f40e080d70286 0x15b42c08447098e 0x12c04e840b081a 0xaf403a82370182) (w 0x50e3ad8412813b 0x145404b80230a01 0x8dc04e81850312 0x4d204ec2bd00ea))) (q (q (w 0x3740fa854b077a 0x12140ee4135813a 0x160411e821301ae 0x131425d865d0876) (w 0x6e409a83af06de 0x36c04e80d101ba 0x27615e8075046e 0x2740fa80970321)) (q (w 0x35e06e823e813b 0x10e4013863f04a1 0x8e43188721028a 0x9e03a804b021a) (w 0x36c2b580d70d85 0x15aa06bc04b013a 0x27402580db0b66 0x62625d8626826b)))) (q (q (q (w 0xe7c139823b0b02 0x12c06d809d0ad6 0x15ac28280d7034a 0x4d428c807501b6) (w 0x13c04e804b0ad2 0x2742b481350a32 0x6941ce404f8096 0x36c04e856b0efe)) (q (w 0xb8a06bc04f0096 0x6941cf87c30532 0x141406b80db0ad6 0x8a0dac09d0096) (w 0x25c06b81b5072e 0x12c28280db0ad6 0x9cc37a4023813a 0x36c04e856b0736))) (q (q (w 0x35e011806f0096 0x10ec20b80530381 0x11dc222848d055a 0x4e426784a50182) (w 0x27428c867d0f72 0xa0c03780d10096 0x12c06d841f026a 0x9a027c023009e)) (q (w 0x146402780d70652 0x12c04e8023026a 0x42c0aa40239042 0x8ba013c0cd03c6) (w 0x9a027c4ff046a 0x1d3c25d81bd0b26 0x1d42b0802106de 0x860118513046e))))) (q (q (q (q (w 0x1e3a013c15709d1 0xed4125834b029e 0x841e08235012e 0x173c0134053809e) (w 0x17d413d828b0782 0x8c0de80cd0376 0x1ca010c0210a26 0x14c01084450ada)) (q (w 0x25c3d0804f0a26 0x6f2010c04f046a 0x842b140278e9e 0xef410b84fe8043) (w 0xeec2b0404f8042 0x1542029c0210552 0xaa401040738bbe 0x111c25e8626813b))) (q (q (w 0x1b0406e80c1837a 0x840118053013a 0x1f0c35182a680a7 0x8411a81a3073e) (w 0x1ab406085010776 0x84011804f00a6 0x9fc0e9404f8a26 0x13fc283802080a7)) (q (w 0x3360d28266813b 0x64428040d78042 0x27406b86ad0182 0x2760108023012e) (w 0x1b042b080dd004d 0x13c03a809d0776 0xd2010c0230042 0x8601080d10046)))) (q (q (q (w 0x1592011c06f0ed5 0x8641080210096 0x9e23183850dd5 0xcfa01ac3bb0199) (w 0x2f4050404b8446 0x11142f682de809f 0xccc20d87b306aa 0xccc31c409d8222)) (q (w 0x30618686e88143 0x336103820b0679 0x194a06bc25d0de5 0x6340e040db862e) (w 0xa14231413581b2 0xf8a09cc741072a 0xbbc0a6414f8666 0x5560cc8394829b))) (q (q (w 0x55e25a86e10eed 0x2a20c8c1a109e5 0xd6420840a981a6 0x882007c82b001e) (w 0x16c43e741b5830e 0x1c9c2b285e10562 0x16442b181b7096a 0x6e41e485908373)) (q (w 0x6f63bc85908373 0xe4a0dcc1b90a79 0x77606081d38666 0xb020fac3291031) (w 0x43c2be41d383a6 0x8dc1b84105820a 0x78c0858462821f 0x19c416d42078e82))))))) (q (q (q (q (q (q (w 0x18e031816a8427 0x3de2f6859301ed 0x164c2f681110141 0xe440d7838e8143) (w 0x12bc12684ca82d7 0x89c16141af8702 0x89e1e183b6842f 0x8be18580a10d21)) (q (w 0xc62003c021000d 0x8e61bd837904ca 0x8fe1c282770719 0x10a125c2bf0575) (w 0x1c405d40438056 0x9360ce88108177 0x1fb20eac19703a9 0xf241cf4251833a))) (q (q (w 0x6544094267833e 0x1b4069864484d7 0x9fe14684ce84f7 0x15620bfc19b02fd) (w 0xbbc18d428b8b9e 0x7b617781ec8527 0xd2a154c2fb0ab1 0xc4c2ac42ad85de)) (q (w 0xaf618a85588577 0xc62166c3110ab1 0xd242ac42d585de 0xb7617c855885b3) (w 0x1562090c1210ab1 0x18a42ac41238246 0xbc6305855885c7 0x156217bc6230ab1)))) (q (q (q (w 0x129c2ac42f98e5a 0xc361a6855885f7 0x1562092c2ef0249 0xbbc41443118f5e) (w 0x17e02f85588627 0x86218ac6690ab1 0xbbc11c421985de 0xbbe1ae80028473)) (q (w 0x5bc18cc3570bf1 0x5be1468079032e 0xc3218dc06d0dfd 0x1af4162430d86ea) (w 0x64c3fd42b5856a 0xc9e16682ea863b 0x6e62b081b909d5 0x4b2054c2b10151))) (q (q (w 0x122095c12b026e 0x7240a480c300ba 0x65c3b1405d838e 0x4de13982668187) (w 0x8820a4c329102d 0x51409e42218326 0xcfe0d285a88663 0x174a1a1c3610a61)) (q (w 0x1efc1bd43498b56 0xed407f868a8697 0x49a07fc17502fa 0x10ec21181710132) (w 0x2661b78607098a 0x5d62c987550b39 0x5f21a6c2bd06f9 0xd5424b42cb8596))))) (q (q (q (q (w 0x1904230434f869e 0x45438d435b8056 0x12ec2c984c50876 0x13141f6831a86eb) (w 0xc0400743778c4a 0xf0c1bf4387822a 0x97e12f854886ff 0x1522129c2530a91)) (q (w 0x3cc2a4438d878e 0x95612a854881e7 0x15221c9c3c50a91 0x98c2a44397879a) (w 0xa6e14d854884c7 0x152212bc2570a91 0xa742a442a38546 0x8ae1158548853b))) (q (q (w 0x152214fc29f0a91 0xadc2a442a18542 0xae615c8548856f 0x1522116c22d0a91) (w 0x3e42a4426184c2 0xa5614a854881f3 0x152214bc2970a91 0x3ec2a440eb81d6)) (q (w 0xb3e167854881f7 0xa9a134c2bf04d1 0xafc1e842a7857e 0x961778024857f) (w 0x1eca043c25b010d 0xd9c24342ef831e 0xea61dd828a874f 0x57a07fc3c301fd)))) (q (q (q (w 0x63c04e415f832a 0x7ce1c081f2813b 0x602186c3c30619 0x3e4167418186c6) (w 0xa6c1cf436384c2 0xebe1e4828a8757 0xdea1dec4790591 0x3e40e443c184c6)) (q (w 0xf1615d860c8787 0xb121e3c25506f5 0x40c0bd412f825e 0x2d4048417b872a) (w 0xf3602384808123 0xc721e8c45108c5 0x48c02443d380da 0xf6e0cd866c87ab))) (q (q (w 0x2e20f5c25f03d5 0xccc30f40b98336 0x4be097837287bb 0x12607580fb0091) (w 0xa9a07dc0810c75 0x3fa1efc33d0416 0xac40c040ff8336 0xa5414f820c8303)) (q (w 0x7ce1ae81f2852b 0x16a14fc19b0391 0x16e18183a703ce 0x1ea14dc29b0735) (w 0x4c0b8406b80d6 0x5ec1094015802a 0x556141815480f7 0x197a0bdc3330729)))))) (q (q (q (q (q (w 0xc0e0368237051a 0x2aa1d3c119001d 0x65c3a9435386a6 0xe9e19983a687c7) (w 0xb0a15ec2bd06fd 0x6b4289405180a2 0x14416242c38ac6 0xdfe1c483a280a3)) (q (w 0xeda0c8c19b0321 0xedc2b243ef856e 0x4341878412876f 0xa8c20084fe87e3) (w 0x10061cf83fb84e6 0x13fa201c0730735 0x6d403c8407834a 0xdbc262843b0806))) (q (q (w 0x10041fd83b7056e 0x1a0dac2370aca 0x1a9c26d4007846a 0xa642ef80730232) (w 0x17b41ce839f0652 0x131421d81870976 0x81427f823706de 0x13fc0d28007036a)) (q (w 0x6d600381b5040a 0x81427f82350161 0x1e0da80070d86 0x1ae2c9806b040d) (w 0x2c626284bb0876 0x1c2b1818b06de 0xcc40fb4007846e 0x434147815b016e)))) (q (q (q (w 0x16140ac82e50422 0x62c0adc42f0876 0xdb20dac4ff09ae 0xda42a887dd06ea) (w 0x21c18841f7846e 0xb9c194839504e6 0x76c1b6874305fa 0x6d40ad81f7098a)) (q (w 0x14f40c5823709fe 0x17fc0744087800e 0x154411b83690fba 0x1db440d81cd01d3) (w 0x62c043829d0106 0x21e003853d04ae 0x1c320dac2930241 0x21e11b8087104e))) (q (q (w 0x4340c582370131 0x21e04384eb02b2 0x5a400a8441004d 0x12ec195843b0b26) (w 0xdb40078215098a 0x15443ee869b01d2 0x62c11b816706d2 0x2c093400f810e)) (q (w 0x108c0ad82ef00fa 0x56404380070b0a 0x5a40b2816302e2 0x1e2a013c10d0316) (w 0x135c1b6838f05fa 0x5a41ab8027098a 0x14f40ed818b046e 0x3e007810d000e))))) (q (q (q (q (w 0x3e007856d0311 0x1854262843b004d 0x56a007c00f0a5e 0x113a013c4c5030e) (w 0xc2400a833d041e 0xca426d82df064a 0x9c27f81a5067e 0x16641ac816302ca)) (q (w 0x12ec21d85ed0232 0x158c003853d098a 0x189c2a88187001e 0x8c403982e6804f) (w 0xbf416b800f0ac6 0x14f4187852f03b6 0x189a003c027000e 0x92a003c0070e16))) (q (q (w 0x654370400f84da 0x1f6131834a804f 0x21e069809b0ec5 0x1261c980490395) (w 0xefa04cc25f0629 0x88c1ef409b8352 0xd2a074c2671032 0xe5c1bd415b84aa)) (q (w 0x54e0a987468313 0x9d20d2c2590699 0x136c0b18165002a 0xeaa00ac1690e92) (w 0xad40d941f78796 0x83e2d5862c840f 0x172108c30f0d89 0xe1423142238336)))) (q (q (q (w 0x8400d42598706 0x4c00680a28037 0x9dc266400d83ae 0xcc1a940a3870a) (w 0x6a40fb40338112 0x98e35286ee83ef 0x76c0f081b50009 0x6d62d582e905da)) (q (w 0xe41ab811702d1 0x88208bc139071e 0xa040a7413980da 0xecc164414f8702) (w 0xd9c0f384790942 0x88619182a883c3 0xff2133c3970781 0x4ca028c14700a2))) (q (q (w 0x240b88437085a 0x60c580010016 0x6ec0e080cf087d 0x185400141338316) (w 0x5a42b684bb0266 0xfcc000802d0882 0x4341fe83e1084a 0x704067873f0e56)) (q (w 0x5aa000c1590316 0x110437683d7070a 0xfc1fb83f507f2 0x4fc004821b065e) (w 0x26086842d027a 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,96718677692073662904385545),(1,8523808833),(3,8120705077),(4,70617772817452615671046803938804367369),(6,802269773363694759718796132377),(7,122610378850401),(10,7221300421399992395799762334818340),(11,9187509990133503410328),(13,1026937271796539457),(15,1121466134257213464),(16,5704785945),(17,1531292598487195673),(18,136897721180225),(19,572025878663045173),(20,1531277205324603421),(23,7969714099905478402181),(25,534854479687639169636777533585),(26,140204713123997),(28,14648101971933647749124),(29,11068532865973251973137),(32,8523817057),(33,22065110055966401192239129),(36,1148524019664142432),(37,138554371817693),(39,1261042532360593416),(40,65139920545477648263606003882791763998),(41,12544240887016878350356),(43,88520887705732),(45,4464643551073793753161),(46,17181450428),(47,76775977055518536274329702),(49,1387141674135920659),(50,1153060607392129205),(53,15385971734884177641525),(57,139104127500388),(61,63145550785781433046466174740629069916),(62,140204443902048),(66,125906229338245),(67,314474552489288129207978852360),(72,810731505810702365),(76,1153058407294222432),(77,140204712665269),(78,4612140935320630206489),(79,25691887514810288246521864),(80,1878069771070382140),(81,4612231018859996078140),(83,15705219276),(84,4686035998005518376985),(86,1031427680908845189),(87,38388007003783336561287228),(88,1697925784700158005),(89,119857371897885),(92,125907034874009),(93,1387141674135920645),(95,544968543817670675),(96,1603350193599430729),(97,14020097521897922011165),(100,8707908163812768448712),(101,114859759342588684935741469),(102,15906668763),(106,69823350931488),(107,1148557009912242329),(109,136904567234713),(111,1736859),(112,16980025497),(116,76473745596111278883176545),(117,106113677910112),(119,1135032458946773057),(121,106113677893728),(123,1032479775680835256241600561188),(124,106113677860960),(125,66498041368793302781075596),(127,140204444229813),(130,477431043625099282),(132,1540295949988618310),(133,1711436583985127484),(135,206716307046453),(137,136904567333065),(139,7708078258234751351925022227079186),(142,14295670812),(144,1335398),(145,1433702),(146,1400935),(149,162734700732424),(151,4464580493531580956704),(154,1441205211434975261),(155,139104932601949),(156,1387164214124322841),(161,36573991008492344408711204),(164,140754468479085),(165,131403519107230),(166,1540199),(167,4686036000207494881353),(169,106114550308913),(170,14020088505352818696221),(171,9482747918919106297916),(173,140204444393568),(174,1878069769794723865),(175,4686036001857030864949),(183,4612172453919945162781),(185,14647169704821623529523),(186,15385971734885721145397),(189,1711436584656273468),(191,12953493658),(192,572023680042541129),(196,136903694753888),(200,103915996053532),(210,136903493492838),(215,38388006990259342935556143),(216,169878909001760),(217,288265013855240208),(218,1117022465329635509),(220,869260704417824792),(222,1121513415472283712),(233,4612235514213554683964),(234,38388006895661207014055961),(236,32040223973968167777640452),(238,37783433323428591448956988),(239,1053968221517553861),(240,124831036756651288075976777),(241,1711436583582408764),(244,1720444884831969342),(245,136903761911904),(246,1630311),(249,4686036011203081052220),(250,139104932601965),(251,1139527816666587232),(254,1958059),(256,1958042),(257,195720318345317),(258,544988886930464797),(259,520009945263176621170682705642985087156240),(263,15369511093),(264,1333132015054389273),(265,881451091367652224668736913444),(267,12986944728738600394769),(268,16040419431),(270,128452353245149422426816524),(272,1067482319873949798),(273,17181450421),(275,140204444467393),(276,1736892),(277,114912724066400),(278,114912455172192),(279,68727597735996),(283,974901),(284,1153058409106579559),(287,1711436585126076507),(288,1062977070777966805),(290,1062975420436349077),(291,1736874),(293,122610177523809),(294,106114684526745),(296,140750441652377),(297,119311307448416),(298,136903762026592),(299,119311307055200),(300,217711691915340),(303,136903761928288),(304,119310501748832),(305,1697926886695223393),(307,136902150922336),(308,977397680794959969),(309,563003285439946777),(317,4464580493528828977177),(318,1711436583984922653),(319,1878069769794723860),(325,140754200338534),(327,169329153187860),(328,32040076413534074370097180),(330,139103926198368),(331,121510732996704),(333,1153060608667197536),(334,121510330343520),(335,140750441848992),(336,121509793472608),(337,139103053258848),(339,8154442781860312612961),(340,130857454583910),(342,131407344418919),(345,436901394885492752),(346,945892580172179116144766713887),(347,140202699612256),(348,140202699120736),(349,128108474212454),(350,9408960984412958433382),(351,1157564759123951713),(352,195721459196005),(353,103914385932340),(355,175930249584702),(356,188023401332809),(357,12617760924),(358,136904835899494),(359,9445723876418527690848),(362,128108407095399),(364,140203773485158),(366,16040927334),(369,1031441426146426982),(375,1441220606745387033),(376,1121526064956604518),(377,13208945181965146710114),(378,900788651863580725),(379,10268835942),(380,136904567357542),(381,1153058408100339814),(385,37783396443444093468778521),(390,77682671442750254937022566),(392,1081446),(393,16643973223),(396,37782916774054981961932820),(397,1261061225534693401),(398,169328347684884),(399,153941627371545),(400,140754468700317),(403,1121522214451314790),(417,8121000001),(419,1540300898462081097),(420,1044961022195703989),(423,4538444037068069576740),(429,545000430997020692),(433,77379369959587935748825184),(443,4686017983607008895001),(447,16980345020),(451,4612172463818771234869),(452,1941692),(454,141304224751712),(457,141304358510688),(459,141303955857504),(467,563007134804443189),(468,1148557009912373350),(470,7707625171273604751040649284182020),(471,1139547610291904614),(472,1026937276695224345),(475,17181687934),(478,227056064118857),(480,140754199715936),(481,1153027620096647264),(482,1062975420436652134),(483,140754200207456),(485,141304224292960),(486,1450143),(487,27716804681),(488,178677753790540),(489,169328347684889),(490,10604380262),(491,213862125879372),(492,216056316706820),(493,117110941851801),(494,563016480787832868),(497,114859316620739711194136605),(498,229253879201812),(499,126035128817725671611801620),(500,35737684934676),(501,3514709),(502,3547417),(503,140754602909792),(504,544975691113209906),(511,3481929),(514,4464404832802060869657),(515,16980090908),(521,4464580473187864035364),(525,4612235513113774399513),(529,3547433),(532,3416365),(535,3547437),(537,68727597662261),(538,1697925786243924028),(541,3547445),(548,797203662417756196),(549,36574359943354027390402592),(552,3252549),(555,7969952794534355280005),(556,4685968447862754517065),(557,14698422429),(559,206716709838952),(561,217710416576588),(567,229254349103172),(568,37783433354950489835864124),(570,3121461),(572,3383639),(584,3514721),(588,3449189),(592,3383655),(593,4686035991408918568989),(597,563016479579480093),(598,1531292598487392285),(600,175926223011872),(614,4612235524110300184636),(615,229254349103124),(620,3383679),(655,8121024606),(681,138550545227837),(694,3416373),(695,15532644956004581916740),(696,12101532540045925859345),(697,1697926886896533564),(699,3449141),(700,1153060608667033781),(702,3911115109376611991556),(704,3416405),(706,3547457),(707,3481957),(710,4464580475937112850464),(712,140754200207513),(713,3416445),(715,4686035995258887045140),(717,139101174407332),(718,169328817643570),(722,3449175),(723,206716307161189),(725,15369412773),(726,4685909894469320441876),(732,15369470133),(733,15369412756),(734,125908377051289),(735,12986944728738130567197),(736,139101174407316),(737,1139527816666587289),(739,37782916796570231319535641),(741,136904768659609),(742,37782916774043986845630496),(747,1351829),(748,12617949349),(757,114852565098906732856778781),(758,3416421),(765,1711437685778587708),(772,1148557009912299708),(775,1711436584052031539),(776,3449173),(781,4685909890618882261021),(784,140754468700353),(786,25233973369),(787,3080313),(789,1153060607593291957),(790,12953493668),(792,11363577188362316185625),(805,1153058409174081689),(806,10330613570576935264281),(813,186926976696405),(817,139104932921537),(818,36573843402994766131363869),(819,140754200109209),(822,117110606307481),(824,4612231013362907766876),(825,563016480385048629),(830,17047126135),(833,3394583748519790002196),(834,25233924200),(838,15301845101),(847,13909331477518141128740),(849,140754602926299),(851,15301812329),(855,1603340847951945826),(859,1531277205727518740),(863,141304224292990),(864,141304359002208),(874,195720251244645),(880,572025878663045180),(883,106115020071060),(884,1603350193800781922),(885,119697676230361338300080188),(892,1445724208050831420),(894,119859720831134),(896,4353854990343666712596),(900,103366241001625),(904,1607853793696514108),(907,136904768659657),(910,1711436585126092892),(914,140204444418241),(915,1148554808472903833),(916,12147916861),(917,1441205211435073553),(928,208915598762044),(939,4612231007312170688537),(947,544992736026566685),(948,954846687443263509),(952,141303955857534),(956,141303955292224),(958,141304224751742),(959,141303955308668),(963,12147990676),(966,12147916837),(972,1540248),(973,16980123800),(974,1153060608600219836),(975,14631313578),(977,140754468700341),(979,188025011970118),(980,3579051189256885518365),(982,12147990681),(991,141304358969440),(993,140754468577468),(994,1148557009912176828),(995,136903761911961),(997,15302459497),(1000,4686036011203349512252),(1004,229258174365781),(1008,136904768659655),(1009,117110136389781),(1015,117110941851805),(1017,4686036011203081052225),(1023,139100368904345),(1025,106115490029725),(1028,1711489362959507516),(1033,4612122914324513988633),(1036,139104932954305),(1037,8449599696438547783828),(1043,13422764137),(1047,2693517401725943939097),(1048,1153060607526142109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x183c13b82850af9 0x5a4005816502c6 0x134c21b8741051e 0x4d408681450012) (w 0x5640c5872b0376 0x434000c1270002 0x260ac85850846 0x1594005c0030a41)) (q (w 0x85400981d8805b 0xe5423784cf0706 0x4e2c9810b099a 0x144a01fc1990141) (w 0x67c0a640a1800e 0x18ac3e182a6819f 0x4d63ce82948267 0x11e02383cd0091))) (q (q (w 0xca419988190ac5 0x1262b083a5005a 0x158403681370475 0x51e12f837a826f) (w 0x4dc23b843b0639 0x84290813780da 0x13ac014807c82cb 0x15840db802d0042)) (q (w 0x13ac01483c082d3 0x12b42b18779026e 0x4de2b081690a42 0x5ba0b4c2670ac1) (w 0x3a42b1816b8d1a 0x5a42b08235016a 0x3a6290811505ae 0x30e3bc80c30ee1)))) (q (q (q (w 0xaac15882270ac9 0x1344061828b0592 0x11b4308852f08f2 0x3a42a8813701b6) (w 0x30e29081690ac2 0x144c074c0070a41 0x2c60ca80b0822b 0x5a619b803904b1)) (q (w 0x4b4095813b071d 0x1542095c02b0422 0x12ec2f682c1041e 0x1484182835f06e2) (w 0x1542096c53d0042 0x14840d385b9045e 0x9fc27f413b8042 0x54c094413b8276))) (q (q (w 0x154435381110246 0x6140cc85b909fe 0x131425d84230276 0x1a9a094c0210a42) (w 0x141658373015a 0x4840cd817f018e 0x2b601085210252 0x18403786e709fd)) (q (w 0x4b40108521015a 0x175c2e040ad8a7a 0x14f401085210b36 0x13aa056c0ad0ac6) (w 0x12ea063c0ad01c2 0x63c1b086270026 0x4e187830b0502 0x564332878709fd))))) (q (q (q (q (w 0x12ec2c0865b031e 0x158c009828106e6 0x4a635386848027 0x1ee2f687d900f5) (w 0x4a414084bb0d1a 0x12ec2c985510d4e 0x4c29080b90252 0xa7a009c56309d6)) (q (w 0x2e4275412981f2 0x4a61c981288173 0x9cc126805501f5 0x1ec17b818509fe) (w 0x1a3416085fb007e 0x154435381290aca 0x164c2f685630172 0x13ac00986270976))) (q (q (w 0x514082813c807f 0x32c13f8069016e 0x1d0425881e3058e 0x1562c9818f0216) (w 0x204026878d024d 0x106402a84ff01c6 0x1d0408580bd07ae 0x56416381e30962)) (q (w 0x164c01f8521031e 0x12ec2c2842f0846 0x158c2758627098a 0x14f405680c70026) (w 0xb41cb82228027 0x25201fc0130ac2 0x13ac0108521008e 0x158401f853d00fa)))) (q (q (q (w 0x514159403f8026 0x16fc0df803b027e 0x13542c2842f0922 0x1a34088815509ae) (w 0x13fc06c856302b2 0x158c0c785510a42 0x404123403b8a42 0x13ac01d8085000a)) (q (w 0x14f401f85210042 0x148401084eb0f5a 0x4c2b080ff0a7a 0x66c2ec862c8077) (w 0x4c01d802d008f 0xe7c13781328077 0x4c1d2802d0352 0xdea026c0b5046a))) (q (q (w 0x200a02ac177014a 0x1de402684ff0352 0x158c1d28025005a 0x9611a80130ac2) (w 0x18243e286a3054d 0x8d400985610346 0x59c1618708805b 0x1dfc2b18565005a)) (q (w 0x8d40098561004a 0x8404d8520805b 0x942b2802d09d6 0x1b41f340258ac6) (w 0x13601084ea805b 0x10e06981930085 0x10a034c79b0a65 0x1cc1ce4043821a)))))) (q (q (q (q (q (w 0x5203dc1ab1062 0x1baa00ac43b0bda 0x45c3a0803902d2 0xccc0cc80f68073) (w 0xbc08f40818222 0x5e417b81c301fa 0x932017c37b02ee 0x884178405980b2)) (q (w 0x21617c828b061a 0x97c12a81eb00bd 0x6dc0c8405f8f7e 0x41c0b184128137) (w 0x1ba4199871c814b 0x5ea056c5930bda 0x11401940b7831e 0x18c05d80388067))) (q (q (w 0x1161e5829a8073 0xfa2031c0f309fd 0x6ac0e440b981b2 0x31e14e84fe8177) (w 0x13fa065c38d0781 0xa2412480d98106 0x16401b40e384e6 0x2ac00c85cb03f6)) (q (w 0x13fa00cc08301da 0x6607180190512 0x122c26e8571040d 0x11fc23c85a507fe) (w 0xd140f383650702 0xc164830708b2 0x14ba01bc2b106d2 0x154417c803701b6)))) (q (q (q (w 0x15941b480970372 0xde1c582bf0032 0x6ca017c089005d 0xb1405e8195035e) (w 0x123202cc003042e 0x19f41588059015a 0x172c16a802f0a26 0xafc00c83690aca)) (q (w 0xb5c3e5852f0716 0xf6c0af85128033 0x69416883010aca 0x25c01b81b90032) (w 0x14f41c582bf06d2 0x642c8853c8033 0xda400540198312 0x14f200cc0190aca))) (q (q (w 0x6f200cc01904ba 0x642b283690006 0xf2403d40198a7a 0xf240d48054805f) (w 0x148400c82350076 0xde2b283690006 0x15607683c90175 0x30c02cc25109fd)) (q (w 0xc29080370a26 0x1ee2b2801906d2 0x158c03d819502ad 0x144c06184ff00aa) (w 0xc00c8521006e 0x26200cc56506d2 0x9943924055871a 0xcc17b4037806e))))) (q (q (q (q (w 0x1ee04684fe8067 0x1672041c0030a45 0xc64341408d8362 0x2426b409780ea) (w 0x7041ab86f88013 0x15b403540ad811a 0xb4c19682da80d7 0x1bc036850a8177)) (q (w 0x38e22d84fe817b 0xdba079c3ef0ac9 0x3de1c0835d04c6 0xca07dc0130229) (w 0x6542b9403384b6 0x4d431040fd8c4a 0x158a07fc3cb033e 0xc1c297407380e6))) (q (q (w 0x4163f784fe8203 0x13fa083c4750639 0xbe16b802f02ca 0x13fa085c19d09fd) (w 0x1f42b241178ffe 0x49e1da8564823f 0x112a094c1a109fd 0x4b61af830502b2)) (q (w 0x5b411e817308c5 0x19c2be41338d6e 0x13429e406780ee 0x4d615b8564809b) (w 0xfa209dc15b0ac9 0x4ec2b0413d81ba 0x8429e813d028b 0x14f209ec0070006)))) (q (q (q (w 0x1c0018021028a 0xcbc2c983ac82a7 0x234056844506ae 0x3740c3815905de) (w 0x158c09e807102a6 0x13fc03680b880e3 0xa941dd8320811b 0x1c4010853d011a)) (q (w 0x158400380030aca 0xf1c2b0408d800e 0x8429e808d0d82 0x1c001856500e2) (w 0x1644038c4eb000f 0xda400f85650776 0xd42b2408d800e 0xd60038369003e))) (q (q (w 0x11b43d4835903c1 0xd427f81370a5e 0xea4080853d030e 0x15941dd864b011a) (w 0x32c0038369003e 0x47a01ac00709d6 0x1c40038369003e 0xb342e58070803f)) (q (w 0x111420e8000811b 0x61c0ac810d00d6 0x158c00f808d0a7a 0x36c17a4001806a) (w 0x401a856300e2 0x7e39380188003 0x6200dc01b0a79 0xaf400c403581ae))))))) (q (q (q (q (q (q (w 0x1f603e8018811b 0x62039c2d700e5 0x6541d340198752 0x2161668084815b) (w 0x16a057c361015d 0x65c016405b86ce 0xbe1b4802e805b 0x142035c19500d5)) (q (w 0xb642b24051856a 0x35e3df85648197 0x159208fc3930ac9 0xee42b241378572) (w 0x54e0d584fe827b 0x13fa0aac1ad09fd 0x3b427f4157854a 0x3c607884fe81db))) (q (q (w 0x13fa045c08b09fd 0x39427f407f80fe 0x56e14b84fe81cb 0x13fa0afc2a109fd) (w 0x2d415341638546 0x59615583b6816b 0xc44018807f0155 0x1fe0ab839e8063)) (q (w 0x2ae06c80c70491 0x49a065c0cb024d 0x5425d40d98646 0x54c1d04015898a) (w 0xf40e7821c82d3 0xdaa01ec335050e 0x8429e416d886a 0x5ce03d817682df)))) (q (q (q (w 0x35200dc01b02aa 0x38427580d1031a 0xc05080ef0036 0x356203839e8037) (w 0xf2070c11f0395 0x34c097403d844a 0x6340ac840481df 0x5561e48578825f)) (q (w 0x72205ac0cd0169 0x1afc02e40cd81da 0x58c0b4417b8352 0x47c08581c882c7) (w 0x4340b5416980c6 0x5960b2870082d7 0x15820bfc7710ccd 0x4d4119418780fa))) (q (q (w 0x8040934135876e 0x62e1a185508313 0x842758521030e 0x144a0c3c5210a7a) (w 0x5140c3407180e2 0x19a0a2c5210316 0x5a40a2418784fa 0x64603e84e48317)) (q (w 0x161c16080990761 0x4640ca8631086e 0x26c02e40998aa2 0x51408f83c680bb) (w 0x64406184ea833b 0x62c2898145036e 0x14f414680968323 0x15440c883330326))))) (q (q (q (q (w 0xec2b185130316 0x10e41f58022812f 0x88c0b585128323 0x47c04b85670a7e) (w 0x25e0ce818b028a 0xf340c480f30165 0x3e608f80f90396 0x15820b5c19b02f9)) (q (w 0x8b41b14097812e 0xaac185851e82fb 0x47c1db80970aa2 0x3ac0a54097828a) (w 0xcf2075c1c9038e 0x6261ce87c30646 0x51408f80eb024d 0x25e04b8145033e))) (q (q (w 0x158c1408009016d 0x148429e80970aa2 0x2401d85128013 0xdf417e80ac8013) (w 0x144c2a8856104ba 0x3ac2a9822e81d7 0x148400480710aa2 0x60c13880b280e3)) (q (w 0x135c217813f0262 0x5640948289016e 0x24c04b85510666 0x40c290872902ee) (w 0x1c4004808902f2 0x75a004c56309d6 0x50406084510022 0xa1421485ed04b2)))) (q (q (q (w 0x2741aa85cd088a 0x444199818f05de 0x842a8841b02b2 0x32008c09701ba) (w 0xb6c14282d307a2 0x13141f6821305c2 0x12ec2c9823f0bda 0x44290400d86e6)) (q (w 0x1d9a004c5630012 0x1df42b040118616 0x2260c4812680e3 0xe7204ec0710732) (w 0x24038809d080e 0x284004807101aa 0x1e405c409d8a42 0x13ac01a856080f3))) (q (q (w 0x25c28980790a7a 0xd41858664806b 0x25c2a8809d031a 0xd629081590012) (w 0x2401a811709d5 0xe7405a839e80f3 0x3c1db409d8f86 0xd404987a3012e)) (q (w 0x44004807109d6 0x25c2a8852100f2 0x1c4032837a801f 0x14f42b080070a26) (w 0x3c00485210042 0x6140b980a08013 0x5643b3853d0b1a 0xc2c290802101ba)))))) (q (q (q (q (q (w 0x25c2a8800f0012 0x13441aa856e8013 0x52007c39508e2 0x5b2008c36d040a) (w 0x5619981990512 0x722010c17f0ac1 0x158a01ac6bf02a6 0x144c01a8065815a)) (q (w 0x3b42a8802105fe 0x64c00840358012 0x841af82ff03de 0x2401a85130222) (w 0x4a010c551012e 0xdc04d85610cda 0x1c4416040358012 0x158c19981990512))) (q (q (w 0x25c2a8803502f6 0x198a010c0210012 0x842b0800905aa 0xccc0ca800e806b) (w 0x14f42b1828103a2 0x144c2978561003e 0x1dc41bc400f8602 0x154401a800e806f)) (q (w 0x3e0108009012e 0x49c1a0805b0a5d 0x2435f802105a2 0xe1a010c00f0aa2) (w 0xd62b18333032a 0x44401a83dd0a2d 0x15440078021006b 0x6a435f8088801f)))) (q (q (q (w 0x3a038c0090043 0x8e2007c00902f6 0x158a03cc0090ee2 0x44403c856107ba) (w 0x52a007c551001e 0xedc0e481c7018a 0x22203cc10b024e 0x22600486bf02a6)) (q (w 0x28625082f3024d 0xb4427683d30862 0x2b635f8301046e 0x10dc2c381f50d5d) (w 0xc0416884eb07a6 0x154404480ad0a26 0x3e289800f0012 0x19203cc77100f1))) (q (q (w 0x15442898301001e 0x169c05084b8801f 0xbfc16880090d7e 0xd4007835f0aa2) (w 0x5aa007c551001e 0x3c0048035824a 0x28616e8126801f 0x2b612581fd0279)) (q (w 0x204c3e582fb0a79 0x154427580650ac6 0x1582059c563032a 0x14f203cc00900f2) (w 0x67c04e40b58186 0x1dc403c8097003e 0x14f204ec5610012 0x10e417d83eb0052))))) (q (q (q (q (w 0x13ac02181390a5e 0x154400780970053 0x243b8851300f2 0x2d204ec09d0ac2) (w 0x240db80b7803e 0x15843b8809d0166 0x2404b851300f2 0x5240a14079801e)) (q (w 0x1a9c35f85510232 0x2240c980790012 0x1e418580648113 0x1e628980890aa2) (w 0x7c01d407180e2 0x1e400480710ac2 0x24010856280e3 0xd44127402180f2))) (q (q (w 0x126417086af03e2 0x171c1ca847b09a2 0x1740cc82890102 0xde417d82fd0a5e) (w 0xccc2b0803b0ee2 0x1c427580210716 0x1e40078009012e 0x2202ec5510222)) (q (w 0x174009800f0066 0x6140b9400f80f2 0x13ac006822f01a6 0xc2c08881ef001e) (w 0x25c01085510666 0x1e402e8013046a 0xa2433881dc801b 0xccc088834f0332)))) (q (q (q (w 0x3429781050616 0x25c02e80210026 0x262a880790012 0x1e6a006c40b0635) (w 0x54c3bc800f819a 0xc29080218ac6 0x14ba019c5610012 0x53c27581d3011a)) (q (w 0x14842a8826b0502 0x65400483810006 0x26402c84ea80bb 0xcc02e8397046a) (w 0xc29085610a26 0x1c5c3e540598012 0x15441c5806505fa 0x1961cb83c680bb))) (q (q (w 0x1642b0805d0a79 0x152019c5130066 0x10dc2c382030052 0x12427583d30762) (w 0x8d42b08779016a 0x154428980090006 0xf1a02ac5630066 0x10dc2c382030052)) (q (w 0x12400f84eb07a6 0x1542b087790a7a 0x144c00480030a42 0x1482014c0330aa2) (w 0xf1c29e4049816e 0x75426883970bd6 0x12427583d30aee 0xa419983810ac2)))))))) (q (q (q (q (q (q (q (w 0x148428981190066 0xa600485510006 0x1482019c0750265 0x71202ac0090036) (w 0x154076810b0892 0x464004835d0616 0x14c01940598aa2 0x55c1bf403380ea)) (q (w 0x13ac0a980330a7a 0x1b5402c80550ac6 0x12ec21d85810bda 0x4641ae85a7098a) (w 0xce2a8830b0012 0x54c1e5838902c5 0xcc29080538ac6 0xce00480290036))) (q (q (w 0x154419980fd0011 0x144c014803300ab 0xabc13c80508067 0x2ec03b806707b2) (w 0x2fc052835702e2 0x136421d85ed0922 0x130c260803d07e2 0x4425c84c50976)) (q (w 0x241ae86a706da 0x64c2a881190052 0xf0a008c5130066 0x14842b183cb033e) (w 0x15400880090036 0x1a9c1b840118052 0x13ac09c856d0976 0x1544004802906ba)))) (q (q (q (w 0x4628980110066 0xec29e838b0049 0x14840088561003e 0x14f2014c0090006) (w 0x158c012877900fe 0x96290809b0ac2 0x941c581730075 0x2400185210136)) (q (w 0xe240aa40258022 0x442b085630352 0xce00480030a42 0x14bc030802b010d) (w 0x74c0d2819b02ee 0xe040cc82890076 0x158401280330716 0xc290802909d6))) (q (q (w 0x9600880090aa2 0x1408883dd0241 0x9400885510116 0x4a002c09b02ee) (w 0x158c00880250b86 0xa6004801b0a42 0xf6009807b0b81 0xf4069831f0b81)) (q (w 0x13ac2d384c507da 0x6c2b185210052 0x942a8800906ba 0x1fcc2a840298022) (w 0x54002403d8012 0x1a9c014803d0a42 0x242a8802506ba 0x7dc2b140058022))))) (q (q (q (q (w 0x6c29080330026 0x5600280110012 0xc29080650ac1 0x44002803f0012) (w 0x73434f86248007 0x24063807b0492 0x1a9c2a881110666 0x5401f82530006)) (q (w 0x7ca00dc0050022 0x242a8801b0332 0x6e00180150d4e 0x440028105007d) (w 0x54353803d0a42 0x66405740058006 0xc00d852f000a 0xe0048551002a))) (q (q (w 0x72a002c397028d 0x4c2894009879a 0x39407883d48023 0x47c0794013838a) (w 0x6e2d58002802b 0xa012c3170005 0xbb4001402983b6 0xf617380028067)) (q (w 0xa01fc33b0005 0xbac00140518236 0x16619c800280ab 0xa02ec1df0005) (w 0x3240014017802e 0x1c6120800280cf 0xa03bc3270005 0x206c0014079859a)))) (q (q (q (w 0x1fe171800280f7 0xa040c2bb0005 0xebc00140878b7a 0x6600c80028113) (w 0xa045c3490005 0xf140014097836a 0x26e08980028133 0xa04ec5bb0005)) (q (w 0x17c0014085810a 0xbe017800280bf 0xa000c0010005 0x914001407380e6) (w 0x2ce07f8002815f 0x272001c0db0005 0x2d628981210fc6 0xdf205bc3cd0129))) (q (q (w 0x1f42045c0790116 0x15401982fd0652 0x13b4003852280ab 0x65405180388173) (w 0x12ec2c984c50876 0x144a01cc23706de 0x28e29080018002 0x2ee29780430a25)) (q (w 0x164c413812b0a5d 0xdbc26284bb0846 0x2fe1c082370132 0x158c05f832901f9) (w 0x2fe2b084eb016a 0x16601f8059014d 0x16602c80970a25 0x54c1d14097817e)))))) (q (q (q (q (q (w 0x1141bb80c182ae 0xf4c0a98388808b 0x11431284c50876 0x13ac04b80070a42) (w 0x158a022c561017e 0xf204bc0b50072 0x47c065805d0142 0xb3a050c045002a)) (q (w 0x87c00e809100c6 0x94c106804b00f6 0xf4c085404b80fe 0xdc426283890876) (w 0x8dc050804b104e 0x11400a811f0196 0x148405a809702ce 0x12e27580b5000e))) (q (q (w 0x131425d843b02e9 0x12c2b04063832a 0x3ba02cc0590097 0x3041cd882704e6) (w 0x32c053407f8132 0xfc022804b0d7e 0x1afc1db82ab00fe 0x1fe022804b09d6)) (q (w 0xa6c079803f0419 0x1c29086bf0196 0xfc03f8560807f 0x13ac02c80070a42) (w 0x1c2003c0450096 0xdf4154830d0646 0x28c03c83790fc2 0xc42003c0070116)))) (q (q (q (w 0x3d4020825708ae 0xfe2b0800705ee 0xfc04180e90169 0x24c056879e807f) (w 0x10601f80070462 0x32c02e80f90155 0x10412b8015023e 0x158200ac03f000e)) (q (w 0x5600a80b501d2 0x1c00a80790b95 0x2c401c84e4800f 0x3e0a9800e802b) (w 0x83201cc0070075 0x14f201fc15b02be 0x2c41b74041800e 0x12e289804586ba))) (q (q (w 0x73403980810079 0xd741b784bb07ca 0x145c07184eb00ea 0x4aa01ec0410096) (w 0x131425d84230b26 0x14241c08625061e 0xd6a025c51709c2 0x114275853300ea)) (q (w 0xd74003853d0096 0x134290403d807a 0xf601e8007008b 0x1384312815d0975) (w 0x1892025c0070a16 0x1da418e856d0976 0xf4a025c0070096 0xdbc02cc4c50876))))) (q (q (q (q (w 0x12c28b84eb06ba 0x541b7403d807a 0x560038513046e 0x47c1db81370129) (w 0x562b1803d002a 0x3ea01ec059021d 0x5600a804b800e 0x11e415481e50f4d)) (q (w 0x189c07b84b90682 0x98401840598102 0x158c00a80ed00b2 0x144c33980408063) (w 0x58401f817c80b3 0x16408f80e10196 0xc42b1812301da 0x2c422f4031802a))) (q (q (w 0x158c00388270a7a 0x14f2018c0310a26 0x1c28985630ce6 0x10ca018c03102d2) (w 0x128c29e403f8512 0x1c28985630326 0x81429e40598062 0x144c00380f900bb)) (q (w 0x3ec00a803100b2 0x8a200ac039000e 0x12c00a8007033e 0x7e41be40158ac2) (w 0x5403c8077010a 0x42c05b80128063 0x4e00a80a3011a 0xe5c003826906f9)))) (q (q (q (w 0x54051807906f2 0xc8c033404b8026 0x1f1c154830d0412 0xdf4009804b00b3) (w 0x1e400380a306f2 0x4e003803b002a 0x1c2a081d509c9 0x65c2cb404b8026)) (q (w 0x13bc069861a80cf 0x40c025828300ce 0x1c04680310ed2 0x1dc402f85130026) (w 0x5403c837d06f2 0x158c14180668063 0x4c00387690082 0xde43b8805f0a26))) (q (q (w 0x16400a807906fa 0x1c1bc837d0062 0x4e01c801500f2 0x1c009803b0145) (w 0x540448013802a 0x540098019008a 0x42c3cc4007800e 0x42c0a680068027)) (q (w 0x5c0f68006802b 0xc63ab85128033 0xa24018843309c1 0x144c016800c8063) (w 0x3600a803109da 0x13bc28b830504f5 0x1c00a800d0ace 0x144a006c007006a))))))) (q (q (q (q (q (q (w 0x164c019810307c6 0x131425d83290876 0xc14144868502da 0xc60cc80070052) (w 0x54018805d0021 0xea018c0070626 0x340188035810e 0x18418e400d8ac2)) (q (w 0x158a018c25b00f6 0x7b400b400d801a 0x2a437084e48073 0x9400c8037032e) (w 0xea00cc015001a 0x6428981ed002e 0x3200bc007001a 0xda00cc0070072))) (q (q (w 0x34c00680250b5a 0x642a0806f0506 0xc00a801709de 0x41c1c84003801a) (w 0x66402a400d832e 0x5e01485610036 0x740cc80550ac1 0x94c014807b0122)) (q (w 0x3403684ea8033 0xe0400c82730a26 0x1bf2006c003002a 0xedc09381370432) (w 0x34003811f0462 0x5c00a400d8006 0x15c1674017801a 0x8ac106401983fe)))) (q (q (q (w 0x23c01980d90032 0x8c4014807b0036 0x27200cc11f04a6 0x3400b80190486) (w 0x36003800303da 0x14fc05e81910639 0x142c182803c802f 0x66003801509ca)) (q (w 0x4427583050605 0x1c00680150032 0x3400b84ec8033 0xec00a80190a26) (w 0x2024018400d801a 0x131425d843b0b26 0x144c0cb830508be 0x12ac0084017800e))) (q (q (w 0x158400a80170a7a 0x3e400a4011801a 0x4400180f8802f 0x3401a8015001a) (w 0x33c00180050ac6 0x39c0044003800e 0x13ac326852e800b 0x3623c83468013)) (q (w 0x604008c0030a5d 0xef40034019800e 0x6600c8560803b 0x144c00a803f0ac5) (w 0xd6402d40258ac2 0x14bc1a0819307e2 0x3c00181270a26 0x1c01280190d7e))))) (q (q (q (q (w 0x79c29740198ac2 0x1ac0c382910212 0xcbc19b8391014a 0x434031819502e2) (w 0xe041af80190a26 0x131421d84b908f2 0xc1422f84bb0b26 0x14a012c0070006)) (q (w 0xf428940298032 0x1c27583050052 0x9405985628053 0xaac00e40258032) (w 0x7408f83b6803b 0xdc425c80030a12 0x9400c835f060a 0xd0402d401d800e))) (q (q (w 0x16742718359024e 0xdc4262843b07a6 0x65c003835f060a 0x9408f801d0026) (w 0x5c01480030032 0x4e2b08019004a 0x6ca006c00d000d 0x169426e81e9009e)) (q (w 0x102422a85710592 0x11641c08345001a 0x79c158802b0ac6 0x13ac2978101000e) (w 0x360038003036e 0x3405d83c9001d 0x36009800309d6 0x27a007c0650025)))) (q (q (q (w 0x1d40178563032a 0xac086800f0a7a 0x34009851309d6 0x6dc010400d8022) (w 0x7c289853d004e 0x124006801300fa 0x144c1b481b7001a 0xb4205400d8026)) (q (w 0x54001800909d6 0xda40db80490a26 0x2600a80130a26 0x13ac29e802f0ac5) (w 0x1a2007c0130a26 0x13aa001c0030012 0x5428980030086 0x82c0a882ac8007))) (q (q (w 0x141db81270496 0x3400987710006 0xa340b24003800e 0x8c1e7846c800b) (w 0xc032853d000e 0x260088013002a 0x79c004800509c9 0x1943b482370022)) (q (w 0x54289800300fa 0x1c009800d0ee2 0xc03e8065001e 0x2a001c0470026) (w 0x1482002c003022a 0x4740b740098006 0x1600284eb0012 0x13ac002812f0011)))))) (q (q (q (w 0x144a002c0030016 0xc00480010172 0x474000c003022a 0x634068812c8017) (w 0x13ac00380090016 0x3602680088017 0x3e2b0800b8016 0x3740c7882f0a5d)) (q (w 0x26c00481590012 0x5e40004011801e 0x2ba009c0010036 0x1f8c028823100e6) (w 0x13ac00080110026 0x4ec0074001801a 0x4d2006c001000a 0x340b784ed01ae))) (q (w 0x2400280010016 0x158400181148003 0x404380a2800b 0x404380050006) (w 0xe09280068003 0xc0c1800101bd 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h64 h84 h89 h91 h92 h93 h95 h105 h107 h120 h123 h125
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u20 := (R (R (R Z3995 u56 56) u84 84) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u43 := (R (R (R Z4143 u56 56) u107 107) u120 120)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1868,Z3386,(R u1 Z6 1)⟩,⟨Z478,Z2341,Z3722,Z478⟩,⟨(R u83 (R u65 Z849 65) 83),(R u20 Z2651 20),Z3977,(R u83 (R u65 Z849 65) 83)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R u57 Z3106 57),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩,⟨⟨Z87,(R u101 Z1937 101),Z3512,Z87⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z2370,Z3784,(R (R (R Z571 u11 11) u28 28) u44 44)⟩,⟨(R u91 (R u83 Z958 83) 91),(R u37 Z2710 37),(R (R Z4075 u56 56) u120 120),(R u91 (R u83 Z958 83) 91)⟩,⟨(R u93 Z1532 93),(R Z3208 u125 125),(R u93 Z1532 93),(R u93 Z1532 93)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u105 Z2145 105),Z3613,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u7 Z725 7),Z2439,Z3862,(R u7 Z725 7)⟩,⟨(R u22 Z1102 22),Z2806,Z4138,(R u22 Z1102 22)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3296,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z2267,Z3663,Z440⟩,⟨Z779,(R Z2567 u58 58),Z3942,Z779⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R u57 (R u43 Z3002 43) 57),(R (R Z4162 u56 56) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z1758,Z3327,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u101 Z1892 101),Z3432,(R u1 Z36 1)⟩,⟨Z482,Z2345,Z3756,Z482⟩,⟨(R u20 Z868 20),Z2661,Z4022,(R u20 Z868 20)⟩,⟨Z1512,(R u57 Z3117 57),Z1512,Z1512⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z2035 u39 39) u56 56),Z3528,(R u20 Z160 20)⟩,⟨(R u75 Z581 75),Z2379,Z3792,(R u75 Z581 75)⟩,⟨(R (R u20 (R Z992 u19 19) 20) u28 28),Z2753,Z4105,(R (R u20 (R Z992 u19 19) 20) u28 28)⟩,⟨Z1539,(R Z3232 u64 64),Z1539,Z1539⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z2169 u122 122),Z3618,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z758,(R (R Z2461 u44 44) u64 64),Z3868,Z758⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2843,(R (R Z4149 u56 56) u120 120),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R (R Z1655 u92 92) u95 95),Z3303,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩⟩,⟨⟨Z447,(R Z2271 u107 107),Z3675,Z447⟩,⟨Z791,(R (R Z2589 u113 113) u122 122),Z3955,Z791⟩,⟨(R (R Z1310 u28 28) u58 58),Z3052,Z4166,(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u39 39),Z3335,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R (R Z1788 u3 3) u33 33) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z1907 37),Z3437,(R u1 Z42 1)⟩,⟨(R Z487 u73 73),Z2351,Z3762,(R Z487 u73 73)⟩,⟨(R u22 (R u20 Z877 20) 22),Z2675,Z4029,(R u22 (R u20 Z877 20) 22)⟩,⟨Z1516,(R (R Z3181 u58 58) u64 64),Z1516,Z1516⟩⟩,⟨⟨Z182,(R u121 (R u105 Z2096 105) 121),Z3563,Z182⟩,⟨(R u93 Z635 93),(R u43 Z2388 43),Z3825,(R u93 Z635 93)⟩,⟨Z1023,Z2770,Z4111,Z1023⟩,⟨Z1563,(R Z3236 u64 64),Z1563,Z1563⟩⟩,⟨⟨(R u7 Z343 7),(R (R u43 (R Z2195 u11 11) 43) u44 44),Z3635,(R u7 Z343 7)⟩,⟨Z770,(R u57 Z2490 57),Z3876,Z770⟩,⟨(R u83 (R u71 Z1174 71) 83),(R u57 Z2920 57),(R (R Z4154 u56 56) u120 120),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z1726,(R Z3314 u120 120),Z1726,Z1726⟩⟩,⟨⟨Z454,(R u105 (R u101 Z2320 101) 105),Z3710,Z454⟩,⟨Z798,Z2615,Z3962,Z798⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R (R Z3076 u28 28) u44 44) u58 58),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1819,Z3351,Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 Z1913 37),Z3469,(R u65 Z65 65)⟩,⟨Z557,Z2365,Z3778,Z557⟩,⟨(R u22 Z882 22),(R (R Z2696 u84 84) u120 120),Z4033,(R u22 Z882 22)⟩,⟨(R u22 Z1520 22),Z3204,(R u22 Z1520 22),(R u22 Z1520 22)⟩⟩,⟨⟨Z247,(R (R Z2139 u41 41) u44 44),Z3569,Z247⟩,⟨Z676,Z2418,Z3858,Z676⟩,⟨(R u22 Z1088 22),Z2784,Z4134,(R u22 Z1088 22)⟩,⟨Z1609,(R (R (R Z3263 u95 95) u123 123) u125 125),Z1609,Z1609⟩⟩,⟨⟨(R u71 Z366 71),Z2263,Z3656,(R u71 Z366 71)⟩,⟨Z774,(R Z2562 u58 58),Z3880,Z774⟩,⟨(R u22 (R u20 Z1193 20) 22),(R u57 Z2927 57),(R (R Z4158 u56 56) u120 120),(R u22 (R u20 Z1193 20) 22)⟩,⟨(R Z1735 u33 33),Z3319,(R Z1735 u33 33),(R Z1735 u33 33)⟩⟩,⟨⟨Z459,Z2333,Z3716,Z459⟩,⟨Z803,(R u83 Z2627 83),Z3973,Z803⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z1846,Z3380,Z1846,Z1846⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1870,Z3388,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z479,Z2342,Z3724,Z479⟩,⟨Z864,Z2655,Z3978,Z864⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R u57 Z3110 57),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u20 Z155 20),(R u101 Z1939 101),Z3515,(R u20 Z155 20)⟩,⟨(R (R Z572 u28 28) u44 44),Z2371,Z3786,(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u101 Z2729 101),Z4076,(R u91 (R u83 Z961 83) 91)⟩,⟨(R u93 Z1533 93),(R (R Z3209 u122 122) u125 125),(R u93 Z1533 93),(R u93 Z1533 93)⟩⟩,⟨⟨(R u71 Z320 71),(R u105 Z2150 105),Z3614,(R u71 Z320 71)⟩,⟨(R u75 (R u71 Z736 71) 75),(R (R Z2456 u44 44) u64 64),Z3863,(R u75 (R u71 Z736 71) 75)⟩,⟨(R u7 Z1137 7),Z2817,Z4139,(R u7 Z1137 7)⟩,⟨Z1648,Z3297,Z1648,Z1648⟩⟩,⟨⟨Z443,Z2268,Z3665,Z443⟩,⟨Z780,Z2579,Z3948,Z780⟩,⟨(R u57 Z1244 57),(R u57 Z3010 57),(R (R Z4163 u56 56) u120 120),(R u57 Z1244 57)⟩,⟨(R Z1760 u97 97),Z3328,(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1901 101),Z3433,(R u1 Z37 1)⟩,⟨Z483,Z2346,Z3758,Z483⟩,⟨(R u22 Z869 22),(R u20 Z2662 20),Z4025,(R u22 Z869 22)⟩,⟨Z1513,Z3158,Z1513,Z1513⟩⟩,⟨⟨(R u20 Z161 20),Z2048,Z3530,(R u20 Z161 20)⟩,⟨(R Z598 u92 92),Z2382,Z3820,(R Z598 u92 92)⟩,⟨(R (R u20 (R Z994 u19 19) 20) u28 28),Z2758,Z4107,(R (R u20 (R Z994 u19 19) 20) u28 28)⟩,⟨Z1542,(R Z3233 u64 64),Z1542,Z1542⟩⟩,⟨⟨(R u7 Z336 7),(R (R u43 (R Z2191 u41 41) 43) u44 44),Z3619,(R u7 Z336 7)⟩,⟨Z761,Z2481,Z3873,Z761⟩,⟨(R u71 Z1165 71),(R (R Z2855 u103 103) u120 120),Z4150,(R u71 Z1165 71)⟩,⟨(R (R Z1657 u92 92) u95 95),Z3306,(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩⟩,⟨⟨Z450,(R u37 Z2278 37),Z3689,Z450⟩,⟨Z794,(R (R Z2591 u113 113) u122 122),(R (R Z3956 u56 56) u120 120),Z794⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R (R Z3073 u44 44) u58 58) u64 64),Z4167,(R (R Z1311 u28 28) u58 58)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z3337,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 Z1910 37),Z3439,(R u1 Z44 1)⟩,⟨(R u91 (R u75 Z525 75) 91),Z2353,Z3763,(R u91 (R u75 Z525 75) 91)⟩,⟨(R u20 Z878 20),Z2676,(R (R Z4030 u56 56) u120 120),(R u20 Z878 20)⟩,⟨(R u22 Z1517 22),(R Z3183 u58 58),(R u22 Z1517 22),(R u22 Z1517 22)⟩⟩,⟨⟨Z185,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z3564,Z185⟩,⟨(R (R Z647 u69 69) u73 73),(R u43 Z2389 43),Z3830,(R (R Z647 u69 69) u73 73)⟩,⟨(R (R Z1049 u5 5) u29 29),(R u22 Z2771 22),Z4112,(R (R Z1049 u5 5) u29 29)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z3258 u123 123) u125 125),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩⟩,⟨⟨(R u7 Z344 7),Z2260,Z3645,(R u7 Z344 7)⟩,⟨Z771,(R u57 Z2493 57),Z3877,Z771⟩,⟨Z1182,(R u57 Z2922 57),Z4155,Z1182⟩,⟨Z1729,(R Z3315 u120 120),Z1729,Z1729⟩⟩,⟨⟨Z455,Z2329,Z3712,Z455⟩,⟨Z800,(R Z2616 u19 19),Z3965,Z800⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z1335 u89 89) u92 92),(R (R Z1335 u89 89) u92 92)⟩,⟨(R Z1842 u44 44),Z3353,(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 Z1915 37),Z3508,(R u65 Z67 65)⟩,⟨(R (R Z568 u11 11) u44 44),Z2367,Z3780,(R (R Z568 u11 11) u44 44)⟩,⟨Z899,(R (R Z2698 u84 84) u120 120),Z4070,Z899⟩,⟨(R u93 Z1527 93),(R (R Z3205 u122 122) u125 125),(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3570,(R u22 Z261 22)⟩,⟨Z704,(R (R Z2430 u103 103) u107 107),Z3859,Z704⟩,⟨(R u22 Z1089 22),Z2796,Z4135,(R u22 Z1089 22)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3291,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z2264,Z3658,(R u71 Z367 71)⟩,⟨Z775,(R Z2563 u58 58),Z3881,Z775⟩,⟨(R u22 (R u20 Z1194 20) 22),(R (R u57 (R Z2929 u41 41) 57) u58 58),Z4159,(R u22 (R u20 Z1194 20) 22)⟩,⟨Z1752,Z3321,Z1752,Z1752⟩⟩,⟨⟨Z460,Z2335,Z3718,Z460⟩,⟨Z804,(R (R Z2641 u113 113) u123 123),Z3974,Z804⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R Z3101 u92 92) u122 122) u123 123),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z1860,Z3382,Z1860,Z1860⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3390,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,⟨Z480,Z2343,Z3745,Z480⟩,⟨(R u22 (R u20 Z865 20) 22),(R u20 Z2656 20),Z3979,(R u22 (R u20 Z865 20) 22)⟩,⟨Z1500,(R u57 Z3111 57),Z1500,Z1500⟩⟩,⟨⟨(R u20 Z157 20),Z2022,Z3519,(R u20 Z157 20)⟩,⟨(R u75 Z576 75),Z2374,Z3787,(R u75 Z576 75)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u101 Z2736 101),Z4077,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R u93 Z1536 93),Z3211,(R u93 Z1536 93),(R u93 Z1536 93)⟩⟩,⟨⟨(R u71 Z321 71),(R u105 Z2152 105),Z3615,(R u71 Z321 71)⟩,⟨(R u71 Z740 71),(R (R Z2458 u44 44) u64 64),Z3864,(R u71 Z740 71)⟩,⟨(R u7 Z1143 7),Z2824,Z4147,(R u7 Z1143 7)⟩,⟨(R (R Z1653 u92 92) u95 95),Z3300,(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩⟩,⟨⟨Z444,Z2269,Z3666,Z444⟩,⟨Z787,Z2580,Z3951,Z787⟩,⟨(R u57 Z1245 57),(R u57 (R u43 Z3011 43) 57),(R (R Z4164 u56 56) u120 120),(R u57 Z1245 57)⟩,⟨Z1765,Z3331,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3434,(R u1 Z39 1)⟩,⟨Z485,Z2348,Z3759,Z485⟩,⟨(R u22 (R u20 Z875 20) 22),(R u20 Z2663 20),Z4027,(R u22 (R u20 Z875 20) 22)⟩,⟨(R u22 Z1514 22),(R (R Z3179 u58 58) u64 64),(R u22 Z1514 22),(R u22 Z1514 22)⟩⟩,⟨⟨(R Z163 u3 3),Z2055,Z3531,(R Z163 u3 3)⟩,⟨(R (R Z625 u5 5) u29 29),(R u43 Z2383 43),Z3821,(R (R Z625 u5 5) u29 29)⟩,⟨(R (R u20 (R Z995 u19 19) 20) u28 28),(R u22 Z2760 22),Z4109,(R (R u20 (R Z995 u19 19) 20) u28 28)⟩,⟨Z1545,(R Z3234 u64 64),Z1545,Z1545⟩⟩,⟨⟨(R u7 Z339 7),(R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44),Z3620,(R u7 Z339 7)⟩,⟨Z764,Z2484,Z3874,Z764⟩,⟨(R u83 (R u71 Z1167 71) 83),(R (R Z2856 u103 103) u120 120),Z4151,(R u83 (R u71 Z1167 71) 83)⟩,⟨Z1712,Z3309,Z1712,Z1712⟩⟩,⟨⟨Z452,(R u101 Z2304 101),Z3707,Z452⟩,⟨Z796,(R (R Z2592 u113 113) u122 122),Z3957,Z796⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z3074 u28 28) u58 58) u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3339,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 Z1911 37),Z3446,(R u1 Z45 1)⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z2358,Z3764,(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107)⟩,⟨(R u20 Z879 20),Z2681,Z4031,(R u20 Z879 20)⟩,⟨(R u22 Z1518 22),(R (R Z3184 u58 58) u64 64),(R u22 Z1518 22),(R u22 Z1518 22)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z2117,Z3566,(R (R Z188 u67 67) u84 84)⟩,⟨Z652,Z2392,Z3833,Z652⟩,⟨(R (R Z1072 u69 69) u86 86),(R u22 Z2772 22),Z4113,(R (R Z1072 u69 69) u86 86)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R (R Z3259 u95 95) u123 123) u125 125),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩⟩,⟨⟨(R u71 Z363 71),Z2261,Z3652,(R u71 Z363 71)⟩,⟨Z772,(R u57 Z2499 57),Z3878,Z772⟩,⟨(R u22 Z1184 22),(R u57 Z2923 57),Z4156,(R u22 Z1184 22)⟩,⟨Z1732,Z3317,Z1732,Z1732⟩⟩,⟨⟨Z456,Z2330,Z3713,Z456⟩,⟨Z801,(R Z2618 u19 19),Z3968,Z801⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z3095,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,⟨(R Z1843 u44 44),Z3372,(R Z1843 u44 44),(R Z1843 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1931,Z3509,(R u65 Z69 65)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z2368,Z3782,(R (R (R Z569 u11 11) u28 28) u44 44)⟩,⟨Z910,(R u37 Z2703 37),Z4072,Z910⟩,⟨(R u93 Z1529 93),(R (R Z3206 u122 122) u125 125),(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3609,(R u22 Z267 22)⟩,⟨(R u7 Z713 7),(R (R Z2434 u103 103) u107 107),Z3860,(R u7 Z713 7)⟩,⟨(R u22 Z1097 22),(R (R Z2802 u86 86) u120 120),(R (R Z4136 u56 56) u120 120),(R u22 Z1097 22)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3293,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z2265,Z3660,(R u71 Z368 71)⟩,⟨Z777,(R Z2565 u58 58),Z3883,Z777⟩,⟨(R u22 Z1196 22),(R u57 Z3000 57),Z4160,(R u22 Z1196 22)⟩,⟨Z1753,Z3322,Z1753,Z1753⟩⟩,⟨⟨Z462,Z2339,Z3719,Z462⟩,⟨(R u83 (R u65 Z840 65) 83),Z2647,Z3975,(R u83 (R u65 Z840 65) 83)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R (R (R Z3102 u92 92) u122 122) u123 123),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩,⟨Z1865,Z3384,Z1865,Z1865⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u101 Z1891 101),Z3412,Z35⟩,⟨Z481,Z2344,Z3746,Z481⟩,⟨(R u20 Z866 20),(R u20 Z2657 20),Z4019,(R u20 Z866 20)⟩,⟨(R u22 Z1511 22),(R u57 Z3116 57),(R u22 Z1511 22),(R u22 Z1511 22)⟩⟩,⟨⟨(R u20 Z158 20),Z2029,Z3524,(R u20 Z158 20)⟩,⟨(R u75 Z579 75),Z2377,Z3791,(R u75 Z579 75)⟩,⟨(R (R u20 (R Z991 u19 19) 20) u28 28),(R u101 Z2742 101),Z4078,(R (R u20 (R Z991 u19 19) 20) u28 28)⟩,⟨Z1538,Z3230,Z1538,Z1538⟩⟩,⟨⟨(R u71 Z330 71),Z2156,Z3616,(R u71 Z330 71)⟩,⟨(R u75 (R u71 Z742 71) 75),(R (R Z2460 u44 44) u64 64),Z3866,(R u75 (R u71 Z742 71) 75)⟩,⟨(R u7 Z1149 7),(R (R Z2829 u39 39) u56 56),Z4148,(R u7 Z1149 7)⟩,⟨(R (R Z1654 u92 92) u95 95),Z3302,(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩⟩,⟨⟨Z446,(R Z2270 u107 107),Z3670,Z446⟩,⟨Z790,(R (R Z2588 u113 113) u122 122),Z3953,Z790⟩,⟨Z1288,(R u57 (R u43 Z3013 43) 57),Z4165,Z1288⟩,⟨(R u43 Z1773 43),Z3333,(R u43 Z1773 43),(R u43 Z1773 43)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1905,Z3436,(R u1 Z40 1)⟩,⟨Z486,Z2349,Z3760,Z486⟩,⟨(R u22 (R u20 Z876 20) 22),(R u20 Z2667 20),Z4028,(R u22 (R u20 Z876 20) 22)⟩,⟨(R u22 Z1515 22),(R (R Z3180 u58 58) u64 64),(R u22 Z1515 22),(R u22 Z1515 22)⟩⟩,⟨⟨Z178,(R (R Z2060 u103 103) u120 120),Z3534,Z178⟩,⟨(R u93 Z628 93),Z2385,Z3823,(R u93 Z628 93)⟩,⟨(R (R u20 Z996 20) u28 28),(R u22 Z2762 22),(R (R Z4110 u56 56) u120 120),(R (R u20 Z996 20) u28 28)⟩,⟨Z1562,(R Z3235 u64 64),Z1562,Z1562⟩⟩,⟨⟨(R u7 Z340 7),(R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44),Z3632,(R u7 Z340 7)⟩,⟨Z768,Z2487,Z3875,Z768⟩,⟨(R u71 Z1171 71),(R u57 Z2919 57),Z4152,(R u71 Z1171 71)⟩,⟨Z1724,(R Z3312 u120 120),Z1724,Z1724⟩⟩,⟨⟨Z453,(R u105 (R u101 Z2307 101) 105),Z3708,Z453⟩,⟨Z797,Z2594,Z3958,Z797⟩,⟨(R Z1313 u58 58),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1818,Z3341,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u37 Z1912 37),Z3458,(R u65 Z64 65)⟩,⟨Z546,Z2359,Z3776,Z546⟩,⟨(R u22 Z881 22),Z2687,Z4032,(R u22 Z881 22)⟩,⟨Z1519,Z3199,Z1519,Z1519⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3568,(R (R Z190 u67 67) u84 84)⟩,⟨Z663,Z2411,Z3854,Z663⟩,⟨(R u22 Z1087 22),(R u22 Z2773 22),Z4133,(R u22 Z1087 22)⟩,⟨Z1606,(R (R (R Z3260 u95 95) u123 123) u125 125),Z1606,Z1606⟩⟩,⟨⟨(R u71 Z365 71),Z2262,Z3654,(R u71 Z365 71)⟩,⟨Z773,Z2541,Z3879,Z773⟩,⟨(R u20 Z1187 20),(R u57 Z2925 57),Z4157,(R u20 Z1187 20)⟩,⟨(R Z1734 u33 33),Z3318,(R Z1734 u33 33),(R Z1734 u33 33)⟩⟩,⟨⟨Z457,Z2332,Z3715,Z457⟩,⟨Z802,(R Z2619 u19 19),Z3971,Z802⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z3099 u122 122) u123 123),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R Z1844 u44 44),Z3375,(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1934 101),Z3510,(R u65 Z71 65)⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z2369,Z3783,(R (R (R Z570 u11 11) u28 28) u44 44)⟩,⟨(R (R Z913 u84 84) u86 86),(R u37 Z2706 37),Z4073,(R (R Z913 u84 84) u86 86)⟩,⟨(R u93 Z1530 93),(R (R Z3207 u122 122) u125 125),(R u93 Z1530 93),(R u93 Z1530 93)⟩⟩,⟨⟨(R Z269 u5 5),(R u105 Z2144 105),Z3610,(R Z269 u5 5)⟩,⟨(R u7 Z714 7),Z2435,Z3861,(R u7 Z714 7)⟩,⟨(R u22 Z1098 22),(R (R Z2803 u86 86) u120 120),Z4137,(R u22 Z1098 22)⟩,⟨(R Z1630 u64 64),Z3294,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z2266,Z3661,(R u1 Z395 1)⟩,⟨Z778,(R Z2566 u58 58),Z3886,Z778⟩,⟨(R u20 Z1199 20),(R u57 Z3001 57),Z4161,(R u20 Z1199 20)⟩,⟨Z1755,Z3324,Z1755,Z1755⟩⟩,⟨⟨Z477,Z2340,Z3721,Z477⟩,⟨(R u65 Z843 65),Z2649,(R (R Z3976 u56 56) u120 120),(R u65 Z843 65)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R (R Z3103 u92 92) u123 123),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩,⟨Z1866,Z3385,Z1866,Z1866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
