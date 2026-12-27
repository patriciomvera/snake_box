import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2457822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030076833871) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 15435874311) (lf 11476967587) (lf 11476967587)) (lf 139100906021045) (lf 136903762043093)) (node (node (lf 647199) (lf 2072701) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 116560312827956) (lf 97318121808009) (lf 97318121808009)) (lf 1613893) (lf 53332690034775)) (node (node (lf 7822122132367603810436) (lf 3162391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 59930430971941)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 5704933395) (lf 136904835899561))) (node (node (node (lf 1597603) (lf 17114718383) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 12482723857) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 423388948615282762)) (node (node (lf 401425) (lf 70927023595583) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (lf 8412670172895966150788) (lf 105784551419033653416149022)) (node (node (lf 711652314142883974) (lf 3211559) (lf 711652314142883974) (lf 711652314142883974)) (lf 1450157) (lf 6241787981) (lf 1062977070778040516)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 12416524441) (lf 8043744303020015894674) (lf 495455339820105802))) (node (node (node (lf 1122439) (lf 130857723298000) (lf 1122439) (lf 1122439)) (node (lf 8412526037914533249156) (lf 16643981329) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819308705) (lf 999919527894007962)) (node (node (lf 3025491222364862709779) (lf 70927023841377) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094009387) (lf 126458199326806) (lf 4094009387) (lf 4094009387)) (lf 8486466157489704943750) (lf 576514084926357536)) (node (node (lf 119307280507029) (lf 3277119) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 1695823) (lf 128108608643271)) (node (node (lf 6375596055) (lf 15435874309) (lf 6375596055) (lf 6375596055)) (lf 270248416591036442) (lf 121510599237781) (lf 1071986469458493610))) (node (node (node (lf 9887797121271134814212) (lf 135255098540210) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 783718705347707014) (lf 136349643374616) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644342851) (lf 68725718556749)) (node (node (lf 46731190542357) (lf 3178765) (lf 46731190542357) (lf 46731190542357)) (node (lf 8707709976289488486564) (lf 16912449632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874766020804) (lf 15772459235)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 14966972619) (lf 66527500754985)) (node (node (lf 10625473221738958618640) (lf 11274616839) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 47834259308566) (lf 15906726061)))) (node (node (node (node (lf 286739) (lf 69826438291535) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (lf 12685058205) (lf 136903762043033)) (node (node (lf 1433745) (lf 70377133670460) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 125356405981236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953868503918561476612) (lf 53332690001999)) (node (node (lf 1677910035) (lf 3162395) (lf 1677910035) (lf 1677910035)) (lf 16040452263) (lf 129207314800843) (lf 486445941139456036)) (node (node (lf 1946378261) (lf 3187075) (lf 1946378261) (lf 1946378261)) (lf 8120639529) (lf 6107586627) (lf 1908905))) (node (node (node (lf 172037) (lf 140203773485263) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 14362001425) (lf 95119098552483) (lf 95119098552483)) (lf 12819325103) (lf 423388398255423514)) (node (node (lf 1450129) (lf 70377267773502) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 7315628109) (lf 1062977070777794724)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 1116994424494424216) (lf 46734814781461) (lf 495454789460115498))) (node (node (node (lf 1122313) (lf 130857454665904) (lf 1122313) (lf 1122313)) (node (lf 2751782947) (lf 17046683665) (lf 2751782947) (lf 2751782947)) (lf 12685025441) (lf 68725987057755)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 139652339056726) (lf 4094009381) (lf 4094009381)) (lf 14564335815) (lf 1859683)) (node (node (lf 119309428007063) (lf 3195205) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834773) (lf 7449747535) (lf 135805726941351)) (node (node (lf 12819112095) (lf 16643981317) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 8117540287063797563540) (lf 68726792478821))) (node (node (node (lf 1286277) (lf 17114783975) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 5570650179) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 1044953874766020744) (lf 15504007363)) (node (node (lf 10404224882845128286226) (lf 3277149) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 16040845519) (lf 15638257893)) (node (node (lf 10805813401) (lf 12482723847) (lf 10805813401) (lf 10805813401)) (lf 68723570860077) (lf 122610110881943) (lf 139104127639757)))) (node (node (node (node (lf 1204357) (lf 16040943847) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971885) (lf 16711884953)) (node (node (lf 1695879) (lf 139104127525053) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 138550545711156) (lf 58827831877675) (lf 58827831877675)) (lf 15369543875) (lf 69825498701855)) (node (node (lf 5838675991) (lf 3178785) (lf 5838675991) (lf 5838675991)) (lf 1369121227842879504) (lf 1053962173398221003) (lf 130307766132963)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 14698586323) (lf 61030211084363))) (node (node (node (lf 1220741) (lf 9372022478413690945710) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 786449) (lf 125905692565667) (lf 125905692565667)) (lf 17114325151) (lf 121510733373595)) (node (node (lf 1812111379) (lf 140204310257855) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 126458065109076) (lf 129205167022243) (lf 129205167022243)) (lf 14430036163) (lf 1144036915530088654)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (lf 417827) (lf 15906480331) (lf 61029808365607)) (node (node (lf 2214846491) (lf 14362001413) (lf 2214846491) (lf 2214846491)) (lf 34638710399003) (lf 46734747664404) (lf 130307900334251))) (node (node (node (lf 6198790635083801870468) (lf 679987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912548903) (lf 102264782405656) (lf 6912548903) (lf 6912548903)) (lf 104466222612640) (lf 51133398294557)) (node (node (lf 12013756563) (lf 3252619) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 128657491050586) (lf 11611234469) (lf 11611234469)) (lf 15637995657) (lf 6778806307)) (node (node (lf 119309428007061) (lf 3211591) (lf 119309428007061) (lf 119309428007061)) (lf 270246767524986916) (lf 6375989319) (lf 9076870068535266394278)) (node (node (lf 14966579355) (lf 17046683653) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 990910679573102740) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 2039929) (lf 1679517) (lf 1679517)) (node (lf 3837174991453258285064) (lf 11275075624) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 13624713411) (lf 139103053717709)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 8634112179769926238370)) (node (node (lf 120407194837147) (lf 3309923) (lf 120407194837147) (lf 120407194837147)) (lf 3422871575) (lf 14027448525) (lf 15638257833)) (node (node (lf 2885984291) (lf 14362001415) (lf 2885984291) (lf 2885984291)) (lf 11658617006051033448476) (lf 122609976533143) (lf 15906676909)))) (node (node (node (node (lf 1335431) (lf 17114718439) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 11274616849) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 52233044189259)) (node (node (lf 927837191354318982) (lf 139104060407996) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 119859250413626) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295867589) (lf 69825364451407)) (node (node (lf 87421443301523) (lf 3178789) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 5167996997) (lf 130307497681061)) (node (node (lf 10805813403) (lf 1089553) (lf 10805813403) (lf 10805813403)) (lf 16711622837) (lf 14430134467) (lf 59930564976683))) (node (node (node (lf 73735) (lf 16040927409) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 15435874321) (lf 125906229469349) (lf 125906229469349)) (lf 12819341497) (lf 999920078253867210)) (node (node (lf 3422740499) (lf 140204243140798) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 139652204838996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15503909063) (lf 1144036915261587614)) (node (node (lf 252219172996677640) (lf 3195197) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550840499) (lf 14832738501) (lf 4058752127208773959718)) (node (node (lf 2080595991) (lf 786437) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 119311307530389) (lf 131407411765419))) (node (node (node (lf 237573) (lf 2023603) (lf 237573) (lf 237573)) (node (lf 96218610196643) (lf 10201333784) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 68725987057749)) (node (node (lf 46730922074131) (lf 3350935) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 15301640288) (lf 15906250925) (lf 15906250925)) (lf 15638143173) (lf 7181459523)) (node (node (lf 7969822190145161576596) (lf 3195211) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270246767524872212) (lf 14027448519) (lf 9076870067985174806694)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 47834326425623) (lf 13429788191944845393964))) (node (node (node (lf 385041) (lf 136905708339384) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 136350717116456) (lf 92919941079177) (lf 92919941079177)) (lf 14161600707) (lf 1135028616763703452)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 138554169589866) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 59930162520133)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 30789681332246) (lf 1728595) (lf 16712016101)) (node (node (lf 3422871587) (lf 786439) (lf 3422871587) (lf 3422871587)) (lf 12685107357) (lf 9076770979996205891734) (lf 139104127590573))))) (node (node (node (node (node (lf 286725) (lf 61030076833839) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 15436144742) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 119311441764505)) (node (node (lf 647215) (lf 70926889492573) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 117659824472116) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 53332690034767)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226795) (lf 129207314784459) (lf 57731139018789)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 6107619411) (lf 15638241449))) (node (node (node (lf 873787397950718084) (lf 140203773485287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 12483436602) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 423388948615282714)) (node (node (lf 663569) (lf 69826438225983) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 122610245099727)) (node (node (lf 963853893275631750) (lf 3227943) (lf 963853893275631750) (lf 963853893275631750)) (lf 1450153) (lf 7315529805) (lf 1062977070778040484)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 16711622825) (lf 1744981) (lf 495455339820105770))) (node (node (node (lf 1237127) (lf 130857723297968) (lf 1237127) (lf 1237127)) (node (lf 8412526040113556504708) (lf 16644186232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819243169) (lf 1810525)) (node (node (lf 10134659219) (lf 70927023808609) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 128657222615126) (lf 7315234859) (lf 7315234859)) (lf 14027382981) (lf 4722803383716721328160)) (node (node (lf 88520954929289) (lf 3309887) (lf 88520954929289) (lf 88520954929289)) (lf 837768498751226002) (lf 5436465227) (lf 131407277777063)) (node (node (lf 6375858207) (lf 15436128358) (lf 6375858207) (lf 6375858207)) (lf 279255615845777434) (lf 119311307415701) (lf 1062978719843958954))) (node (node (node (lf 1286289) (lf 17114800375) (lf 1286289) (lf 1286289)) (node (lf 1035920284480454790) (lf 138548666662936) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5033746499) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3195149) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 17046683744) (lf 1433647) (lf 1433647)) (lf 972891882010476680) (lf 15369789635)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 16040714443) (lf 66527500738601)) (node (node (lf 10625756950164884652048) (lf 11275395112) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504365) (lf 51682885550102) (lf 139104127639781)))) (node (node (node (node (lf 548883) (lf 69826438291503) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 16644104312) (lf 15235080355) (lf 15235080355)) (lf 16980091061) (lf 16711885013)) (node (node (lf 1695889) (lf 70377133539388) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 126455917625396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953940561512599404548) (lf 69825498701911)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 129207314768067) (lf 468429893160960036)) (node (node (lf 4093878299) (lf 3219847) (lf 4093878299) (lf 4093878299)) (lf 8120639513) (lf 6107586579) (lf 16712016041))) (node (node (node (lf 303109) (lf 140203773485231) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 14362484822) (lf 99517145063587) (lf 99517145063587)) (lf 12819325087) (lf 122610379350227)) (node (node (lf 1712273) (lf 576530578674532414) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 119860995244116) (lf 102816082649251) (lf 102816082649251)) (lf 12027664488512300269574) (lf 140202699612319)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 14027432139) (lf 1892455)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 51132995510293) (lf 131407546245323))) (node (node (node (lf 9739988966106397196292) (lf 129757943038128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56627600613411) (lf 17046839422) (lf 56627600613411) (lf 56627600613411)) (lf 12416589985) (lf 53332555816989)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 14630518874) (lf 7315234853) (lf 7315234853)) (lf 15638077639) (lf 6913040483)) (node (node (lf 88520954912905) (lf 3227973) (lf 88520954912905) (lf 88520954912905)) (lf 29140480991253) (lf 5302214727) (lf 131407143297191)) (node (node (lf 14966595743) (lf 16644087928) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 990910679573217428) (lf 59930565189709))) (node (node (node (lf 1417349) (lf 17114783959) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 116559507521576) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 121510733455517)) (node (node (lf 83418980840616371454885892) (lf 3326221) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154468903) (lf 138553766936676) (lf 3154468903) (lf 3154468903)) (lf 1044953874766004360) (lf 15504007331)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 128108608659625)) (node (node (lf 725166411895472272) (lf 12483354682) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860061) (lf 135804250415255) (lf 139104127639725)))) (node (node (node (node (lf 1335429) (lf 17114718443) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 1117012018962530456)) (node (node (lf 1433759) (lf 16980476124) (lf 1433759) (lf 1433759)) (node (lf 58827026554915) (lf 139650057355316) (lf 58827026554915) (lf 58827026554915)) (lf 117111747289283) (lf 52232909938767)) (node (node (lf 5838659603) (lf 3211553) (lf 5838659603) (lf 5838659603)) (lf 11879702701) (lf 1053962173398212802) (lf 128108474425541)) (node (node (lf 4093878293) (lf 1106053) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 14295916739) (lf 61030211084331))) (node (node (node (lf 1351813) (lf 16040960233) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 1187936) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 122610245066907)) (node (node (lf 3422724115) (lf 140203773386943) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503777987) (lf 1004422578034032798)) (node (node (lf 252219172996694036) (lf 3211569) (lf 252219172996694036) (lf 252219172996694036)) (lf 417811) (lf 14027432133) (lf 61029808136231)) (node (node (lf 2214846487) (lf 14362386518) (lf 2214846487) (lf 2214846487)) (lf 33539064487979) (lf 414377900465750036) (lf 130307900137643))) (node (node (node (lf 237585) (lf 6577340466) (lf 237585) (lf 237585)) (node (lf 6912532515) (lf 116558433779736) (lf 6912532515) (lf 6912532515)) (lf 104466222547104) (lf 68725718605901)) (node (node (lf 7748434236364146507923) (lf 3260675) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 14564335813) (lf 7181492323)) (node (node (lf 119309428072601) (lf 3227975) (lf 119309428072601) (lf 119309428072601)) (lf 270246767524986900) (lf 7449731143) (lf 8781695141208057757862)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 1761367) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 136905775325369) (lf 1679533) (lf 1679533)) (node (lf 3837174995301750325256) (lf 125355600674856) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 14161584323) (lf 139103053717661)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 1876069)) (node (node (lf 102814874558611) (lf 3178861) (lf 102814874558611) (lf 102814874558611)) (lf 4228177943) (lf 14027448525) (lf 16712016103)) (node (node (lf 3422855203) (lf 14362402902) (lf 3422855203) (lf 3422855203)) (lf 11658900734477227884572) (lf 9076798002144061571270) (lf 16980484301)))) (node (node (node (node (lf 1597575) (lf 16040911055) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 11275477032) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 52233044189211)) (node (node (lf 1187857) (lf 139104060407996) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 12483035194) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15369609413) (lf 69825364451359)) (node (node (lf 118207768879251) (lf 3195173) (lf 118207768879251) (lf 118207768879251)) (lf 1450159) (lf 6241755211) (lf 125909316706469)) (node (node (lf 10537361557) (lf 1187973) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 14430134419) (lf 61030076801099))) (node (node (node (lf 188423) (lf 16040730801) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 15436226662) (lf 125906229502117) (lf 125906229502117)) (lf 12819341489) (lf 999920078253867162)) (node (node (lf 5570224147) (lf 140203706269886) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 53332690051105)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (lf 12148170915) (lf 15906480325) (lf 468430992672604198)) (node (node (lf 4228112411) (lf 1089632) (lf 4228112411) (lf 4228112411)) (lf 279256166205636650) (lf 121510330785989) (lf 129207851638955))) (node (node (node (lf 368645) (lf 1859795) (lf 368645) (lf 368645)) (node (lf 127004935774371) (lf 125354526933016) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 53332555767837)) (node (node (lf 46731190509587) (lf 3178761) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992677) (lf 15435874400) (lf 12684992677) (lf 12684992677)) (lf 15637979273) (lf 7181459491)) (node (node (lf 7969822186296669536392) (lf 3244363) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 14966989007) (lf 1908841)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 52232641372183) (lf 15906726117))) (node (node (node (lf 647185) (lf 136905708208312) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 138549740404776) (lf 101716705222823) (lf 101716705222823)) (lf 15235342531) (lf 1135028616763637916)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 59930162520101)) (node (node (lf 120407194820755) (lf 3162479) (lf 120407194820755) (lf 120407194820755)) (lf 34088618868758) (lf 5839167571) (lf 1908965)) (node (node (lf 6644129827) (lf 1106016) (lf 6644129827) (lf 6644129827)) (lf 16980091067) (lf 9076798002144061472918) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 155655) (lf 69826438324303) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 15704342535) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 16711885015)) (node (node (lf 9961593105864873607174) (lf 68726792364093) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 119858847760436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 69825498701915)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452267) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 981886983818403986) (lf 3342703) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120639541) (lf 5839151171) (lf 2040041))) (node (node (node (lf 1089541) (lf 131407411994831) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 14227767313) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 423388948615217178)) (node (node (lf 1187977) (lf 70377267904606) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 138550948364346) (lf 102815948431523) (lf 102815948431523)) (lf 47834057990211) (lf 140202699612375)) (node (node (lf 963857191877664902) (lf 3309863) (lf 963857191877664902) (lf 963857191877664902)) (lf 1466419) (lf 6241755205) (lf 1044961022799544484)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 16711622809) (lf 51132995625029) (lf 495455339819909162))) (node (node (node (lf 1368199) (lf 1071986469257216176) (lf 1368199) (lf 1368199)) (node (lf 8412526040113757855876) (lf 16912449553) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685090993) (lf 53332555817045)) (node (node (lf 10403094675) (lf 70926889590881) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 136353804124246) (lf 4094042157) (lf 4094042157)) (lf 14564253893) (lf 576514084926259232)) (node (node (lf 101715631349911) (lf 3350935) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 5436465223) (lf 131407143526599)) (node (node (lf 10805829787) (lf 15704342533) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 121510330671253) (lf 1071985919098699946))) (node (node (node (lf 1417361) (lf 16712130791) (lf 1417361) (lf 1417361)) (node (lf 1035923583082487942) (lf 139648178307096) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5570617411) (lf 105180088500219139439820828)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 1044949476048404616) (lf 15369789603)) (node (node (lf 50031738740763) (lf 3277139) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 14966972615) (lf 15638257893)) (node (node (lf 10805829789) (lf 12080021511) (lf 10805829789) (lf 10805829789)) (lf 33539064504349) (lf 122610110881991) (lf 130307900350669)))) (node (node (node (node (lf 548899) (lf 13503516619794991923246) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 16912449543) (lf 12013887651) (lf 12013887651)) (lf 16980091053) (lf 14564368537)) (node (node (lf 1302663) (lf 576529479028670524) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 128654940913716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13758931139) (lf 53332690001951)) (node (node (lf 2080579607) (lf 3244315) (lf 2080579607) (lf 2080579607)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 486444291670442020)) (node (node (lf 6241361947) (lf 57349) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 102157552558725185994768402) (lf 1925227))) (node (node (node (lf 565253) (lf 140203773452495) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 14630469649) (lf 125905424130211) (lf 125905424130211)) (lf 17114325179) (lf 122610379350219)) (node (node (lf 1204243) (lf 69826371108926) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 14227865684) (lf 129204361715875) (lf 129204361715875)) (lf 12027736546106338197510) (lf 140202699579599)) (node (node (lf 18143619768329) (lf 3260715) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 13758980293) (lf 57731273482279)) (node (node (lf 8117414157133615939732) (lf 14227767301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638710399027) (lf 50583239802948) (lf 131407546245291))) (node (node (node (lf 9740061023700435124228) (lf 811091) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452519) (lf 92369177608216) (lf 3154452519) (lf 3154452519)) (lf 855787295642878112) (lf 51133398294605)) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 14027382921) (lf 7181475939)) (node (node (lf 101715631349909) (lf 3342661) (lf 101715631349909) (lf 101715631349909)) (lf 33538661720085) (lf 6375989323) (lf 135805189808295)) (node (node (lf 10671579287) (lf 16912449541) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 972894631594852500) (lf 59930565189677))) (node (node (node (lf 1679493) (lf 16577781975) (lf 1679493) (lf 1679493)) (node (lf 2066251531580122365960) (lf 117659019165736) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 3615931174303144902723) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 15772442819)) (node (node (lf 87421711769747) (lf 3342687) (lf 87421711769747) (lf 87421711769747)) (lf 4228276263) (lf 1712209) (lf 16712016103)) (node (node (lf 1335331) (lf 14227767303) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 118211661586583) (lf 16980484325)))) (node (node (node (node (lf 1597573) (lf 16040943823) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 10200743953) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 1794139)) (node (node (lf 1695903) (lf 16980476092) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 116560715481146) (lf 58827831894059) (lf 58827831894059)) (lf 125907840311491) (lf 69825364451415)) (node (node (lf 5838725143) (lf 3244321) (lf 5838725143) (lf 5838725143)) (lf 11879702701) (lf 1679437) (lf 128108474425509)) (node (node (lf 6241361941) (lf 139269) (lf 6241361941) (lf 6241361941)) (lf 12416622761) (lf 14295916691) (lf 59930565173323))) (node (node (node (lf 1613957) (lf 16040960209) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 5570207763) (lf 140204243271902) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 136353669906516) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430101703) (lf 1144036915530088606)) (node (node (lf 252215324504653832) (lf 3309873) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 14832771277) (lf 495453140528414790)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 50583239688212) (lf 131407411962059))) (node (node (node (lf 368657) (lf 2023651) (lf 368657) (lf 368657)) (node (lf 6912598055) (lf 117657945423896) (lf 6912598055) (lf 6912598055)) (lf 104465954111648) (lf 68725718605853)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 15638077637) (lf 6913024067)) (node (node (lf 6789122479188201341064) (lf 3342663) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252230719546621972) (lf 7449862223) (lf 9076843046387410583718)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 52232641470535) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 136904835801273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3837174995301750308872) (lf 126455112319016) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 15235326147) (lf 1135028616763703500)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 59930430972003)) (node (node (lf 120407060603027) (lf 3244397) (lf 120407060603027) (lf 120407060603027)) (lf 34088618967078) (lf 1712335) (lf 136904835915945)) (node (node (lf 6644080675) (lf 14630469639) (lf 6644080675) (lf 6644080675)) (lf 12685107381) (lf 8191327264458147414166) (lf 16980484269)))) (node (node (node (node (lf 1335443) (lf 16040911023) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 8523341883) (lf 51133398278219)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 125356808634426) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15369674949) (lf 69825364418639)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (lf 11879686313) (lf 7315497035) (lf 128108474179749)) (node (node (lf 12684861595) (lf 10200743941) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 14698569923) (lf 61030076801067))) (node (node (node (lf 319495) (lf 15906709681) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819341473) (lf 999920078253801626)) (node (node (lf 3422773267) (lf 1148553160883421374) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 14362083414) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 576514084926357584)) (node (node (lf 84122774184073) (lf 3309885) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 15906611405) (lf 495453140528185382)) (node (node (lf 6375596059) (lf 15301640197) (lf 6375596059) (lf 6375596059)) (lf 279256166205636634) (lf 117112149942421) (lf 1071986469458690250))) (node (node (node (lf 368669) (lf 1859763) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 68725987057741)) (node (node (lf 46732801122323) (lf 3211529) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218149) (lf 15704342624) (lf 15906218149) (lf 15906218149)) (lf 15638143185) (lf 106993846205060452603936802)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 16040730831) (lf 66527500755045)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 846779546229620890) (lf 51682885648454) (lf 16980484331))) (node (node (node (lf 253959) (lf 1121531562716496056) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 139649252048936) (lf 128104984289447) (lf 128104984289447)) (lf 15235375299) (lf 1135028616360984732)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 55531981545509)) (node (node (lf 120409073901723) (lf 3211631) (lf 120409073901723) (lf 120409073901723)) (lf 34088216215574) (lf 6107603027) (lf 15638241449)) (node (node (lf 3615787041520735256611) (lf 15301640199) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399665325) (lf 9076798001593970114710) (lf 1957999))))) (node (node (node (node (node (lf 286727) (lf 69826438324271) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 12685058221) (lf 14564384921)) (node (node (lf 1302673) (lf 70377133670492) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 12080382004) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (lf 12819226791) (lf 129206509461699) (lf 486445941139456068)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 5839151123) (lf 16712016041))) (node (node (node (lf 73733) (lf 131407411994799) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608580) (lf 14228267092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 11732696719070832476190) (lf 414381199000682522)) (node (node (lf 1319057) (lf 70377267904574) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 139650460008506) (lf 129204227498147) (lf 129204227498147)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 963857191810515078) (lf 3162411) (lf 963857191810515078) (lf 963857191810515078)) (lf 434227) (lf 7315497029) (lf 1062975421309026468)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 51132995624981) (lf 486447590205374506))) (node (node (node (lf 1630343) (lf 130857723101360) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 16912621692) (lf 1368103) (lf 1368103)) (lf 12685090977) (lf 53332555817037)) (node (node (lf 12013707411) (lf 3162371) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 138552827412566) (lf 7315267629) (lf 7315267629)) (lf 15637995717) (lf 576514084792041504)) (node (node (lf 119307817394327) (lf 3178821) (lf 119307817394327) (lf 119307817394327)) (lf 33538661834789) (lf 6376005711) (lf 131407143526567)) (node (node (lf 10805829783) (lf 15704563818) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 990910679573217476) (lf 1941613))) (node (node (node (lf 1679505) (lf 16712130775) (lf 1679505) (lf 1679505)) (node (lf 1035923583015338118) (lf 98967321215016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644359235) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 3260685) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 1044953874094915720) (lf 15772475619)) (node (node (lf 50031738707987) (lf 3342675) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 16040714439) (lf 136904835916005)) (node (node (lf 10805829785) (lf 12080701492) (lf 10805829785) (lf 10805829785)) (lf 68723570860085) (lf 135804653084887) (lf 130307900350637)))) (node (node (node (node (lf 9518817198302440767492) (lf 13503584176538449985582) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 16912539772) (lf 15235113123) (lf 15235113123)) (lf 16980091037) (lf 136903762026649)) (node (node (lf 1433735) (lf 68726725247036) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 14295802051) (lf 69825498701903)) (node (node (lf 47830836387863) (lf 3277083) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 1053955576194228418) (lf 486445941139210276)) (node (node (lf 2214830101) (lf 1105925) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 14430150867) (lf 61030211084387))) (node (node (node (lf 1122437) (lf 140203773452463) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 14630920282) (lf 99517413499043) (lf 99517413499043)) (lf 17114325167) (lf 122610379350171)) (node (node (lf 1543675923) (lf 140204310388959) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 125358553464916) (lf 129205167055019) (lf 129205167055019)) (lf 13893165251) (lf 140202699579551)) (node (node (lf 31338296188951) (lf 3309867) (lf 31338296188951) (lf 31338296188951)) (lf 483379) (lf 14832738507) (lf 61029808365639)) (node (node (lf 1302559) (lf 14228168788) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 50583239802900) (lf 130307900334283))) (node (node (node (lf 11342651529) (lf 811059) (lf 11342651529) (lf 11342651529)) (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (lf 104466222612656) (lf 68725718605909)) (node (node (lf 14161207443) (lf 3227907) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 126458467762266) (lf 11879686315) (lf 11879686315)) (lf 15638143175) (lf 6778806339)) (node (node (lf 119307817394325) (lf 3162439) (lf 119307817394325) (lf 119307817394325)) (lf 2213861519564692815892) (lf 7449731147) (lf 9076870068535266394310)) (node (node (lf 12819095707) (lf 16912523388) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 990909030104334484) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 1144050661371723990) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325284) (lf 119858042454056) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 128658296356966) (lf 7449468971) (lf 7449468971)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 102815008792731) (lf 3228003) (lf 102815008792731) (lf 102815008792731)) (lf 4228276247) (lf 1513254010252525584) (lf 1908967)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 135804653068487) (lf 15906676941)))) (node (node (node (node (lf 1204359) (lf 16040943791) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 10201735192) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 52233044189267)) (node (node (lf 1695919) (lf 16980345020) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 117660227125306) (lf 58827831861283) (lf 58827831861283)) (lf 125908377182403) (lf 52232909938719)) (node (node (lf 84023517438318590189256710) (lf 3277089) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702697) (lf 5436448843) (lf 130307497681093)) (node (node (lf 6241624093) (lf 1187845) (lf 6241624093) (lf 6241624093)) (lf 12416622745) (lf 14698602707) (lf 59930565173291))) (node (node (node (lf 1105927) (lf 16040960177) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196232862) (lf 120410684874907)) (node (node (lf 1812127763) (lf 140204243271870) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 138552693194836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15503843527) (lf 1144036915530023070)) (node (node (lf 252219172996694024) (lf 3178813) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840787) (lf 15906513101) (lf 495453140528414758)) (node (node (lf 6375612447) (lf 14630821978) (lf 6375612447) (lf 6375612447)) (lf 33539064422427) (lf 121510599237843) (lf 131407411962027))) (node (node (node (lf 630801) (lf 2023635) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 119856968712216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 103366442483872) (lf 53332555767885)) (node (node (lf 29138736029715) (lf 3326211) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 14027366537) (lf 6913024035)) (node (node (lf 7969714099905612644488) (lf 3162443) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270245118056103956) (lf 14027448523) (lf 9076870068535266164902)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 52232641470487) (lf 13429720636300764741676))) (node (node (node (lf 253969) (lf 136905708339416) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 128654135607336) (lf 97318121824421) (lf 97318121824421)) (lf 13624729795) (lf 995415378645057692)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 4058562945784431853606) (lf 136355146301546) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 12175328513094859710530) (lf 57731139264549)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 34088618967062) (lf 1712333) (lf 15638257833)) (node (node (lf 2886000675) (lf 14630838362) (lf 2886000675) (lf 2886000675)) (lf 12685107373) (lf 9076798002144061571222) (lf 139104127590605)))) (node (node (node (node (lf 1597587) (lf 17114718415) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 51133398278171)) (node (node (lf 270353) (lf 70927023726655) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 126456320278586) (lf 96218878664867) (lf 96218878664867)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 118208171532435) (lf 3309861) (lf 118208171532435) (lf 118208171532435)) (lf 11879686313) (lf 5436448837) (lf 130307497435301)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 14698569875) (lf 58830516477995))) (node (node (node (lf 581639) (lf 15638077617) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819308721) (lf 990912328639266970)) (node (node (lf 5570256915) (lf 70927023841401) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 436900847076114464)) (node (node (lf 101715094462613) (lf 3162431) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 8707854109071898132676) (lf 495452590436827174)) (node (node (lf 4228112407) (lf 15301910628) (lf 4228112407) (lf 4228112407)) (lf 279256166205571098) (lf 121510599237829) (lf 1071986469458690218))) (node (node (node (lf 630813) (lf 1728691) (lf 630813) (lf 630813)) (node (lf 127005338427555) (lf 128653061865496) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 68725987057693)) (node (node (lf 29139004497941) (lf 3227913) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 16643981408) (lf 15906349229) (lf 15906349229)) (lf 14564335753) (lf 15504023779)) (node (node (lf 7969822190145161560200) (lf 3178833) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 13893198023) (lf 57731273498665)) (node (node (lf 53328528777241) (lf 10201653272) (lf 53328528777241) (lf 53328528777241)) (lf 855786745484361882) (lf 51682885648406) (lf 15906726093))) (node (node (node (lf 385055) (lf 136904768684216) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 102266661453876) (lf 128105521160359) (lf 128105521160359)) (lf 8338874188302428700867) (lf 1826911)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 59930430971973)) (node (node (lf 120409073868947) (lf 3244399) (lf 120409073868947) (lf 120409073868947)) (lf 1515577) (lf 5704933443) (lf 16712016101)) (node (node (lf 11208532131) (lf 15301927012) (lf 11208532131) (lf 11208532131)) (lf 103916399665309) (lf 14564384981) (lf 69826438324327))))))
set_option maxRecDepth 524288 in
private def p2457822 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c36285498a92229260bc39910f5303e4338c0e8003000460b837f070e0e2c4d089c91837219c60cc78710f1305e014802702713056015802710ce21ec43b83a30eb609c44d04b7d90ce2df2609c78510ed1cfe3ff873e982312642e3490993122422607c8770eda27043c58251134130364548555114d302e35680989217262c4854bcd916e22e435786ad179900060888000981317742a988a4980f09b44d04c05805a00a45fc4c038ef221da600c49f00e92fe62bd85b097b31a8c28486409783124c2e3412f932e009444b88950ce219cc02dc7f900e9000600089b11782016c0978bd897d319642da4bd9882e2f645f489a097b3076c1d18bec978300044d8805b025e2fe44e0886d1392105c0ed8161020e265c4c7836f178226845ec875b0ec626f436f84b90e9e1ff440e881b103202644e881d90cfe22945ffc8c313712ff6191845297f7206445b4bf9825e016c4e48bdb13420dbc5e0c02b00522fcc5e04bf78ce2224a5fac32308992fce20b839503b62fb61918454800326c400089c900b604bc5f64bf18c0221ea5ccc02d00522e625f7c76d10ed2fb64338be5134a248c4d0839917b21d6c43c4be990ce2fa45ec4beb8b1e17e25f4c75b17cf181443b4be5805600a45f1c32706a92f862168b16800326c402d812f037200025efc8c317bb1a144544bd78cfe17da000cbd71342000443689c117b71d845ec400197ae268402c899500020dd41978169121223244888bd90eb61d843b189c1137a1b7c25c81e30e9e1ff440c89d11186229a5ecc02b004e09c21dbc995131a22a44538555076d2f5e0ed8375064e0cbc4d289a9072a0fd45e84baf872a0fd45d789bd04720d8a5d7c75d175d2f56200889497a30c8c22b405b8222016a5c8c50b0c810ede405808480b7016c4d88b91134204bc083837106e60edc5e889c897a70e8c5e14bd190ce1d6c5e3c3a310f10ede4d08bc710da0edc4e04bcf903222d25e6c82101312f1e3ad89a1048e0edc4e084b90eaa1d5c42d87fd103217f44e8867f11592f163f6884a876f1d6c123802b00521d744de8323076d2f061aa89a4972b103403a405b93622e444d0812f0372041c1b8837300b62724491c78707462356433887880b726c44d08247005600a402d886d138223344de83230efa0ede1aa89a5069f0e5411c828480b726c44d08247005600a402d89a9069e2e544e088cd137a0d544d2839507ea0eda1a7c2471781016e4d889a1048e00ac014805b069e2e544e083bb06aa0f844d28395119a23461db89bc919b1b2c5d743b7931e009411c836310ba0cf419d87250922008a1a7c7891341016e4d889a1048e016c4ca8003131a0bac1db834f134a0e5446a808511de23c446688d11252248c14d82570da62ebc4de82390efa2efe1918284975f00b4015870a925b1a942fe48d5869e2694175805b00b226540018001178a2efc464891103c62ebc4da816b0b2e243c46a892d05361b4c4008735094615442fe88ad0d4a27425d7cbaf138a2f1c4e68bcb918a2f26324888a978f00ac20588950f8e1f8c5c189bc978b091c5ca89c097870c8c1454bc1972a2704016802b0f0626f4365870a977f016c02c800300022424493816b05362ebe40086d30e6a128c5cb8b7f13592e460888b90974b261c4914b91975e26c41238ba51392041c1288b90974b1d845d289c0975f04445d74bbd8ef221e25ddc7ed11292ee61948bb7805600a41aa4bb589722e5a5d9c49d09d52ec63b38876975f041c123825113822e544d84bad8fc622525cac86d005a00ac01484b9172e26b42d8884d0e162e525d5c60b10ed2ea625485dd0aaa1cd25d3c39910f12e963ad886d0ec626f436f8ba389721d525d0c02b004e09d25cfc98712a52e7636988529737160c34984a90bb92e662be85b0972f163c2ff85f8972b26f436f87690ea92e4e40c8848869f00ac014834e97232e244e04b8f810a23b4464893106212e3620584569717102c44a4b8990da12e43b986050eaa216c2fc4b8786520f9c1a84b85864e0e041aa4b838d961c225c0c40700e92dfe2be885296c314bc5b04b7d8b1e18042fb4b7b8e4a1c8c29d87f100e92db62b38b6c96f30ac43e24b77903602625bac8110f892dce432886096e322fc4534b6f8d9a1f243d04b6d861602625b5c86311692da6375802296cf14c416a807496cb1fcc4494b638bbe044452c4b618a62224a5afc435086602625aec5ad0946120423f4b5b8fea22525acc81f11692d5e52c80e3150d2d56129825516232c440074b5381aa16ba5a8c2130e4d2d3e06a8354969b0f640eb863a969705fc31d4b4988560f625a3c11106ed2d161288374968714f43de4b4187b2216445b4b3f8d561aa404c4b3d90d21b9c4304b3b90aa1ef258fc00f04422c7a59cc66d00e92cde20287e8966b0cfc1a0802296671efc3e282df0a6201d2598c7dd11312cbe40987be965b23bc595c061119a238a594c8c7001d2c9e376850b0f852c963e28b238dda1bbc0114b21801e2c7e03088c71312238258dcb1b11d92c763fa8074963726244af47e98fd61fa403a4b198a121aa431c4b1786720fd41ec4b15883a229a589c4b90be52c4604288cb131623ba587c8ef01092c3623a84710f792c2e2cc859b00452c2612d8754960f08ac1b34b0581f61732581c031018a066c0c0808700e9) (ReplayFast.packedGroup 6 0x339a679cccf0c8630d2674c7031436087c5158cf1143e30d43818a1b043e287c43a8a430ec628fc10986cd0116021c4ed806700c619dc674862d0a1e11dc205836910b2320c2fe4cf18bfe28aa677c7c7113533b632184810b9d33ae3e4888899d3286c6728ce788160da2672c9db1336217419d833d004611fc25184bd1476337e128873a99af1c0c50d821f143e084c51f8cdf148e1f242ff8607144e335c1f0888f19c719645194cdf99be181c50b4ce18afe16045904cdf8e06286c10f8a1f0426337c205836b0b82225a66fc129043e287c109840b19ad337619d833d0045336636687cb090e1c1a66bc06313360d8c1b5833d0201333e36687070b6a16b43e58cd890eb1c0c50d821f143e084c667887519ae336e3028a2a99b315fc6654cd7947e31c466ac60b144d334e3b6887898e31b342bd87750b6203541b3487590ea182c3028a27145615ec6384cd1972628ea638ca3f0d9a1bcc05485b10eea03541b48cc1144610046384ccf8e06286c10b821d147e1b344eb899701361814515860b0c22289c5198a17090e12142bd8ccb0b5e196c03088e11192231c666c00f0666214a665c9d7132e026c06c80e1164133262008cc79982288a662c76d1725330619788528eeb0c944294703842602a4052870314763304521877507460a32660c7031476084c05480a50ee20a1c123828d1726292c6608cc3918628ca660ca3f0ee22e4c5258cb1020e1dc436686f300ce266c1ca83a1143e285c193811110a628ac2bc886d0bfe12e465e85fd094219fc23a88a50ffa1d3a65fc0ab0152324a658c37f1961232e4c588ca997b02ac052877709721392596cb2d010932c61bc8327196103ae47c80ea997704441bc4cb9864e0dda65bc789050d1ce63d487a30a3a13d2381c0ab01521c0c39c87c70f12212a65ac0df06a51c0e10980a9014a1d6c3ae8703051a290c1ce860b0c0a184450f8a271456285c5fcc0e317f11ce61098a3f0d9a1c1c24087389967230c5254cb1872a287a657c9d7132e026c084810d16a91ce605580a9014a1e24424828709ca1ff412384a30e7132b614387fd1957091c39b4b93815602a45c94ca987ae288a653c7770e9d329640c8846994723840304ca1815602a43ad884a993f20c44224c9d8152029c2294c9b885a114a64cc6050c2228ac50b8c978af6325607185ae965323245944c938f8e212a648c75b191f02a46384c8d81c60d4a5ecc59717b1322e45388a90aaa1a44277c085101a23d44b5898285230a4414b86230c42058c0b384f309de2c824abc98912ad3226238852d0941321e2c8863a97ef32145ca87f317ed321644b88950ce630aa641c0cd02412e562078b94990314dc299872098ff207412f875098fb2d842864c7b916a22e42188b6c988712fc6214c7990da31de01084bd0e9e1d5440e826098eb14e42504c73903a2122638c06500ce02ac3fd884a98df21e443389b314562b2455d88c118d62b1a634cc650fee1fe46344c6d8dbe1c92635cc650fea1fcc634cb3900ea319e207889698cb224c44a840d1671318e2fb84c90bf931860e381d308a52ce63378b3898bf158c2ab884898bb207c62dc57510913166205836498af12dc3a74beb8c062faa5bbc81d16ed31563b78750963b069429e8b1c98a70c8c2274c5189221c92627c309051531363c4828c989708ac624c2590511310e40d874e987b1f1c3904c0f8d021b02605c41d1845301e4e287c913792ffe16d807497b70e7c43d4bcd980a26c25d7c81316d52506308887e927324e44e040018222000249cc8cd13792346479898112811aee11c877d0e4515264c58938876f1fd42088894825f1b8443040018002303c4e4839117c901662a385488003303c4e489a5071626c44cb8029004e0094000885910da21ac4e089d117b6268409c839503b601644e6840b112a225c22b83650a7a0c740d4807480b3076c60789c907162f6c4d0810d00b2265445f8c0711520edc47688c9188e24441f081e30d76222a000c107181e27244d2838b00022ffc4e88baf139a102c44b8643025e27044d88997131e2f34217843118162f3a097c40b005a00a446888cd137a04bc61e4baf975e26e25f9c39517d92ebe0138029071604e45f489ad18862f6c5d78bf31341310e4d88bb513812ebe0ed838b17b62ebc4d08c4707c20fd41de89a897ff303c4e489a517fe310a623c39517a1310e0138029181e27241c589b1020e04e40ed8c071152310c4dc4c078056009c20b8373083a26a41fa845308a20c3c1ca8c0691a32f6c4d0839511a12fa6016802917d1311619c83f506c52ebe1c58bdb13420c94427832f175e26a25edc25117b52fd61ca8bf4988700b4014867f0d761a142da89b5135a31062cb85ff0bed23de4b688d9810a236447b4c0f8222303a61fc3e7077930f62da89ac987721743df4c1582fe1902607c9b1181e0dfc43388790f0e0e1c4d04c0f9362303c30089b9135a00b401580290b6a190c32c89cd112e0f8420583591349303e4d88c0f182930e640488a4986f1fbc03a4c358816225a619c7db10890006088800098631fb4617c49d0e4130b63f9884a98571fcc58e4c298d961cd2613c6cb0e75309660289ac98471a2c454482d905a22d2610c4b90e9d23463ad875d11a1307e1838098800300044d84bcd932e263c5e64c1d9186)) (q (ReplayFast.packedGroup 6 0x1ae403380630cfa34945138a2b0116021c51986b31a4218b43178b3d10aa216443188b10c26232405480a7072e1152464c1290af619fc32189db13362d742ef8d03020e0354069802303da232259ec08701161acc3168a27145628cc6908d250cfe190c4ed899b167a217464c86131a7e351419e8b5d00453516094885d0cfe190c4ed899b16ba2cd46a24b5d8af62d742ee4d45944615ec33f86431192347451f86db198134fe69086130252289c5158a330cfe190c0f6833b1193287c2bd89d7132e026c2ef85dd0b5a340c057811508b6039400788c7119224444af81e10d7e147c2a2856e9933190c64c8d3b8f0a21e2697c7ed0e45331e032899b040608f264cca27193234ba59ecd2510c21b24043808b0d6618bc5138a2b1a4215ec33f80a9014e276c4cd8b3d1a761b8c37280231a7e184c66381510292034a69fca2b144e15ec04389db00c6266c69f83a50732049408280d29a7f02a40538cc69a7734ec69f8d418f0a290a69fca27145634842bd88710c26347451b86c9014e02946488d3f1a8205541cb8a1f1a870c9c4294d41810e276c0934d3f803a007c3784b3d90c2289c515857b167a1b7c5b48a371922034c69ec1070bbd34ee05580a51a6e34e623d847509c934de05580a50116276c033899b098212842724d0f8eb61d7c43c8a1b1a3a0e9c1ce8d0f142e038c50f4b6993b6266c3748b689a531d6c424884b10321fb451d875d146d34865138a2b1a5215ec33f86431a42342c50b4d359122114a690c0a7014a34840ab4d3387ea10da698c4a309c534be1cc8a1e9a5b0e8450d4d29944e19fc6944d2b8eb613aa694c1071456349e2bd85de9a4b18ac03380630ced348e2bd8d0a9a4303546814d1f887221ea68ec0ab0152204c3ee88469a2728fc3c280eb1a25346e3fe88449a330f841a84d178af616b268ac20510c1343e3c28d0f01d628fc689c6cd197f32fc3844d118ffa1cd2687c75b1a1e218c0758b9310f228ec1bf875f14360e745f18a1e9a1f182c5138a330ba6022c04386b90af602ac05480a50112019c0318d030b62190c32c86450902291c51784e51092225c41884b30a1e18e431e83fb0b3e0602685c1110bbd32f61b785de9923324450b86111922285c65e8d0b1485331e22a842d198d342e51f80eb1922285c3068a270af603546858a4702a21bcc05580a9014a276c032899b1a1e1d6c3b1875d19ee286c51d828b03fe090c07680230966139424085b09a1f289c3668d030e12190c686c7c71125342e3e48d0b0c1a289a685c61119e6290a67cc659110d32f63038a2a992303ac67c8cbd192134261ce88789a0715ec2d74cdb83ba1b12648c6f3147e1b34648870899a31d6c3ae8cd0997b1bcc0948cdb197a28fc366808900ca018c4cd88970b82289c0828101003a007c064833d018a0ad41ee8a231a0621844358a2b1a0f0cbc682c57b10a5340e3788cff8ede2e4a65eccdb197a33fc44b4d01815602946804cff80ce018c67f4cbd8252336c045808700ce018c4cd88970b82040400f80c9018a143c32086b9197a18145214d018eb6139267fc5c10ced32f64388cf9025203ac51f86cd01560294045808700ce1c24386875b0ec61d742408a1b147632f427286130d7212cc2e085b919fb143c31c4cfb8a1e190267cccdb0f8e28fc3e48895148d336e51f8cf90f92291c2058cda925b21ac4964cdb99b6290c1f080d501d633ea67cccdb14860f8406a80eb19f233ee50f839106b133e651f86cd06c20d743848cf7815202943ad8763051a286a66dccdb02521e142e986f30156029404589db00ce018c4cd860b020a04041ae801f10f2128443284c109c933d63ff873499e31a2c4524ced8222335e197837699931ff464ec2510e6d238620b841d08a60fec511487588ae102c1c28a1e8e071ffc39b40eb947e1b343818a1b043e287c43a8a430ec6238466480eb07c20d7420583f5148e288c3e48cc10e0e223c2bc8cec84d7190c2e740eb8e06286c664821f143e03ac1cb8a1681d732cc3818a1b19920dfc47085a3043e287c10b8213147e1b344eb899719ae0da419287750b0a161c0888379001e327413588c7026e23240c780ea99af32cc3818a1b199203540888c9c999b16145944c9d86fe04d4135837b082e3272664c8e110ea290c65985d30e06286c10f8a1f0426333450b839319920d8c1b5832501aa04441bc826b026933261f087031436087c50f88751486102c6644ccd814e029404389db01f60d9c0aa833d024d332651f8a4719d631c64628a3291c321d45218cb30e06286c3b1821f143e085c10e8a3f144e336451986cd144e15ec3ba85d30426184c47085af01aa0e5c1b348e18d9a15ec3ba89d7132e026c32c865b148e018447088c9118e33246388485199933260a88cc906d132ce3818a1b043e287c5158cd7072e21d45218a3f19e2289c6598a470f9233ce5198ce98cb2333e462888699671c0c50d821f043a085c43a8a2b19ae33c45138a1714861d8c50f8a3f0116019c031899b19d203541ae8101003e02b406480c50a1e28cc66c89d7132e026c6678485001e231c46488e100c2196c0ef85af0afa28bc320867f0d4a32cc3604ccf8d9a1c1c66787c70c862262674ca3f10ea290c3818a1b0ec6087c10e821719e2289c50b8a1f19ea33a42408cf299eb087c50f821310be) (ReplayFast.packedGroup 6 0x230c4eb809b0116019c453837b06ee1ff41798247065e322c3ac8a230f1a36445b44d8199ae292c68f8597111a354c2f985fd029235fe51d8a4b1466230c6e888a69aa7335c6c08a4b1aa61ff464c8a3b09461d6c6bf87349aa728ec2518d530eb636b43f68dd1185228da6dac2511b25360668f8597111a0224032899b13b6022c03384bd1b02218459a8dcf0c82143c3ee88110f7e08341594d818e821d146a94cd79a3e165c4468db51a522f3c6d78a3b1b0236bc3fe886b0e6a335c2518dd3820e17f26dac86b1a3e165c446808700c6276c04580670cfa374c6ea87fd103236044098a3b0e6a128c6da85fd0c0637660908dd7803e032c67d4dd5911a36ba6e9cdc71ba628ea6e3c75d146e17fc6e34dd3911a20646d74d358f760f7a0a4c4170152029c20e8a2307f611340a48d349b9f021c03180d10301370607185b49a9f1ff43df4d3d9336276c66e88609a6b021c4ed81211906032c1ec4cd791722d7466b4d1f80c6019c33b8d3d111a353c68f8a2b162721b45894d1f9a3e290c6e08a33111a353c5e78a4b145e1a0469a4d83918622926a7cd3d1a9e360c6e1c0ab014a276c04584e909d6123c2604d839a9e354c3fe8d1f148628ec6e18a370d961d7469e888d0b1e360c6dd84a30e69360e6a78c991b81353e68f8a431476370c51b86cb1b8228cc51786431a9e360c515886b1b9e292a6c1cdd31b06292a6e9c6811186374a6a7cd1f148628ec6e18dc1146628bc4468dd5149622d4419889507c2102c50f8385064e1e246a74d838b061a046c14dd591861a146e9c8a51ba302ac05487fd0ffe211c3ee8a3e9b9f230c34288e11151347e6e08d3d111a373c5258863117221dc45a88331a3e225264cc0ab015202240458d531932212a6e7cdc114663734517868511c222b25f7c86517dd373605580a90ffa211c6a887dd1b9728ec3ff8a3e91c302a405388e09b9302ac05487c70f9221144088a3e9b8f1d6c5d94dc5867204ba6e1cda91b83019c031867a9b7f1dfc5d94dbd8fb61ef25d9c0ab014a2eca6ddc86b0be536e63bd8c2e9b6f1fb405580a90ef2212a6d4c7ed015602a46d44db58b1e17ca6d9c6df04721dac3924db1890216b26d7c86b116936b605580a9108d2e3605480a707322e326d5c01d004216826d4c77b1095369e3668708979f21a45e748f191e202126d2c38b0152029c64a8a1f0816114c20b842d19da288a6d1c79b10a5368605580a9014e212c6a988910ffa114c20b88ac9b3f1d943904b5d870a2d7450f4d3d945e018c03386770cf6183469e4d9b90d222d269eca331a7a366c3058a429b37285c2db8a33111a366c525838b1a52367c4358d9d1455367e45a88b90ffa20646c08417085a28ec5118735065e128c1bb85fd022228aa694c0ab015234a26cec5830d02342a5e2c77b1789366e32185ff1b3534d646180ab0152029c45288a90ffa105c69a4d9b9466285c51588c318461a1445282f50b06275c04d86c10d7a077402c808511da26244af86210a2e15ba6ccc5830bbd365e04288f31302245c0f04d359a6a211a6cac41d115134f62ff8a2b0d02160c69e4b138b1e2c4a6c8c01f02fe33ea6c6c10706ed35e643585f69aeb160c6854cb387ce222a464c8af0f7922364648d791aea32cc5158643148e02ac05480a71b1a364422a845711660f8442387c71119364e3c48a1a9b2302a4053837f072e285c088888b07c2114c66bc417085a335c5114d8d948e02ac0548a1f1b1a22cc216884714461f1c6c7c3e7111d363652380a9014e114c6c5c3e11115362612883789b0f28fc6c2c813108d23266bc8a47119231c66388a429b07188c4298161064e0cbc50f8be11445360640c881314761b4c51f4d7f8ede1dec51d86cb146d35f63e3888e919335d443188c91af7182c6094d799966232404580870cd21aca6baccb31ac7022c04386b8996732cc5258d63148e35d46bbc8c114652fc64338bf09aeb32cc6b18a47149619fc32180ab0152229444387fd0f8e211a6b3c0ab0152359a6b9c6cb19bd35c63008d24827f021c4ed813f018604826b7c33907b135b605580a50eb61d8c275849d146d35ae20b83e1089935a605380a506fe0e141c58a1f142e180c07d815e9acf212c6b2c7c7110d34ae05580a51a55358e464808b010e19a435b4d61864e0d426afc417116d35762518d109ab303546ac4d5b81ea0da26acc4810b99339610f8b829967022c03386a500c619ec68e8511147e2324435858f0ba602ac05480a71ab2354c42388b70eb61f1c44887ed082e10b422b8a3714460dfc366832f1ab628ec3b88a1b06ee1c2438381071966087c24085f9143e1d0467288609ab70cbc1bf8789168a286a6acc6a500c6019c33d8d1d147e02ac05480a70ffa22cc40c845314762244369884b0eb61e2464e8a1a9a9f286c51b8d41843e0d42464c06700c623246a086a50ced350659e88c90cfe292c5198d4f1ab2356c4618d409ab71f7405580a91a92211a6acc7dd1aab02ac054884a9a9f28fc6aa8a4b1186353a6abc78517cd355652588a50ffa1ffc51d876f1aa702ac05488489aa302ac054876d1091353e5218d4d8f0a352e4338be69a931ff44524d478f8e1c1a6a2c0e306a934fe3658c9c9a4b219c6094d218ef228da64cc7dd10612d7605480a706fe2e3259ec06700c619f2464c08b010e))) (q (q (ReplayFast.packedGroup 6 0x1c9471381eb0fca08b41ef80930569399e1f083d69c970f84718c0d506a538a65af8c4d14a604447188ab507160c8c714494992c2262c4a44e29889e11541f083f503b62a04727832706a238a41bc4e31989a392c42c89ef144e26bc432878b0646113c22a83f507f20fdc71381eb07be024c72f8e31050931361918c4c9ccb0fec44a4c4d92822ad4027844f07c20fd45408327189925063c589409c970c8c5af8e4b14a60444227845507c20fd40ed8a81064e0e0c60c8ab506a20de47278e29842638a2725c323009e113c1f083f515020c9c7258ab5189b0e141a882131899392e3c58e4a9cc31ff44518e609cc703140cd8102989f2ab4627868b0ffa39862f184a30ea5397e10082429cbb013c0aa4e5b8412081c1eb4e5990ba1b843728e57856a0f5a72ac649110d38e61938e390519394e32186c09ca304445294e4f8092013c5298111071604da726cb3509661d3a725c61110f938ce16883d69c3b1ff445e4c4f99e22ab2585c86d10b62c245854b5f955227bc5138e330f0638d446a8a81156a0c9c1c28b5f157238746278c529c8f094c36b8736989f289c4d783e107f60fe41fb8351156e01d4109849b11121f1c3944b5f90d622dc45c8e470d5a013c5af8317189d234604288d1084d38ce55489ef144e26bc7198c1b156a391c55c8e1d06461e242278c9387c20fec1fc83f7156e01d42bb8c931111392671383d89c8f21ac45b88b90ad21abc5af8317089e11541fc81ea9c8b1ffc4524b1b8ade2c6c0424d838d0a360a721c2b107ad390633f8d828beb215c2fa4e3f8cfe229271ec33907ad38ee1f08e3984260d4271bc86710f938d611c8c449c6726bc02783230f12113c146828b07ea0fdc0ff82429c63081c1334e2f896217ca716caa910d627bc51388b711721ab44108b5e9c571a9445e4e29848e0a0a713c1c5033207aa710ce210e6938963c088789c47160c5554e21909a178270fc5771089387645f8ab71c370c8c1fd844e9c3315d42724e1782e60f6270ac49b0e41384e1ef83d7033a2cca708c3f5089930de3f88c36929f26244a74e0f8e121c3c36784889c1b0cbc20e83bc9c1716443348897190e382631c82df033a2d8403a4e078dbe381625b87549aa7197c6a9888a9c07109434f88a89c030c1415a4dff8ce619c403a4dfd8eba1cea6fdc36706c6069c0804df9806a1c92684c7871a1137de1168722983f011460f4df5904210cc45b4df3863220844244df18dd637be022830704c137b601880350b9937ae3bc87289bd3163c30085ca9bcf14d44494b5f81322d7c6f2c6af1171378e50580989bc322e46efc1d30bf93776431886b1589376e36586cd15dd37664c488ec9baf11c42874dd58c162b4a68fc031034e30aa59ec031006a173a4a9ca3b12a628ec43a8a47079a290c51b8643117e221c4bdc76f1b9124564c4897a90eb28dc43a888d079a290c68f8a3314762cf40a48669144e15ec2e980ab014a190c2d689150902184c6d2c76f09d52cf64618bcf1495245651d81491a3e19a4513857b1466190c2d684850b5e24543458953967a292a48ac12913ae026c2ee85df0d7a1b042a281b3031e12b44a98987122a078259ec88d179d21d668f8669079a0524321888d148628cc59e872b10ea28dc3658a430eba2d7468e80eb0e121f1c44a83e108160fec50f8a2319330ca41a84b3d946e289c2bd80a9014e021c031899b00ce2cf45258da5142e326469884a11912007c2ce8641030210b41fd84529933326408385e09933029c052815702ba03541cb83a1143e0f4c50d4b3d8af61a2c2d684811a6217721e6cd1f167a19a451383cd147605246db8a371932218c68e8dad1a1e344a64ccb3d079a1e1464c4dad90c6304a59ecb3d0c1636b26dfc86310ed36b60a483cd167a174c6d0c7851b85359e6e88a3e9a6302ac0528d3099bb266c4ed8cdc99af20443a74c33815602a44088c32970b182c6df4b23904622d21e6c785079a02ac05488491032292c5198a470c8623046b343cd8f0a2e4c5258a3302921a2c6d04149945605245218605111a347c51585970292290c43383cd0cd2289c2fb808713b6022c0338b8d10f6287c1d283a3142e04846418a1b01c6375c43086e1146e0f4e10f8b84879b28ac0a48a4310ce347c2cb888d010e276c0458067148e0f4c2fb83cd146623045258daf10f6204c1d28dd887a705245218a2b00c6019c300867c879b291c3218b3d1b5a287c59183cd1966288a1e6cd1f0292290c4468a2b10ce165c2fb85f30152029c4cd89db166a11dc23786410b9a0f341e9813f08992c8e3218d1f0292290c523888d1456219c2cb85f7167a36b44cd89db19ae046c4308b23147e36fc51b8dd18f92221a66bca1f064e219c2cb85f7020e021c4ed808b00ce285c09083830196374452583770116019c66b4dd190ce165c2fb80cb10c2375c32087b51b5d36b60a48a431b5a28aa66bc417083a335c5114dad90ce305a66bcd9107be21843dd8640829328ac0a48cd6962717fc5894cd799ae292c52386431b0322fc05580a9014e221c44587c707c2211c3fe8b71082e114a6bfc4171b19354e0c886c099171b4c3ff8c9c96d303d41b241499456335c0a4886d10eb292c4708d7e8293347c5198a2b19ae292c2cb888d0152029c6a985f30bfa041c0a48d8116d20dfc43a4b698e56) (ReplayFast.packedGroup 6 0x99a250c0350941090e0198242847f00cc11f42418066090211ec0330479316e0538e2696ef00c47314b258a5a375a585c0351911227e1158235056909ee51389af04f610b455c8b2506462c2c55b889f1d392c9613d842d1572105c51389af164a2adc6358aab17ba2ab2592cb7704f610b455c8417164a2ac44368c5a964b09ec2168ab91c2e2ad44f78a27085210ac59280989d4f013c0ae4b25955a105c5928b709d4b142431c4ea38a121f0a70bcb7704f610b455c841710ce316e5548c2315592dde13d89ef144e10a421580991c2e0c8c5bb877118b53a8625f87589c2f09ec2168ab91c2e3a8444fc3a3113d3a8670b827b085a2ae455688c318322ad270bce1715593a7e3ee88949d3b0fec58e84569d3714243de4e1784f610b455c84171c2e229a724c1e908ad385e558827b085a2ae44f78a27085210ac04c8b258ffa1ffc559841713de26bc61188a915521a145924b3f8ad2156c4244b35908615744254b25955614245ec83d502fe2c92476c5090ad50126024828a8f5b0e0c5a3427b864623b43d6827b10d2219455c889f9c922ad213dc7ad11da09ec3ad8bc7156a2fec7248ab88f5b23b43d68859113e2ad470b83a1144e2ab459a8b3e9c2f113c1fd8ab7118a2ab244fc8ed144e26bc1d1889f10c62adc649cab91617230455647ad956223b413d875b16162f1c55a87ad157222fc55b83fb17751eb613d875b11da2f1c55a89ef144e26bc45b8aad0f5a2cd646283fb156d2c2e13d8aaf0eba2ad4477c3a3183123b619188ed04f61d6c64948ed864609ec3ad8b3518a60e5454083a114a60dfc70b88ef08a627bc51389af10322ddc55c8c61039623b443684b9161617f274cc27909c923b61348a25135a27b45548111114a1a7c4768e978846229a74ac04f02bd2cd613d8a27135e2cd41f083fb07f20fdc55b80750eb60c8c2bb884b0fde1f7c5578ceb15652cd65588e1704f61d6c4f78a27135e3a5455a875d06462abc3d6c44f07422cfc42e844f0742114c7138b3f07b60cfc1828b350f5a39ea74ac3a318a52cd63908723166a126c11b8074988721b46214e178646385c1fb8a27135e0fe403a827b0eb62342610c86d18413a461d18e4d90ca306270bc32311de09ec3ad89ef144e26bc22783a307422ad470b8e4d167d385e229875b15621d744218aaf0fb62acc3698e90966b1c843918491045a2cd470b80229d2721b44304e91944e26bc3e38c3703320f6c14787a291df0c8c4774e8f83321142477c7fd04f61d6c51389af11de0fe41fb88d100e939ce43188b691df26bc4f7827b0eb61ff422783a3156a0e844778ab91ce639345138b3e9c9b217442c8e4c9ce71ff43ad8ab10ffe1d744218ab30fb62aba477c453144e389c5a048e39cee201404288ef1316238c73987d10f9e0182746c49b0e513a2e3f287bd0a5a1c82744c1d107b13a1e2c18aa8963b225458e88969d0b1f7c3f080749d070aa41eb4e81832a222a73fc4bf0ad537666ec80849cfb13f43de4e7b85aa0ad273cc1db0d8d39de32f8e7587de222a739c889110e0fbc1f6865d00c139c617a82f306e939be2128e6d8d2222a2735c0df07de0d4a727c19506a53906428837891d301844b588e89c53160c2ee4c4f909a1c1a5afc6491555234642185371091231e0e58454913f0fec44a8897089e114416c853d034a01d213dc269144a26b44f68b5f06fe0e8c1d08395156a294c5408327118e2ae413d811106ee108c21288ed113e3924452489f96be0e8c55a83a114a60e54540832704d20dfc4638ab904f604441bb8379048e1e241918a2711a2227c5588c93189e217459f48ed8d161a7404288f311da26044c4891711b6013409a813701be078a13dc26916be0dfc1d18ab50742294c1ca8a81118e2ae419389ef135e2aa413d8e29156212e43bb8b0b0646392425c8c93155a21b45138b3f10ba1d541238e411ba7374c1bc4e2984d22d7c1bf83a3156a0e8452983951502231c55c8e2910b20c8c3c48e49144e324c59f4e29955209ec1348b5f06fe0e8c55a83a114a60e5454088c715720c8c3c48e291c93230c5564e2d88ca1cd2714cc931c8e294c4638ab9064e289c59f885f1c52393a649ca27135e324a714ca5313de28944d689ed144e26bc2298b3f03b62cd422c8e4906e6229a710c6cb155d09ee1348b5f06fe0e8c55a83a114a60e5454088c715720c9c51387fd11a22ac425c877710da1d5c3a7827b10ba1b9c36f8849108614dc59f83fb07ee1fea468c7fd144a26b43ff8ab306461e244218aad0f8e1f6c3ee88c3155e2adc3658e2910a5231e19383ab144a26b44f6889d1cd638b4088837906ee0bc446388691562391c71084a9094e39240da88d09c9304dc099804d01ae2374465c8cb001d2cfe7248452918f04444f78a25135a27b451388b7117219fc68585e30b0a161c2c18aab167e20bc5588e470952003c5aa88c7036a262409b88db009939ae3fe88b7117621ac434867f15522ac408883790e66178a734c721093619f2727c3790e7a041c25188a50cfe17f271cc6cb0e6a214c23284aa987730ec1eb4e299112221c38383ef07da197422f8e2580c21224472894b930e252a626c2e705ca0dd25afc3231c5238d45408c4d14a60e0c5af8783144e26bc227845507c20fe41fb81db00ea126c71c8e4f156a389442a88590e42)) (q (ReplayFast.packedGroup 6 0x214c3658ab09e573cac5338a8915061d8c45c88691e422a2c1978e629e570ca4795857d1e723cec56c88b910d23cf456d4f3b8afa0ca43228f3b137a27f445c886915ca214c36b86d30daa340c2d6862117361af406e851f1e7f13dc467895a9e770ca479d88b910d229d479ec6cb10a53cee194838f043e30142d68487090a214c68183510da2177435e80e501ba0f8c01f80a316413ce655f88b910d2214c3658ac09e5f3ca47998f2f15362a643408a969e5f3cbc79bca871e6b2a143408a829e5f0ca47974f33955a2aac3408aa89e5f22ec795857d10a63cbc56c8681157d3cbe36586cd1e5e1a04798cadb10462b72797cac310462b02795cacd157615ec45c885310d21b2c5674f299e3a3bc47958f1d1e5e2a6c54a89e9144229fc54c8a970c8a15f46c18d030c4618842ef88a90d7a039406e8f289e5f3cac796cf1d1b293cae78e8aff15da2b8c4e88a11149229f45538ac915722b5c549821f0b0619141c783290b5a214c24384850b5e0d4431186d1016206241f18b209e5306e40b4854305ea3c9e4858b0e9e4b191442985af0c46188436786d10d7a02c42a18b109e471b0460e865716593c861c4838514cd3c7678e8f1f15961a5455e4f1f8d0a1a2c55d4f1d95c62b243408ad69e370cbc1ba4f1985461f0278bcadf0c922b4a78ac6ad0d5e006a789c55b0aca13a2788cee108f617e2787c2b11c253c3626984d910893c2e07e8f0988120d92783c1110bc53c161c5838914993c0e238863e9e0307440c14eff95c6192456b4efd8116021c35b4efb95da1d8c53e4ef9839607aa77bcc3700ea127c3934ef5860a0c241084ef384be1d62778caa31b2a2bfa777c2b11d0a1efa776ce850f793bae3bd87209dd3025c2b08ee78f8a281c1594ee58ede1d3a771c06d00d219ec59e4ee1808e010c2fc4edf83aa0492289c5610a253b762b284c08e071b4c3814edb95ba19245684ed59daa3b6657d87c915d93b5e0e881809dab2bec7658aec9da7324451b4ed19bb63b3e3e487069d9b262c4b88ecb8d9a1c1a6fcc0331bf135ce5768a7d1ae62bd2764c0930d713b1e019803106cd1ad6377833b10c11ac635a80950d613b16048808d0d713b0e2c986ed10c13b060ea81269d7f1ba43a74ebd8676218410283629d770d941b5833b047d3ae64e58a4300e93ade008801306853ad656c864915993ace0888a569d5f192455e49fb93f63abc4434eb18b9a06a42e34c79867a1654430488d911a199c63c4eaf91120f9c543864915093ab616787be9d57259c32489da98ef007419e8c769d5301c40c04e9d806600c41b54e8b808e01143ac4e638d96094472fc8530e7638d62ec8378940708045014e178dc21efc391820d1405343e10f8b8698f318b43358a0700e931de07a8a1386ce0d9416d823e93f727ec443487d8ee621f2507c50b08fd282e305877f10f9281e3de82d50f89280e168823c93ff2c34370849f0a1a1ef24fdca9b0c922a624fbc21d170527ce4318d0e93df1ba463c49eb8dd231da4f3c8c119e1278e3ae88cc804726cc01149df935e278a4e7c9cf13bd276e4dd89da93b3272c4ec498f93a6263a4c5c9c7131526264d38988930f267c4c34981938626024b8c9bf12e125be4d1896e92d726ac4b54967936e259a04cc99b013125964cd896492b326644ac4041805e010201bc991006d25160128944932700cc70b4051805e0142025c09d0095013604e804c809700e4025404d8072013204cc9930131006e00d80988033006404c4017802e0262011c9f30045278e4f7802293bf283c01149db93f6008a4ecca0b0045263e50980229317281c011498993ce008a4c3c9df00452606501802292e327fc011496f93c6008a4b5c9eb0045259e4fb802292cb276c011495993b2008a047c08f004502360468022808f011c0114045808a008a020c041004500de01b8022928b263c01140918122008a021c043004501864a28060801f2514007408592d60212473c98111cd235e4c088d691a7260446946dd930e1b72467c987119d24764c3891c920b261c48248fd930e23f246fc98711bd24fe4c589589253262c494491b9316246a47dc98b11f5249e4c4893e9203262449348f59312240236ec96f0db923ce4b886dc8b1b25942c648eb92ce1632042c8f50109239e479808480c323ac03048e591ca018246bc8e700c1003e46b800e91a7234c00748cf919e003a5bcc6ef16f131e600d8c7898ef006c63b4b55807a2d5258ec0a7163936462cf8d9098f7011c63d4dfd8d9637f2713c6e11d1536863058da08e7f1b4c39f4941874e25025fdc86917f5381e3b48e06978f1e045e34ce58ebe339263fc6eb18fd2f961c28be4822f00ec08b431181420c425bac6e716e9078604f81e083c7027c0f140e9805203a2111c02b0445089e0158226844b00ac1124257807a095a255c03f095512b601f84ac891700b42454489805a1222025c027009515be051856e809b009c02640e78052039a70bc2d11cbd375e1cc8c4499130e5471a4c338eca30ca63ac03518e9320e0218c82976b21b45da44c1808e130207fc03101fd04060188100820700c40814051808201420f5c0a703d52db60238b6c8243010c090412580860492091c04302450996022826484c3011413041278086049a082c03102090916019824484c701141314267808a) (ReplayFast.packedGroup 6 0x1a0c57189f915c226e451889bb146629c45658adf150e256c34c869b15ba2c4c7d38ada8d073d5c33f84670d061a144db8a2f15aa256c5688b13159e3ebe3ff8b148d073d5c33f8d9b08ce274c57f89d1142229245258a7d16022b5c549895b0d061a1c57d8b1315ea3e9e3b08fa69f5b1b647d5c58910a53ea60f086c69f4f0ca436988530b1616247d28737100623c44678297042a07f27d2c24f04962c427abcd951eae2c02618c6df0eca30c27d1c1db08a53e865898bb5184215a40ea86b69f3f1c943908f9d85ba08f27cdc7ed10813e661f1821b06a13cb64a789469b37119c30088671805256e3f1895b1bfe224a4adc7f90dc2225416d82d30e4e1efc3e184970ac631f2233c95b08ce1bcc78e8f2d15c627445088ac915722b5c6cd8a929f2f15b435e4f918dc21f8c3de8893112a2d847c84f95992e2992148c29107753e4e37087e31126225439085391f2306ac33b4f8f81c63e0e32285ae88cf256c78e84671f063e366ca8b009f073cb45648ad70ef2160c7a88f8315ea3e2e3698cc09f13183c7c24f878ef21c8a7c2c3a510fd3e0e4328baa9eb310741bb44678b46256c3798f1d1eb22b545708a9115fa2b1c53d8b010b060ca423388529ec3269c50f8bf69eb33cb47abca4b13a62fda36ec7650e9d119e1c78bb91152107c21088a5109a17742ef8f43007e119c39785531eb223c410a8f570db9256e78e895b1b2a2bb27abc8cf0f363d5a4adc6b107563d844ad4f818e122c3c3e58b2a9eff10847bec41f16593dee2c188529ef32e645684f778d9a214a7b0cf1d1ec236545644f619ec23dd66ca8ad69ec33d847944f739a1629927b8c75b0e113dbe20b8c229ec33d846058a929edb059c5904f619ec23db4194858310a61b344548f509edb308c5804f6b8c1e3d7a7b0c3290b063d844294f6591fa23927acc1bf1e8600fc20f88a50aa6239c6ec88ff122e3d9431186c102c63d627b2c3290c96191c65183e306ae3264057838d01d13d867b0841d16013d86366841d1ea13d6e2a984ee9eb30ec40f0838d19313d5e05b86289ea3274c5258b9915f53d2e4c1880c9e87028c04f86c49e771f744494f299b2a2b8a5cccf570ce619c43f48b951129256e79484171732256c54d8a95135227a454e8a7f15322a5c322857d0d023d6a79bc6231eb21882798c57d1a85256e4ad8f331e863cec79b8f3115962aec2bd8f689e6315f47988681158a29b44d88a2913e23d427a1cad9157e1a045664f3b9e6e3cec5368f4315753cee194857b1e761a047b04f3f945e006c00b801912cd256e79f895b155e26f44fe8ad915122afc5668d9b865215ec32288530bba3d5435e495b92b62aac5548a810b060ca442986cb1eca366c558495b92b62b1453689b1145227c455d8a83157a0e3c10f857d1e71256e2bd8f311e962a142ee895b0bbd3d2e2bd8f4b1ed326d44fa8a2d14de2b4c7a8c21f071e3ce2798ca870652214c3658f311b362b6a79fcf51155e2b645448abf159a1914194857b10a6188479f85dc9ecf122c007894c9e7f19142d685190b5e037423589fd137a152c7b386d70da63cfa7b3cbcf15c93d5623385450b5e16b406e851f1ea93d467a88aab15522a042c1832916d6214c7b2c6cb0d9a2ac44118ab29ea33d445368abb1e862a0a7a8c57b1ea22a141948f6196d6214c36586cd159e208c5684f518af63d447a58b6b19821b2c3668a8b10462a327a8c57b1e762a1a798c6cb0d9a3cc25cccf511ec1256e5cc86450b5e18842d686bd0d82063c05784630a32028c01f895b1e92299c7b1c32910a53d8678e88a9154d3d4678e8f5111522ae27a8cf1d1ea222a45644f5f874a21ea7a8cf5111522b5a7a8cf5111522bb27a8cf5111522a4a7a8c8a91e962b8a79dcae114e2087c7a84f299e523cec7aec86311713cee78e8f3b15362a544d489e9153a29fc54c8a970c8a15f47adc5ad1a06188c310848501ca03747ac4f279e4e05a27acc5dd0bbe3d240dc885302d20cac467890c9e773c7479d8a8114ce2a1c54489a513ca28745428a830c8a15f42d686230c42121c242816302ce17744adc54b1e92214c19a88cf1e8e256c472875f09ee1f344fb4f498d961b447a34f3b86523c7479d8aaf15522adc5558583135a26bc51388530d961b3c36886cd15663d5c32186230c42059c7a44f579126225c20787e89e770ca478e8f3b137a27f456c8abf159a19142c188530b5a340c310846101ba14642ee854b1eab122c4a3894f16521b5c2564f53920a23c279dc3291e7615f47aa8a71143226844f0864510a616b436586fd14ea3ce44328f529eab087c2be8f1d1e863d2c5708f51946226e44fc832910a61b2c36786d115b621947a88f5386fe334a7a8c32906aa326407280dd07c20f8c467889711ca190c7954f4f83c23d3646b89169e9719142be832910a62e6468186210d961b3c36880dd1e9317747a3c03f0a9612b47a2c00f12a93d0e10f857d157a27c451489b10652214c79c86cb06fe2b047a0c86519a53cee5658a6f15760e042bd821f145a27d44da8f398652214c1aa8c990d9e1b4407280dd07c62ca46518f2f8cae3cae24385ac9e533ca47958ab515d22b4c5518a8f0afa0ca445c88691e7a2bc2795cf2911761ff47978f2b14d22a743b188b910d234fc54f4f2b9e562abc5558aa91502160c19488b910d2)))) (q (q (q (ReplayFast.packedGroup 6 0x87c10a821b1fca382c7f48feb1fbe3f8c4518421083e3c8c7ec81e101c63f7402c8c39100a1af432b8fb311d2214c2d8846111e53fae4c889d718d227f27f1c8a90d1e1a444538e0b042a00ac1948fe30436085410f802b0652195c7e08fb311d22c3c429880710160bbc479846107760d342d84fe99332026c6348a349fc73f6c7f1857f0b5a3f9e23088529fc7234c467890f11e205ac7f14fe59396290c6348ae89fc70bbc1e14fe18b5e16d47af848719453f7e70588a5114e1a44347841f1fbb37644788b0f19463f042418fdb119d3ce6194821f0ec63efc79c4fdb8b0203742d744838afe120c2d64f5386ee39c47a981169fb324444898dd91f823f5e02c86bc9b9b2c546ca868b1b9a31ac6a689b29fab0f8464c4fd38c0a2fba7e8c6cd15853f3e3378c669f770e944338fba9f9b06e41bb4fcb8c222fba7e4c7ed137d38ee37782a70f7d382e19483e501ca0d4a6b8c9a31c151a0e23386831ae238ec5804fc78396114a7e2c01b002e011271dcd950d1619fc1948b1511462b1c53d8afd071e2adc1ba82511c753f0e09882729f73125c7da4fb78f4614743d44f9d8e4a1c840ff8f9c9f271b7c3ed8f929f6b1f6c3934fb18dbe3e4e3b287229c772c4c5794d719c7635c27c0c21f0d9633944058fb09efb1b344038f809c7716443348b3d1c763e4c1c78f7c9f2738ec334889707c2224c7c887ed0b2219a459e8a3718d53e4610f8c989efb290c6354eb98f8e120429d870f0ec63ae2792c21f0e1d38ee3348591167a382e50d8c6a8d07119c3418ab714f62c046ca867f0d162b1c5be810707020ca47ac468387561a0c525879b15711a0e3418d709c13225c4498e090c7535c64d78a2718d523863f488948d070ca41d58669112e1e6c34188e092b7158459248e194562384611479b8cd2225c44982df0b222cf4705879b034e01d45b0863f018a3b5a3cdc5910cd2182c2e5468387c2219c3008de910f603541bf835288cf1a0c2338a9315022a1c4d289e5143a2a44542895b15122a045438a850c8a15f434286230c4222a445283b90ffa214c7c8879b1519256e322857d0d0a188c4548165083e0ee4792464d950e3e9c542454392be15ba233c6830a862b842338adf155a2b2c2be8ae30c9a35c42d78acb0d361a645568a7112b62b641c7857d01ba38ea7b4c6d50dae2c4271dca31137227e419488530b5a1b2424084611ed22b743f18bad1c761c9a7b4c6db11963da45874d71955a2b2c538864d1f360e3c51889b913f22b8c1948f7d06a60f946b84f7d955a2b2c538864d1f3628c44dc89f915c603946b8c57d0b5a188c31088a9114a059428c854f1ef919365388f9b146226e44fc8ae30c8619343288b2b1ae21a6434d8f3b161e2b747b4c41f100e229a6b8ca3113f22b8c45488a51e76108420f8add100a2c3a4adc38f0afa28c44dc89f90652087c4298f9b06aa1b3c36880e501ba2ca465189178c9a3caa233c6830a862ab45658a7115c22b8c23389171b2a256c56c8fb714b2038c2be85af06520d4c1f2869b0d32193430d8a31137227e4194835506a6086c1f08b2b175a2c3c56e841f052a0f0a4adca71043e245c433832906aa038c6b88a58922f219c1bf838d10f6182452c454386521a0c233895b13a228445248a7d16022ae456b857d0c8a3da457f838f10a632542d785ad1f361b2407280dd08c2150c3438f9315da3ed464c83e1175a2bec36d88d31652245c7e18ca29f6b120410987ed0e4d3e4e10f8f388a87118431086bd0a32150c651895716521b6c27b4f69957219142be8867192a35c4532495b8d06119c4ad8fb91b2a1a14348868f155626d44fa8a2d15aa3da45668fb5161e23c46ec891112623e4c7cd8fc1192a16b42d780e516563f0e28f8fa89f83196c32b8b2a9f370e3c7ccc3291f313e4e46f8aab145a27d44da838f065221342bf8581119e08541aa8c9901ca038c2d383e303c22cac363856d0a2e012c188877b04da3e4c7cd81f715a21ff43d44f69871e21c4194821f0ec63da47dfc3551f7b21342d4870a9f77182443d4fb99b2a1a146a68ad29f6f219c3048c029f6b107c45387fd100e3e445684fb3842a086c6704f6190ce18146014f5f8afe16045944d718c123d7a4adc32914f629ac537857d0d0a22943fe895b14e63e4453b8b9d14ea35b636f8d598eca30824adc6851152107c210857d13c2268450c8f248d07119c2c7868312b62b844dd8a3314e22b64543821f0652356456f838f0ec62e6456e86cd1ae1356651989bb0c02219c43d8d9b1ab22e6456e4d598eb60dfc300832914e2087c2c786cd1ab1256e4ad8f61152126de2c588ce92b7256c6b689b69f631c2c587852716553de63e38894945f1f640308978936f365434289b7145e3de456a4d6d92b635b47d38a6e9adb256c34184671ada2b547d3c6851b29366e300886710ed35b66b68d4d0b1e17fc6f68d9a9eaf28e45008b2c9b37290c5fb4d6d8bfe366c3ad87630ec235b45728b13176a3e840ea86e90dd61adc4b88f13023601426cdc5ff071e0ca42c78d9b0d9a3d4610f8d589b37163c2ff8ded146e2fda4adc68308ce256c56b4d718bfe35624adca931602256c6b88afe9ab31c2c6ac835492b70ca45768a7d043e29244e885a31df60e3c1a88f5107ca0f8c3668fad0e121c2c3e58e248d07119c6cd8f570cfe) (ReplayFast.packedGroup 6 0x1cda82bd0070b9d40de3b49036a0ab237c4725053890241462be85aca09f163c2ff85c6a03b0b9c13941fb83f64072826c52d0c7d0e361c68c8ca097163c2c88f1ca09316142ee50478af6177243ec61110f940f681e8638a08b1f6c39050438e4e280c3e14d2f8eca1b7c697503f8c9640fa820caf70d9a2ba281fc1630c4540f60e8863ea0771b1429086c0a00f066c06280fe9feb094478d4fc186520f947274cb587860ef416082ef1f822c3a4b4c21506a9193619483e519690ba64b48a9305d219327acc3e911120b0c1dd4f4d8d821af40f085231e9924c63ea89f6877f0cbc7ac42e992d20ba4549893115022a1c1df8d949ab322a420f84211116221c35e8fd707d2148c59643bf8c2a28744f289a50cfe1a44347868b15063fd432e865f083a229c6ac8b0f12162cac1f4888905860eec1df833702d53fd63458a830d1e1a4433f8a1d13ca2694445888707d20fac3e3841d114e1ff46ac8b0f16561f4c3e78a89151a1b843df8a031f871dec3914d5990162c4c54549318c9a299c4988387150e3f0c20e8a4f1ab22a3a7e1cf211263107449888a89c2f287c00b801b00322622498ca8714ce24c4547865911160fac1f48887083a229c543868b1506219c2cb868f0d221f1c50e89e5134a1ff47e18b0f16561f4c3e78a89151a1de43708e1710c13f0e3fe880b100e2a2c54686e70eda30826accfbb18462a0a498ca870cb228744f289a51116221c7eb83e107d20fac8038c23114e22a454187fd0d2240ec81e89311016201c5458a8d0dce3562498c659161e37640428ff5165624c44c18009001a1f3c29185270622203436385b50ec23e947e1503d8ffa28744f289a515121f4c3e48b2b151a2c3c4058a8b0dce3fe281dc659110e3f5c44583e107d20fac80388a90d22229c50e89e5134a3ea481cc2f31e353ea67eb8dd9203e24442918fa8a00f1f1c32c8a1d13ca26941d584170842107c5878b2b09061f4c3e785230a4e2a2454686bd0d8e16b437088a303b621342c08fe308a607b4190831b05661efc4088a8b0ec23e9439b496985d225a48038eff1965401e4b482e9200e0e0430d4b5f8cb22d7a30dc96905d2186c803ca7117e229ba30dc96905d2401c20e8acb07ce0ca465983bd0c3622a281bc6df185d401e4b482e9083a2fc44da8a2d200d3ffe2c785cc97e31924659496992d229f41c08bf0837306e405b816a97e33ffc4b48bf105d140d624e85cc97e32ae453e859117e140ce0df81b5026d40060e18689161d3f96365875f0e152fc6659864307ce2ae47c88aed0652404a4b4cfff0c2a0ba45f88a71083a0e0451889b906520f9c65988890a523e64332818d0779199633288d712d12fc67ff82e9083a40045358fe517e222a2818c383149940b600c896e97e30dfc3458a6d1e422fc453c4fe591521a3c3488e7713c2268450c83e71966222432e832919320eec45382cb1fc940061c09000a02b00644ec5001a05a40544548cb30c860ca41f3868b176e40045148e311bd1400673b8329200200ec1bb50158c2a32cc3219015200e2f944e4502f8ade1b12816c3811cee22a44f68a25135a40063478691196619747cc8b2b20022c3a815cf6501d1401e19483e7196639dc1de88a90cba1a4480350298f0a21fa813c0af0b0e177a80fcb2b203e2c3a812c7ff15e1408e06a85caa04318043078a54a03f1a3c7eb80590cba3d3c362501d8f2e0a6a000c029004e000409a501b8c162fba80cc49d0e51405e2c89010a02b0ca41f38a251f22164451a901386a60354808c49d0b9d403e24e85c6a01b32647cc900b842a2c82804c4970b8d401e1948f9906a6235c058890f02d54016004800d0b193ffe1748fff1fe62b8a801c1b50d813ffe174841d1fe63ffc454832907ce06f41de4fff9ffe4006453832907ce0bbc1dd4fff94e227e44dc8a31070230346ec8cb30cc2198c7cc8ca29fe71964659479d8f3a0a6a604c0e506ad1a7634e8c089fdf1a7461c4fd78d1e3f5a233cdd91fe62c3a174c46705d23fba7fec6cd15193fee44b88950ff22ce206dcdd9161e3f047f185af0b5a121c2428ca301b6232a7fcc76f18413fde7f185ac9fdf3fbc5484ff59bb22c3c7e08ff51fc616ba7fac0e101b23fce651848311953fbe50f89a718d53fae36886cf11951a0e3458d2685d3119c174868315c13f3e3ff8adc91e71dec4214683946626ec63542e988ce1a0c4798a7b16020ba47e78a629fd33f0464a8fe38afe16044654fdf8dc21c8a7e7c0e3071a291450683290c2a0d5420e8fe29e47081c15942e994f60e0430a8a7b05d23c8c57e4bd7820e2f5a791cfbb18162b1a174c9cd148a283409482e91f32382c10a8fe31fbe108420f88a31e4523ce34188f308cd373607280dd1946239459488df0496012c1384c659f9e1fa463248f391e63732601c61118053f662bd8ac89b9b292c4e98c6a91e735c44798dcd071e3fba79cc607097217e2479cdcd0c2a35c44798fef1e723fa47f582e9883a0ba2791cfd903c23c8a174c32906aa038c06e8f991c162edc45388a90d221a3c1748fdd1bb22c3c46d8931121605ac1e181f700960c4413642e985d20bbc179826d078605ac48688df00953ce61948bb70ec63fc479c8039007a09c27f8c09d014209d27f7ca43139631aa7f6c2e905e609ba7f2c2ef165923ce19486150056)) (q (ReplayFast.packedGroup 6 0x37b400a801300220c9475b89cf0cd2259c86a8fc90fba271c36688530b063a7275bc64310ba00d4019888711161f1c1668727137e1f4c87690ff1d6e229287fc6431332264401288a305ea26ec3608fd71aa606d459650f18b061882876c8a91d6f217c6f68015002600444dd868b1d3b17fc011461b802a004c0088d3b13b2217c42e8999006a00c401280331d3a262430d89df0b9e190c75b89d321fe43b44e788bf110e222c65987c7059a0f841f7896b0e4e26fc3e487d3070a262c59590f1082e0f446a78b70a1e3190c4cc8991002a004c008844f061e0c8c4b789bb043e3f5c737826f049a2c3a876c013002a004474e861b13be3adc4e98d3b13b200d4018885f0b9e190c87889bb118622a4360841703b61154228832307f60ba44d54eb79d3a369c00880150026216419288b711722064410881f1026260404c89c70da637e635786ab1a8326cc7bd89668c373a7442c861b13a635046d388b71172208440f8837118e02626d3c42d1d6d35066a0885d006a00cc39389bf0026004400a8e9d131234ec4ec8385064a0d4410f8df91345350630d89d30026004400a8e9d131221641f08895139e0f9c4b5842d1bea22dc45c8451103e072c04c461ba1fe005400980111a76276474e8989064a217401a80330c3622fc4e78df912de0e3c6d38727112a26fc1f08d409b4f1f1c3ee89c71f92087c6d34df98f12436a30dc0150026004469d89d91d3a26241c2861b0f12004c00880151d3a2624192885d006a00cc4b78df907c20d4410f89bf0e4e1f1c3f68889139d37e60098011002a3a744c490ff0c3625bc6fc844f082e0c941ba82510ede270a6fcc32510ba264401a802500660c3c41e8727137e087c1aa827501c603747de88531fd62374025461b8026004400a8e9d131243fc192885d1bf226fc86d896f043e0d441aa83e101c6267c880830f063609bc1238015002600444b78d3b13b222742d1898910b2217c42e806b00d201b44dd861b12d609444e190ed0ea21ff44088567106e360c15a80990a1e22544b390f50cfa18e2880c0150026004486d896f113a3a744c48859064a21742278457082e079c30d896b08520264130837504a238144e150db805e00cc86d50ff802a004c0088d3b13b2217401780330eb637e44df876321fd43f63b1821f0e1143d60eb81d107b543c642f80350062005400980110b9e19a44b3868513753a7687889d321ea005400980111d3a0f8419c89ab081643f44e750ffa1b6268a87ec0150026004469d89d9117e217c4458e0d0c86058459e863b135e193c4b350f5867226ac00a8013002234ec4ec8e9d0cfe102c4e788bf1b2943c642c90f121ea1ab4357809921f7208487cc42f116d43d642c90f4a1e3216487890f5917222d4410881f08620262878c9b321e23a7442c8031005e004476090f521ee267c0aa843d116e439641090e4a1ef005400980111a762764192811107160dda87ac67f136600540098011006200bc35581cb12ce05542c190f39a16261a878c33913560054009801110b2105c20e89d3116e22e440c8821103e204c4c08099138e1abc35586d31366259c877c583198143b642c885d21d71d3c3aa881d04c1355e36786d1165134ee69d88591aad435686a8894a1c722dc35786ad085e026286dc323051934ee86d88591a75436e4d990db10be438c4d78643002a004c00883a5130e43ac1cc8342a1d7005400980110672325c4c450e98c22055a873c25112dd439640f8098a1c7182c6f650e1890e437e2428b20a1b7216486d89a721bb0e6469d50db9376217c59e89af0022004c00a90d9139e26cc32c8c97133e21641d2861110f5436686a8896a1af158431f50d58026004420583fb06851f9e1108da68fcb1f9c3f28074a1a7094436a83790226233a868c0fb06c9433e038806f0ff511e623c85590981433625384a91621432e208841300e92ffe44a88930e4606ac5ff4f8f8afa3e3a864c32710ca2bd44338ac906fe0e941d18a6514fa431e0888d88a18b11bc26050c38d123c1a860c21f1fc942fe0cf83dca17b0f6416983de9cf735bc1ee83031cf542ee11c8722a1731b2442d90870e0d42de38490b5909e0d42859c519091142c65198019002e276a58fc219163d335e3738cd6a15f0fb43ea8888a15b1b441958852a15700fc595909ea153214c1bb83750daa04240868b54a14f0f9c1a950a5872e3112851c1cd0241428637486eb1315427e2a881c3161d42761bb82f106f1426e06b832d06a530062e585cd035630025c0cf0b1701426602784e69dcf217477350978932413a84ac0190036010a849c699187142461c78f90a11f20443a8508d84262e1a845c031006a1742844c7790e41421e24085c6a10b12046cf5083893e367a840c32108a541fe2be8622a0fb030c07f507b8642211a811c21f204541e6188826ea0ef16144295023a0460d5215fc1f1057e0a6a83ac4ad0bc141ce0fa8224a0e3038c09a506f87761e4c453506d8af629aa835c6d510a541a68348b0e91ef23dc35050699fd6214a5d8c86517611fde01c803d13fa087c138405b8fee016a833cff1043e28d2832c03f00761782831c8db00950b9613a827105ca0c42830c06112c5302619483e51811417e32f905d87d6222a82dc2cb111132d619783771ea6160405780b7196a16ba82cc6d70496) (ReplayFast.packedGroup 6 0x5487b8989064e16a488d8861116e1b24217843101321ab43548d40a23719fc4cc8991005e00540098025002200cc434886b130226cc1ba8377048e09541288253022a044c86689a30bba0e8414190d90b0a0c5c04c854116a937963d58031005e00540098011006637944c483271176105c217843116d622d46d789d910d226cc0938ec71302099c1ba837704a204444d1899f07420a0c2218154a21b215c45a4c1990c63062801c68d2005441608a85dea1cb26ec00a801300222cf67f98cb313be190c7558591167937962d4803100660d9c1b4843911751eae87291050f56269c00a8013002244344ec84311bca26cc88c88b90cfe16a40188015002600440198367072e43ca88cc5a9006200540098011006621a4763836706d226041ca839707ea25bc4c389ab222f09440889111865e0de26f2c4311bc9443e46b893b07e11eae00a80130022439421887ab004637964358de48f570054009801121ca441488689d9012600bc01987ab0eb620644c082670ec2268c1918286a21731b44e147ab80260054008910d13b2174c1c28327086206bc3fe8999132201a4012806d221626bc88887ab0c8619dc64a8fdb0d56267c45c81e710d226047239117221e076288bce4703ce06bc4cc8991006200bc00a8013004a00440e6817d02aa26ac1d0896f04a21cf478d8f4d883243323d5c013002a00444dd8431012a16a40348f4d139e224c44b83e107f60d4c071899f03ce1eac88a8967030a1a042ef8853020e1b240ec88af10c1445635586388f57005403687ab0a1d3d364dd81af002a004c00888c50cb23fcc64a896b1e9a1aac0be863a9e9b004c00a80111376259c3408f4ca22310c400a801110ae168435588b8a21700540098011221a26ec0d787fd006200bc88a859112ce1a0468585df133e041c0f381572222442a88ac3270ffa16a46f69111138621a443091138d92214a888ce47222218344cf51118026005400889d913760e141938999132200940888d0b213a0de42f0868904a243346ec80d711b6013409a510f820e427486685e09e9b004400a80131376266401288c51d56354c4458887059a3d32886c431002a004c0088863117219fc35781d5039626cc87490f2a21720644e150e9806200bc874510981c6429a882c7fd21ca06bc88290d9220f10c445c5105909a15e44cc8035006200540098025002200cc42a886310d221ac4ec89811366161c2bd85830b0a277c4b385cf0cd2190c4e789bb118a221c3e38727137e1d7439a873709522d5286cc0150026004435586af21b1440e21683fb07ad43de2d480310066339a763c5a906fe0e1476350ed8b520dfc1c08ec79d8e269a86cc9670b0626ca86ac3f507ad39b62108e6c8a43147c2908d169fc3065c0c98d029d9b181c2fb49c7973a271a735c3e7111138e65958b0f1bf3108c73888a69b4f0abc3df4d3b802a004c00886430cb22cf44ef46f98b0615ec30dc96713be16ae33485ce8b53186c00a80130022216419285a913a616ac40c8821103e204c4c08099138e1b4c2188df9117116ae42c80150026004445a88b703ae105c6d3842f072e02644c386ad21ee26ca2d4c61b06fe005400980111a762764192885f10ba26644c88035004a00cc71c8b3d135e43544e788bf21da1c9c4df85a913460e541d08989130e42bc0718e6b06aa436410c86611fc116a64df80150026004469d89d9117e0dfc19287631d9a1e342d4885322021be42d588888df3198c33086d10d9e0dfc19289991322009444287d50df61be465183510b622ca44d380d9072e267a880cfc9110d16a600a8013002234ec4ec8763117e0c944cc8991004a440c443888b0faa1f4c88087050b520d544d3833913560fac20e8fe104923c6a880c84d1332264401285b50e16064c8805103909a26644c880250cc2198c2d287070e161f54880c21719c13b364df8015002600444e387c90d9a221c76690ff8b4a214a876c0150026004469d89d9139e22fc192885d1332264401a8025006643b44df87250fb61d6c3be8765138e25bc4c087030da61ffc39a824f0496214c5b888a51fc6427a876c0150026004469d89d9139e22fc1bf87c71112221c0cb8661064a01ac03686f30ff61e3486c896f0ec616aa86cc37f1332264400a8013004a00441ca83a11312261c85780e319460d5410c8f5f10a61bf637e85b08b57065c33080150026004469d89d9117e0c944cc80250b56269c19c89ab07d2365420e8b151656155478d8e7112fa094440645ab9e4a087c2d58354a1ab436471cc0150026004469d89d91c723a7646189ba9c7301a40368e9d1c7219f27f4c8111ff13f2642986f90b593ade1aa87050b6938e630d8e9d135e435432180150026004469d89d91d6e26fc192885d006a00bc3e387dd138e1b34429857b004626ec71c875b0eba270c7fc84b9106a139271cc37f002a004c0088d3b13b23f5c1928eb7137e271c36688530afe16042bd8999132200bc01280331d9a1c2466c85a91c723f244d1839507420c8c1438989130e091c3f382191cde3fa41ba8423161d3f264cc8991002a004c012801121fa085c10e89a71fc2232c1cb8961130e3d162b781df0d8d38e600a801100262644012876f0f1226044b787ff1c7241647a24eb790ba00d400a8013002200cc39387c70fda221c4e74e9d90be))) (q (q (ReplayFast.packedGroup 6 0xcc04c80251396375c4c4899b130e0f4c4df8659192e3d84011499b804a266c4e543d3804a272c1e98cec934f0e94308902887a7004c00880150066026401289cb1bae0f4c4c449a381c6266610f835487a70f4c4d183a30f0e436a1e9c0e307a5009604c85a9006200cc01289a707ea0da2060c81d06021d42017c2610ea1009604c806b13a600540098011005e25bc01280c1137d2646321888a85ef20146ec40c1806a00cc06089c30eca31b2060c0c1006a0054009801100660944381898b0dc23ed2060c03500661d6c3b0910a804b0e1419383ab002a004c0088763043e03044e783fb004a24dc1aa835103260fcc16687e71d3e262a012ce9d0022004c00a89cf043e0e141938999132200941aa8d4105ee43f442686d10d9e2ca405880dd015e277c84e8c4d137637644b386851bdb22942a7862885ef004400980151ef2273a060c21f0ec60e1419383ab1332009445f90af06aa0d441f78d3b19462394484894b1a820bdc07180d702d20304426870b1bcb117c2444d41884a0ddc0e088a89a771f4c79284398a4a221a17bc21f0ec60bdc21c4d25816205a221cc8bf070a42bc012832706a20fbc4cc88870fa6239447e8355132226ec21c80e9015e42747d444399f7a3f2217bc385043e0c9c3b1835107de0d5445f90af13322644012888521fa3c9436886cf0a4a2ca4057909d203e26ea060c3271322009442990ad0d9e2ca408480d7018100be17b802f0871314e212810d06ed17261bc82471cc100be3218385064e00d4018802f002a004c008803306461e2486d82870742091c4c383790222008c4dd8eab0cb2165c4ef85ff0b9110e617b806b13a626ec45f8385064e26644c880251116221c73b8e6f1fae0fb43e38439137e1f4c71c4439806a00cc3be872885ef0e141938099075601ac4e98015002600444e783fb0872261c1918c53135e038c44b86431376230c64685af06aa39bc7eb82c905ee24dc4af83f300be32de0c88cb58ade1b1a629c01500260044626889712ce190c4dd88c30d0a22a436084171f45313601a80310cd22cf62c885ce93571a144548623082e05841ec42f7933226440128f5f1bb207bc0f88423189a39c417b45ab87e6235c49d4439874202641fd802f002600cc19190db18a60a0c3b8842904cd026603589ab013210e42d5499f8a521c3a2d5c5ab133e274c00a8013002227644e790f713120e1459e89bb083a26644c880251186308c73688a7181a32d259ec0130022005487b8989070a274c20e832f006200bc4ef89bb11860ba41d08377020e056c3018c23136516ae00a8013002227644e78b3d13be16ac4dd4b3d93a600440098015139e27641c590f71312107419780350066038c1ba8b3d137e1fb47d8872913021df48734b3d86aa091c0178033043e268c1918cb68b57274c46180350062005400980111b2a1a1482585aa8873004400980150132273c03589d321ee26244dd843919da0e0c59e80231f1e277c300858f1bd933b64cf899b8c221eaa21cc0110026005404c89cf21ee262421c83830702267c4a089a28873004400980150132273c4cd89670f3626bc87b8989135633b421c80e3088133b60098011002a01ac4e987ab130e2cf46928022967b26ac4e3c41d19d91eae018802f00220e947dd815f0b43056c0f38126887310e4220c611133d10e60098011002a43dc4c4832f06a60f8444b8643192a005400980110af60bae3028022813301ac4e989ab002a004c00889bb1182026459e8988813301ac4e989ab1182107419785a913322644018802500660d9c1b4837f07c2222c82f8f59077639bc60683750cba328c1758dd880d716a40358031002a004c00880330f56379422089cf0b42105c216842f08620acc04c89c7134e0d9c21c8368938f004400a80130d52259c35689b30b063aac2b089ab0cfe0f9c4e3898b1afa1f024e3c32f1332264401282908df323147f9461b8a9e16de22e84f48b43004400980150882273c3d58de51ce6276433f85a9006a00c445b885710d626cc4dd8d3b118a446435e8989064e43944b585a10d561aa404c82e30b6e15ec44589df07c2173c31783d88b6f004c008801510d626cc43489812232262433f90d88b4300440098015139e26ec69d8991004a259c7718583135e214c8808f550bb9110e18d845288831eac2208ec7139639cc6f280110f56271c76084411d8e272c009801521ee26241c1899f21d243b44d18e9106fe00bc019842f04ce110c14144418f5637944e389b300223b0433f80150026186c2bc8857116e10bc21880990d5216848798031005e1be444b85b702b611040ab46f9806200bc21e843902a9186e0098011002a1eac6f289c7136619fc37c861b130d271e43590e28c37044401a8031002a004c0088d0b1a4e186a37cc0130022005487b8989064e379433f87ab006a00c46a08417116e2154434886b13023b744d98ec1138e3d3404c82e30df2436230dc5830c3516ae2d58966a1b30c9c4cc8991004a177c2ee81150226433436b88529e9b004c008801521ee2624193867f133226440348031005e009403681af03ce1aac86c815702aa177c2ee83a1022625bc3068677112e0f841fd8351135608547a649c780d200d40178015002601b4008855b0d52259c2c184e30c1a19dc44b83fb1dd2271a6a0c0130022) (ReplayFast.packedGroup 6 0x21543ab41f383e628ec3b78d310b7a28dc2e980ab014a019c27484eb094611bc25091570bba178c42881071a5a3c1c50b4d2d814e029404480870116055c0ae80d501f6385c1aa821f1a59455e05380a5010e0dfc1c58a1702ba057c06181269a6307cc51d80ab014a1da45d984e9144e128c2bd85bd0bb907ce05580a50b7a07cc6988a270af61774251877b09d107ce6618a3703e6190c43a8a332006291a698c72b0ba61dec6e145bd8d1628ca0f9ca330d1628dc51985d3113a022c04386b90eba07cc50b916122ae029c05285791702177c69881070b7a422a8abc6cb210e1c2c8ab872b0ba62c0e10f8a1b0f12370a0f9ccc3146e22742e98087011628cc35c916122b6457484381290eba1b2c4eb809b0112021c4cb808b0e0e1c2c3e382cb02163cfc0f98a4713ce354c3e98fef101626ce0308b2b12c62c3c0db902e83e701940338899190e2c0c200900682171b2c4eb809b132e160c4d789b31b06214c2ee82f5021e042c0f990cca2c30224043808b00ce289c2bd85dd1a6212042508b0b0b5a11cc322915f8c723cfa8aeccc30b96456e4eb809b0112021c4cb808b0af216542c885931702177c4b28f3f021e042c0f689af1b06456617a90cca0071a2c4eb809b132e354c44389e71fde308c3ea87d31016400c5965157943e455607d85caa2a71c2c4278354a18b13a486284eaa2a312046984e118152029c708514f8646210a8a6c40f0fd131364348c4c9c6b214471a514b954e322c5505149803e04028a3c2b10f8544fe1b38363034e44fa8a2c33906c6450e1fe83ff00e9450619d86e506ce0d8c3918725034e14ec89fc2df00e93d6e17a868b0d0615ec0df8f5b0bb944f634588c3114a17742a984aca27719243428624a27322f442a87bea26f21641ec83df03560b4c03a41f585960d2c0308ca310a625e437d81f50fae1b64594451388fa144a89ac58f0c02171a899c53d035601d24dbc589136d44c60cc8182a25f1a146c185ad090e41fc4548fd70d7a06ec17a8b1aa25b100c44a4f278c5218840dd818d1e4d104e3f48413112d44ae2e7871f06d144a63b8825d0ea1449e893845103ca01d2893c321089d44963579106a1f320bc87c512396262ed40ea8120a2430c8c4254ee7867a1b9c42c833b1d160ce477384770e9e1d643b88260a23f00b4015870ea23b110419888cea23701844bc87d6a2331bec85a510b81ea03f40c150d78b22435c64350f7942e006400d8017130d43ce1938f3c88f313ac23c84e6a1db069c07f50e9a1ce0dd41bb825102222972873cac11fea2a5a064c367019237ea824c45b20912e060448087011615e42c885dd0d023cfa008c0111701432e00890caa12b004484a405b8022016a3f2c0110fc9238600888e0973300445cc4bff80222ffa600c011180138260088e089ff700447fd4c65802231927e2c0111f893bde0088ef69ddf00447774f0f80223c3a047c011011d3b160088ec49ddb0044776488d80222232046c0110119010e008804281230044048404580220112770c0111dc1011e00880469d1700447454f1180223c4258ec011163937fe0088dfe986f004461b4e138022384a742c0111d0937ee0088dfa990b00446424c2b802230aa5fbc01117ed31a60088c68972b00445ca4c6b802231aa59cc01116712d9e0088b6696f700445bd4075802201d2599c01116651fa600887e8966f004459b50e58356067c1ed50e390a6221c73b845f0cba196471250db8d2a229286cc60d01fd422e3068156a01714b42864fff802225945fb4fbb833a06025adc2d105651dd62058b5b08161dd444b4f798342114a3bac0111ef20e544b28c6b12ce102c6ff89df0afa22543ee8c2b0fda262c0d48971047e1b343ba83689f6b06940f54fa9833e060a7bcc96508163de41918321112a004461587ed1d7606a444b4f798022102c58e84569ecb0e146b04f558dce21a43ac4f4d86ca0da41ce823e9dc70ce421b4ec7878607dc12b4eab8d161af258fc487090a2c7a27cc6e710221d4a236cba9094e13e42364e398d9639cc71c8e9d1d553b062f085510bbd38e65c189f71c713aae7d28b0f04de0b1c5954e9d849e3fb439b4e73843a38e610b8b209b3308641958354826704440994ced8f0e21fa413c6e7104e369a626c823116d274e2c186810bb9272e2b68e789387043c34b8d26937f1a6c45449b38b0626ca4ddc7ff114d26ce34a85de935f1a54454499b8b061a042ef487b8cb2345a3d5c57b0bc11c4631c85a98ad21ef20dbc1b5036e22a22a3c32d10a507e60fc81ef06a11106199858110a50f4e36385470add0bae20083688133193c445406d9eca039a035c57d0c9e16ba034c6031ffd00d66068f528067154439a4031855e10cc1ef40258436402a00ac6cf119d004e4548c0d11ed004604c8011002600541e989cf07f600944e588970c8639940198dd7131201ac4e98035006226ec17587ab130e01a42e6858f133626ca034c3830c860c9c2d48069002a004c0368011135e19dc0718c970046219c2cb887b10ee21841d1871112de26644df42eb9376004c008801505d60fec44b86430026004400a80331bae2624220899b8d16005400980110222325c4ef8c4d1b32259a1e9c0130022005401289cb07a6277c440860b00d200d4018806d0b9a422c2c8867a87a726ec0098011002a)) (q (ReplayFast.packedGroup 6 0x217436480ab015216bc06a80e3143e16b404c88870a4e0f8416687c706d21c5411c884514361ff43b090590e6a116c66541f58bca2204044808700ca022c51b87170f621b9c37786ed147625940568c9f06fe361470b8243195a3b745138ca103ea28ac3038a1701c601ac79f8dcb14460ca485341f5906642bc77e80e303e9328633087d31a0107d641990af1dfa03942bd89d70136265c0fa8485163e32846e68a1a83eb039436489d70136265c38381f50e153bf62bd89d70136265c6cc8d030b62198c33090de820b05440824edd811602240438d851c2e01943d886ef048632b437689650bca216c2e780c5190e3cfc2ff8a2b0d923a062c18d42995b28dc3d886e71476220438b86c9015602a405284810e0e1c2c26c87c7043e286c65688449b0b28dc3d886ed0dde2594440871710b61b2405580a91b0a1ebc2e784810e0e13642ff87c7146628ac42287fd1026279c52547af8dda1bbc4b288331b0a327c2f2885d10b602ac0548089010e01940458a27072a08fc1b483e101323cfc31c87af0f6a211a6e5c85b1695328636480ab0152029438487c71b95327e51b86e714761bb4377896510ba1b2405580a9014a327c6508d8506ce084c384870b0f8e12046e5c78909ca35744224d858bca216c04480870116035406280f50c76289c6a8c06b1e7d32862f2885d10b60224043808b18ee284c51380d5018a01ac8ab4c9f946e20cc6528a430dce28ec37686ef12ca02b43c686c90112021c032808b1c2e090c64f87d30faa328450d838f1a1e087c3858e9d06b232fc22d8cde997f265c04d88e513ae32fc12588ce86b30fbc7408358997f275c04d899711ca328c467890106560a740fe4ca18152029404482670505327e3738a3b0dda1bbc4b280ad0bca216c36489d70152029404d8089010e265c0458d010e121c1c6728221043212042928a1b0506091c39d845b1652328c3318655144e3cfc2e780c50c751ec64408717146e1b2451f80eb0e8f1f243844717946e329452180ab01520294032875b0eba1d8c51d8a1b0dd63554422874705160a1c1ca82428bcb220436487170bca327c51b87b10dce355451f80eb0f92328438447b1994a290c38b8a4b193e28dc33f8833015602a451d875d114a22a461c87fd0ffe28fc42384171066217436489d70136265c3e387b1110e2224383870907c2065c164852507ae3dfc5114c9f949619fc41988a50dbe1b846e545e5997e1c5c05580a90112022c6a88a370dbe1dec2f28c9e9aa328cc65f8a3f110220cc03280670de61f243fd8d37217233e45134d37994a290c05580a9014a1d6c3ae884509d21d1451d47918c421e444524cbf8e2e292c37686ef12ca329452181f3145619fc42d8855015602a45198efd197e171c2e580c5018618fc5cb87af0f6a131c4224cbf8dce28ec3708a370dda1bbc4b280ad194a290c3ae88330d92275c05580a50136265c0338a2719aa196427184eb09461e246a987350e76286c61c88a90d82202c1258931036a119a38bccbf1102019c0328d55147617943fd86ed0dde25946528a43146e1d743e3867f0d921c1c68084811aa228ac8248d371465179605580a50dc61dec38b84e509d6179476e4d5580ca019c37386df0ff5338e6a88a2a997f32fc6aa885b015602a43bd906119c63612830cd550ef6418451b4d85944e171c2e78d851da541864198f9198e2221a6dbc18f1b0f41842b74d7792c215ba6a8c089010e022c3528f3f0c9228ca69bc5251066216c04d8089010e265c04586590cbe289c24485cf01ea253470b90af00c134064198886997f11d4240885b0d92019c65f8a3719aa35543ad878909b2286c2e587070e161f2410f8a3f143e1bbc07a8964997f1c4c6aa4ca5815602940458ca5197e28dc36f86e30c0a1dfc26084e50e2e355265fcca50c1632fc3798ca5015602940338cd50c0a1e1469b4cbf9a02329436486e70eda03ac65f4d01994a182c3ad86f3194a02ac052806719aa34043028d369a0335443a28d009a6f34dc23d84e49a271ed431c4cd588ea1282661c17f0c7d329642a8c1298e302ac05487c70f92361a5aec0a9014e326a419cc71148e2d7452183cd11261f746388a4716ba290c1e6889310aa32945258cc3106621dc66a89f3998a28ec6a68a2b1b6e28dc4f98d1299872d7452180ab01522f12652cc71148e2d745218db7015602940338ca50dd22fbc6a8876d0e8a182c25084e4994b2d74521889d015602a4044808b10622f163c2884896bb2d746618a4a96bb31c452380ab01522f146388a4710ea224c3e38d1d16ba28dc51d8d290d9202ac0528b938112021c0458c351c2e339450d87070e121204075878909d52d766388a471a3a2174044808700ca022c39586df0dd62e4c51b8953056a1dc444b8a1b07c22d7461a91031c2e3e445114c71815602a40328067110235dc5258c710dce1b7c3fd8ca498e331c442a916121ba287a8b0d1611a9a28aa8b2c455085a10528b0c5d322c215ec6d08a26a2c702a4052824704a2286c1d18787051545863648d42a2bb396c13040cf819e0334430515b8ba6029c0528089010e022c2bd86590b5e03540ab8107024e177c4cd80cf019619fc8abc63b1e7d2ece3b48bb292d30cac4b450099cb632241304d318b264022696cd1b114930f624087208eaf120461e88868b7b) (ReplayFast.packedGroup 6 0x1c1a654ca331346290c46186f1148e1f1c44483e10216289c73780870112022c6c086491e7e164432f865d00da142c3d98cdd10c23b8c20b841d19513b8e4d18a431466230c4eb809b132e2dc46118c0d145621b451d8b8310160b245964dcd80da1ef43df8dcd1f2222a46ca8417162e288a6c0c9a314861bc46c08a468217268c5218a3311861bc4523865900ce018c2d1867d00da029c77183f50672042c5fa8a1b0ec6221c6e887c7147e0f5c58b8dcd0f7a34fe3fe88111a7e28ea6e6c16114660224043808b09da44ec6e68f3e8217268c5218a3311860224043808b082e2dc461188a90ffa28ac33f86851e7e165c31d83d51466268c52188c300da221c6e887c702153b8e3788a471466268c52188c3144639b432c889d0152029c0448087162a365421b868f1dc60dfc6c5844c9dc710741978a330cb2268c52188c313ae026c4cb888720be3d6473887d3165936a604480871dc51bc637986f099df1bcc43a8cee9b43021c3658a3b10da404464185f89a6702a40538089010e115469984568f5b0c9c3d64b8d803e03fa4d1c9a3144e2e346a68da0971b268c80d8a26934728cc4d18a3b171a291c4608da919f12e364d18a3b10ca0224043808b171a3a4470b8a1b0eda21e410f837f074a285c5e2c3271a89268e04480871346291c5e2889d0152029c853845508ae0fec21b50a78746286c8b1875f1b95268e5e28089010e022c853837f07320e8c1d28e171436285c19389a2a14f28cc46080a9014e1154830c417114d2f1605580a90ffa2f12808c06d10c1400e34590469f2328cc0448087011619fc3428f3f1b9a18ea77ec5290a461b1a76ecd55048537362858d2c9b971b2c39b4db58b223cfa6d4c76d1b9136963e486cd19d6364e38483e104260d8a6c2c6491ba1359e0ff823e9aab02a4052828d03fe0a2a6a8c28d051634de0ff82429a5b021c0318d2d003a0ac40c04d2d811201944b2817f056534ae06a835301f6287a694c17f190d344e00e81809a0322a40df85de9997198c4454cad814e0294031815f02ba030c0814ca58c42221c27687c70f79327e3b38878992344042454b7788462dc25a5c59f16952c0e11983689067202c5b840d181a2373c19f89648e8b217c2cd810106d111ce285863883eb11cc430410b8f7e28fa036c06d106628ec03381f50216335405580a509d61d04271406d906628ec37381f5146e03ac033810b19aa1b2405580a9014a01b4384875b09ca1d14424406d80da291c0fa88751a1920ce0fa8a37194a290c3ae8b0300da291c43a883296073294521810b03ea28dc3ae806719aa1b2405580a509d6138c2518db50e7520ce44987c70fba03ac5c1447b88f61302378c8751869042e4198a2b0de2042c05580a509d212e451d84a303ea28dc6528a430eba1b2405580a90e6a1ebe3fe88488de31d6c378848103ea28dc0368a4710ea1b243d7483382161bc42408ca5148607d451b806d148e21d436481f3149634a43d7cd471125042e0fa86f1090232945218a3700da291c36484d90bfe28cc515810b01d61c2c38687c70f5e34a452547af906602ac054868b1a59042e6528a4303ea1bc42ff8a2b0c1a285c51984d9090228dc0368a4710ea20cc42d86c9015602a4044808701161b9c51d875d0e0e1c2c3e387af14961ae4345810b1e7e344c42247af80da34745234717a09e1302378c1f5146e01b4523887510b6173c2e38f3b1921179605580a5093a13920fac06d1b52291a036c06d0bca07d40338063110219f22f2c72b0dbe254a0fac06d0292174c0458a33147607d451b86e3098202ac052849d0ef613920fac06d0292190c41990031f22292a0abc17f07b901b60368ca5148622040fa8a270de228dc0ab875d1476355469b415790b601b40fa8a270b8e17943788a3708ea12040ab88550d920224043808b0e161c1c3e48a3f0dce1bbc4b280c301ea17dc5818e168e2b087c6c946f190b6403a0fac15701aa179442d8089010e022c03381f50dc21b8c28786391aa107d6519865902ae03542d7883302ae17940368a330cb2019c2d18cd5146e34ac42d8089010e022c2be88871e7e1f2431d8a3f0f5e2dda0abc157142e17940368a3310b6172c51386590112021c04580670e2e28ac2bd85af01c6287c2d681f5193e1bc437087150a1e457a378c06d193e120405580a51a561ebc6d286f0993f120405580a508f6138a38bc8550bca01b442d85f308f617dc0ab8a171466172c513865910660224043808b03ea2594065863b1e7e15f438a88870b5a325451b87c90dfe287c3d78a3e83eb20cc64f41578bca029c0368a3310b6172c5138659106621540528157020e07d438b8a2b0be611ec4b28c9f8dca1bbc6b38a368e2f15ec2f091511a2d07d60368a330236456c515406d8bca216c04480870116019c0fa86e10dc61b9428789650c723cfc38b8a2b193e285c0368a2701de4042036c5830dc61b944b280ad0dc228fc36f8a3b1066026c4cb864f0b5e2e7468b8099110e149c7f083490fa201b2650c7830519327e04380890116216c2f2806703ea1b84371850f0c723cfc38b8a2b0b061b7c51d86e512ca28fc38a8a27173a12742e780f50f630c9c70b4717810e0224045885b0bca019c0fa86e10dc6143c31c8f3f0c0e285c38a85ff144d1c562be864f194a290c36f8a3b1066))))) (q (q (q (q (ReplayFast.packedGroup 6 0x311c20b8ff514352d761fa8b5c9a1b12a48614cf780da16442858d3c99df204c378c42d116d03ae66e8a47147e03ac37887c91466190c1e68717999e290a378ccdd148e28fc3e489f3029228ec36586f30156029404586f1191e1d6c38b870699bb27cc0a4801514961bcc43a88930f8e347451d8cdd01d6182c521875d1705337666e801514961bcc43a88930f8e28ec36580ab014a36fc2758dc3148612046e3870699bb1bcc43a80151496347437888930f8e28ec36580ab014a022c3ad8b830e0e03ac38bc4810e2e138a4f9c6f319ba21d45138015149633740a48a3b0d9627cc521875d1a3a2e4e05580a51a1a2e4a4f9c015149634744f98dac99bb291c66e8785191f005452586f3015602a44248813191d337651380151496290c6388cf29963288c1f08b5c989f115c1f08888934700744d141498ede05224d1c1ff1bf525ee62785ac8293268c0a48015149621a409486f3103225ea657c021094125ee03680ab014a019c3a78c210966184c25084ea8de3164c247897a829328cc3788015149621a4094806d0112021c045814903e632bc1bc8a1f064a31e443091230b2228ac4cd8f3e995f07cc62ac32706f1268e00a8cc5149525ee2e38ed30b9d254e36881ef0e111ec63b8828a8de301b400a8a4b048e042a0a4c3870716286c7488a42821721a440c8c54802b1bcc05480a50112021c032808b1346290c0858e17002a1d6c3b1875d0de2286c51d8a1707160c9c0a483511a8a0f8451381f306ee0de420b841d048e288c143824313260cfc1eb41f3820e04445da8a2a829300543788a171346290c3ae8a3b0ec6286c3ad806d015602a4052821319ee0a1c1238cb1022228ac61084b9102203ac274401581160224043810b1c2e268c521809b132e052450b839103e6286c10f8015109a214487e870b06a20d546a282cd0a4e117c06f8e24802b32bc51d808b0112021c0858e1703e6286c4d18a430f62291c00a884f12f643f200ac9970136268c521808b0112021c0858e171466052450b839111861ec452390af1cee07cc50d8d3b11ca42b410f89d706aa214c06b80148f631bcc65789531346290c0458089010e042c70b8a33118622740f982e91446286c10f8149142e0e444eb806500c6265c1fd87b106aa351406a80d7144e33bc44c90fd1d72173c3678feb0b1e254489e8a2a8f63022c044808702161ec2657c9a31486022c04480870216385c51988c3113a07cc1748a2314361bcc67287c7195e291c43a8cbf87f6226a657ccaf01160224043810b1c2e07cc50d8ce5043e268c5218fe50a4e1b2c0a48a171466230c4eb809b132e39dc85790ad10a6328c030832d1652258c22d873510123e042b781dd0d221b12657c08b0112021c0858e1703e6286c672821f1346290c7f285270292285c1c886cb1d3a28cc461889d05d2214422f835106aa0f8416680df01ae32fc67787c9148d32a66958dd883e7268c52181f301160224043810b1c2e0ca466e86cb10a628cc4618ca90292285c1c8864d1cda275c04d841d1b2a2c541bb8f1b0d0a39c43ff8caf161e117c48589290e1606e415f83c299bb28cc4d18a43118607cc6548149142e022c04480870216385c1c8864d1cda0ca413489d7013610746ca8b1506ee3c6c3428e71161e23c44858ba503723b1a654ca330d1e36520f9c9a31486052450b8a33118601b451181f30d1e30e44528a3b0ffa154c3b88f07184228aa0f9c9a31486022c04480870216385c5198149142e230c0f98a47215e39dc04d899719ba1f4c5958ca89a57202c5b882f11b9532a61c889d7013632a266eca33118639dc1c889d70136265c443865d165632a61938c53161e39c45bb41f387f61bcc43a88968293022c04480870216385c0a48ca9064e289c09489a3148628cc46189d70136265c1c28e6f03e60e8450d821f06aa039406e8fbd10a63fac4818913022e078484e8c1d161d07ce4d18a4301160224043810b1c2e0e1419380a9014e02940f98213043e286c141824706ea0de420b8107089a392c0aa4ca9944e268c5218a3311861a2c6938c2306de15ec519868b1346290c46189d70136308c45288530d961b347ad41f3864e02a405380a51eca0d541f080d5089a35fc0aa41498c1a022c04480870216385c4d18a4303e628ac0a4858f1ad20c9c65483a12046286a654c0a9014e02940ae815f020e34ac6b583768de3042c4d18a430de601943ad876314360e8476e8cf68bcf18340af410b8216289c043808901161bc45238a331b02192479f85911346290c461889d0de601b405580a9014e029403280670bce28fc3fd8ceb07c232a43ad87630eba286c51d839505162fd442287491b522182654c6f1148e28fc3e486cd0216289c0438089011628cc6c086491e7e164432187090e0e03ac84345e78216289c043808901161bc45238a331b02192479f85911346290c461806d015602a405285e70eb61d8c3ae8a1b14760e541458dc91022222461083e11dce28ac430836503e61d342e184e48bcf268c5218a331186179c3fe8d3f114e2c5450d841714460e5470845e79466268c52188c30216289c043808901161bc45238d810c923cfc2c88643113a01b405480a700c637343e3888907c232a43e2863f0c7234b433f8d63003e22a40c084170672113443083970bce17bc2e38da10902) (ReplayFast.packedGroup 6 0x1d22dec5bd0ea519d633a80710cf132862c18f3698e3213c88e4c57805639ca58fc02b163d30ce01f90cc983f00ac7d94c19913a0ba25edc03d1f492ece1949108970b027c6cb4b8193823d5a5bec7ef210527de3af89f696b7118c7a3446b88d63d22525c5691dd1291e3698cf49487216c78849318ebe24c251fc81d225128ee4368f3890fb219443e4a378dd63bca519c6ef228d28ae4118f54944f11748594a2390c643220fdc2c303f5286e1808f22942f08045ad49eb8196428a4ebc6e72141265e273855909d5259600a8019002e006c4c047af98ae1c5a3c0c4b71dc91c5e00a80170036006474545e7802a307a1c6c0191f8902ae55b8b010d062b1a054c3fb112d018e32c8c94802b005405580a900c6212a09fc41d1e35034640c8d6c802b00543bd8a36818f0cfc43040a590d6022e2c7886081131a1432486bc810f007407f4063802a28dc3e387ed00c6291a036c01f0301018e03180a51485018e0318015146e0e6403288631a6501963bc8ba680c70294521808b0112021c70b806300ca289c5198659110201b40538a4b10c621846388579074a325450b40a79182221a031c065144e28cc32c80630e2d02960328cf3144d018e0328a271466196404480870116018c1a0833d1446363c70b406781c60e0c1a94063802a28dc3bc806310b22e9a031c06d018e331c00a8a371436018c50b8065144e022c04480871c2e019c3928325071a0f9c511833f09222592033c0151a41018e03283a500c6040c05380a5010e019a063c859002a2f1c51b409b87063512033ccad19a20552032c015146e026c521806501121e0403380a9014a0e8c1458d5504cd026e5198089010e018c04588c5027e385c068809b1caa3cfc2f380ff200e031c4448e6b07c2288c69483d90cfe105c21688a91495179e00a8a3701160224043809b1466231472a90171e7d17963478c38879b105c1bb40d180ca0e8400a8a3701a201941e6822d12ca03bc05380a50bcd0f3603283a100ca005451b80a9014a32820f9c0fb07360d9a09fc015146e127400a8a3700ca08e4036813e81a3005451b849700ca01b40688239027f1e0c39240d1802a28dc24b85930136173c2e3801f00c6436204dc643199e28ca033c065002a28dc3b58a3300da0224043808b170a2ecc24e85e50972290c30687251b66128c2598a2b142e084c1168e17071625942ca8b8714460d040a48a4b0d163c1a032c015146e28cc0368089010e022c0338a1b00ca1d6c04d8a3b027e290c46285e5097230cc25184b31456143c4438b810c86192479f86390c7e358c068814990d2218209fc0650eb6286c04d8a3b198a292c09f80ab01521ebc0a4413f879a28cc33f868b145637a43008e37027e2df20a4ca1b00ca026c51d8cc5149628cc075c8c11149026e00a8a370ec22e145214065943628cc4eb809b132e03ac52188c503e628ec128838900ca052439d873d1112221c42786d710ea197432f837906ea2cac47281bf21a627ac515886b1495052651988c5071209444eb809b132e0524515886b1496221c73788890cba197c43a8b2b13d622945b88423213d27ae4eb809b10162024587487585920b1413741498946005451b8a3313ae02ac052809b132e38d424e84e30c1a285c68581110d1a0de41bd884f06620ccc8ac873680cb03ac521814903e628ec51988c514360e24128806d0112021c0458889110e21843218649064a3cfc1ba841700ca28fc3698703173a1cdc39d8a4b1c6a1ff467188bc80cb01b44308875002a28dc036806506820cfc19c8965047a3ee20a4ca33118a052444341f3946603ac52188c5110e07cc5258819011205240f98a4b10d201b400a8a3710c227ac50fc7650ea127ae104826090eb288c6e783e70c7e33dc50f41f381d6290c51988c5110e22240438089011628cc3248f3f07c2052432f865d0c86290c50d8389118a39bc00a8a3700da275c04d89970eca30cc51f89eb0ffa201c4028875161e285c59582c9058a09bc7fc81f3048e28ac7308c2293d7005451b8c330eca28cc045806713ce2294515867f10da27ac67e48759466290c4628015146e275c05580a90136265c3fe880711c6211450f80fb18320e5c38f836a81d700545c28a36802b32c400a8a4b10ea218c0758a1717b603ac50b861110e93346304812699630054525887510c603ac50b8f6b074a18446564c8f840208fa627c4011131306651986430cb2052451380fb0b9d27ce15887be90eb290c00a8a4b19a2290c0758a17146602a40538875148e27cc4628c19072e313a496c5971259306600a8a4b011602240438e17070a28cc52388c501d6285c63883a11832286a638c0a9014e0194031916508ad30664f980151496343c6588888972700740814b5d8736183407d8e9490eb21d451d801519fe292a43ac0151496347451f86cd0de621d45c949f3802a31c45254715874630620a4ca330112021c04586590c9236d451340eb829228ec3658cdd01d6291c00a8a4b18e23dc464740eb99ba0224043808b191e03ac38a8e1681d7052451d86cb19ba291c00a8a4b18e2323c3ad8707090203ac4f98a3316ba34f452188c5071634b269ec81300da021c031808b079a218c89a8b6b18f21acc76b859119ee18fa696ccdd148e00545258b5d1446052451d8c710152029c44483e108a6)) (q (ReplayFast.packedGroup 6 0x331456485bb152e10742c785bb152e3c041238f1a9e03163c6628ac9228a16ec54b8a2913e2215c2bc885b1e021ff4197841d1a820dd473888530e622b0427787510d9a1d9455f4f01962a2b22662c58f17ee2b1c6548cc4960f0dfc2c785950b26008c42f838507160e245418a5514da03ec5834cc58b1e2fdc5638591157616ec54b85950b26008c42b857910b62af43248bc91caa32cc1f087c715063314217843100320cbc40f910d10a619fc2b086210f7a1e545614cc58f8e22e445b85691042331400c8abf039608cc22988390e450ab615680189c3b20bc45b45bb8b76163c8ab8ca9918a2af22ddc58f19522afc70e85bb07c2164455d8bf71e0116ee2c78ac922b216ea757c429003116ee2c78591157616542c9802310be0f5c10085bb158e3abc55e45bb8fda16ea757c85f0af219244d54e1d8b1e32a455f85950b26008c2c88abb10be215c2bc91631c3a459403a842d07ae0f641558161033e05bc0548019158e207c45e867f1d5e188a70ec42d07c2163c6548abf22c616542c985911576217c42b885b1c3a1014780cac71d5e222a70ec023186e01d48b0823105a62b0c3918fb104220f7c3ad8ac1048e3c043698e1d0e6d458e2c785950b26008c2c8885f10b601c40398ef704260804119916315060f847b2516580de0a948b1c3d707ba10d40c1516185621efc51988290a19457e1fc83f700e9456e3b487ae8b77216c393849f0b76453644c8e67880a100c03a4ca98b1e399c56485911576453442f885b17ee2b1c65483e107ae456620b904b115132a651489f1136233ac444888b15861f1c3ea87d30caa1efc65187fd1022229c4528ac103861a643ae8ca89ccf163c7339157958e02a46429151880637fa733d14d0b1e16542c980230b22217c8a8881f1042331400c8889086a399a8a8cabb10b6454456187bf0fbe2de42868561221945362c785950b26008c2c88abb05622b0c8a68ac722a31f2472a8abca29b163c2ca859300460a946ff80a8a217442c1b45147833a30da8a2c58f117e2fdc56344ef914e30342775143902a205c00b5141a2821bb4377896ea2831ef43e18305102a3eca89fd13b14e61d84572513b8eba1d8c53a513795d61d8c53d4015802a4532893c015224d44ce00a9132a26b005489b512f802a44fa894c0152289448e00a9140a1970054865405b802a016a3f2c0150fc9238600a88e0973300545cc4bff802a2ffa600c0151801382600a8e089ff700547fd479b802a1e6a632c01518c93bde00a8ef69ddf00547774f0f802a3c3a776c0151dd9006600a8018802f005400b401b802a006a6ffc0151bfd30de00a8c369c2700547094e85802a3a1268fc0151a3d321600a8c84985700546154bf7802a2fda634c01518d131ee00a8c7a972b00545ca4c6b802a31aa59cc01516712d9e00a8b6696f700545bd4051802a01425b6c01516d901d600a80749667005459947e9802a1fa259bc015166d4476166910e9f530f741eb81cf1f5144262bf858116a9440e1a883550e16064c29388e4a1bf1d741108b83059a0d42866c76f103612dc2de50c995aa26bc58050b9802a0e3400b801b0032011c2de50b38d961d7438350a78fba1f02851c0150cd6199c03a47478d9a1d1a850c2db0485427e00a90cb112a425616e8368a02b005400d90149bc7005435486ab1bc53c5600a8f150d5e1ab400b50878cfe1a046ee88b89e2b005435786ad00323c544ec5083802a08e485d87250a7644fa816c25115b5408e42a88571db9407e00a91428023005400890d09d770b7c16e836a922703dc1cb8eba831f15ec2d786c1204e063c09581e101ce23ec48950178cb23742808c0150fd21efa7e2c5f30bfa181c0904fb9918233e27d9c015003640b27d2c01521961fb470a4f918ac6165c320892d0c723dc60cf8d329eb73d5c2fb858f0b3604027abc0c302413a260eb8e889eab087c3854f4990b221743aa8ebf061209827a3c7c30f7a0c141594f398246076279bc0150032005c00d896a9e231ef478887c09e4700544098eed0f8222dc788c6ef1de70c0c1594ee9802a19b433790cb11c1104e00a841311253b9e0d483649dc700543f68e1517fd3b7600a849d201e1c843928eb10a7a0b7403a4ced874633b2769c55f08ee1432768c0210a0e0ad25d1c77717453b3e1a0833f13113b1e41788bc9d7319142be912e9a6707346994e738c9e221a731c1931655392e0bb83dc9c6f1d745454e11896a17ca6f4c7891e25373e3ff8a8c99a31e246684dcd84a2094c1114dc99202328a692c6270c4206f46924dc7886210bc70b411f823e02326e1c1d301a536d67cb8848874f0e9c74a4da9883a0cbc1be40bd817a05a26d0c25b0511365e16d83d69b0322a4452862105ea153c2774d7f8d9a3b3a6b5c707110616b26b4c32f14fd358e297850e9aab2a7410f8a689a7f190431c819f030134f6037867c9a67032c0c04d2d802a005c84a4d2196be2ab43278aca9a3b2c2c3208639033e33fe29c867c99fb1ab441488b499ef20ac45b4cf5802a006400d8017139d33ce2608ce389ce13a429984a099bb013c1464cd1809e0a2a663c309071b00541c64cc58f92204c5614cb19182407a656c75f1cc532361c88c8c97e323045f84c19868a30623a2c58f0e89290e3c68ed08fcf1f343f3475390aa290a33cc0150336) (ReplayFast.packedGroup 6 0x48c42c89214a40f224c903523d84820b82903cd15240e1e14216841709021d6c9198b0b09021d6c5a586390b3a273c4c589710ede290a91dc8a923dd481e68a922d11262c2c90d84c70eb6481c21b52398f0a48ca903cb0b246e12047549206a46f1aa431c92358b3a167c0485207a40e18fc31e801b002e179c67a885b10ae22cc4c589710eb2290a754c01b002e3aa425052338cfe47ee8fd91ee9f773eec44c5231818a485a916c2fd06161354423521f8b3a167c0474eaf845e0b8268ad22d243e34549178eaea45b345490f922f245a0062917c1d7039e321a916d22d0126487c2c8801d09b2172c90b91b2a45b1bbc911522b85560842914c433086a0062913c85b11320f2431f522595ca26ec573521f8ef6487a911c30b06061efa910ca7d15fe2a4c1c78a7d168a2bd290fcd1509aa2c2c90d921ea3e347c457f521f8032487617e830b108d486e0eb81cf0c7948661178074a42f066c0c05209a3d62bfc9048b00a3ef2a1c4608a92a1af2c0457c870315e534568fb85911a2a025400e90d70302066c90ac4d90b9530fe1948c3e841321a43ac820910c1484e3698736a4232acc3698ab0a05b40b4538520f8b2e36ea906ca970af62a52905c4d9098e17ca904c8c515c547de3bd878523ed474e8e98aaea3ef345404a801d00421284038818123ed481e354863ca3ef2c2c20b848123ee18f431f867f0af231ac86391fba3d622a268ac097067e345486b83d523f61b9438e877d0eca47728fdc78523f548168ed92038e16290c546821f14ed47ee68a90d7079222648fd856114661d6c240842d23de47ac900c67f23ff105c45451fd887e211a8f5d1fd23d62bf28fec8bf11862b82868c39721a147ee68a90d702ee164431c84fb0ac6155c8fad07b00e947c657b89bb15e147be76a8b00a04b409457b51ed95ce1ffc5724d158f0a1dec68a50c796022ae48ec8ae29a2b0cfc010848109422c2c038807314661dbc3c48d1510b647dc863863323da091410083f507b947b633f833f012e007420b91ed113247948f751ed867e0f1c8ee514da3e22a4a863c021161647dc3ad8481094201c43b787891a2a216c51991db082e453431e90c707aa1ff48fd821323e647d48f688a6a3f70cfc8fcc09723b9479e8f38b00a3ef1aa440f90c69a2b28cc31f8639079219fc35186a91a2947d63858aeaa3e71c2c57651f194fa3d545764d15867e007420b889923de21bc68a91e4a3df476c8f191e7115247b645f91eb91822b7a8f4caf714862ba28f3caff14fa2bb476c90fd152547961b490a50201478e5758af314f6430454851e196022b1c3458ae0a3ab475455f51df95b61a2c5604b738dd62dca8eec2650421476e6ed8ae70da62b928ecc6590b59475e562868b15bd47563458ad8a3a7196456c51d18d9a1c2a8a6d1d109f645328e8c63d079222628e6c327168920b6434882ca18f18e42c884a10a66131c2b550a98b76403a7b4c86d0bf11526854885308463da2241c1a90356190c00b801b10b2120c8e6896b065e32cc4c48365072e0e5487b896f0a9210748c4886910d6259486380228a93005c00d8b45168e1522241c19f00e244d4241842d2311120e03788590356067c1ee82b500e244d420b8643002e006c42a888716e222a43e387fd0cfe1ef428689db00de061c038801b002e00dc4ac894510ae0eac0bb863b0c862ce43359135035206ac67a89df082e22a43478691239a2dc4674888b059a120c3458549930221b48be448390162c3c2a48b2b07e2120c1938fdb239f2d541ba51cd90b20dfc1c283651311472e1668b2ca3930aa48e3807502ee2f6415782b110ce165c320863f0cfe1a9c59c91352312006c00b8cf5082e276445f88a8a38f0aa442a8071238b01d42818eec9c970ce43df87df1d0a407c72551c3839a032c09351c195e6193c56751bf80e201cc20a51bd8eba372a239c59d08e546ee20c841b161d46e611c839506d546de12788030e6d46d61259078a31300648c447b186461ec2175c33905d546ce2c890d7164a18fa718ce310b9d46c668b85ad0afa2aea8d7c48d09ca14ac23f51ad80ea459c2fd4da1845636828d5c53922cd46a619b8852a34f208c45e51a590ba0d9a8d1c6e7104630828d0c23506d501a607d80689edb058c7b6519f897245d28adc6df22b546764848168a337208445b4e118bfe38428ccc5cd1d6203fa8cbc3170505465625e8046a327331c3aa51918dd61d6440d881d0031463e25e8758a31b3be4229518b85fa211a8c4c0170036263a8c3c81b103a34b28c2c91d11c9460e40c88baa303142c7a3517f897a12fc00b8046a2fb006c00b801900451d0685c87170e82216c2fe517b91b601328bcc1a9020145de37586e9008537ee6fd810100de08fa8bac7770b7945ce1198366a2e308ec89787269d773aec422516f867a0cec4c742d98a7a0b64229844f034a0e9403a82d518b60f6a16cc53d05b201d40cf90e507b20be419f87dd05690bde40382f6a2db10c445b516b918630622fdc0f706c917d62fa85faa2d3193c31351678812101c03a4f838afa3e0a8b1d1630c7545962c88c8722c718e40bb850300e945865038a1aa2af100c7414cc5990a33148ab51598c1636b28abc895112619c486542b785a60ada8a2c22d0e493c061158362998b1fcc8654b0784661c9a2ddcb070b1e))) (q (q (ReplayFast.packedGroup 6 0x22a263bc41d1549168620e8d7e8023422c3b7878909b61364240875b2412347494385c523de47c4008927124160e5c0af8c770b41482e90491f123b64a52008c75b090247bc24c84c709b2482c2fa8859020e4a5c1bf8f0500223c8294bc3bf22954a56782914b065e10746ca83bf10a6175c8735293954a2bcc7d78af89aff35fc54e5291865e10747068b15077e35047ac8c0d07d639c401d8b2c9aff35fc55051f1954610748f8508b879212043ad908b10ae164445c8c751126466c8e1528f843e2a42845d08b11264a363348c74a11713541e484810eb6422c944d1c324d32084907c31b108d470e35486ab24d1422e26c84c7241e1e2426d8d1d117222ec24c88591042207c41c9287164a19ac2e2864123864a2494581c508aa422c1d4528b802e0602944d16721a2316c22952878c72498c04a8b24a50b2abc55f91d31a2d488e10f91d08f6b0e641b243c58b7e0f121e4c785079116fe19c9284879316fc24883c887ab11d4238859d0f86488c58683d50c82075c3da528390da17ca2dfc3c9091e16fa940c385151148ce15487c28b7f31ac1e4859d1a3a16fc1e4847108de135494084750902075c9199223161a205400d5233882e1d6c9195281886610d400d86a9103e15aa1e4c7890791497e0eb925e9fa33f4455f4ea395de473453b43c9a50212741e492810cd24a0c90490a30b8a164426c85bf0a72105c240875b098e1dbc214842b07ee0c8475183391a2a4a1c10982d1045e21bc1ee886102fe1b2438589709d47478c94482a91d4648f2944d1db23ce48149125287a1460fdc19c8d1521a20b441ee862f13d617d2942c33f048149de42e86ef24ed4a0e21685bea41f1a949074d1586723452940c3c924ff1dec63a43d183a634b21e2c3d1078a0b82939c86f24e549f65518cb3151d489e2ce9226a4f733d437c89dea4f30e245a2527390c21ad419e808ca44f007c2859226a4df0ba4553522f956e15ec563522d90b20cec19e8ee0a443373c58a521b835206ac1b451b9812a48b2525ca9702222942459d167237116fe3bd85be8f6b15a400d45bf8b7e0f243da862d24ba075c52590a309aa075c21b88b320f5292e29c8c7519aa0084525801a8f6b486c2df83c909aa48bc247926f0f693a8e15380190dde3a8a3dac6690b22105c3c2876f0f1248244379273102e10dc0e786410f6a49e41749221152e308c54d527998f21ad4046527781a60232937c3c90b7e135429c8813161a49cc250526d954a2bcc7fa8a7aa437131c2cb921b10d61a9426c85f2a43716fc1e4921b03ae18b492e8436a437165c2df84c709b217cc2fa885503a6462e91184368b7f0f2490d90a3231649bc0eb85bf0d72156c91c51fba2ce0d922dfd26f0d46075c1e484c7243616442df91fb10ce17e49368d2ca4eb1354939d07b214547ee937867f23160f2490d8669082e12043ad91faa4df486c8c5859124de497c21b5271a4120ba45508a9d154a35543a3526f8792486c936c4d521460c2c83d522d812e10da8c5c3c9243619a4240875b245a135435488b303ae462c934ccf524cf006c00c8017131635fc4b852658d921d648ed522da43616441e490a309aa48b4932881f20f5499692f8b25002e489a92fc095039e2c94320521b87922c2c26a8c75003e1674903921b0c82075c59c921d003648e62b4907aa4370f2463a84d51616105c240875b243648e41e4922f98ea1674585801f244f481c320521b803e481c2ce864103ae22cc354918b0035481e0cf81cf0301413641c82e087931dec1e44d15a03e0da21e4d25f2436164468a8899080610141e4904d00e93456903921b245e497c913926724ae345420b848f24d9481e90d922f24be489c93392570b22481c68a848111661aa4586926b098e179c26a8503145613644b289710d9649944b852678852497a913d21b245e164492f92071a2a12042398b4b22ca321c0478971012201cc15483c91132136426a922724ce1efc3649264a4cf263c047809119ea105c3fe878516e24052913c42d24bd486e92f92071a2a105c585921b1986499c934926b116615a400d926d244e1f0c1e38898a4db19fc3c2920924b549ae3de87c110b60f5431f526986162c3404752678c7218f442d83d50f85497e3bd925e9d4b167c7528016a4bf48b468a920724be48bc21b8d15240e497c917922d0b222c6400d801712e2179c0238a2b12ca1b2c24092631166135426c849924cb172c00d80170eb61c2c3c4896f043e385c07e91f4a4c7164431d9231242949861c58a5aa4bf2c2c90d925d1d5248d431c8a4b0ad233540398f109d532c2c754801b0c7e128442d80731e8d49761858f191e21496e454898ea4b32d2c9248638a4af005c2b08cc38b3e330a6add167067a356a837c9bb153e0ca41f3906f1cd5495657c8af3191629ea8a5ca9f229629a2910caa7065e4882929cd330c79481e3bd9206a1cf439c5365251a2ce0da2927c001133949369068a97247f342c5284bb9977226a2903cd15082e481c2c8922f247e46cc0bf83c902ee22649248639085210b492686b91d8a15a42ad849323e9493633f86a32312006c67a89db118222a2925c7ff115949265928471012135566aa8a7e9b9f373c545524795222b1c3d68a62a48b0e1454952438d9a2a828f4c8bf23d1490657c87ff15e548fe90391b3039e) (ReplayFast.packedGroup 6 0xf24240875b22721b2442e83d707b23a243dd817f228226247aa8970a2731dec26384d90e3a082c8ec8011079244e440987bd0c6a2d0289cc67f227218d458583d90b9621641a092951d8944e666187bd1a92263a1e5c3410796263c6a487bea22b18fc1e787c2a09b0cfc924471d8f121c74105801123b2458c15483c907ee0f5c61d85bf20993bd640991388e3b004410591d922c60aa438987bf0e3a4134105801123b20fdc8b1420b9126082c3b791150ef638cc3c484810eb6478c8f491ee9cb70964186420b841632fc008420f94ea1ffc53b420b8f1244543bd8e330022476492c895b0c7e05dc81e867f0ede47e419f91db079212048f384d504160f5c72d8a03054a083c91580750d46126496a420b92b618fc1e791db23ce05dc81e833f09020fdc12280750932082c42a8ef4841719fc430820b25aa1a8c00c831b1a920c3292cc01123f20cfc8ec83c925ea0a941fb83d6a22b1e248fc877b0ede1d6c26a911511261204944511580220cfc8ec83c924e64bd442a82a51b2e44528fcc76f23b2004492c867f12b6330c4c0898b23f2263c3ff88a5197e48228fcc01123b21dec92c895b1986023c240875b1126470a77ac33f10de1a8c77a51158022476419f911523f21aa426a8ef4a3f30cfc31c92f5164a0a948fc52f58c7218ec296817700e94bce0be83dea3a3100c44c4ecba3a23b2c3e4927ea5e32bdc5738a8d14ee4ba610f8f64a51f15942b48758a50b0cfc375922b04be00628ecc785002232fc8ec5223931225c44b79223131547663b785910ef6128428a8b0b0b3e0044240875b0f124a1451991d8a50b1dec3b785911c661e242cb84810eb6476c94292e9240a49fe9478a7aa4930ac41ef4e3380220f2419c924924fe14e42e290a3203e38cc68a527f89b249fa977c33907ea4342976c49f1a2949fe0088c4f249216441e4875b0b9603f407a927f0eca0ce42408499203e01d41eb8d6f054a0aa4150817d139e0244933527fa49216442e580f501fa004462783c909021d6c24e84990672407c03a83d7054a0aa44b889cf1486262a924d27f24914bae32c8ab29deb00649158ef505f6211a974c70b250b4a1457551d993b2277c4b78981011e25c401b8959139e024404689db0d96231432c91d90e1615fc2c08c570b6a064c44552498ef61284039807100220f249248cc30f12479419c823f04024352915d22b0031479619c83f523c94b9e40991c4a4930ce42968b0b203e1c741eb8d6f1a2a05fc33c82a9054a4922764c0971d914b962c881d10b95489620e9224a5c716440e891b3164a02549185253a4a617da008c78500214b8694e8ab0a5bf4aa4563529da53a2bca96ec36906c60e7c08052db97b61cea96ccaa1258e29da96bcc8b15e14b5645292d30ffe2bcc5608ab110f62b6a969caf915862b7443d8ab2a5a30d9c22283688197032c02152cf87521152966caa51536196454a50c79fb2431a8ebd1d715fd3f667ec8ab8a5970cbc94947118a121c42964c31305c14b1e1978389252516a628485a8a58b2a6c3458a96a5234a4454d52c387820eec960c1bb02d54afe5608d0b14b94af65618d0b14bd4aee1e083bd05da0a6a95cca97255232ca88ac6ab012a0f2445c8857222a18ec2968b25102649c295bc2a300e94ad640988baa5672edc4d24e8f833a3a3a13ec27d0899476600c90b119ea47644ef52b1918a33d27bcc1a71ef14abe0789250a55b01bc0ba808f05654aae7a18a30a5532af432c8aa89193232431c52a7889e114c1d08c5aa54b2c940e586a9117500463bd8010946f1c5c51b8e8aa547044c61952a195922ae46918a64a53f030c021529d8cb22b6a94dc39506cd4a663de83050f854a5e58a8a9ca4ef365454f4f1990563c62151c82b05461efa8d3c869234d49ce45e81cb0c71450e11a83629aff39ac54341cb8ac62c92008cc6b002212040e5885b0af21644585876f0f121ef44099209218e1ff46b48aa3153a29a49058a9e9ad31ff458a41cb80220f242408d7f1ad214e426c8c750b8a428c263878906421dbc8a19167252e114c63081cb038a49dc2fa9272a52f14e48b38c7521460c841e48ea988a6113c1cb8fb49ad335fc00884811d5240f42818b0b0f1213643b78d6910721ee48a185cb01fa03d48b380751d5e02326b4c0111d5240f43b784d90a061e245858d7f0902172c8a180fd01ea35a28a1d143241f48241745143953a29a46aa8fe5153d422e1f383c09d5335fc008908b0ffa205c8a188150032462467a89d91d5222fc71f9262a117004426a84c709b235fc907849924c6172c0e88509250e422c3df88550d724a562fc80c31dc1422e2e581d10a124a1c84582cf108d4a4e20e8b44a50f1bbc15687bea41f128458580730f7a1f04377920f056549d637782a70f8549c60b8817b1ad335a403a520b84a246f2845c075056603cc04741d18c72074431f4d7f8022204c6bf927518e935fe008881307922c6426a88bb116e41ec42386ab10aa0c6c3df8019056535a671d808c89b70c9c6b4401189021d6c84580110b22165c2cf8c7509422c2c26c84db0ede1e246358071241619fc6bf520b8c7a060469981c523de49c4905839702b90046635801083a30744918523b9c6a1cea8f8cd951545168691d85a118ed0046008867f211612043ad876f1aff48248f792930b42)) (q (ReplayFast.packedGroup 6 0x94419885da9ae32acc49889c5140a28f44518d7125e24ca63318fe1111541be006824b09561cea719c4870fa61c1a2edc73b06f6176c0e0906e9ae32acc4e28a05147a228c39a92f12156121c3308e3292e73a8c3bd875b12e629d45728d71265227045008a39068a1d1c5218dd119d60874292819711ae24ec45288a9100a3dfc1f84d7195ca1d6c30a8d71265331ac5794d719382280451c87471486374467582c90a4a065c0308ca312ba35c45b782f70d222b6a6b8c54d0b6d25ce3ad87ff12e64ca44528d711432268453d8747148637446758a471a5626ec1648525032e42aa7dbcfb708c612ac27a893f12a14ca63ff920aa0c315442ea8e3988ca12aa4b9c77b14e61d6c645405d871e37644b987d900ba437c1968e389d4731ac3bd8ea315e62bac53d924124153a8e3bd875b20c23a8a944c94d091140be4b1902e853b196473b8fdb11d2239449788cf053a4a22978c8a50e6a41645b88551038641be06d88f69d4729dc546838f15ce476c87e87d515de27145028a3d25e23a8c1f78c9d084a3e064048f80a0c341bc8308a7515162b9497bc21f0e8d41868ed87ff114a418433f932719d61f2497d83e10f46217c97b5327993a29ca97dcdd125f62dba992c107026d4c8e2588046a2e301cc8b85321953e1ffc550531f81ea2cf2835c37f263e3c12806d06b20192c163068b04a63f03dc1b5531d8daa1cd2582c59116094c6e2fe84cf0bed4c660cf864096a339ac5c387c716a14c5e3218d64a62b0e1454053018b2203f49804d4f851e353a989c3e706520eea988c8f121a71b5c869501d849e407296bd2d715ed4b661c48a68a0df452c8378a8d1516322c533506fa5b241bc57752d99f5e4b62837c41d20dd4c3e3e7900ca4b7457c987867f24b61ecc285871307ba055c20b833f1301496e661863f10be16741ee83d90562105c92d530fa2c618f442f87b307b94c361fb82d507ad4c2e227845303d20ea2984d0a3190d4c1e410831b06194c163548b58a607207c42345738ae6211a0abc34102ad4c0685185cea5ff12c423f52fd8b3a18ec31c817709fe01d297dc64309da18e297cc17f169642f41ec8641214606ac297867ca5ef0a3c1eb51f9940647e411e51ad872e46b280ac0172029369e40b8da69b2f365c11e52eb8a1220543de44438852110a974d11d11154b561f6888aa59342f4851528d842a4a26195824b03f949ce282801a9a7b01cc69e52598dc61b940478e58a4471a2c4ed52059ade0f7418182b4a39b1a745c049898fa22cb24c0c989130227644b78389239947e616d83daa3c70e6450951d98b3a006c0be864084171dbc008c20b0a7200448e1cb9511290b4e1698894879744b459c4011841614e4008877b094216741e58d1ca22b219c2fe5081a10201d2863ca6d15822b0c12892129ff709445354e339a2e2aca315cd1506720b448ec44d58da61cea1e4c047008617d2008c48f093a082c33490a30cd614e41e484810eb60044719878922be16a426a83d907ae05fc152922289ab16fc19f834109aa02448f1808d24cd16a68af82a91c8609042d0c32122be0b82201c25114ed0f2e3c28c6b041614e4201867d035616a4317867f079212043ad83cb0d4a482431591ef0ede1e242d08d6f23c6229490291ec8797100c2d483cb0cfe3fec35486ab23f13fee2409209218e1dbc96a4713a2be0f6a315c491079516a61e584750042082c316853909022c3459385a925321ff492c801b080618ac7a3806f05a6225433e462b8d5619fc1548b39241222948634403891e0f2e10583c900221c4c1e5928d1672100c7fd43cb8a720f2c3bd84a0879714e4317913509b218ac8519115217a0d04240875b093a0f2a88ac33f054a0f7a1e5c08f23860f2a389c20b0a720f243178011226a1364316862b0c86120488a871310ba0d043e18ee10552008c8518d1713bd1c4e29c862f226a18ac1ef87130552428c63a52598d461a9c00d524986722182915d2eb15b9450619c83f507323eee1eb82f9089d13568af914100e90b3e1748aa484171e1410584710b3a18e410584710b3a007c16784d50c7e40f47dd44d589aa082c238859d207a48ac9044e1d90d2387265dccbb14a5135692486a909aa082c2ce8471207a49a400d524984160b3c23884750e22124424085a18cfe1d6c2d091eea4732a0410f8a6aa4571aa48fcc01b09aa49a28f4c11118a9476680f83d6859f082c238859d0c7e40f40bb83c923b20ce42468075203e0f5c15082cf2272006a8ecc20b08e2167431f903d092205dc26a848d0f1201d48af8021048248e400d914185424b2289cc55b0ad2211a388c59d207a1c4494c801a9cb70c5c72d4f5591822b74816870315b51c4e38988609deb218c6fa471d9586348c52f43cb9dc23b12105c785079200448ec820b07961c7477a863f079e1f04449881324113bd6296915e8e3b390c44d871d1696458c4ec89cf055222fc77a898e8e3b390c38e8cc313b2273c46289da8e3b18d41ed87b9168248221e5c7891eaa0f24008820b0e3a44543bd91d91c660f2a88aca330c6a41321e5c3e1079634d466189d9131225bc97489709a6b217431a8d348797445429683cb102644e43df43cba22a18d433f83cb07be44e615483f900e93d5610580110792390c3c48f549c870cfc7214f558ef61c7410580111c66) (ReplayFast.packedGroup 6 0x176c10588cd14f629c44d982e914d20f1645288a90ffa105c1e249b3943227844d08d53087234ac61c89b3057a4c0403a48cd8eb61dec4b9805d20f2176c105903905d241e499a88a511521ff420b8b4f078a0b3c12786cb12a223348fa43c5a0f2457c65b83c50b52390c42e8341209e45943de850b1d892d3e5438a9b043e0e3c8af8cb7078a0c945a78b3ca0731b2c3ad88cd12a2093c45484171cc631dc4549039255647d649884391872354c4d95039882e398c7bfcd951535176e4b9805d20f2164433f85db23be17fc7bf87e121464c2433c85ca9eff1dec4b9805d20f2176c53a91df0bfe2b6c348868f15e627045008a390b22082c8fa8a9f241e417c5828eb10b8e297403a864307260af444387d317023dfc81c88a6a3eb082c33f91df0bfe41e42c88d2922be1ff441c8815102e2dc44b2841718c205f42fb91350b8d41e63ef85030aee1264333853e8bb725cc02e867f0bb61f8485193090cf21b2c0088b3c8bb7082c3bd897300ba1d6c2ed8a7b14e21a2c53685ff0d221a3c50c89e11342164421c8d2b161e23c45cf907914d2417c5958eb1057a01d283cc6cb1a521ff46e588a70e6a3e06830836d86da214a2edc20b0d961dec4b9805d0eb647d483c86cb12a2233445385db05d20b3c99a8a7f153624c473b86911f01176e45387fd049e1b2c4a888cd0cfe2c14837864321460af490b85db0146027c3638a30a42f2c1433f91e114c617fc1c9932e8bb7303421c888b0bb629641c992168bb71a445878dd90bb62caa90bca9b07d62cac58781bd252147d66648d29a2be19fc69483c522ca0c841548e3b24790f168af90a3058e16a419083c4a0df321c239931f167a49c490b4d298cfe407c19c82c708e634a48b2904f1c76488c83742c7a1460aa48fa87c080bb1dec163805d15ca31ac5798ab11382280451c8adb253a4cae6a98fb9114a22a47eb87d30faa0bd44d9405d98d60172598ce6716614bc61748a9ca5d3005c7d951f58c620f728e2c5030aee14fa82ed0cb11310176163877b00ba26f451a89fd155e2bac56c91d31aa63ee444588a518721af4166880b0a4626ca02ec2c70eb601744d089e1143229ac53d8a711aa610e47dc8d2b18721f544d9405d858e4aac163875b00ba27b455b89ad155a10e46a98931049e30e44d94b1ba0be3dfa2a3c5430d89017636582c712e61d6c45287fd1012202c008895111524cb402e905d00e201cc28a87df0a0615dc8e2853f10ba190c317854715c21b0435e81b71635151e45484170d96254446689310a8e222c97483e107b22a6c1f58f7ea0bb22a420b875b20ba2b1c35186a719ea47d454882cf19ca457c15787c7187501763ad877b058e22a420b86cb002222943fe897300ba01c403985150fbe140c2bb91c50a7e216c42e86ef0dda190c320823f25e2273c97c8c76a5e31b2c4668951114a2024454932d0a8e222c97483e1150e276c729c0c506d101763ad877b058e1b2c4668951114a202c40488a9265a105c4b9878d20ba2b84563859723ea2a44167927f19ca3f943e38527090a16a402e9163036a394a8fac4171cc631da82ec8a9082e1b2c4a888cd087224c42a392e9150e398c54d8f7f1fdb198c82e4f459d0a47d2731d01f067232de1ec83d702ee4cda163cc6b1cc61d6c1638a391402270453a8ab115e62b6c94e8fb90d1e1a4444587d30faa32dc670838905cf3fb45b882e705e209ba670c2170e0a16d42d6819319c132de5008a391bb2176c5c042c79cc61d6c16389a113c228645358a7b14e21a3c348865908723ee469587d5161e376465b8b2b1ae3257c7a242c79cc60e241634cb78d1e1a4432c8dd91962222c2edc95f196d0b1e3ad85db148a2adc5708d7113ee0874163825104dd176e99d893108721d6c12786cb12a223342ed8aad0d1e1a445878dd91656257c32f856f1116064436345db92621d6c12786cb12a2233430a8d71265630342ed4a0f8dda283a6b8c24f0d962544466868b0d1e1a449788d7111e14cee051809f144a28c432c86c6849f093c4058dcaa67314a43835337855201d2837c2a91c762c9c01144398fa610e48594951807e00f439d45478d9638cc49888cd043e332c3858b2b19462394242895120de3d7c2a388cea6571b2c7198d2b119a228c0e18dcb0e6a00f42a8932aa66b28741c79066a6574cac47b4e638ef625cc5728a7318d6398a7fbcb3922c5398e5758aaf13fa28d44de8ff7109a4cc456c91d30d1e1a447dc888b0b5a16bc58782cd0a4e398a998c80b1d2d3fde55789fd146a26f43c6875b15b2474c345868f0d223ee444582cd193a202c04288f1161e25dc5cf87d720de149c7fb4ea38a4e221a665c3ef199535c65cf906e92e71dec3ad8ea312e62b9c53b8d7126622fdc57c8aef114a202c61c89c5140a28f44988add1aa626cc6a3c65d0fa6221a008c75b0902351c008533195ce476c6359330a6670b44647533195662be44e28a05147a0d1471992e915b94cb6693836f1a094ba67dc86591aa635649744d7192e62bbc3bd8ae723b631ac57c8a770eb635c41c4867f15ba1a2c5618a77265a29dc3ad85ff265f094439d837b0946041c2fa532d8eb641e64518c9c9ae30e245598d2b126227145028a3d0c2a35c46068add0d224bc40428217049624d483c532b8d3e2c3c9948b2aa5e31a4406d45db968a)))) (q (q (q (ReplayFast.packedGroup 6 0x10a41c4825123120dec35181b3031e2b22114cc6b04511ee644d845703d230aa114c78900ba33842d18229154e2c043bd8aed15ea1b2c3ad8a7d241e41bc0088931167a03f41d9907922ce1ee21d9cae31602482482f89d114923b6457d91ef1112221c32e88e51296289c24487a708be0ecc42947b99d0a1ee28a6c60d22a941be3bd805d241e29f4904859116022bb457a86cb15fe1d6c321866b21460c8420380111ba2221c5828afb0f8e29946ae83931d5e40e44c74eaf94fa2bb407a85cd0bfe0cbc6568ac899c301741148aa716021dec55c920915c619646704bd987162992236cbd919450cde3658853066a0cdc71986631946255c8378b29148611b2670c88b0f1230565718ab90eb6417c5768af50d9638cc4e88a4907d2328c4a78887142229f467091f3090a2f64125833520b2309c88085530af612aa5eccf5f23522ca2114d209045116fe2518c26845301743bd8aed15ea1b2c60a82290b7e2d2c9a2847322be263c2edc7df17b116fe3c491e684530174580877b0c86453455c90a30cce4d0c1fb87e10552176c0ab85a11d5e263c11485bf07b94536321805d182a0eac580877b15ea2bfc5719245053b2bb43ad8dd10d9638cc5498a1113a22924857878914fa453410f84851d3a0a7260ac3ab00ba2c043bd8aed15ea1b2c4e88a490eb60d1419c83f5182a49d49a28ed915f62b8c4448709059247bc6e885250cbe443a93acaf50d961d6c321866b214600446e88afb24d63a141548eaf07b930561fa834507560174580877b15da2bd436589d114921d6c55c8c15268a3b6457d8e330e12374467582c90cc6443a60ac05d15722c0469e87890ef601743ad8af515da29f449886431ba22bec3658e33068a222c1d589d11492443c0c38e850bb6190c0c3819300ea16bc2978bd90af23052837c4850b4a214c19b833516513abe318817f24ea263a60acc15131d1ee62c886390a06321c239820b20de20e43dc8b3d263e19e4757898ea68b2d2c239898f05620cfc72183dd039e05dc7428f0ea6873b6444353419e1e46244c782af02ad4cfe19f83dc9f8f075c7e3533d86060f6299dc83906360c8480a807509f615aa68fccc1154532163348c851e76224c6158d1f033a46cc59e532fa00e2cf202ecc6b00b94cb63fa840d11350176904805ca613006c85852f9a2be10a42294fbf9f7e214a978c7dd1cc94b5e54d8329150d4a46051809f0d8d4a1e38585270fb149ae2c8850b1aba05dc335863ea4b7457c65b434b869616c202ec78900b948f66e582f1114d093e3f0824ea4470ff411a833906c5485e3ea91f587d222228f8d0af19453c3e37792eb1e1e00628c0c0210dda4602787c817250d3576376850b08fe35747764ee7953632cc5434e5384520a9c1704dc38dda142c5034cdb867a394a5ecc503146526ce4ef865913b5258e1a092f91b86005a2edc6ed0a164bac6d391d8878b3b9c03a42c782ee1902127c3fd063e0aa411a82e080bb31ac02e83c500ba176c3bd82c715d22bc43f08e8523e22a8c53c824f119a483a127caa315fa1b2c5208a0913921d6c55a8adf0d1e1a447198931049d176e02e83c500ba0b1c3f08e850fbe176c85188cd1365176e57e87c70bb62ad2361c1b50d85176e67c8ade858f31ac02e82c7078b29e43ad92d6858f017416383c5241e2a8a1e2c77b00ba0b1c4b185db04160f125a7d01511db05f485e93088bb741e4105867f05d2475c55185db22be23b47218b4e92c701741638a8f15fa1dec5748af10d9629e45208a0913921d6c55a8cdb15be1964719893112c52d3e2cb8b4f13b2165c0bf834125f22f641ef86a7055e005a694c6ef067e3c3a4b1ce77187222940308b2b1016258c587856f036e1b0a66dc20b0cfe0ba48eb8aa30b2e2d3c2ed88ed0b5227644b9ca331c86140c8af45a986824be2163c05d041616a41638aa312e6365258dc0611656258c58d4b31901212a439a4b1b961e15bc66d49738b2219fc8eb85ff169e413c91685cd214603d41e486ef054e08bc71d8211102e0992163d0790672407c73188ed0a122054163926a8b53017457e877b04162ba45788a790eb62ad42d48aa312e630e449886cb15be38cc5208a0913922c6c454497380ba2bc43bd8ae914f22bf455a86cb15be24c410585a915461d6c7198a41141227243478691049f093c587905f165516a619c83f512e647fc7318b1707ae140c2d4817d055e1bb4975801a92e719fc8eb8597169e176c4768e63162e140c2d448ed885210ac80a45db902a15d425a88ec8b5328cc0bf89d880bb1dec4b9805d20f2176c2d487c70fba1f847428aeb214623345448e6b13662a722d4c5db0ef625cc02e90790b5219a482e8b3125e116a6105877b0bb601744b991f505d22a741e2877b0bb647d44b9805d05d22a74575820b20f219fc69487fd16e2105c2d49165a14645928fac5db0ef625cc02e820b20f247d445484171cc6365454e51f5a0f2459c2c8867f23aa17fc82785cd214603d41908b4f079240e61538eae969f1bb428592fe8bb701745fb897300ba41e42ed87e11d0a428c46682e9169e26cc54f4b4f919a0ba485187c70d9626cc53f90fd14d126ce0bb925a919b428c2c8930101fa48522edc5db0ef625cc02e9079041623344d982e9078a2a7a4d9c8a9082e398c93b48cd8eb61dec4b9805d20f2) (ReplayFast.packedGroup 6 0x5c7a2801b00323ecc58289871e0a445a41cc05d085e0c6c858844f08a63be40a68b3c8c6b3744321859125f61ff466d8e3a8997104c02e8c8515f20f445618aef15ce168c8ed889d0eb600443c4922d085a480c1fa92ef162e316c229883d107220fc19088bb23e6132c31a853ea4072bbc53b8931138a28f45469203071e087c87e83591d3a1f4c595806112fa2534244845f08b62ea44078734a45b29dc6428af915ce2a8478c8a8d160a297c913c393065e32b290acaa9157a405c56351c58e7638d45ce85df225b0cc41998115186543a600c801b12e1359e0548b390fea44b21e8c6a507a127de3e689f68c3737445218ceb0f921d1c016852507c2065c16483d719460a3c4ab87a30c361e9a69ac62f25910dc639d837110a533ee9158af887a3165c43591a926364c1445c882107a11c46945801b19f5104e02e881308261c4441e87dd1d0a1f7c69a842d19de457c42c8cb69a6b017466d818723521f1c3ad8d350cfe1aa46b38f45085e22dc8588857255643a41f08889141a2bcc5758ab715222b1c693811320dd43a622784532616066413f863f0f660c327a2cf4519e942c62c88f79242a2cf2808c3a108a93d1679b8e6b1c2d359e0d281ab08a610bc6b34d3599b6443445a88bb085e34d458c8d679e6e371c7358cf49a6b067c320850919ea120e00c8482919319ac4644031806221646fa48c98b2218ec0b892631c751c4620987110f12359a388c05d1026336c78788c917ee164410584131a6a1c4458c878909ba3d1467a44dda4d213742e34f45802e3cdc70b8fb312e23c661f390909c77164431d92310b9d34d602e8e3b1026336c7878bf70c8619ac8518f450f1215d469a862d1e323cdc67a8cb31c2d34d666d88bb082e10bc9138d3491931e244644e3b80e201cc79142d385a638ea388c6ed0a161c42464c41300ba359c635881319b63c3c464918120224c1445b8417085e34d2808cf232302204c66d8f0f2352215442b88590f7e3bcc15992ad117649a418d808f0cfe15b47bc80d3020e404455b8d27158d404626d8f2120224b7c69383791ff62ac2808c6bd1dcd23264098cdb1e1e41ec2ba88c9116e105c217801b1a692326039806f0cfa215442b88c90546142c79b8e172162005c93d4d6780ba204c2168cef1ace215442c87bd25ce140c1fc8cb69c772ce444942d380de204c42a82d32021359e02e88131c760aa459387bf0f8214244668417086610d469ac0171301233642a8d351171104e2098d671d0a1f844664d678f12359a7fac06f2601359e10584130b2201744099079160a132c0378cdb22ce4714190907b235207ac2ba84dd08ae114c2e6837f082e10bc07a8fb31e6e0cbc87444cb919a01d2209c05d09961f1c41e8e850fc21f7c3c48412991f21641b24413a38a204c66d8413245a3fd46b3823f040a323c3e28509003241ae21793069feb102466d926b116e4c148358417085e005c7d98f371fea2592935c85710b249440cd8f79116218ea916c4090c86069422b845306fe105c443926ca38b10b473151a98d4a36ba265c05d1026336c787878909953c8e9738f2300e9336e21886ab1175132e02e8413041646a48e291670996336c935806f2302204c11f92750f7e3bcc159922d011e2164957527590aa21741b188b7260a47f42b6934299b701bc1cb80f703d249d2265c20b235247148b3805d24d6104c4098f4500ea15b441f8575099638ec98f8cdb2686283e2ce8a0e99b701d48b3881310aa21643df82a305a2336c0809250a68745b445b88b51e0a105c217867f24da005c85889b30d794c7e1cb8457089e076c0f3842f19ea006c00b89b30d8e42c2935c42d19de398c42a88570a062322916c8b700b9336e2cf8cdb002e1aac31d43378af641948e9929d0cb24b345188336a353017420988131a7a47cc91681ab034a311c8d487bf0f7a18b445d926b1de549d6623836b08a208fc935c4311e1d48b669e92e71e4619f28f9c42d117618bc58b51e7886a48a400d801713bd46ae08d80429e4721542818f22a3532174377823f2435465e06e8b1ea2ab074459e506f8d9641ba871c7e90cde2cde59b8896a0df2e0c58f8706a0730c0410382669dd305fc0484eaf8c1a171a717c8510b5d389627d84ff0981104e77484129abb08d403a4ce191120d1c8714cb98c0e01a465c848f245932e6034914d2356434260ac259232d18ce1c28cb887670ac4108429d8342068c1b2422990b238bc916405d98d61e2402e418f816a03a202ec05d160208a43bd8aed15ea1b2c57f875b14fa063c5539209241e0a742d1859120de45345328393002224c4757904f167a0ecc07e90791d0a35748b380751d8a0c8481c429d95c62a9c55c8659182a222a0c7c77b00ba29f458082290cfe2bb457a86cb15fe2744524875b24122b8c0c785a3053a2a4c8f3821f071e43f483c87c70fa61f548af820b0e1649ac3198ac920920d6471246338d461a9c9a0429d95c60eac33f8aed15ea1b2c4e88a490eb60d1419c83f51d1249d40088931263e413c35c85610ad20a7476c8d531112221c32e910e853b49ac5bc898e831f0eac114867f0ef601745768af50d962bfc3ad8ab90cb200446e886c115f6063c549838f0539063e19c83f51d12063c319817702fe3a146ae8f0f131d063e19c83f51d120d1433f8d6f082e)) (q (ReplayFast.packedGroup 6 0x4b7c3088c5b26ae429c55b534990fe4d24308832318b6317c22b8455033a073c20a85e705b60a129acc3d110f14d5e32c8ab9268623041918f6f08a94d561e88ba70732215c43f863b0c724d649ab9354a6b304046479357a2ce140c298857709f6210442582ff10610406062819b02014d56647814f2462073c22853538ebe1d1a9a8c3bf14f93476192885116a60d920c0c6431a3a06041cc83a3074a4c2c9a88d4d26954d4656c8ae314e22b743af8c8a83030f440c08323269f478c9a9867ca3c714f49a7418187a221e443386430c2a06049a4930a83030f4443c885910ae347499c867d0a7a14bc29a86411082212c17f8831012a48c40c0801d23c534761e88d1d06460e8c9a893538356069422b53519d0a19f49a7c535109534766a683d11a3a4c2c321861526920e949a6934ba6864d149a5934705d14d169a28ac6a69321fc3089349269b2ab45438abd192e29629a4d34326924d2e9068a7f192a29429a4d34305d231bc9a29347a3ee23047ca530b953e4c2c579534589b6429e8538aeaa6872adc54a9307157134761e88d3d174e0e6442a885710ce21fc68e861100a24ce4742867d08da46042bb933b8982139299cc4090352323a1dbc3b7167230d298fc30704cd3e5655c8f9515914c6e0468091011e1c4294bd29715d94c668b3829d08a143a600b90e887a31e141e8530b95ea2b6c983c8c105d14c060ff8044a0db41b453652eb883a2a52969c32f15394b2656487ff15854abe6e78a92a55b47b4576527595661ffc55c43d180ba0f4426e805d00220f44886c813221a20e645a88551072495e45d8db719b63c8c704c019002e006c4ed88c520290f4663583d0899716443348e0887a3004402e875b09960f443c48cc91952495c4644ca999522b1a92bd257118a49d292bca7124ae2b7293acaf914f6495e369863499932a944628a9a91932b6c4628af289971d6c5788af715fa1b4c3c48a7924ea1dec57487c919ca2a3c664805d1b6e16444648cdb202a132c26384cf0abe495c2e6527b87022a3a93ac05d07a22b145788aa3156a49b62bd8f8a9ee318e47b88640a4d70e1c1bc519781ca465a3fcc42f08624052118c7f904621c9a931c23b0e4d495e9188640a45b158c28752278a4a4ce274dc8291d35480e0b8863c9f23159c7c851f39a7a18ea8e2c2d1164d400636a86d7119630cc80085dca22f14245035103861643fe2188f3712ca006c00c917d002e277c4b8832f214f15ec79e4fb3872a08ac1b54f45872a47ea5a1c50316853c8e217843119e9397e18e844c9c572a9455b8d07158d38464358e1080231dec0084db7904210bc45d4d5b886a02342d4c59f0b5132ee37092ea96cf49a415949f788aa11441908414833307140cc928a919b14bc320483f952a3fec78d483da1ce0e24536461b95623fec65d43379c2e0f9c79b40db990e2cf40e79230802300446b3801101b62bc457486cb148201743ad861515fa0cdc6f1843300622bdc6fa88590c3500c641e8e8502ee00c241ec2af104210cc6d388cd0f810cde06d801115d22bc402e842d066d20e6284846d26322c62008cc6b00210b4e3ee82d28ad70c0c853862d1e75137640987dd05a622d2008c0db15462bc457486cb00ba0f445628011065e0a8e6828ab48023036c02e8af115d22bf426e83371bc60a8c57b80db15d21f2402e8de315e21b2c0088ceb110e0f8432188388547017441088b710aa0c6c44690b11d0a0a8c79143378d960cda26ec78901b62bf4574805d086210bc80a8de311924c1442a846d15ee1f2457886cb0eb629e41288ce5151e132c251873a899740542ba805d260a21542368859103e378c2b5933b24e613ec42387fb16ce0b748ee8d5b012111b674292ea8827073c71d43378eb622ec3fe873704a21e2453c433590d638aa06dc05d0826476c1e880db15ca20fc57340db98d6017419a842d09961d6c1e8841323b6185419b92150f1211b433f92ab09ba27345068af3156e2b8453d857b1a4e27dc8db8ba907120454656833101b5137630d874714863744192833921fe48e2236c75b1172215c41e8af31d9629ea19bc75b23b62bbc51e89c515662b0c57c8add19f638cc2bd85af0f122ea453b89311d9619fc3608db70d790cd663584cb0eb601741e8841323b6185419a9215066e2a946838ab6866f1d6c90a87c90e8e3744675911f259a0b2419b8ab10f1218d45354335947a28144e28ab315862be456e8cfb25a62a84719857b110e121482f91010faa0cd423644cb80ba0f4420991db09961374572883f957e28d44de875b107e2a74216878914e6397c33f91b7071209448e24e5f91761ff4993483f8eb61e245398635871209441978e5e89bb017431a842d0f12132c64285910826476c3ad8011107e2bcc53d8ecb0d521aac67a8df510b234d426e88390f8e0fd487e8a909d97332445d483f80ba10b41d585910eb61f243a38a431ba233ac88f86430a4a065c1f082c9107a1aa4355883924ae006c00c8fb312b2087c887483da5f61ff445d46358826017464287890996168c1e891db0eb6004431a8af3154a2b1c53d89f7107a2c149138a62907b29ec52289cd1d962a4493f838f21fa0ca488187cb10a6252c2c284888c6b0174642841323b600443c484cb07a21f246e88ceb0c6a190c1f086a90d5620e479b917d12ca) (ReplayFast.packedGroup 6 0xb1c23642a3822a4a8a0c0c18105462bfc5518c0323ae3652601cc6b24110a8e0c08ac515460a8c5788c030da631bc57b47578cb21d5c43d4c6f902632ec66d92992029300e55a8d0715450a8e578832f15d21b2c151471d8e3a4c146f187f923351c7645c93050ff10ede370904483031c740c083b70d9221344278c0318de2b6c5588ac1253a2bcc9a48af51182440443d8fb915ca12043e3908898df1c7492383b718061b240c086cb0da64ae46378aeb15f20e6491f4c6f8e3a0edc92392b90d96060433f8c6f152e2a6c5539319153931be38e83b7248e4d9c95c86cb073221340c0867f0c2a4d5c3bc8f2915922af46378d949e53060433f8f29134e3dcc4608b629e530e640328f290cb24da41f08b53191d4d5e55f8aed26ae2b629b3d2b90d960e64364818124222abc91fc7db19761de439086b90936075c8b39126876f491c0c083b7247d4c6646083990ef2019443f885526aa279c4548aa10ffa105c3ed931926bb134c390523f952e483433f89a7247d0ede0c092b9076e19fc9b38ac9157a4d7456353198ef20e645d3884110b21fbc98c8c36a6cf341c9b35375934e298a9b4c65911154d9e95c83b7156e324c55c81810cfe4bac45452b987321e149ac5247830229fc6358a91248e47dc174878726f1491e35486ab26e2385a5fcc8531b16347238ec71d15462bc455a9369248e1b2c3698af717f22ba46f1929990560c6c479c7db11e5491e38e936697f32bfc6358adf15fa47ac7f9456b8ad6466a511c77f130f21dc511887e8e3b4da495c8c030e3a2b6c54f8af326922bd446092468e3b0d1436586d3130e300c38e8a9d15422a943bc8bf88e3b213436586d3130e19fc1a28c6b25321e144d393790e3a0ba45648abd11822b1a38ecc6b068a4dd43bc871d17f24dee6858a62a6f30e8c1918b3f0d72075c463537595d62bb48e9934515b14a666359298930f1b2c43186a90d56261c9ba4c0398d231948ed49878d561aa433f9371002e006c8be80191806348c4c35375a42233dc9b74c0390c6005c00d8019180625c29a4c6a90d564dc44b252b9a5724da267bc42f19ed4ae663592b9152e2a549668c97134e294295cc9a718d64dd494c934915922af456388c125714dde6918a58a5332aa494c8ab6a6eb19fc35486ab26e245f487b8d2326dd4dce6358cf4a6e3218c87d536f802e006c00c89dea6db1e146dfc6111b7d41be7ed906ea6d70c7411b8cdca6d3060455a8aa315e24da463586cb15d21b4c57b8cbb15be2bf47f992091026495a9b4c18126cf2ad45519349158930b62bb8c2ca6cb039432d85aea4a703942d74d5991823562670c02b19c14006426900091c7201c4714eb991863ae221cc8bf08711d06436874085b30b647324ee38ef63b8a7d2c77b1f49244e2048912a2d315f48b44cfd90d633f28e7c377022a044c8e74d599e86356258dcf4316353df64028f7c91c723044714db5918236d231ac7610c69258e0bf89629c1f447c7074c6fa6b231ba902c59724a52e3e0508b8e9f7710a47dd51c986724812448c86b2391082637582088e8334b43a042d991220b6284fc073213d244e03789129a571d746954e7b867239ea8a0c4292281168603985a08c5701cc31552e38b8a4b8a8dbc6d3236d3d260108f4881132304044422990be08a265cc58f19714a3636b928ca0f71fd483d508b8652422a50fc6df143d3b1e4348ec6974721b45d14969871e25a2777c6ef1ddd08c63728230a2e70cec8b94ed1812e3b422dbc5190b6d43e643490f896fb1b7c5be4ecf86723b3a898c1c52261402e238900aa2670b7c8994cdd874233729b1c0e50cb6340a7efc7e31fbd4d86369875d1e5e437c5d48ca31bb24d7e401825524254d563458e4499771f6c65d533981624aea8b7d1db10a51a0e5438a4f02221a0a0c0cc6b030139467288aa88303060443383d110ee18140c05123a20608e41444ccd8b0e3332881c233224539a611c90830e4a12448b7418187a20604881839926b22e9c9aa8855267230dc734535990c621e2923d2e11965440e88183d126b22c0463b8f85248d4d664318f5d260a3c8a1d3c611074d4a669ac8ab8a20706041e8910317f24a6454f8adb15824d5c57a535d918236525fcc6e10fb61c842408f8526b62fe45288a9526974b349069347992a29fa5fcc2e917f24b7c9a38abc97f347dc9a5935911822fe452c535b99da0c8c269884aa6b32ab49abc8c118154d2e55c8a9317f2299294cc4db253248345ce8aa0a5330f44881929925be2af45418ac9268b2304659529987a2060426d9103253215ec9a193451f0b18447c25345a28e0ba44608b9d15b9451e5e383230746215442b934f0c7218ec62f8c5b164a115c8a38720a6872e7457d5299955a2ae493a89e6a207218c7ae8db710f24c1421883a50036371c8be8019002e43dc4d98c9713bd0a2614682890632099a6a5c7f10e41235694c8a170f8506060c0886307a22dac7ae93051b7e1814881418183020f449aa88d506fe0e8c1d2930b1a962b8456c8a9b150e429e6878a709a97352c9a193450cb24d2a46ac18126aa23548538ad9155a2a6c56d8a87157a1b2c9a4c57b1ec5429e0c088d526aa429c54f8af315622bd457292e115162b04194857b1182440246ac3d111a9429e1e8887f03024d5430a935910ae18ec31c84db2692))) (q (q (ReplayFast.packedGroup 6 0xf7a3d7c2ff05f61d42341cac915261eb4532444785521f843df41578046359c223885b0dd61b9c341817f169612ec3208d3d012e13ec0ab44bb82fe23345a5444780461db443284bb18fe111c04a87ae946f1d2c42244bb80461db443289db088e206c9c6874f0c8212ec7744447888e008c432876d0856263a0abc67d056a06ac0ab48cd919a36424edc59d0b3e3a2a4c7d38f0bce2db43a84447804621943b68d670b52111c2cb9395188628dc19f8b72888f359c2d480230eda21943418447012a025c3d7c81b0f5d1a0e37486eb0dbe275c4c789db13be273c3418970888f359c2d480230eda219451b833f18fe00640be83d910f20e942238f38946f359c2d480230eda219451b8e8b0b3a2e4469e90e309664e3a745c045008e1d525c8c6390c7605f49c78477008d28de2d49045146e204474287171d1605dc90f8b90a733019c52c5341a3c24d045635397803600648a353958dd21bac8a35393812e02542ce92730c71464e1938a88946f16a48228827003600640239193146d3d262598f48a5e71d4412f820725e642e29c8caaf157e2bb48ea9046a71f1d54663874ea71b158c2af874ea717157c27053898da61e8a9c2c85910aa0abc709538390ae44d431d52fd96960aac15092fd011d4e0618992f8a6b71b8415487e50f854d3e6a58721267b14c403a4067864e019a822d04502fa16a4826808ca08b024c04a9044a63310b445c52a382020da2011cd4d004548969128a9ca4eb49d45584105868205fc00b80d31ac6069c0825259938a281451e8b2ca48f26f44fe8a351659451e02380430bf9450654883271522026c53150e3812a024c0be808d23b20ad429787129e531b940634d63a67a0f72684c7c9151932ee445888919f61f248e94c6986320a2a30dc243051111d6030894d09150f162cb85f30bee0f1425a89eb07ab19046b1863a8797139c23a8ce2878b165c2f985f708ee27ac32042c7a1c60f2a011c8710302186c9c1861b10e206041e283d515060ce46eb83f5073245041b292471bae176c163938100464ccc11f87e1164d0f5630d8abd159231ac56388c1078a2afc55483d5202e2b0a1eac61b15820f1455f86cb155221c40c08327058e29b410f875f07023efa163cc6b06461e1c1d19379269e2d2c23980230dde0b1c42b8878878b186c438818118d234246eb83f5073208cc11d877900ca450442a83c523924d9c0bf87ef0046125439043c5847608cc65d92a30fb645f41ea83c50119342630d8abd159231a456388c125be2b0443881810ef234249649147134e222c1f088a7082e3ca442e833f06823e7c24880229e530f5c1ec8a0302ee05fc62d8b7b08a60c8492c4d098ef21b8465d92a30fb64d6c6d3872322fa280c70a842b02fa1c4a4b9d0610e7d186e438818112e6186c19c8dd707ea3ca42168d0926660f5a794c61b073221c40c0833907ea0d948a08dd712e63ca4923c89f07ba269c080489f913e4cca794c39906720fd41b28dd7134e1e140808ba707ba215442b82c72665186e63588710302186c4318f2926e24c14923923f19ea4c2432c8c97134e4c62341c8c1202d186e4b98c6b0c361a0a163cc6b06461e1c1d19379269e0b1c8b1863b00de1f841fb817d1b4e115c1c68cd103d51a0e5588adb15162b9457a8af325c215ec46083272201186e43881810d0609ec5408a6b07020c9c4d3861a8d0725cc2bd8683150e43cc56c468392e631ac9c293890d9615ec4d38d430d062a4a9c4c6591512325c9a1c9a714b54d066918a6285b30b64054497390e2060463489731bae0fd41cc823304761de4032935910aa45049a091c926ce05fc3f78c810e42210424a809110614d063bc887f047608cc65d92a30fb60f5426988410ffa4d0c9a089e713b60f149845341931e0f149a05343939e0f1467a497398d221c40c0877912e6218c7949371248e4d64982923f074a33d498490f70cb2325a4b9cc6910e206044b9934315622ab45598ab71572324c9aa53438af64d0c56d8a8715ba4e1e1938b9ca6874e149a189c1140228e45458af515de23044f38e0311c54d0e9c2857b270e47dc460832726854e1e3bc938715264d5454653878af60c9c8898756a28f1de463493791f0a451a9c2c57b23c2342c9ba49738ef231a43708cbb25461f6c2408da70e464d6c5018e150922457c0ab9385270e21ec9b7897313bd4e1e984897313b54e1667a89cf12e710ac4b9535b8ef24d6a9c1c8631dea4c1491f917c87ab12541ea8e629a13218c68449638666233a2edc3390dde0ac49c18e4b102a00640be83dd0bb6407a1e2c17f0b3e0ce404a938512c60d840ab8e890789258e0bf859f01a63b7c4b1538581da04640695383902e0abc7255381a66608fc16d8156878b05fc2cf833922c616a432083c70a060f1270ac7ef1c294dfe370833904660eca9bec06f04762dea9b3d01f00ea05dc8e453578aee1392894c339203e44a41b2823b01ee01d29a4c72704161c8a98ed0bd0569236e253931c84eb236c651804b043609d298cc8631dea4c1491f90f6a48f218c92352a38ef20eda923cef5260a385c91fc6ab23cf10d445c4f2990c63bd49828f2926de1aac7ae519783be1b021e5c3cb1125422621a817d209a024c3558d5b208b142c8ec4f298866479a637c8a9114a105c3fe8d289807465c1a842c78a12) (ReplayFast.packedGroup 6 0x20ec99d49cb85ae2112092c14522b2396c6428591024a127424c8db702a2346c31c86410c8619ac851832118ba4a2c0d7925f19b6460c45c87fd23b621ac4e54d1b83962c942ba8c5d10821fee19087fa82a336dc24c849d090232142c8915f169e10b48c188bb254a207c31c8641214605f419090e919ea499c953913a824b05148ac8e5b190a164468d812509761ff440c881f02a2190c33590a30cce0c843888431117221544358d4b035e396c2c891db1397272c57b8ae925f62bf24e5c4db1d8e221c4458ee70f8e0f8442589cb08a53b1e4e68a4515d62b1c579875d237a095412988530b0e30cc9ce41518b22054431d44bb8b22336c71d866b2146199c1908c5d0e2105ee0bd871082a7474432041259a3605148ac8e5b085a049445d88b9103e2164757866b21460c841fb90bd08a648a4227801b1dd207ac023815309cd04966428591024a12ec0bf86410aea4e2a68dc1451b6d0f1643585ff0789055e3069098828b346c35486ab02ae005c41091591cb61644763866b214618bc2e28315085e210c45b913310b2114c22780d3028a3be276bc4c310893b1e68d895b09321aa43558157002e20848ac8e5b2366097c0ba8075062a212426992e49cb71dbc0084d1b8d521aac0ab8017104245642c88d1b0cd6428c18a90f9085e0044421913308a63b1c77c4d1b8d521aac0ab80171042007c8ac859104be43e418d801111a2143c8aa425f803e330c28785770a6249a20abc6ab0d5232148ac825f0902127424781571bc60e3467a801924ce43a4023875d193725bc4b2415784be126424781570d561aa4047833b212a4b8c64d90a3045e494264dc6a90d561264247808f212a256c24e8c8523663b5c97290cf09a649a212fc1570d561aa48ac8ff504be3bd4984838d0032011c774898b128a25644b7801109ca15dc03a8d1b0d521aac4b28b0521ee1a948be8c8519ea45646f1867f21d20e2c6e8864303b925be40c829f8ede16f212fc1571fea1aac58281eb04be428c18a842f080e114a12fc1571fea1aac58281eb167a0c6c217845506ba114a0abc6ab0d5232148ac825f0902127414f8de319ea499c874875b0eba055c4b2429f84be123c24e9159190a2084047896f0c86428c18a829f21f210bc72d801123b6210c3e38c9b151e2ba486cca7919ca2bc264dc887237d25be410825f12b6126424e8c8522b243e418d842f0022212445b884309a621643fd930d25c9097e35586a90cfe32148ac859104be378c77a930919ea00644c580471dd225bc874877b09ca15b42bb850f0d7a190c31f90d903362cf24b7c0191dd2011c70b86cd0f9243f44b7878909ca15b444483e1066e1b140ed83231935097e41091590b224e8433590a30c5a0c5412f8011085e4bce4219133089e114c77c8153029a173212fd2f304bd419e50e90671431097e997810b04be023a9d0d0d9167a0c6c2178f78898f179c4c784c70eb14e7e18e8286a73b2bac6148af29d8f183476351e9958e298c548839123d134fe04a85091a7d45163c19144a7370e141c58a4e83bb16442e38b3d0c1a035487b8d0b1e0e04cc2c384651c6a12a40ee8b54a72b052c271531d8ed21b7c6a551d18abe11dc1ea4ea787423a9a757c5911d5e4742092c5ff0c1a007409250bd886a05f485e521fa43e2a7a865c6ab0d523bd400b931d0a1d425680f9228a0bb41748659094a6f3149428f86bca6832be43668aeaa65f12cc23f41498d9205248ed531d80e2126486c52f38dd21bac04750d98b22171c86c8b3ca113422480a5271888e45920b8c4730c7218ec28181711d0a49c28e8c591265e18ea3f5c6690fd64742961c6d520ed4b0614792c291db4b041e044cb899636dc21688bb1172207c42c88ed247d346e11d87f10e512d3e8ac871d10b236dc21688bb103e2d3a18fc31f046a0a324fbc56d1a35104e4c2880e82a3104c64285910c7622ec40f81991c762cf42e38171200e05444fb52b181f60daa935cde3247f4ac49845229867e0064155922907ad487e54583e715e546fe5758a9121fa29ea0bdc17b07a91c5e21887169aff35fc54d50e395ee2ba43e48afc9e733dc428783d500e234ca6adc25d0b790ff619c8d1507fa0b441ee4cd390c6334a2e0c81916d504962c8801f068205fc6ad8125169617040694ef58d521aac00d4ee9802e006c0204ec98dc23b72763c0ef0b993b161978dfb822209449354d678d5220b25d5c77f175531fe2c892311ef217040f5863f08a646fc28740ff9ef203fa5c4c76d02ad2dce9c68477271d276e6fd8a128bd3008c432802f247e00bc01188650eda3bd49828157903242e2082c39f10f9031e2198ec6805f008c0ab802f0dd21bac37380c702fa075c6c840c780461db401786eb10b6055c43288ef174e21e443b80c713b61a8c2f4810493b71ae476482612199031e37586e922ee3b140228b88805f055c33f802310ca1db46b38b6d16e61a9c0eb802f10be276c43c92f3074a1ff49508f391dd22292017c15716e6008c3b686a726f2075c0be809310ca031c408904d005d031e0118b730126055c353817d03ae1db49bc8c7f10ca031c6c84f39a6822ada774cc9311824ddc55e4d91812602341a088cc98ff1db4432802104c212cc3aa4b9198fe00625b9c0230eda21940ab8b6d271e12e435c4b6d8aca15a43a748cda63a)) (q (ReplayFast.packedGroup 6 0x1aac3548773131d05360a886a521f23194217882b0cfe05340bd8abc829b05340a890f918ca20ac171867f0af60a8c18d8011109215b48238d2720ca1af432c8170828b19642bd8d531a06411c69390650d7a1b042a28144854705340a8803121f20b8c33f8adb137228c454d832f04bf15ec42986d7208e0a8c693414d81b605446328ab721f22ab4217882b0cfe0c6c008814c8417233c4bf41dd85a620ac2b5415181b6054487c802282a343e4352842f0cfe054455e8c6b104205ee18d8011158e053642188490f8e15b40a64151a1f2036c21782e30cfe31ac410831b0022210c42487c70ada05440bd8add19f61af20d1c44f08aa457c8b382df034610520bdc57b180a349c8329047255605c40a68adb225a2e720b8c57b15e62b8425486bd0d8a342c08a865b170905465568ab7029b222436283e11f4505263b6830705fa2fbc2de84c918e505160d9812b170904963bb8d5a81ff2ab46818abc81b732148ac859101b6204c0a280ff02f620e207fc0db102641e46db831b085e33dc0928855111a42c407f414581b6204c8ac8e5b029205340a291591cb6036c83c88130b222c6431d8171217240544b28151229a316c8b38c4711764ba420b842d24f20cbc79b41518b22036c58c9159029a05144098171190a33d400c8e5b21723a942398e171176105c21689811e6e453c3e38e6a829b36dc0a2d1591cb6036c409867f0d4a1aa435581251bc63bd400b9309003245f44a28959028a052633590a31d0a0c844214145a2b2396c09288132172259483c8591028a385c8a690f70716342c78388510b0a161c2548e35168e2d5420b841b1cc63cda0a2d1591cb642e44b281450902127487486cb0eba42cc38587c7043e453c9744145870a42e40ee8964824b41e44098591063610bc09288490cd63de459e84d30b9504967428075062a210a07fce85256d036e2c8812501fe05146db815101b6123c24c830522ce18e4320866b21460c842658ec681b73214092814502a245646db80ff0b223fd458284bb078a1ff440c881f07a2036c85186670642101c38884311172114c227885510b207141ca937d0c820f54028814909da474401084e5057620d41708213029a2bdc87187a0829b32a466488c9169e44fc31a8a770e8e29ea06dc3d1160a3fd42c88e3b0c7218ec06d81c519b5051607f8125028a097c42c88b102f60c6c1058499029a459c33590d12319082e7fa8b051df2114c22a916706ba199c59e417b8d561aa4642915924d503fe6429159024a164407f849d091e12641058db702a20c1431c86410c8619ac85183210996495c388819902f61ff440c925f011a114c1e891db11720f8489982b705b6215442c884b23ba135c26c8afd21c6223a26cc8c919562d3a265c83b18b90c1624c849d190a2c9441d8d1a841703fc24e848122b23214092814504be053443488b10cd6428c190820b10861f1c8998453089e3be41d08304841703fc24e8125028a097c4348c8522b2120410587890f8e0c1631788c921662d3a0a2c6ab0d5232148ac8144829b04944ad814d25c6126424e8c850b22172c26984d910821fec424414d8d561aa424c848f190a45648af8305198648a4047923f13b103fe8ac8c85024a164407f86430cd6428c33384cb1b6e054425d8819103e0f443888431117221546a5814d151e2a8c57e90e31b1d05362658125190a45642c880ff0cce19ac0a88db70976207c38884311172428c190881910d60f4442a8d4b029a05ec8cc91db10b206bc3fe84db195233244648b4f0eba31fc89982b705b6212c26f8cab07523c848ee84552636076c31a85d899571d74655828682f7007c0bd4c7f835e114c22781db038a0dfc1d483d504d2176622c85d8969f2b644628aea8bb3214c95985871c8e1cd439b8951119612a42ec88dd16aa0134457c137142905360f384550742053225dc12502a232148ac8db724ae12ec41dcd6707a1132e6429159024a1aa435584cb028b22bc41081448997049407f83050d561a94642915921460c84335859104be21a445892f30ef61e240a68fb5259d0536317860d0b9a03540a683e1099518be5478ae921c64362265d1db09b632a466488c91e4218d41a98a66829b114c0a6844e860b18bc35586a90cce428c6429159085a0fdc389913516820c140a2d23f0e3903fe7578c8522b2049435486ab01fe1c7412f8821247d03fe35586a9028a32142c888b10b8e2cf430681d121960c6c07f801f18fd097e35586a9190a456438e88b7085e48fa0a2c125028a05462658b4e828b32148ac8125085a1aa435581450e3a37d491f41458d52164442c85c7167a1834803863f07b2432c12f90ec824b32148ac85911cb605140928db710761274247849902a2459c68d86390c8219ac851832118ba3b1e0bd8199240e114a41dc1451b6e04948ac8e5b0b223fd458283c51076190c85186670642101c62e8ec709761c443fe8819086222e4229844f10aa21640ed81c5072a352c320805102924744272856d1dce1b1c56f4ee7a27e431c3638adb14e218d454d4ec7880e0ce421690bd1c4b3ed4229483b828a049458283c51fea36dc8ac8e5b0b2218e431d8c5b107612ec06d881919b7336c8b3908099b715dc2988e2510961394191805090772c146db842d07ea05f45fa91831176114c9398051103e) (ReplayFast.packedGroup 6 0x5ac95d41718ed642ea0a9c23716f505263e787d111c9036e00d80170032262a018c8552691004606d81490022008c4318c4d104605c445a40118292004441591a9006100460a4801102a616dc886415398ca0522018c0db0022052404b82e3006220ac0a986dd0b52495c18d8cf7253210bc0c0867f10aa21645a78cc911920cbc38885d9118a15ec6028a45141a066454881cb072e4dea0e5c14908aa113c14e840725cd06662bd838521be4d8c797841502a22cb20a9c14903ba13720a4c1490b2e1a944358daf11720c2c0a99305058d052606d81990046359c0a48b890d5617020a4ce1d105e05220ccc01118d616a406d84830332060446484df118a072c57c46a983ce404226fcaad09be2b720ccc5b7002210b445c88bb10ae216440f819902fa48fc80a4199833223322dbc0110d521aac9354483802231ac36e85a901b610bc410831b1b6e22dc42c84830b6e060466488c90e2e1764462857b1f162be238bcaad24da2b72241c483002231ac2178821116e21646db867f05c61b742d480db0e2e060426d88c90e2217644628a45139a097a38bc77b06362344421915f25f230dc6b181e918b5120e0088c6b085e208445b88591b6e19fc18d82e30dba16a406d91db090616dc0c08cc911921c5c68385d88e2f0cbc388caad137228c412f45b787ea2c5c7dd845302ee0e5c77c4483802231ac6db867f05c616a406d86dd0b6e120c2ec46dd99522b12241d1db0af6120c317cd43151d120e2bd8b4f119223148328a45139a2be45488327070a120a2eccab5118a2ada2dbcadb155a26e45188abd150e0c9c12f45a9802221a487c8d67179e1c74355923e89074d8c0a89360829b10b45fd4011829a004406d85c100450cd690d92dc85771fc44224011829a004415d83351f2236ba1eac6df0db90cd615d8011085a207c19a434f86720d9215dc14d00220d3c15d859710d6120c16343d1890216d21e2c11d1d990d3e008814d0576165c43582c71172054e2cb81d3039e054c49642c7802e4e5a0ccc02107a900460a680db00220b1c0cc818105c321a459142b3980616b20ccc1990022053415d82c7105222d4284885510ae445c3e28d3f003a0aca0ccc011057605340cc848322f9066606d814d05760044163819905c21b841e285a907a216dc2ec834f082e10c479b801926123ba419786f924f2371c9748395224517660a68f23256916de3708adb0eae2bca2d4d36f090710c495a43c590d2469c411871685c3036c16382bb05c243fc1a7c011029a4ad218ac32f1e790b8600882bb029a21a48d388230dce1c5a169c20704c10b1e00882bb029a036c16982c7211220a42848b79246a48dc3208d3d02ee05fc03a89d90dda2d0a169c42d00220b4c42a885710b20b844148e9b163244cc5a18cb685c30b4c0cc814d0022036c15d8813208a33d442c885710aa384c154916309062d0c33e42d3829a004440988bc8333053426e801181b605340088199179e06020ccc01105760534216871d10ae22ec40f87ab2029004631780db18d60aec0a6801107a206645548abd158e2b0c5608a97065e1be454182e105a629b43b09279082e22ec3fe90c685c3485455f41998c5e053400883d118d6036c15d8615033215ec1a783c5062a2bbc550832f1a0a1b2417044d799a233740ff8266862b15ec26f8c0510f6196494884cb1a06221c44587cf0fa2064c595806112c2257418a86d3173a105426b83270b6e2c3c88e829510061ea218ac6590af62a7c90f85d905a60c521e2d1db10a60f141978aa0878b0f14429901725a50d3e57c8af303971b4c7154199829a0f4415d80db156e2acc5589211152a066455781cb05a618d453542d386460e541a7910304cd072e06d832f15024c541f38e6b0c6a1f1c4298a6b229e222c5c385790c86084c31c81cb0e51066606d8a95065e0aec0a687c90c6a214c5358887111239ac2bc83230c860f8454086390c76311c62f819880230aec0a6842d002222e445d8857103e1eac8be401181b60534635862f0e2210b42d482bb0ff620e400888b91176215442b881f111a20ec1698720907710b445d87fd1172216442b80db10760fd458b83d702ee227c8f2488d81b62c94320863902ee33fa41dc6590af6476c68188531076222c1a48a8c9077214c97d9192907310b415d814d117222ec42b881f0f564c223fdc42d0576053445c88bb10ae207c67a87ab82fa4e0c1ea84ff0c811c462168ab1242209ec53587611d9518be0a68bce8bb30cbc68286d90db6222c443905f02a20fa43e784bb91ca328c46784bb022642722b5c6eb1425135e2b784d689530b4415a44158952105226fcadb0da60f1226cc3271a09135e3468d2703661b12265c03f00761eac4f844bb9bb22ca40898ec0882b1a2482343c5957a341c54d4305803e0c1218ac38914e90c162588fc485fb1f6c3708c3c85c315ec3ab8a9b1f162b7216fc32f22010b4e61b87ef02ee4e0a15dc14d1b6d0ade5bd823700e905463469104829b036c35486ab029a05445c4802285471d9c36f938e82a31aac354814d00323bd400b93090d4a45f406d867f02a231ac67a89b301b64dbc00c8017008e0104008857b0b5a12047cb84e482a305340a8417b871a25ba0a8c6ab0d523bd41c68019002e011c4b7414d82a20534431919b02e3036c01186e710c6)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5491145ed945a004452443cb8afa026444385ad059a064c2938ca311ae018447f894d12f228dc0738349079617b44294a37801602cc64843cb8b5a149c7ed83cb1651276e3e38e5493b30a541dd498b96021a1456a49818c42188c6ac887a92ff3bfc580496f957a2b1c3248aba8187284c06189da88df1ba423790ea925b2af42bd8aac913f3f640088119913e046455449259db22c0245ecacd15aa1f2456848b19d662aea44fc1191c4522363b68865174d0a8e43283d510360a8a43dc887111614740c5911c9077450c03a482b848e31523fdc7ed1b71192e32591968e3b116c25546b99a422b545708645156d17b66ab86d90fad0f2e856832b0fae090e36d8852828f11dc9c6850e808b013c1d088b306461ec466e838d03ce011416d8456808b013c021832307421ec466e825b008a079c03a86a908ae074c0d38154808b01c403985770486126c61b8a3709c9010e1d0804f008617b40a38777116636841e5807506461ec466e86b3071a079c0aa80ed008a12cc98046b38aee15c440d888c828f051c0ee447f90ba217c23f44d7886211420a3c40b0bda051c30683a106461e246358c2b0f72448429a867683bb0e843c4832303ba3342267cab7158e2b543228c0e83bb077406a84cf04ee0e842f687ab0ff60a22267c043074239741b5844919b912be1918cd083bb051c303860d0c220e8402781dd0946133c264887b0646334412384af1be60a22257c4af158a2b046fe8abe895f12bc55a8afd15be196468144af895e2abc6fe8ab0895f15ec25785af27221d7497044af8b5e4e4461392e083bb17b426b81dd012e12ba2f6c043074203dc0f48e5c89af024c257c789062f0c8c144c3a109ad07761d0804f03ba03b400b87ab062e1e241458cc70aee227a0eec789009e0e8435c80458742013c18f80750742013c191857719a213942468044828f010c1d0804f02b6051c75380ed03ce17b425786b90d660a2438e8289095e010c75381e7009e0e840ad80fb0eee0774459801b19c51c763c490c509ce14cc18f807485131e240218ea7009e0e840ad80ed028e17b425781e70d721acc02384b3218a0a2411a857700e91ace2fa84b1079112be021804f0742056c07687890742013c19185750516337427481ff095e01122f6c04f1bd2010c75381e7009e0e840ad80ed087a1ae4991804f0742010c75381e70d7210f40ad80ed028e17b435946b98456305400c46b3809e0e84021815b01da03ec3a9804517461e248918ce28bdb10f401085990ea63da42fc886b10ce1adc02e8289235e35722f5c4b1095e10f635980110d710f2e11a831d0f1233721d3c53d0ced051e1d080f703d23a52021c7890085049e008805c823315f42bd8aba8087046402183a1009e049c04a811d03ce448c5ae8147004233ca0a3c0430742049c0f38e950232013c0e9828906c22fd2093c11900860e84027814710560e9c69684b5024e00741338bc2874f010c41583a702320e84027831719ba0a2c115843d023612c42f685f1228d051e08c80430742013c07d80ed01ee04ec1e5929f028e139c25881268797008411591031892006409384b519c5051e94f848d22ce01d418e883a8233010c1d0804f0eee368445981191a5a12dc41584e909ce03ec076929f0aba12441e58c21024d04663bb83a1009e3684021811903a6079c0468e95096603dc27484e70a6605068b38e5f00e9010e1d0804f0bd61ddc6d08141012a051c8b380430e39050602783a10bd61ddc45981410c0e183469688bd0eee22cc69684b71162049c00f84a11c3122f62f58777009e010c2b848b384ba31a238ec119011a12cc9ab4147828217ac3bb83a70742013c6d0814706d620bc696811903a602348bb844d096609dc3aa4571896e15c42724043828217ac3bb83a1009e3684246853b00861c7419191871e1922c6459849b1b65227e272888d8a76211243dc783224517ae0a383a1009e0c8c3c48cd119ba07fc41d91670742013c3c485770bd608ac272853b06462114145830904cd20ee4178267051520be04b8093062e0a2c2f3844c90570e840278e9509d2139c0f485330f57459c8d080748bd70e8402785eb023612d4258811d0086312c69645eb8742013c191828b19ba07fc21ec267012e024c2f543a78742013c5e183a110b20d9c1158c8f1e8a215442b804f04ee10f474a83a704ba1d243a691af0f561c741c6857109ca14ec78643a7874221641b3822b074e024c133443d874221641b382770456323c7a2804f03ce10f44a0882b02b6181c417883b012e0c2443780110d6622ea41dc38d0ae220e4272856711a120e629d884a905f0e8442c8f4506ce09dc3a488d09057013c0a3882b04ba1d341c6857109d120ae13387fb861223422f5c4c1003e049a1d3c3a1009e0e9c0aa8e950bd621bc1338011012e1acc6db47ab8742013c02193011cba1124145471d8232079c72e471787220cb406b83548e231d1c10c87e70d9a37446759227068e0fbc42988e5136e1992355c6df1b3d1a960598193164117663bf860b204516de2be8ad68b531e2c1ce8e6889bf3d0401144a584ae248449288cb010a161434484a50bb913768e2918089071b7c7494415848e16f21cdcfd902a22b220dac1b503660dda0eec6df0ed60e6c8418859271d072e3f08ead1085066611d87228303) (ReplayFast.packedGroup 6 0xe1470b93090c02405418b91891186006c00c801712b2251401b8c9b12ce0c9c01a8c5302aa25ac14183f707f6457c1f08cf50a2a0d4403388891cee277c3e382cb19460a2c06d88e3114e2294211868f1bb10a2e85185910a06459431f867f079e22943fe87c08507006c00b801926120c5c8c48e17193600d40aa896b12ce0c9c023838d05060cdc06d84f92612180480a83172312230c00d8019002e01741a18b4716e222ac8be89cf0cfe165c7fb831d0fd60a2a1a1d3090c02405418b91891186229420b83170c0201748c493090036006400b867f0d1645f42cb82c710b20f5c154832322ca0a2e14589de866f385c01a82830036005c00c9309062e462464d8601202a230c0aa896b12ce01041c6878d114e229420b867f0d1645f42cb82c710b221b41eb805d056a0b449cf4283862e462400c801b002e011c1c687fd0506036c3ff917512c90a0e9848601202a0c5c8c488c3064e39c400d80170032326c0aa896b12ce314c02389590082251401b838d0506105c19184f918d6259402e8cf510120a1c1458e771bb2084c4ef835107da328c28a8439196e43a442e87db185d0a0e3fe8b4722fa165c1bb810906ea314c00d8019002e25644a280371152303433f8741058e259442a8549221249c44ef41558c024054461832718a6006c00c801712b200dc58a83bf083a36543268c0b1e361ff47388c0d0cfe45f45878741121624a44b281b91376094c1e18e0d05820a6a01ace17064e005c00c801b008234b41c690f7006a0e841f0835106a6084c06a82830892055201ac0190036005c01a89cf1c2e005c00c801b19362f1201ad0f72612180480a83172312230c70b80190036005c0238959006e34b401a8417114e308c4548c0d0ffa45f433f86910bea1d0419383751ea6180c4b287310882277a01ac31723124c2430090151186385c00d8019002e256401b83271a820d0c4b5833711222c5420e8c0b06a602c401a4343868643dc1d0801b0032005c020838d07ae186c15a831d05a20a0a448c01b0032005c4b583371c19186e3c680190036005c1a190f70742385c64d8967062e4624300804107ae32dc15485150a06224437089d700ba186a448c2a92612180480a88c30036006400b8b770b224594430867f087a35244484b77864e230c6a08e7712b2251401b89df136633a444587c707da1ef465887fd16ed0d0e00b80190036385c64d89672612180480a83172312230c4ac8945006e217442f832510b20d0c9b98e7719a235042118cc3058e45f434589e7028a1ff447189df24e2036a66dc7e91131334642c885f0c024054461801b0032005c61188a922fa19fc8a34cc3a1ee4c2430090151186006400d8017008e00dc696867f087a22944548beb05ea26cc6554c9ba612180480a83172312230c00d8019002e00dc30a868517be1adc452841705ea0c9c6a08d9512d6326c87b83a11986386c4e74cc38d0a192473b8cab9fae2e143604c9b8032006c00b80471a5a3e3c6ce89df22fa17fc2fa4317871a006400d8017008e0c5c64d4c918036006400b8327065e385c5f0896a862f32ac648831710be004479f93090c02405400d8019002e43dc0f58d9d00e206842dd8f4513be3e3c70b4cab9a5a004479f93090c02405400c801b002e011c65590f71b3a45f44358b9713be3e3c70b877519ea48fc04c83e1188d32ae69680111e7e4c2400d8019002e010475383a102aa181c30680d522fa277c3228d029923076c64890f7062f1e2418b4c9180223cfc9848601202a006400d8017008e34b46ce917d10d63f145cb867f13be19147c786c11c2e1dd491f43178e560c5a5e9c8c51b092f16635896689f31dc427c428b8036006400b8041071a0a2c143837f072a0e841098e17178a43da300c6011a9a45f2300c60110c61e145d38e1700223cfc00c801b002e45644d3930913be43dc3228c968c031e141c6801b0032005c0208bd30c02385c5d3886722fa0e6443f9189111a269c305930921ee008c08c8f1f1a152f4e3c38bd28c031804648802f1e7e006400d801713be269c98486b721ee191464b917d0c0a0f22648d2e90032006c00b8047008235ec43289650f0a182c27385d9090243044b84601a5d2462400c801b002e25ac20e8cab192218047b5917d0f5a43da648c01b002e00644b5841d07020c9c6484caba312006c00b801912d610749748381064e32ac648c865192132ae00c801b002e277c4b592e907020c9c0238cab05461db44b88879043e0e946a290f69957462420e92e907020c9c648cb4512c91806300858f1dc1282e2ec8a0a990b0e6443f47538032006c00b80471a5a45f42dd8b190ea63da41e485c71dc2259433f849f10b221ac8c48d951c8a25ac06d915f114a22a43fe8417088e19e41ec4c7f8ed216f2639c8c3261131a65fb89ce98cb161436c8852989721b44b283f507ae215400d80170ffa1ffc06d8c49238e32da624cb1707ea060c898807103362fd42868d151b7a4cca61ec8c1002e006400d8959128a00dc4ef89b32655305655c86591601303e43685f103aa4e3a601cb6d271e07547b44bef80a213aa51dca3b1ff204748c34b8990a20e441a94b5d90b221541ca90829687216442b80fd22552cf62058bba9643159c2744b198b76172a278c4f110021e82582c593092e173c8998726946f)) (q (ReplayFast.packedGroup 6 0x5544548c0d10160e24128927906f601744278333066231c41b881c108b630cc46c85ad12da193c1e443b1841646243009015117e0ec4452880b0032006c00b804113be25644a285511a4e0dbc12f45518c0240541059189117e00d49748761076230e400d8019002e09441c48337173e01044ef85510e7617542bf84aa8bab180480a803525d21d8400c801b002e277c128873b128a00dc4298c7108b626cc2d6455193be251401b884d109e1b5c36a8379119e02bc4d985ae87630cdc00c801b002e01044ef8601202a00d497487610416462445f8959128a00dc45181c320b20ec41c4825100ba32741ff8449109e1b5446c8379119e25b4057806b0b5e0f2632c86a08763082c2119188866f180480a820b231222fc19b820b231200d49748601202a1d8400d8019002e256401b82510846109422488f0866f082c8c48601202a22fc00d8019002e256401b81551152303440588f10d224c22020c601202a00d497487610416462445f801b0032005c4ac8945006e0e2412884490082213c193832f06660cc464e8e1712d6202c97790f7066e233c4788425021a0dea19bc01b002e0064020832f12d60c9c70b8601202a00d497482510ec2082c8c488bf109e1cec64e8325008e34b4253917d172e17fc6259201079101063009015006a4ba43b0820b231222fc12884490712010400d8019002e25644a2803710a649e46a086cb0dae1b5421190e9066e23c41d888ce889330e440485510e790ec68be803525d2180480a820b2312006c00b801924f210744b5841704a20e241bc80471a5a042487b8beb0c0621643a983c91a6a1ada19bcd4121a63fbc47840418c02405401a92e90ec2213419b804108ca337a19bc851006a4ba4300901501760e246c440418082216442a8601202a082c8c488bf006a4ba419b80db10a21cac00d8019002e25644a280370762229461c88a90ffa202c20b886f071235046ca88f112d6233c7098c4b051e4a3470b43b18c02405401a92e90416462402ec851109a1d8464e88a324f101064268601202a00d497487610416462445f801b0032005c4ac8945076245f47f785870b0a010434f85d525b501061058601202a462445f93091cde006c00c80170e56082c30083b122fa160c4b3805d202a46244a28959006a4ba445f8761109a3fbc2c38585114a202c19b80db0af200dc4788bdb119e010430690f7072648ea020c0470082139c764848112e2085c7f243b18032006c00b80471a5a2e5a19bc20b231200d49748601202a0a0e3b08c8a8417180480a801b0032005c0088f3f050625c410585830afa45f44ef886b26123ffc67a8bd3089233bc06d420b8036006400b8601202a0a0c4b886cb066e33d4429889d006a4ba44a2803707624d4c7f286cb0ec20e241288c9d06660cc474e8c270aa6116c105880e8763006c00c80170c02405414189710d96004479f833719ea214c01a92e912621d844ac8945006e084c10b83b113be006c00b8019065e25ac1938e17064a004464883f522150ec6327806b1c6616b424287050d4a223a19bc01b0032005c14189710c02405401a92e9066e385c1c78327043e33941a887c707c2225219bc01b0032005c3ba42838036006400b8337139e0ec4141861b88022eea141c0190036005c14189df00223cfc2be8035261219142d68481066e273c70b8327173a036c3f186e10c361c9c28680730479186e3f186e120850ec60088f3f0036005c00c896b066e273c14189df0afa0cbc42986c90da631f406d87e3175a10347a34337866e180480a803525d2006400d80170506277c0088f3f0afa25644a280370c9e01ac04c88870b5a064c16685271656186c4b5838904a23c6c1d891bb22d21534311461b866e006400d80170506277c0088f3f013201ac0c9864f110e0b344a289590afa16b429388e912ee328c48488e50de600dc1d58d2508ba31c45ce87d685070a0c224c01b002e00644b58601202a004479f803525d2011c4ac8945006e34b41e7917d10d62e5a1e7c38904a23c6c20c841b065e2e6c988863485070f3c14143ff84a20e243b08737109e0de41ba81bf0daa1cf482c8111022630cc594906320390f3e3708011006a006c00c80170fb6204c4ff87bf088e1c9c11e842d18910a0e01a92e904a2180480a80111e7e1d8406d86d324261ff42168283116e0c9c43588530b0645f219bc01b0032005c19b8c690c0238221a1c7db1b710cde30090150032006c00b89df247e004479f857d006a4ba430090150036006400b8959128a00dc3ba8e1726120e3c19386450fda3f6c9b2889507c20fec5ca896b0a2a403218bc76b0dbe1d52145c219136e214a141c01b0032005c70b8ecf119a060c03783ff1cad05563008b71202900d630090150036006400b9309062e462446180350eea33d4145896b07ea32244b881550cfe1a2c342828322fa259c5b88597058e4bec436834301b5055600d8019002e00d4145896b191225c41a28ecf07ea05549848601202a0c5c8c488c30eea33d41ca88a9187a105c78581eb17e90a0e00d8019002e00d49848317231218043fe839500820e34345868522fa259c8cf82828517180480a9309062e462446180170036006401a839500820e3458a841d1b2a302c3fe8bdf0cfe45f44b38741050701745e14155808600d630090151c2e) (ReplayFast.packedGroup 6 0x8402888730982139a6d0c8670232218c78e886510b22f44640c3d91ac61eaa5ffc865064e2a2a5e8c9a7249a4afc95e8ce312831074925401997a2250400c924d257e107492592bc8607219c08c886510b206940cf91330c86120463a85750042114c18183dd0b5a2ffa338cc81112622548e191e30cda19c45c588670232218c78e83e10c86134c73283231b42269c9504da189b6219c4328da115162ac45608ae51472280453a83810566340a6d0cda1151229cc54e83812595368626d8f3c9903224c44a8b9510f211148f144d38ef21fb42698c8110aa21e4222889499031fb43bc80c4808f011c4494bff952a484466044d38fda1de44258bff0fda1de4425885510ee224c44a91e3035601d426982db1bd52ffe6408bfe85f70c2417d88429b3f218c3784d898ef638526c2cf051e4236145384455863610bc22a4d85918a359e53d8d5d8816225459e89131855356e53b87c914e5352e24b872698e314f48998c709a0f0cec6834d498816226a1d3c897074e225269fca831e6a1a2c0088a929a6b1b9411e4d2d86760cf404640f181e20232692c5690879346e2cd92489a0f0ce419e8f4708e202321cfc39f0bf533fe37087db1f0d0d061a0808c99eb15940ea80168e87008400e93010e861c8a679c815102e005a671cf951525337e2cd848299a30ce41ee4cc39596230456b4c9b90b6306e3df85630f8516a64128ea08a631efc3e285310a19166e2cd85990119137e2ee85e10d023aca1aec85b203e0d742e585390b990e763228ad680331e2c00c8a93073a2ae43058986873b0e8c2d184df0b46306c00c8a9315c62b5c32289411f2900663c5839d0032306c5538e4d10fe21e457a860b10aa227c2d4831515d932463698adc98fb1abc00b4bd18bd219d41d183fb1cca14f433b81a517a131ce335802298e30f64986819f00e903ce079808c98d3457c1ec4b4b80462ac464b86430152470204dc327013511ce2398b4b0119317e36f8c6d0e4614ec8974c4b853a07aa624c2b1267d107e405841f114d30f636a8faa806b10c4217803497d716542c9808d10b62f6e24e914497af123c2704bc59ed2303c9414bc38e461c8411d849f00e92efe00b8261251d2dde16e823e94572db49c740918ed60242064c85f0191154637388230aa228aa5b9d195097e005c1fa842b02f235ba4ffc6851559277e5768ad90d0a2b324ebd11f1379273e42c8362932710ac1eb43039de60c0c3d5c42b002d167e2cf840b072a0c8c6158c47034a1ee22cfc3950b3e102c1ca8993186a14f43d581a5188d264e04791791869167e19e8c5901e230aa2cec59f0b3a02324b8c4b90bf91ec60eb8dde81231b7c841408f8122131c29d853d0f620e54047883b84b608ac3b88bbe8f6303d42ca85ce811f1ec4046c08d011d1ec604884c70a7614c43748593265d131e1ca8f0b22ce20ea048c85d10b20cec19e87711d16123c3b88859067a0cec42e8e8b10be131c5fb87710646216419e833b10ba3a2c42f839522ce4cbc3d88b72811f024404780168f63115c0e481a28eeb221c8648ac6898f14c4997428792e21b9c4088ae3050e1f1c3ee8e8516021dd45538e551cd622244438ad715260f8460a8323188e0e542278f0b1fea07948dc8859098d1dd614389710ee2204419187df22be1f745808e850f8e2b8c3738e5515ae05dc3ba8c5f0f66011472583db1ff2105c34147759602395456b84f90c8630542c8863e89f3221c58042878ee20c8c40886e715fe2114143824709f21d3c2518559008a3fe45328ac90716044472085e089f30a1c123832310221dc442289b30dce2bfc42c886d0f7a2b242ab804514ca0e2c088837b06f21dd420b832f15ae496c5534287864620443b888450dce13e43df84cd09861ec414383b7072a264a4d9c8110dce1f7c42289778a561ef24b8c96b241125b68af842b08a525ae40887710fba453a4b3c81d1036005a4b2ca6712b309446fe49458dce206c43482e119de1584947916116e922ae373908e91231b9c77647eb8d5a1abc25c8795824a005a3bacac913362b8a3a9c32f152d1d0640c8ff88d4b0cc419988cf09e63c9a350cbd7077d19a60ff82608c37428c8a645d5843200246cc8351032640aa2d5c8cb1fc6116c2d8455194361f121e4c7950c410ec635786ad00690e3601d803d18a90cd645282f511510b563c18c2e82f71b843f180c591261c84023c53917fd00de19c840107ba4724037807305aa19dc627402f8cee417200cc401112e00dc00c80110cd200ba01bc401112a225c29e861b0672007400d88e100ea39ec062909e803701bc0d48f4c8033100444a88970a7a186c19c8fa905aa37fc03a8335035208047a64017806e462400c801b002e011c01a817b12c900de300901518e600da19bc76325ed0a7e3e883ed1111082e33081c18f9e221a0aac76f21d5036e1aa835103260b342d5403781b6005c00d8019006a2594452867f26121a2c342917d12ce21b401b40db802e006c00c803512ca011c1c687fd053d01069bc85ac806f165c1634035806a006400d8017006e273c02092f112d500d63009015006a4ba43b0820b2312322c06d40418c02405401a80170036006401b89cf0eea385c105918922d64c2201bc3370032006c00b804113be180480a803525d21d841059189117e25644a280370762))) (q (q (ReplayFast.packedGroup 6 0x3ace56187c9157d393655987c9155d36c653d8da39b460e244d390e29a1334245444da39b4629ec1c38a629b47356c1c38d8d94be1f2452d49df864201d24c5c32f1eed260640c88410ab62f3a404c76f0aea21023c8c86910321d947d88a1f05f619a21e8c6b906fe482440489df13160f4457c8ab715aa2b842be86850f210f4692786b9068a222c1e88a3115962ab456e8a590afa1f3c20e898087a31f1c1a292911b1a2aac56888bd14ae1f3c20e86df223a1d9407083d10e41363604486850a46354c20e911c98731b7c2be8c3897bb36c4390498ba4121ae4443924f141a291463b8af9156e2b5457083ab084610942be898b1fae23c435288a51b4618824efc80924121ae44ef888715aa2f7457049df901248244ef8ad317ba2b7a4efc37f2412202435c88a90cfe25b478e8e4d1b1a16b475988bd13be1a143b1870515c21d1c56e4d8d90da15e44288d8d12e13ace36f896d0f8e1ae461cd0850b59202690486b916022ae418185ad110e12043e386ab1249073640481cd1d29202606581cd030500ce61c88090065078e0db81e29d5b08643854a1b870a0c9c6a041cb9156072c50d49819d5a447243fc61115460e141c592d914fe010c52846118c2226043b68ec7152a21945d38ced14fe21fc5d88d55074a026c52846119d8e18149068eb30c22294454a89810eda21945d393469d931ad40464eb39d662a54763d01b13013afe0ff823c9d67168c00c92cc9303269c6a6898100462a64759924c930326045d5c5d917553356371808c990b1e146424981930231d4534860b153e2a746bd902910ae0e647048a7e9303008c54c8cd5154e269c54a8a51153626044608ebe93032a6c32286850afa26a451089e900322a946a98c951301335600c8dad0c2218144318a950f0a2e9c66a4ebf80322a920d8c1b1154937ce10c8e11215925263c48df2836326a42be86450b5e222c0c985ad110e149c51082cd1946242431180b102d206c4360456f891625242b74eb395361a046a68a969d5b198c07085ae9d4719847518d16933f267c2d64ea5887234ac5964ea18d2206dc36043cb879601aa74dc32d01ba0d52708c84d10a23efa6c8c6e90dd64a7a448c5ff1db9166619788cf119623c48dd89d888df0084237455190461542278c6d309e10c162cc83048c3705e46c845958b364a522c9c811112106162c8861a8207163c70840f58b26040a046c0f5011905ce0b9808c82db05b4046417982f20232077c0ef011903b6076808c82ff05fc04640cd819a0232081c595011902b6056808c803f007c0814183803e060a091c01f0245007600e81849d2b00740c14121803a04826f1c3951bc53a2e34b8e69822a349a731ce731575397656a8ae10d022b1a72bc341025d33de4268c9c861b0abc18646af90c633dc5d78cfd0d5e1802067c0cf024531e663c8ec301193936538868514dd392e8e08ab09c77105c2284e2b982a2b8a0bac1750119388e88180f106c938760d284529c3715ec34e4341867e0d02503c84d110e169438345518dce281c2a8459f8816167c44a4545a08e345c36086bd209207842a28911129e12b20a2c335028938660c881970d81385e04781709c2b19240534e138cba221a704c3270d960e043af8f509be3059459648e1912e19cc4704deb80fe02044064de9885a114264fc865193d046e08d91769bc71024226498f83ae263a6efc5912146171c2e591b3093219e26e3cadb1f9e2b8a63ac60b19d92da642e8b6918e936f61c18a589b5f259c2de4da18aea13a2671ce91004533569a58a50867b0cec19e4c758dd21bac0464bff897a3afa15ac3dd1ac60ad2183c30704c92f46356881f1b5d2dae40f8034873b0e7455c41f783ee1ce25a5c6851c892ce612d8ba2867b0cf48ca90ea93ff4ab4993496d93fe2aaa43ccacf0afa2ac2338ca6f0afa29aa269c07300de19dc99642d9a5d62ae200cc785003107d604a8093106100663388c2b0032319a069c0d3011900663388019106e07d443188b7087e21e20fac4d30ce21f743fa8b391a9a37fc00c8c2b0352067c89981f505b22e9c42c87b485b33c7432182d923b616de08c885285b30c9426d83d9082e10fc43c887f17fe1844671924b1586297c6918ab283eb134c33887dd0fea2ce46a68dff0032190c7a0888d1e3a046421f83a505b207d426d8d0b0b6d21de7fe8a888b6f296c7bb8a5e8acf128c20a41f595062aa464a8a548033006447780190ce207d46a685670b6e21ce00b843d10422daa2dbcc2b034a44cc21884528acf2cfc5ac439f833e43941ec820d056907d6338839f00322e9c3ee84d323b621dc3fa8dff1856069459c86430fe6181430881191e3a01445e892f912da005c2ba88490ace214c272832519aa07d463a44c1954e0ca4549439f80322e9c43b8671185606943fa8dff167244cc3218fcb08a618141cf884909923b946f885bc873f105c3fe88191e3a22b467143038b6e2ae200cc671185606a489988590f6a006442486710fea37fc59c88670232134c3ee88631e3a219442c8c2b034a067c89986430fe636845e880970ace0f7415a8457004221cc25084e0803319c43fa8dff1672134c3ee8c2b0606006200dcb4b14b9006633887f51bfe2ce4433811909a61f744318f1d10ca216461581a9033e44cc32185750032368400d839f06ca) (ReplayFast.packedGroup 6 0x16a118c6e519a9016e3398dff00b608ec118836910ba352c69642319bfe08ec339805b0b8a1c9c1188cd4971b192496a47f18dd6218215ac7250e521b943718c370fe20fe40b982b4810f2e3404385949b0f19544724d7187020e1c5274d5b94ce29ac5d98a4c9a13295c0718aaa98fb230473788e2821f160c34b810f0bbd040e43581b302060f1400b4bd789622f5a179c73b05e61cd2378cc7d1a1222040ee90e30de23b2c4d3860b1a9a36346768eb31ab6368c65ac11104a2315263ec6f1110207748718b3187321c5630590288de322040ee90e316620e6472686f1004622f42be864f0e2a476c5fc4b31910207748718b31124a342472686f1004622f432788831d66325c4d38d8c966322040ee90e31d8e1e1444081dd21c61bc401188bd16621c543e388a50ffa3ba44204b3196623b1a603c32710a615e47044b31910207748718b31124a1a2c6a68eb296633b1c4408011117a0774871868111063aca0eecec70e2a3b2c37891db110231f44928b31180e1d7457389fd146a4ab42f28e4513761a1434881dd1b1a32d417882ed0e7e3edc3d44cb59dfe3b3c6ec865f1ae10776763888118fa24947658c070eba2b9c38a8e450d221794378913f1dfe07746849281232639dc6fc8ecc82af12c42478156980f31f444089251d8e1c5476586f123b625442f28c0715ce28d472287031376291c34882f111b225547c04c079d8e220463e89250e2a3b2c2f28c071dfe1f243ea8a3d196a06dc752865f0322222a65acd2b0bca361c3488ea51bb2197c4af8cb49b0f354c6c34b3198fa22044928ec70e2a3b2c37891db180e3bfc6d88ef31aa62cc419a89e71e863b3c8f681b70faa361e6c386c49de7220463e89251b621c54765875d1c3339145734c7d9d8e1c5437891db180e3bfc4408011117a31f475980b98d02192405c4c7d8f8e1bc47798c7d10d64c6479b8ec71102004445e86490e2a476c6598d091c32207c98181031176393421f857d17f138664358e191d953bce4358c7d1d9615d470cc035117131f67638881002222f4324871518fa15b433f86bc98fb19fc7638881002222f432487150de2476c6038eff0f8e49a40d98eb30173222c16680b883671ab463e40b98b06177c70c86c12522214c31181b30172328c1da919c9db3195473a4ecb8de23cd238ac8810e2a3b2c8714981820e0de238acec711021c54460915912491c564d38d8d0f0a1c52441c86326e22f4489286008e2b393444086f1004622f42be88831d8e23044928863174e325468446f191021bc440c89250e2a230476347158e2a22043788819124a1ff44c090e30eda2c5445286110bd2366c6d88eb28e2b22043788819124a259c0d787fd1302438c3b688651dfe22f45d38d09114a229c86d869908463acc7678d9b19963932378c6f10e2a22044c08fcb21c51c5644089251302438c38a8d8d1d8e2304440898121c63f4c80d8eb31c9a338c35c8c968e2b223468446f1910226048718ec70de21c5430846f190ca1bc238ac8811302438c3b688650e2a2e9c68449819d8e22047798819124a1ff44c088bf035e3bfc4408ed9117a2c544528b711e6e1a3c20b84231e3e3b3c73b8d089de73b1c4c0876f0f8e22044628ef5124a004477988bd108219fc3248f969deb2604440889d1db222f477a86430cb239342c88f0d1e6e3dac75986a716253c36049842b02fa3c7c31d8d0910863d447594ef591023b6445e889d118a26043b78ef511163c341f0842b02fa3c7c1ec8d0910b20d047a88bff1d653bd64c080950ede22046d1838b008a363276cc6850c9223146a98fd71de926063e389671e9a259c3e3876f1d8e22044c089251db222f418d88451dd315b4044498193023ba2786c8811e6e0cbc20e8ecb1d8e1cac6fc8f0c9db31f1c3b780111db23cdc7b58eb31102249420e8967097216f41238f871b463c6a7c3c967064604944228f798aea005a7b5c881124a3b2c6d88d949db31f1c4b38ed908523d3640480169db300443e3876f12ce3b646848f511d6621b45ff8f4d06820f648af857710813d464408385124a3b2c7638eff1b6233c45f28e6f1aa60cd41c68f431d9e238c2a98ae71e0e1f546584ed98f8e1dbc4b3833907ea2c5c1eb81771e9a3d4404b90cd0aea3b648ae4f51802e10f418d82a125fa211429a80749e9b259c4368bff02fe1bac6218b909e3f05f458b4ef59dfe39bc77a4f0d917e30344548eff0d223b3c029905f1e3e3c3279bcaa11e3f1f2454e4f0d940a13ba77fc7d30f9e2b9a77ac3351d9d33c645f8cf09b7f259c2f385bc90871a9c35180169063210c59a88308e2b1e1444087151b460d146df8d8d1e3e004443188bd1dfe3acc6cd8f0c9b7f22046df8ef49e6b2b943e48aee9e3f220438a83451de91c564408715124a3c7c75988c10f0e366c7f98e4c9e3f23046d887870f8e22943fe914e9e1b2ecc7264eff9d8e192468489a71af6363464b8e4c9deb3b1c983892499c70044011888d0bd2338c17486109de710c48c14ee992ce005c18d884284870cc41214ee78c9e0f2a08dc86d16123da42f9811d023628aa584c86d10b62c242cd4ee192ce211276cc32310893b1e7638ad89d9f3b3457387d524b13b363e887c9248d36c62e9868b1d99368e6d88da31ab53b3676391d49d972d3c4628ec78f922b72680c69f1a01)) (q (ReplayFast.packedGroup 6 0x1b2424e8b508df73eb43cb8882874b187c4db81f121150a2e00886f30c1e0a2c5698acb118a39ac378881307ce222c5af86430f8e0ca451186fb082e4c4c14787bf10aa1b9c1d28acf19fa00d237dc011116e22ec42b856120160e14718428b8de60f9c194828b0df62314324888f0f8e1bc44098a2309da2eac45b908721e237725d5c32907ce204c51180110c1e105c3fc931317a2141c27e828f074a21542b14a238f821ef414788551abe0eea37dc60f07ce2b7c37d82211f511bee1f38a23111e194c32a89b913f200444ba832911ca1bec76d86cd10a618744db8b6d852e1e9a37dc9b907ce288c44786530caa25d447288fd11d224bc651864f0c1e2b7c4fc83290f1a0e145c38353043217144db909b0df5288e3078adf1e3229c437987c70de2204c4c7c789229d220e7b683c085170044307897507ce0ca4735888b215e2f242948f170caa26e447289b913f20e147b29119051521e62c18b9c8c1f183c8ac80668df7355c4294601859646147d143a590f222d2033c06706061bec1d283e71102218c35c888f0f8e1bc45d78813116e105c0eb9313051e1efc3e086ed0ac21804286852b243921e645b841703ae4c4c21e828f0ac21f023bccc7500450e961d286fb8022183e0338302874b288c033887107ce0ca418188630c1e2f1c537877907024d641a983a51baa3422326cb6d131d183e51188810c1e182c35c460f87ce019c181888f0f8e183c3bc93590e460dfc846460f97560f9c447806714460c0c379897506521b2436f86e30dca1b84056860f0df62edc5c38213110621e44298583113e40844f88a6d15861934987460f8c1e182444f88529757019c1818863178d288e0338a2290f330f47d68ae519fe2bba37dc3451ae240c2033c06707ce1bec43c8ad9175632641c08a710f0e3e246de4bab843e31d453848799756019a37dc067118231d460c41cb80fe05aa033c3e700ce008c37d81cb10f219649a2487995b2327c1d2939883971bcc033802307ce22040e586e710f2230465d41cb80ce008c3b686f310ca072c460887990ca3d04477837f214d072e1f38881075639ac65d87c71022072a37dc0670046219444e83e711020eac6498e6b0f8e1bec3798cbb0dce20443b681cb83961efa37dc3e71cd61f1c0118aaf0ece1b7c391821319320dfc64f406790f222741f388810d722f744478cb31182324c4fc89b90afa1bec56c86df00cd21e644e887917bb220435c8cc290f321e45ee8bf115592f762be8f630d92019e1f3857d0c9e2f74033934297bb0f9c44787c70ef22f7243cc3e71102366c4e08ab114022b3c7258879111e1bee3e487d30faa25d41f383291ec642b436786fb1eda4aec6048dc89b3722741f383290d96214c08c8d9b15563eac49186709987330c6594fab843e1d7c7de83569b3715f46908c93196526563738d8c92eb25d4512899514823eac5c38c751432087c51a87791b363e245148a15138e45645244fab934e0e0c50a499587ce0ca44ca80d51f5527564628a30932b0f9c4ea899514593e5e3b8914e93ab25d451283e70c2a16442f688bf1116190c2e58a31117e3d0c2ff868b145126565e58a3092eb0f9c1948fb5111e32cc7db8a41117e17b42be8fc9146a3e5c51a857d10a6275403d807900ee015c4ca805300aa1d945c08c3d173a1b5c7ed87d7119e25d27cbcfb714820ca47da8cb3117e17b42be88530d920f9c44787c70e4212047cb4fb79f6e28b42be8a3100c6269c50a4fb79f6a32cc30a85ed118228c27dac65914613eae1c283529f530e1464c4fa38df641ca7cbccb30b5a22fc2be85ec9f2300444fa4f8788be3f9a796c6551115152e55c8b010c9e29244e88a1124120f2a235c4610c42411c28c846b0a96122c79684ac9dd712447754f819d8602320a9d0a30cd6054a7b5c30314fa0e3c57f4f5186062bfa717c3491c5d3d3669e9392969305f45a44f4990be2c0c2cd4f3784920de279ac86d12e13c7e08483789e1b181c27184eb0972049a759cb13176a0754090406981ea17fc034904f0b9a3ac4028808d00ea12c47594effa2e646aa744ce8903b13bd681e843d0c712cde3b4812691c32cdc8a888e0966f2cdc449497f92fe3bce4458b009dd303bc2e64ecb80421bbc2b142db85b6069c03a49878dc21c8c4c387209417285c04b900a930f280c24d84910ac50e763708fdf0fc62354390900b0936124404b8a170ac50c0e181839d152622345718399134e35345058a651592008c088899b15ad0e7600c8987134e35343058a6515922ae47158c9686070c0c305839d1526261e3c2898686073b2c1ce8a9315c62ae4011830300322c044d3806314c93b3e1a088609d973f4c4d38865073a2a4c5718a65003235ec5808ab9113e018a1cec88d07393b1e7a48d2c873b35341ce4eb38a6a138a1cec39915da2bd4365871515c60e6455c889f00460e744298cc11a3a0fd43084b0581f62c120e7c1cf1d290d7619c86ef06ba02341b445638f7e1f0c2b1850c818f025c049843d018d393604683648fd71fac5894dff87324d626d8c6e90dd602326c6c8110f7d335637988711df61d741438af4969b2d346b1863b0c7e158400b4b4d82fa2d32600c3ed20b642d2582c411047630042e68365092e34b2208c36708220daa2e2c0e900124ce2208c85d160a34b202dcdff0822) (ReplayFast.packedGroup 6 0xf4c923821f095e08441f08421048e22ac4328f65148112be02a805700ee01e403d80530ede0f4c9238859095e22aa108c05500ae01dc03c807b00a60f4c9238a1d042212be1238421843e028404e838104d908463b7881107820e945228a1d0dce22ac2de821110ae219443487bf16ea290452487c70fbe3a147698477117e221c0ba80050c862d3451043c18dce09a450183c1048a0b746c643d38fb626521e0c26914061dbc1db871f13290e963b786e710221f743de88410a560d5e5ca8e9e8587123c2e6428b81f62892125c09f01aa03ec0998a14842b2c04920939c83331b840cc41fb9a5a131a0f8d0590496309c2a984aa83971b9c7f441bb87a61b020b5c50902d6369c00b4181872a31120b5c6ed0dde05fc42e87bb0a0605968af83dc81af428c77a400791c21e6a002c881068a183c012920f02ca09a4012860f000a2bfc06b802b12ea0f9c440832915c648245e58e6b11160b2c29488d70c02243c42980bf000e00240f888ec82cf42cc57a4165804a183c4409209004a00143078aff07ce0d1444592451f8102fe1f3888b01ae4c4c61f81f10c3e001a002c0250c1e2204904800480fb0e842574005800a035c1f3888b00fa107498981f1017e09a4012860f11020d1490740bf9cd60f9c445852901ae0b2c015897511ca183c50483290c020594003885280fb183c32f8ade800b0f9c45f888b000a0e147e04005917e39ac1f3888b0a52035c165802b12ea0ca446b88e511d2243c48e892f183209a43008853000a072c003800903e20eec1e0842102d5001e06b8e6b05960f9c445852912ea00ac474892f11ca247446b890f0652089467592bb017e05ac03f81bb02cd0016002807d000e27e41128bcb19d606020e5c0d71cd60b2c1f3888b0a5200ac4ba81651b0d065606585fc81af009430780d71102482206bc32907ce0d5c0148c9912ea39ac4458529032a035c37981cb042a235c88d890f11fe0a2c1c888530f2e0eec1e081bb016207ec0b5428b92ea0f9c4458e6b0a520ca41ab802901ae1bcc0ca82152236072c012860f15fe214c20e8797262508561f38c99070a183c1948f59004a107457f41cb86520f9c1ab888b032a39ac64c89750b4e02d40e582c31eb20f040dd861f02d6243447e8214839702d42d381950a5200a446b88ff0429035e19483e706ae222c0ca80291932035c2d380b5039608561c180e883970f9c4458e6b0a5200944ba832911f223fc48488d7215e0b0c7ac8aed0782108430f816a81af0ca41f3835711160654735852900523264307897510a6072c1c880d714122ba46ab91f083970ca473586f10f1a0f9c1ab8c990c1e0d140e5928115d107ee04c80e883970f9c44581951cd614a40148975065242bc85688d711d2243c47f892f0b8a4aec3278ccb07ce222c73583290b4e0374429816b03764c4c61f81cb03f505961f3888b0caa39ac294897506520e940b24167857e4c4a0b2c60110a5058e3658abe820728244e48b1081bf1b8459740258022183c1f383290516058c56f8ad910f2059c0128add0dc2204c51187bf051e0eec20b8bb7256900960b383e70652183c0b18adf02ca29c41c78353170e08547cc888311020a2c56c8879137227e40088b5112ea3eb43cf888f0f9e1bec7b68853211615e42be85830b161e6455686dd004a189406f867f14b236dc081479f937227e44ba83290ca619544728fb1074a18a65ce8ada82cf058c0b28a710c1e2b7c1c78b87042a3e641458ad9137227e4008888316a222044ba83e706521f1c3ed8c37111e3b6c0c386531f5a23947b683a5077a422c5ce8853082e23243cf91830cfe18a20b2c60f02c62b7c1458ad9137227e4008888316a225d41f383290efa0c8c4c48417086210bc9898c3f261205940b383850a822cd45c387c70fb607c44478edb1f5a16624c4c8810c1e0a2c0b18ad915be21e400883e706520d141c2835301aa26243e3888f0c861ae45afc49d17d6173a4c4c3230efa453c59a8b5f10424c2455686a916ad21e61f382131f51058e307801111062d4414583e7068a23143248ae9111e1f1c43c816315ee1b8440987bf14060a563be914e82c70f9c307801111062d44324888f118a0ca43e787d1193e183c008888316a20ca42a08163082e2f720b1c60f139228244ba9313187e0a540b18df090f30f9c307801111062d44324888f0f8e0a2c4628ae9139228244ba832917562bdc3e78c9f0a8221e420b9313187e0a540b18165131121e640f88bb0d5a3ec4562887915e1327e3fc8bdd97f6327c5788bdd1171327e5fd8af1193e208478a88791589327e5fd8af1116e2f7643c8ddc97570f9c307801111062d44324888f0f8e0a2c4628ae90dc22eac40992b50f7a2ede2b0900b0e4d2d7e3be901896a32b4c4628aca91070a2c008860f07ce22041948e6b11161f1c32186b91d6a3c5c4418b51070a2e1c1098fb1159e2e742bc901296a300444418acb1cee183c1f3888b1e2e0a2c75a88810d722b445af83850dc226d41f3888b1cd614a43e3897506522e1c1a98b51059602d424f84971946158c48492c096bf0a2c00883e71116220c5658e77136a183c78b8e6b0a5225d41948853070a300488d48838022183c1f3888b1e2e0a2c75a88810d720e141f38bc9137227e444586551cd614a44ba8329170e0b2c47283a510a6)))) (q (q (q (ReplayFast.packedGroup 6 0xb5603b807900aa01ec029805717020b54514886b1492216442b89bb147a1afc522915714624aac5ef867f1fee28b235fc6bf14610b5643885d310de227416a85ec8e3f21b451490cd00c628643bb8421008a285237dc3fb10b202a463888948d7f215403d807900ee015c0298055118a3d0c33f828b145221b4435929117022924324865913762dc45168a25147a1ff4938460f8f06408a2e2c8c31461011e0b98074806301ec03c807700ae014c02a8031149217b4435886914522e042108a150b8a011a16aca310d024aaa023ca2910aa018c50c860f146a1df43908481008e291416a8a250c9e345a307ca290b0601dc03c805500f6014c02b8b810d96183c1b788528c1f266c51845c58b06018c50c85c5064e010c50e45c59e7a28d403d807900ee015c02980550fb62e7492c450f9e7a491a210c105013a027c210403190b2215c438809f014628c446186c5252219fc14586851146190c5148a2d10da049c31d81770c7200c4986933c8063215c31c863b02ee05f442a80631432143c51a8031269e08dc97a450f89da01ec03c807700ae014c02a8c6b02d629145b792588423084450a4373918a291419ec7ed11250a8e04f80a30d8e1afc46186810bd90a2e340868b0bd904160828385143909b62058b1d188d0416050838b1429028603180431431018e0828a4100ee01e402a807b00a6015c0318b810ec2028404e838904a209ca120c107115d0416082861e84233e3c5124105820a287403b807900aa01ec029805700c62e044d38d4d142a0e0465a8a28820b027c05187851a9a37fc5188a2914921a2c46086c480c7041450e826d00aa01ec02b807900a601dc108925904d2018c520828b248e0cdc52286fb04060902145c10500c62904136885910ba09a43b2828b04063e7c11e871f05ae43ac261884a8517041450e826d0df631b45228491068212ba082c33d020a0cf4134828b13aa0a8a145c33d072e09a414582a39aba2912145c373067a084413682a3064a015403d805700f2014c03b92591fe2084c2878fb1248e3b3412586cd0e0e33ac42983e10b4a0a2c1b5450f80f601e403b805700a601543e3888907c20dac07d80f7144a30dc92386cd140e214a1e0c48f0b8d0cf650a826d054609a43b7885910ba027404f833d084228a21b9c26d04d21d6c76342a387120a8c520426d80aa015c03b807900f6014c136924700c629043b1933506e6291402a805700ee01e403d805304da491c0318a410ec60f041098ff118d6102c1bf839318b2285407d80f7074d0dce02a805700ee01e403d805304da491c0318a410ec60f0410982110e8e4962031ca31003229146a68fcb203628a450a8a250af6018c4468a1c85470dfc43e8387142909b61e086df042609a4050809d06e636241518a410b8a21a44368a491452143c1c4826d048e31fc3fe8967114a229c58a90db0cfe105c5108a2d02fa4e0a2e2c26907820dcc3b486df1dca1d5440e866885471da436f886505461d54049866886e712e451486df06e621944348a411492183c955850f917e3b8c5224373897228a43b483c10dbe09a41b98a41003222345188a450a1e1d447ce81ff0e3e130c4e5823c8a1f1ff440c89e714910dce36f83730ff629144ea8373206e30dc36f849d097228a425984a30ed20f04134850f149217b4085858303fe3e7c07880f50b9e067c2f0810701a5143e518868b1e850dce10884b3096e1b7c1e08d890a1e1da41348a2506e629143f687210902130c2e2879700ea0b5c4254797897228a425b84a300de08f45c881ff021629248238d170cfe1a543219203145917163f68fa511290dce25c8a290af61b7c1e08d890966128c10980a1013a0dcc50e823b046601d4078879704da178412381070b891e5e1bf8f088b8b12e451484b30dbe287c08587fd12ce29240b688bf21b6034c2ce8a2c86e712e4514857b09461b7c1e08213014202741c7826d0bc2091c50f810b0ffa29241b98b708783015403d805700f2014c03b821124b20f0450e85c514821e5c5228337146a17145208797148a1d947d88c6d0f8e127451289d51f6a221a3cbc3c1143a171452086fb871e015403d805700f2014c03b8d2f248e087c3b18ff08b8b171430fc019148917161e08a1d0b8a28c4300901b1449180632c92908b8b28c44608a49029a12be0028a2087830f044468a40820b041452043c1895e29144ea805500ae01dc03c807b00a618049238211095e29141e0925919d60f841b180d50b8918061e080d5013a027c36f876518be0dfc5bd813901ee28522e2c09d013e0dfc2e244af8782035404e809f095e102c1b185c5872e1712257c37f08160d8a1e0c3c1095e08441b483e111121f1c7d886f0895f27541e0cce71489092e37888868423028404e876f04220f044468a41095e2164434886d149228a41c48ff10426204413982470b7a128c300824b144a411c307c68b1461180692892d11365171609c8a14895f1dbc10883c1111a290437380a1013a20443a88247071209ca1e0c4af07822902257c76f04221b9c134809d013e1d8c51a87db1d8e36240e58199235a28a450a83930843044409b43c1911a08461e082111f2628d2108c211143a09a4379842110ca29043b1838f20cd10863b786e704d222ac06082d2842328743b7807b00f201dc02b805300aa) (ReplayFast.packedGroup 6 0x2792187c2a3070a0e2417ec9e500862782151c2fd0546278217ec03f007a37f44fe803b18aa0a2c4f242a38ec200f401c803f04e61cfc613873d061e28144fe87fd11e50a2e1ca82d50efa08e48b387ef1d19096e2ff9034838703540e14211871a27920b5c21102d5090601888c10c92395444586210c460b3428e818b223508b617e8d16842300ec01f8011142227e434585e2838704d44ee416b93ea160c83241398dca1b8c77441058ed21b7c43684b918421d542708c6d03fe15742cd8bc481470cc44b140a1885e215c8cd409f8062349c0898e1b11520cd41b79068813b2a545528099153101ee69f8a8680f30ac4154817902de140403a40778fba00645c58a8f112a006403c807715d101e63708ee280ef01dc00c8b99156a31ac031857d07f63d8c551407780321b2c3668af1074a2bda031c01915a5015e45c88b5086a207c43940558cc23caa026c11106f20dec42881c31a15009e018802720aa0132029c031004e00e45964031806228a4029828a8063018c50c803112462902029c0311482187c0188a4100c628641d18787146223049ac8a488063018c50c807b00f201dc02b805300aa028c116924700621d6c3ae8a39013a1714524881910d22f3c5fd832322da2cfc2f3409d9462028c0318a1900aa015c03b807900f6014c116924700621d7451c825b020a027404f81391452166c43684b91e8619fc2f985fd0c0e0902018c031045a028c0318a190646028452485ed002228c44628211148a2894269826d0afa191450e8c950f12285469b8cdc81431714018c0a300c62864123810500aa015c03b807900f6014c0b5925905461c0c51c825b04ba12bc018841706ea0dec4548327020e19fc50e84210b3621b45b985fc8063018c50c80a3048e041402a805700ee01e403d805302d6496415187031472096c12e84af00620dd41928327119a28741fa8bf50142316a018c16b095e00c40318a1902d60c8c257850f148a0fec58e84528a1f028c0318a19048e015402b807700f201ec029822d248e05ac92c82a30e0628e412d825d095e374428787fd1036259c4528b6f0c3619fc276861923b228b2287c05500ae01dc03c807b00a608b49238dd10c86018c50c87710146096c12e850f145a28c409c8601145228945ff884302fe321a287c05500ae01dc03c807b00a608b49238bd314610a8e0b584af1492015402b807700f201ec029822d248e028c123814d085a2e048de87fd116e00c415144af80aa015c03b807900f6014c116924724b21b340518247020a2884197813f10a617b42be8a2517ee28c45e98a4482d7041402a805700ee01e403d8053045a491c0518247095e2e048de87fd02d6288409f8f1b149217b420b850f116d05ae02a805700ee01e403d8053045a491c08280a3048e12bc5c091bd0ffa40e40318a1902d6105c98f83751dde0c9c1fc8a1d19a2066c7d9416ba5e2291402a805700ee01e403d8053045a491c08280a3048e12bc5c091bd0ffa34a41338093012e40e429983e122be0fe41fa8b3311161f7c50e885b0c861f040b58327201628b47188099144914ce02a805700ee01e403d8053045a491c0518247095e2e048de87fd0d9640e41ed83d71876217442f832506821f1c3ef8e850fc21f1442984710cf2439450385cf144912be25780a3048e04142998a21027e3c6c52486bf882e2fea299c06314321dc419189b319ae204437380a304b60974223915f00ea28c409c8a2917fe45fc1a081730856079408f8e88895f21b4210ca29051704e4518422d80c62864518828b0842291409c8a29045a30dc3008a2505f717fc24e8beb1d6108b6518806314320c8c2108a450a660a2c09c8a290efa028c59a914f05f6212c66386bf0d8a12bc42a87490e4608b413346c590b6166c0ff87228d7f210c7e38a2d07c22f22257cc6318c2459c8af84af143914ce14581391452018c50c877d0146091c08287ef11a20bec42585330e5208b411c8f430b36099c50e867f0e9621b41938dd28843018c50c83738efa1fb48908de723850a2e0318a190efa2314522837306461fb48f191c2842323145fb8a4482730a2c7a140a3814628c42e285ed00c628644628a4504da2fdc03e8211143902fe5f5900e814704140318a19013a027c051807d142a02fc5228bf7144a28c409c86c701c6190c61a8a1c817f018c50c807d142a041404e809f264a018c50c807d142a02fc04f80a314621b1436384210cfe192432c8a29145a310451242d58f0608e41b1885d18a234b205fc07b00f201dc02b805300aa0b5438f8b81017e29242f6850f944221ac514858300220cbc0318a19173a214c51e86cb146a1e0c5ae839d143a009452240bf85aa288403b807900aa01ec02980570e3e2e042878871113a21bc05f8a25083a0cbc0828b151e361cc44298a310afa4a44516865918d6291205fc063143210743c4832f10b201ec03c807700ae014c02a85ff0c1e491c365832317ee214c52280bf162a26ec50e87fd147a131c3ef8e1e8a1f1714524886b1452215443885d310de288403b807900aa01ec0298057170222742f68583065e143c4ea8a448a1f01ec03c807700ae014c02a8ee30a1d0b5616a8417085a29242e286bf148a31ac5188a2d0d0a3d0a16ac0310e3e0a8e16a85c5149221ac51489d5148a02a451886430545)) (q (ReplayFast.packedGroup 6 0x2144438804302520d14453880705ee371c72d88f905d6039c29e85b0877b21c490484af08c20cbc26582e387c20fd44458aa482c321c490482e307c2459c1fa850302c212bc4458461065e2a920b0c643259a0cbc20e8d95077a19fc0b0863c85c721c490484cf05c62aa455684af0d16302c45492cd082e0ce45a48c6f196e0f64239817f0bd61234507448b970a151a171c4cf0a420b8c06a836506d60ce419d8d2d09ba1f6c5bb42e390e2482496f8e1b1c0630142bd85b1090214942458325065e4b345a482e30a7a2cdc1db42e385c6108c19a8017114e19fc28487fd16f211ca29ec03100720ccc19888f1161e028c2d584852721122e01880391c36380c602857b1bf234147c38dd911b22c3c4a3895509163fac3658533822641d2290c8712412132a267c8712412190c25784cb9a3a118601c80311a8237e42308abd15c226e470d8ea31116221c99491ca88c300c401c8df91a823f5c6ec88f1161e251c4828461136229b45638ce9099616047f181171e6d132e2d691011f0e149c2454461806200e46fc8d411fae37644a38d051d5615ec6028d170d161184290809f091512be5548aad156e39bc34583a4877731ac17e438d825231ac0188ac915722b8c4e88871241238ac5808d17111613e4994839b059a149c5958f4f12c206ea17ec12910e23c7417e838d07762b5c2a58475808610821ddc04302520eec210cb3d12260e9a1ddc03910e2046478e92090d7222a419a842507762b545638ab715c241fc34e8f83099e06245c243bb806200e41d28aad159626e477343a580720cd46a98caa83632a6454a81b115350e3643883e107ea102c90486b9111625fc5638c7721910bf61cb88710c1a03ec977803f03860d9c62c83e122ce482424c85cd0ba2216c321853d0a5e362446a8ef31b2a2a94378888885f340fc0a883cf0a8907760188c0503b90b0e5638d03156d062e1dd83c3031606e2151c4291c7a0be422641dd9fc244720e1c03f21a100ee1c4803a828b230c0a2416b845e03b201ecd2d10be183401e403b8086361401d8a7102d618343038a6b20da359c6968459067229a419289a1006219642d6910120be221c4458527059a11d20b5c0390062010c6c2803b14e22684094803f14d605ac53e801114de35747738a7a82d7010c19c8a6918163654536867f045100fe696885f007b03ec161403b8086361401f816b038600ec53d839706c608bc021891300ea1fcc44a403b8386010c0b58d8500760a8c375804314e629ac09481dd007a221c3788fe90bb641b416f8a68807b00f453542a3808629cc535812914ea44ec36581dd002229f4019803d007200c4539801114fa26844458887059a1f1c3788f0f0bb606bc53483eb1d490776018803914d626847738a6e8387010c6c2803f072e0d9407680d5008605ac6c2803f007629ac1cb836326662ddc0e18b2718d629c453d8da319f1070e3388a6f14d601ac2d78a7b0c8635220b5c0431b0a00fc1cb836306ca08cc11d80ed235a03463718d88807f00ec021840b14f60f84535888b007b1964538403b80860e5c30680fb21a231641f0916714f612644c885d0807300fc50482fd02d600e40e189f10076283401f8a09054628040e581dc807300c401c82a3140205ac4f88b130cfe070c4fe84b9007e282401d8a0d13f2231401e898d1caa27d400888431422029c44488a51152354c32e87fd024a2784068876310ea107488742719b6e005a108cd2d1c45070e01f8a09007216ec4f882a314021b7c3b4889081a327f401f8a090ec61fda01dcbf700730a8c500803913c200ec4fc89fd01a2070c4ee89ed007e282426581cb140a405c506838b071a167c4f240d1807e28240688a11118627e20e1c9ed0546280401c89e10236132a01dc03b01a2284401e8da913d200e44f081c3191208420e1c03913c20344508803f141200f401d8da9070a0e9201cc1c30eb600fc504876313fa108413489ed095e27741518a010dbe362401c803b099604d4138886d097235b406a89e50eaa2074763866924a112be1518a0104d2070c3ad803f14121d8c4fe82eb0aba2792175c6df1d8e0baa210c03f07122822175cd8926fa46b20e1c03f14120e240e14271807200ec83841c3807200f413880d1142200ec6d48c5506f22794192821313d20fd401c803b06d242940e140d193f210844f882a314020bac06889fc85d727b401f8a090a6627841c485c513ca12bc00889f50afa00f401c803b0ec609c410985ad0b5e0de438280d5065e27a41758ccf1419171629989e10abb00fc504838f071914ce21089f113da00fc50482a3140200e401d853313ca046c4ee838520e114ce4fc82a3140214cc2408db313fa10844f8803f14121ddc8d18a05002227d42cf8bd3141914ce4f684af002241444fa411b8eee12e4303811a895f00444fa864513f1108621089ec85fb0e2c1c2838905fa2772210c5d3099500fe4fc842113e200ec01f85e313361a2c7c88a1088430a8c7e98a0085470a8c0b589f1084212bc4fe875f12462782257c16b13e23d84151442182d627c415189510d963d844fe42a3941205ac4f882a3142221ac21084af0a1f43ec0d944af82d627c41518a1110d622e2210c16b13e20a8c508886b006a1ab45ac430f90d6204c67e8035116d0a8e18789dd07160a8a1d2c9e91912) (ReplayFast.packedGroup 6 0x48242e9839702520e3488182c30626047400b842906361132189c1590bee03dc90c89ce85c70e5c35b85f103ce075c0ac844d01ee277a151c397054606cc21782e303d201d4189844e85c706cc217839708a10aae657823e854721ac30381d19b760f14155415d807e181c0ae81e903ce01d40e882a31b760aae25a8270854707a403a839703660c4c217844e83a306c4438920903ce01b401f85d30076010c1cb81290ede1dec190844f03a21adc00b82eb0852128c16141d18c0e12d417581d105ba44e20e8c36b139e04ec2fc415d807e181c1cb81d1096a13440ae815f023a03dc00b80750626115a0e8c1b1007e181c1cb887103a248246dd84550365074603681b1007e32e4303839703a208a41b191ad05ae115a0e8c397025219fc09381b3085e1142093c87108a2105c454854b15ad01b60d888710022482472d803f0c0e06c4438801124120aac0e89167024e0f2c2cb803b072e0ef41c683cf002e01b419288590bf2041c18d83cd089901b61cb82ab03a2459c01f8607036221c40089209024e0f2c1de838d079e005c15185971972108433f831b089a105c185806d0bf601d2036c01110e248240378d3d1b8601b431f8b2508fa45c445482e288430f2c8b38597072e0d948d6923123e50f3e3038cb90d4608a47a691ac877b00fc30381b110e2004490482ab03a2459c09383cb19720e5c0109103094213842ba83bc8797047435385f4877b005c18d8456877721c4904913f229602dc171c9251c5613e2093c011007e181c2e9803b00860e5c0948871094612e425881271a5a0e3488182c316920b8a0e8c2ab036221c4008920903a10e3607691ab02b10746039803f0b2e181c1cb88711cb615dc0e883f506722d2415182e31086138429c92f483a3010c01f859710e2396c0e882fd8c0e28ec25c89ef1ed21bac8d541d18aee21c472d8011007e181c2e9803b00860e5c09481d102b20bf427084a309623bfc16142fd80e234cc01f85970a5a14e431f41d18aee21c472d85970022181c2e9812905fa0b0c25184e10a5a14e40e842fd80e601c461b8d890936058439442c3806200e489f8d7305860cbc58a8d95083a02dc6a0855500123d4a161ca9f153a256453440b7806200e41978b151b2a10741df8df91a8215547a98085017602dc49788531c1a0f0c160879c855706c44388011241200fc021839703d2079c72d82ab0586128c25c84b1096a34b400b831b05fa052c0769103227e35cc1c685771e1a14ec78788451ad2452a1c6d16700ea08bc1b142fd807e12c4696839723f6079c01f84b5002e0c6c2588d2d10e2396c15581e90b2e181c02183970aee0bf41c6867f0bee050c786852d0a7248121c6c36500220f8442588d10f8e1ff4452888916010bf625a8017063612c4696859710aa17bc6c48a131a26478c31d42c38022482472d82ab03ce181c161831b05fa15dc41c84e085fb07a42cb860719720e5c8b3867d00ea0bf41b58c8f045e17e40a18d3323563c0c27342fd8b2e181c0a5813b09ce17e442a937d16160742175c607045217d409d83648557079c2cb82e305560b0e42180170aea0b0a155c33907ea0e5c2148d631c7a0a8415782ab26ce0d940bf8577029634e48d742e386720fd425884b5002e10a46b18e3d055605fa161c5970c0e4a0c2fa8127028613a20d8cc6b081600fc65c847482c3081407686e3047d00fe0218161002200fc0d8840b084106c601d8161007e0044021839702520d1407f86b903860b8c1618417085e10c400b82eb15322a6c54b868103610bae01c80310a8204641978f1b06ee091c866902d21ce054408982fd1bb2257c175836780be0d3e0c881ba85d700c401c8dd911f22e1407386c10b5e0baa17ec24d04aa29d2161c031007204a400882e307c21ae4228844f03b6079c18d8017103e22ec33f81b105861b045568acb13720f2a0e1c011072e0fd419c8be1085a070c74781e703063a5417cc0ed06c90bae555868115590b8e35c809d11163974161c03100721ae408c8ad514f62b1c4e68ab705f22b8207fc161007603fa0e1c3f51bd103fe01f801100860e5c35c8ca90386309417188c90ede3b1c07f80d50ad60d9c50981ff021503fe16188c501fd0b8e0188039030a2d3c36583ff0ffa32b431a832519920fd421688b707ae4ccc4e741c3806200e4021818519521ae41cb877b05d6232461282e315aa0b0c1e781c285c700c401c8ca90d7221c45a888c5079e03fc0e1ccc901aa0fd41a7418594f62314538403f872e183407d92ef007e0d9c0e18c5922ce12642e685d110b615e407a91330a5e45cc0ff88d5030a3324085832f22dd061607d83970c1a00fc62c81c322ce12642e680f522e61744899885b06ce4bbc29788d50c8615e41f08185065e0b8a0c2c85311164d020b0c2fd02c218340c2840703850586018803905fa00ec0218397025221c41c683bb241205841de92df19f6380c2308df918ca12bc5568ab70d1633c432f865d100a0bdc24544af806200e46fc8e031a0a386c2bd8c050db61b4c46c88f112aa14cc467446199f64b7c438920910a21a742578aad08c22b82257c8510d1632f46114461806200e4199833110a2380c0948345180a1964331846108460dbc6ec8b0f0bc223e407385aa88e700c401c83330662213c1ff8b5b0f51118601880390666))) (q (q (ReplayFast.packedGroup 6 0xc488744d180623382267c03100724002265c039171d12be01c8b1a894300c401c88f6891b00c401c84ee891700c401c91ba88ff00e46ab42f7807200c417b447d807200c42a4447580624472236c0312211119e01c80311b01118601880391d71115e01c80311e4d115601c89b6886f00e40188c56884300e40188b1e87a300c461943cf806242aa1e5c0391fc50f1601c8f5e877b00c401c8f7c877700e40188fdc871b00e40188c1e862700c43324305807200c465842fd80722e1217cc0390062119a175c0391ab10b8e01c80311ea5003e01c800e85a300e446942c38072232a148c03100720a42155c039119d0a8e01c8b2884e300e40188b0e845f00e401888f0840b00c401c8dd883db00e401888d883a300e401888e6810b00e40188084839b00c446b41b1806223a2030c03100c106b601888e482bb00c459541598062328a0aac0391941052e018803911c5050e0188b54827b2194305802282772194011860b0286218c42c8857027a052c174861122be04ec2e58b4d200e1e147c4413b82762194011860b028604f4431814b05d218448af8859169232dc214801710aa31cc236414b90ca1de20a1c8570cce304209ec8651662008a09dc8650046182c64289a70f0a2194011860b1bbe01bc039886310b20c84676805105d218448af8b4903d64e0400b857516422122090c7850732218c181885910aa36249be916700ea22a43da81a11c7504161fa899281ef28cc2978eca81a3160c34a8d0a8187100485f83a6815f0cbc551409da4ee2bd2036c7c50ac214c2017c02f007743e40d9402f979e007443684b900da0c14696802f0eee2c242fe8f57072a1ddc25c8967024a3fe48cf8017234a15d473f8f4504f214b4272402f803a21c4589802f00763cd2017c86d00da0c146968b13003a21c44f581211eae166c04e86e70dbe030c057802f19ce49441e88f3909f63dc2017c86d00da0c14696801d13d63d5c04e86df015e2c4c09080c30dce21c411f807300de034401783d081a32c4c436806d060a01cc00e81210b3627ac79c8f710c7648b42ab907b1a7902be1fa83dd26660da204ec01d00da048443684b902a901b643684b900da17f43b780a1013a3b1c43040a18dd21bac08f409d897221b403685fd038e1ec45f9406d803a21c4589803a807f00fc58a8a9a807f360c58a8a988077166c42d8b390b2e217c43684b90ede072c3aa89a303fe0f442058c3524361d1200ec03f0c0e32e401d804310e206c40368675003a0f848b383f50812145404e86f309360414050920911920c3c43585770ef630dc6c484e10a7e144c63d40a180721ae44458ad5139a2adc5708aa515e63e0c2be832f187a214c2d680d10dae02bc7b3409d87c2181c4388577013a12e43b781cb05fa138442d84810e823fe490487fd12ce04742fa867f114a3bec8f7409d8d7203dc445809d15aa2adc5798aeb065e028207bc871241223245a78cc9061e376c07b8579198103de438920911922d3c0c2825110d644fc30380f70b7e17e207bccc9065e23240c2825113010346445837914f6094457940a18afa3cf200ec03f072e028400e84b1027500761cb80a1139e0dac00e80f7007e181c2fc813d01a204ee696836281a31234271852b08fe0d8a050c0f700e6010c1cb80a1047e0344093cd2d05f10286109801d01ee00fc65c81b100da174c01d8043072e04a419d8233040207fc10280a102763a4c09384a3096a052c4389209058643d435b4127a27e19fc303812910e2052c9048143024e15dc9ca4143890214ec29687c323b647bc38592ad114904ee19d80f700e201b40d8803f0c0e32e42e9803b00860e5c0948c8f028604ec0a5d06b0365050e0f3811d02b1028610282010466007401f8607014221ac0e840a1836221c4904833b03da007407b807100da00fc65c85d30076010c1cb81291d7a050c4368e9507ba052c16184a305d5007607b807100da06c401f8cb90ba600ec0218397025221c442d885710be166c1b182330402028400e81e705d63a5425184b907ba05ac90482c2803b0804038815d02d610c408e8993003a07620b5cbd104e105760ff820103da01c4438920902863a541ee814b097246420a5c5d302520eec22887df2315050e30385d3025204744c985f5094612e416140a18b3607fc100885f10ae216c2e981290286028409d81d708a104ee0f68e9507ba04ea0a1c59b03da217c42b885b0ba604a40f38e9507ba04ec050c0a1036504ee35b85610ad24a3c3e283ba81ef00fc1cb80f710be166c1b1822f235903de036803f0c0e0e5c0ae82a3027605ac07b81e70d6e3c4c0a1814b191e17e207bc16b027600fc03682a30c0e0e5c0d681590bf203dc42c89cf00ea0b5c168822f089a0e340eb8183039a1ada0d6c16b027600fc036815d054606c465c86750c0e010c1cb811d0d6e3c4c2ad8569027a13841b582e300ea0aac0d691030922032a171c39706d60b5c75d41cd87ba46e20b5c13b036221c401f806d02ba0a8c9048cb90c0e010c1cb822905d64a0c2fa811d06ca0d8c8d680f7027a084c16882dd04760b5c0e684e7227e11341ee8481161610dc92e91db23de1c2c912413b807e01b40ae82a30362181c01d8043072e128c25c84b1096a0b8c18981e900ea04ec2fb8c8f02d6273a09dc13b235608bc1b5431390e2) (ReplayFast.packedGroup 6 0x1e6617b81588a8701642a146dd88fe1c2a09cc1391db91aa60038c128d2f00449b68a631b5a18143058ac70d721a5c55b430180221b9c41187510e9e12dc259853105a70c0416946978f0a325c6ff8a9088e31b8c23887208d270cec58140578e3e006c02b889d19c63c722e0c007178e0ba202bc303000e19fc2e080ff00ad18a649482708ab30374072813c83331f840cc4185840a0a9a02bcadb15821a2c34083030022018a00dc01b00ae0c0c4608185000e2e9c8fb8abd1142269c3d68a58830b1e1400d40578036001c33f80570b822b0407fc8b916d622d202bc01b0cfe3d7400d867f000e015c308832f175e0044031868115ba160c314867f085e10c441680168037220433f829d0dba4824462801115961e6c2ac8bcf00360e1407f8a86803719fc6db81851192004456586930d2e160c4dc86a9256a1e643ce8add00360ccc198879fa6be0f42354c417085a1e7c1978cc8830b23243b087a9030a00d400b83230d511ea6464875b0ec2317419181848f3f30f4274479d8cfe1e64429479b8b062314440812913721e6c197832719922a1c5f0842d029a0fd462d88bb1192311c3fe83ff03091e6e1c588530f32105c5a34799a3064ad464888c882b70e5c95840ef81de46ac0ad4797962621b425c86a7145519ce3398c2a8f0f12746dc877990b604e23a5c38f13311d2642d85ca8e8b1e242bb84ea84cf099c81c88170f7d1cc625b8da08703087c193838106a1018e0318aab0e3f001c6bd45c59182351a031c87100c6353455d85a30d721c542e28a848e2b001c86e4711800e23ba382ca031b2d104e0f684128df70ce486a46c5812e024c21e46ad90d220b43fc88b88aa30b84626842d0ff215842b285508d4b214400d4679870e2d12338cff916262ed43b7881b181d156652b868114b113de5cf822e89cf15947ad447b80c2253223cc49d09ce13ac2ac847b08f23b7216bc2d709ed19964ab81588c7b03d42e74543840a150a30fc33b0fe1186e04685ca8c031b9c300461981f62c148b980f48c0320943e245fb8dd24cba16bc93f04e10aee03782bb05ae2dea2fcc0fd0462498c03a45f590b62c1c07a45f18dc2235439345ef8ef640620eac1d5190517b637186e501d9086e10d83ed1ec917ae11581808bcf065c18945db93fe2b922ecc85910ba12cc77245bb95ee0e1454645ab8f96036a2a5caff15da46f457a43a595fa33ac57443999e52395c30d4371910e417c153c7d10f9e056214ecadf158a475c340801115a50486790927b14f1040e11990a4814710b437d401b86e21782003c9a710ce006c0518a8307320064563886306062af4460800712de3c7443281030c160464554812102c62fe2081c8670036028c6428a828147006c4338a55157a001c4328ac115760d147c78aa90bb2182c081401b8032006c2dd85aa8037218c181801b0bb6182c05188c10a95028e14e8863074a0c9c18185ab0b062e74153885901462fc4308888b07c226aa051c29d074a0c9c2d5858300363cf405142a78bb60e9400d829d0b56160c193800710ae21543218edb0c92172c2e38a5901f23cf456c87db1a62127c2b180ef054e01d22edc1110b56160c4318867000e3c742ef43a58b56160c431800710ce3c746858865134e2972116c8c10749006e00380190d720a742d58583064e0d144318867060621943c289a7269a2fc4308801b173a3dec365822d192e2abc559827b0bab1f6c4c3422d800e006435c8a5314be08b452d45ab853a001c00c85ab0d722aac2e2cc97134e295a2d5c29d000e2194567860b0bb22b343658ced180e29ba14ec007053a2a141cc8715000e0a74555886710c63c744d38d2314ad0a762d58863000e219c78e83030b8a175414e88a48bab00642ddc9a70ba90a762e2800700320e64814860b0d72362c14e87fd0b8a0e64814860b10c6219442c885506c6176c2dd8e730f8e263c99987be8b7717141cc90290c16160c2dd8aac8bb71bc47399274853b17141cc878510c60c0c42c88551b124df48b38075053a114420b89ae8b8b00641cc90290c16269c2e285d595c2367453145c5800e218c4338f1d060623049bb8c928b7f0aac11745bb8c92218c00388671e3a215431084ed13b61ef22d5ca87134e3674527459985a2243a2aece211561058e0b18ac08ab7040458b44fb8c4618846ca84fa827b0a8c0ac413b840a0562081c867157e2a0c365886719da301c5364007827621940118103000e218c1818c75027a29ec4608a70827b2194011813b10c60c0c42b813d11822b6c2ec860b20522b641cc8e09150d04f643280230206001c57988570bb2182c2ad410390ca008c42b8019027a33b40818af314f617642adcc8515d63824548454b934e29621bdc111070e0dea081c13b10c60c0c4608865027a33b45388adb00463d543af80a38bb22b6201cc0390145027e01c809e806300c408145498062446a2a3c0311e9d151601c80311dcd004e01c8031002514f601c803118f914ee01c80310b3114ce01880391d4914b601880390d4914ae01c803120dd148601885d487ff00e401883fe8a2700e401890e0894b00e401884a489f700c443d44ef806200e438840db8062036a12fc03104bd12ee01c803109750ace018803905650526018814889d300c48e744e380723332270c031145d09d6018827489bb)) (q (ReplayFast.packedGroup 6 0x30dc0ff80d710b221a4904814702a63c740d083d906b205b47c641a1833e066c5af416d857219320a9c1470ed21b7c617810b186e07fc0a98b5f03422ff20a3c7690dbe30bc3f680d710d2216461b8b7d0216172c24e8db302ca3b74306860b11224c7463687c7082e051c5af80f309664cbc0b68dbf0a22075c757416da3723b4416d4147a412190c335877481af1da436f8c2f021630dc0b28edd0c1612743f68b7d0b961834448931d18da1f1c51f8317086612dc25984c9028e033c079816d01ae2d7c32181a50b72206490486b103b2105c3ba45b9943e09dc424431782161da424e8c6d0dbe30bc1ea8317106a3a62219c96722b507fe0d3913316bd042e3b486df02ca3b74306860b112212746368213185e1f1c3f68b7d186e1f6c2198233040207fc101810b0b720b6e16d85cf226642fa16dd00705b60f7230dc67f1e3a428c75745b9a41e482493792c506b110ce3b486df185e1f6c61b87ed02ca3b74306860b11221f1c24e8f9f1d8e03f42e786432266067c1b2837f0866482473d8887158e298c0888b01077e2a920b2c5b910ae2fac24e931d0ed231b430d8ebf143e381c501858f01ea217c10986df185e1f1c3f6881116fa30dc80d810b172219cc2e8860d2096483c1ac816f02c90d665518aa714fe2a945508a9714a22a6c4d483588ce7217c3e386432266067c907920907ba221c55245b990ae2fac24e931d0ed231b430d8ebf143e1b7c61785b9093a30dc41a80f917dd193644483e107ae27ea30dc49d01ea08cc63645cb8dca2f6a2e3c0f50b8e172c24c80f300e9176607a861a845b3a8411641fb864620444d984c70bb207ea0e4c323089e311c8a781c912cd0f263248e55079202e22b9cd2d18f10d0e37083428aa321a450f42eb9aa61af4443888b05d6148c23a443b8dce492221ac84d0d923292219c8691032287c6f782610d8a460a148c60d0f0d00561488af70aa22bc43fc8829002a10b4551842f082e01dc57e84330d921b2c57487db0f7e1ef41478a170ac2155c98980ff23fa273c547443380221fe41488af719fa10ca148c7f917a20a44008843395a62b142c1842d1a3d0a463c686c920821b4c57886ad10d21d94326401588760f84008842d0ff20a4457b8829002a2bf478b8d7d0aea211a00acb95081a005427e8f1085231fe45e8801115a62b142c1829d087610b40578aa30ff2207c1488b950fe615ca148c3e115a6105c4e48afd1e2e0a421e3c4350866005c40f87dd0ce62d642b083c70f8119ce3ee88550f7e0f1e1e38894818721ac5e88df5002e06cc8f3403788020ce41d380c32436067c10080368bab2ad42e0c57d173916ce29385488a6b14d4329864f135a057229ac9b5155619840ae435991860e444448cf106b20fb44038805060e12ba298c3a11c9113162988535098a225229ac4c5003240943fe889d08162e541fd8dcf0a6a4c844238dc7064645aa298c5b30ffe14c22d9d32d0032409444e85b3041e17045ca807511361f1c3f692ad23b643f44898a8a8b830064812889d0fe6226c20583fb1b9e4c848b58dc68b670c8c1d087b916ca2e52298c7fd0a62083c19183a10f722e543f9898e8a630064812889d1b8e230c13485310fe6226c20583fb1b9e3064990453184d24cb45ca807511361f1c3f692ad23b643f44898a8c898b22746158dc70cde006481286730fda4ab426287ff159e1a1446181a522661fd46ca9321088647fc1cf44c595661184568444b8bfe42a2222ca751c8a29da1d1c23720310c1e32e87cf014d0c063998f0685a32a340718a5e84cb1bac37480ed0ad5007e00f91aa84c7242c0b4418984c6099418383091a51039e07382d111fd019e01680290b65008e03392b90045019e6a6806726da008a033c0570312019c6918a8280cf0624011801100c63e3c03341898312008c0038a5d06021e2c19183a318ba03fc01a88c708790c06527818914ba008c00880630afa43cc52d83010da6175452f43018022018c2be8d43149d06263b6844503123a447e585a300460044031830119a605341bf86111ab6112c52d8d0f149d112e2be8bb310ee3302222c0230ee637fa0c4c88d0dbe1d9c7488023000e2ec440c84c4819b02c40c48168804711142d185310046353435880670e221e1418180630d0a230432c8007174e269c1748611114a22a43fe84171b6a0c8418d80a701321f1c1f08841019a15dc2ba844b224e005a066c8c1014e092c3e38e43108215dc2ba8075002e05bc0ec83d902460332222c0670a621e1418185a30046018c46080070d522e9c2e087a90c221a144608659114a22a43fe84171b6a0c8418d84451cb2276c9ae88408a6335343bf87730e22019c18188c10b461964003888d05d218442f4853119ae092a298c4a3096e12cc3f087c70de2209c455881104c21b9c10385308fc323048018e628eff1dcc38880670606230400386df0d5222346a68057114a1ff4262c74f0ea213147ce42d585aa36cc24d91668bab00443bf85d48603001c748830080cf353403385a3004634843c28007134e2e9c9a6406780ce018c3c28007134e2e9c5ab806a80cf168c2f4888d0c22019c54347a9800e2ef23cec0190d2f1a5c38f879d156e269c5318fd3158e4784691479d8f0a001c3ce8ba715211e7638f80230d722adc031857d192a4dd23cdc17907b1) (ReplayFast.packedGroup 6 0x2d440d9807904d20e54644823915320cbc82f803f18ca06c448f8227040e1b6c1218297023207f420882530462385c5674207a0be00fc0ac832f09c6081a03cc06315a62b2c17c8b51036600bc55d89b514de0074458807904860a3c54c832f18ca081a03cc85102320de406b8078851f00bc0318ad3003a22c452b8a6f05f22aec565815109be342c7608f1d085a1bec14782d3058e31945ce909d09ee12b2163c4a300c62b4c4da833308e61ff463f879f159d081e0a8905f007e12ea0e0c7d1059222220d9c65d0381068e161848a807f1f448fa402f80c606cc56a8b51005e068c1a2816b15ae081c163886d0dbe1d940318ad307aa1ff440d881d0eaa00fc1fa86a920110b1e1a2802f03662b541038acf0516322c53742079596018c5a88e6f060e1e344da8acd049633ac3a3865f0592056426e82f7162905ae435850f10d6441c0b541b39596018c56982c7014b230c1038ad710d606cc05242c78f1a00dc54c832f058e15e44298b3d093d0b1e017806315a61e3401b8a99034609b4537838906760b1c64583bf159e041c43685fc858f2b5c17f886b16b23784163433b8cfe365456b82ff03650b5659e8ad4805f068c3c68acb00c62b4c3ad81f310da0cec56a802f15ae0b54537860b0ec62aac5668fb907aa1b7c3e387550e8643aa16ac78d034607cc436833b15aa018c5a8839505aa2b341258ceb0d720f845b4867086c3018c00e8ad2867707cc01b8a990676206456b841d06c10cee0f9875b00c62b4c1ea85bd06762b3412e876314dd0d860318ad31596230c3fe88a6867716f43a786eb0b3e098201bc0a917ee00da17fc09315ae21ac21782fe8347068c56b83b106c2128c1d98a4706750ece0f9886d103a287c3b38acc867712e456741a38762024c435842f03460bfe19d82ff116d068e1d8842f094612e456781f30da6135439a82510ffa0c6c537898f072a252429b81a28763128c25a84b9159e07cc3698a470e6a2b5c3fe83b1006a22ea1b0c4b9048e128c56781f309a90cee2058ea91869081e565806315a6230c56b886b21f507ce0318ad3159e1d743b0819d87662b3207fc40b1d3d03de2cd82b1193502965e780ff159d01b64c58acc804b2e6456a80f700da06745668025085a2a62012c2f900c62b4c07b806d082e081c56786ef004a0cbc542927906ee0cec1198a6f014a07cc458419d85f2018c56980f700da105c1038acf0dde1b2c0ce8a99004a2a1419d80a515760cbc31a837714de22c411581f2833b03dc216806c81ef01b420b819d040e2b3c3778acb00c62b4c4da8ad701ee0ac45fb8ad516e231bc60687fd0d223bbc3df81870f8e1f6c4448acd0eba14cc1648b82841b2b2c6118aba81ef081c567819d00da105c56b8a99041a2b3431e806315a62b2c4da88a90d221a3c82f808a80db06741038acf1596018c56989b501ee2b345fb8ad500da2b5c2f28361150a158c54c92171cda417c299456385621bea1b0c06315a62b2c2f289b5215e001473b8a990a661a44637406d80da4ad20cec06316a22e6456a40f780da4ad4377802100c62b4c1068a990562390c82683e1033a1f942b180f700e60d8477b8a8504263d92106cad7041a18f65fb8ad4841b018c5698207159e1bbc0028a850fb61aec9638a6e8117485c299406d9596018c569806d0116230c4098ad6811701b43fe867f1026229456b406d840e2b3c37780211a5201b454c8201041a022c5cc863d00c62b545a8867f10d63dd231ec06315aa2d4417c8a99157618f43de85610a1a0cbc80586ad0e4e21045668789195a29ba31ec7c715322b544448e6b07c22a141b18397072a295c7628a6e81171bbc010806d041a22dc04586b0840f18f4626863d104621a43778021040e0b8431ec72b0dde1e340108acb00c62b4c56b88c30c7a105c4548f1d209621b476785c7153118f656b872b0f1a171c54c88111a51171e197841d05f2018c5698acb1186365434882ad9bf21232103c06d03ae081c94782ac893f1b345664361a03e127c393823306c218f21e0c0f50782171a1d1c7830745176607a83c10bb11d9e0318ad30ec61d74537919f159d158e99b85628e670c2c0eb8569002d1c461df8c530212050a2a6c3271bf113f645382ed0a9901e61288ace808f0abc1548079002e13f476880468ccb018c50d8ad28a9b1e8c3d286d90a36153433284f48d5b14dc4bb46a988521eaa339c0051531193655d8a5711623904685460b80c62b4c3b08763159e16e606b8acc8a6b0c8c1ca844e8a2305cc1ec44c98fa60572219c39505a90ece1458a6e86b322044da8acb0d720baa19fc0f51782176217cc06315a60be41c48a6e85f3018c56982f900860e2c52b43178d9600cc29942f9950a018c1c28ad285b7254c19883748573064c26e41ff8a4605720d0c6d705550596567806315a62b5c45f832702ca05b61f6905b06a105960318ad315ae22fc1938df91436332c2d189b502ca094c0b682710a6a3f6c17c416d80c62b4c56b88bf02d905964da806315a62b5c45f83271bf2286c6658c5502ca05b62f28aca82cb22fc2d1820504e207440ac8535120e3a8c4438fdb0a4e370408b4153959a00445764147917e1a74751813a82170cfc1d940d78ed21b7c61787db0216172c24e8db30ed21b7c0b28edd0c1a182c4488c6d04264c7461787c70fda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c4dd92f115a101e601b8ad500f2056c054c4d307f60e9c0548e9f163a110c1cf41f3806e2b540ad8abb00f22aac0178a8525e22b4436984d881470fec21680a3117222dc6928fc7106e39920c8c7370e7a1b54255415b805e2a1454c832903222b3436580790b6e018c5698acb00f22aac0ad8ad103222b34365875d153200dc56a802f150a174c052830f15ae0ba47b1841f1cda17942bf81ed12aa1f742558d11131d056e03c878d032200bc5428a9906521cac8b7806315a62b2c0c88acd0eba00bc5428a9906520464052815b03e502965658063014a2b4a0f9c16b15ad06460178a8515320ca401b8ad500c62b4c56580790322230c56b833d0fda05ac44a8119172a2d8429c85f1173a2b420c8c19100f22a6401b8ad503fe07cc56841ff8fc62eb45ca8b61093617c20f9c02f150a0ca4369885302d604620c8c079006e2b540178a990e560ba43c1839d0fda0c8c269898f106230b41858b9500ea387444d415b8ffe1b4c42987351c8a107c73685e509ee418203cc63d006f00bc542867300c62d44569802f150a2b2c4da807915ae39dc2f28037159a42bc7378532806f00dc555806316a201e40ad8ad70ef612741db904f15a23c74722415b80f22b5c565864302b61a3c34880371556018c5a88ad3005e2a144da8e77110e222c3e383ed0a662b340e08205054e2b443708db882b701e40178a8515ae018c5a88acb1cde018c5a88acb136a354c443888b0bca0cd435e83ed03fe09c203cc06316a20be40178a85159626d40b58abb064e01e473b81f30322056c0948643110e222c36086bd07da06d4291854683e7161c2c286890d1a175c0a18c5482b701e4426857905f205ac01b8aab005e2a140c8815b15a2018c5a88ad311022b2c306900f159a22f43ae8747216642bc26841919576161c2c28acb136a295c32687ad1a1a094412981658286138c8bd903282b7204c6778855088e00dc555802502b501e60178a85064e05ac55d842d006e2aac03c8643173a2b4401292b519de204c33f88550bbe111c458815b8c1a0f0203cc06316a210b401b8aab005e2a14443888b0f8e0f841938b9d10a62b443648025102600e63de8c3b008e2d0201bc15b00c62b2c0178a8516a2196401b85a3136a222c1f6803900f204620adc063159619645a888870a4e46c403cc16b05f21cac0178165150900e642985af0dae1b542ac40379c5e222a01ac10908f900be0c8802f15a200dc409816b085a00d455d92b50232070c33f8d0b14ad00de0c883f50756056c0f98acf00f22b5401b806315a60be40178ad1068a2b2c4da8ad71cde17940e0820504e208bc106802525de295c01a87fd102a33cc72386a9162e316c0bc8bf508b229bc161803904a23c7a01ac02f15a200940c8803510aa081c22382271d0a1f6c07e8238844f0fd442a87bd0f7e155c2838047011a2c5c8fe8c8e841b2b540318ad315962aac35c8ce9033a222a0e0c42310650676166893712be0d9c1f8419182b62b3c01b8acb153206740c88ad6833b2a64197807915aa2b2c01b905f005e26d40b5819d15561ae408c93692362221c88083e90b6506760b58abb15320cbc01a885910aa056c56782f9005e2b44012819d21a2295c4588b4706f2105c128853514dd0676409840922ce101c5998e850d5a2d9a0c8ce6f0bca067207bc02501e900d60ad8acf006e00bc5688acb006a2b5c73785e50382067454c833907ea03dc40a8cf30d52264c72187b71a3503de01a8ad700f22b5401b806315a62b2c737815b159e17940ce8a99038200bc56882070322163c07b8aab0f8e33a20c8c03515ae01e456a8037159639bc0ad8acf0bca067454c820707ea07040f9802f15a2083437086ed0dde065411382a90472023455586b90322222a11cc3f506720da41b28395047d089e66887c102e63a120cac6ef0dda1eec2b0855f032a3342106d2491531081e1fa802f15a21aa472186fb162e0abc0238f3f02f205bc3768eec833b056c567807915aa00dc0318ad3159626d482f92c7011606720c8c06315a62b2c67482cd067226d4924812f0d922b347198d2b0a6608140c8895f0375070656b815b159e01e456a803700c62b4c17c834515962aec78e8cf118160d6454c92ef14ae0c04326403582b62b3c17c802f15a226d4677881302d62a6445b8abb065e105c01a92c30a8213a20adc02f15a220440ad886921f225148b68f3e82b700bc56888110dce1cac03c8ad5006e0d1456589b515ae171c54c833907ea056c78e820d06b20bac637841725de190c37d8b1718f2011c62d8eed0f7a2fd40388b4301fa2ddc68a415b805e072c5684079805e03fc5684037805e2b440318b5101fe2b52017c063005e2d4411381c115a900be03c81f300c62b4c017878d02b600dc54c8361065e295c458838b077e2b5c1e68bfa83832cf4566415b805e2b5403c81f30eb62aec565815b0dbe035c3ab8aaa82b701e40f9806315a62b543c6875b159a092c3b18ceb0d7229bc1f08395011e072203cc02f15761e341a28acb136a01e4566822704722b5417c824b19d61d1c0e081b30d72197c1f0821302b61374458832f18ca0de40f78206847301e4566802f0d9a1e3401b8a99065e214c6628118844f018c017878d16a22b5401b8cc5153204644c5407985aa1bcc031802f15760d1456589b505f2) (ReplayFast.packedGroup 6 0x1c7c2f480190d2e008c55881cf060625b46498c6f0e3e006434b80231562031c0e7c8231b3d031e38f80190d2e008c558827b018e024c13081cf155217a43738025000e0c0c64987730ea21ff486d41cf8dce001c2cd8ecf1022463a063c6e700321a5c011871f04f617a400380c70d5e166c4308ecf097a07cc0f78097177d031e00c869700461c7c13d85e90d72073c0638827192635920e7c6e7000e005c130876d1c0903b600c869700461c7c13d85e906720fd46eb87b5266633441eb81050202066c0c181cf01d907de1698def07b507ce42f86b703df001c2f991150c12320a085c6ef0215079e73e807483b3008c3ce41798c222a8a0b7c15d1aed04a637789f2816f3bf47094009981a0cbc05b800905c5048e118871b25d903de42686fc81530a6c0c5400f801e23aa036d3790911018e3718d4a807722dc5b08b3a806f204c3ee8895078e22dc733840510aa2d84776402f865a0aaa012c037159e01b40128bcf15ad009601d8ad5005e2a140318b5105f21534565806300762b545a8802f150a009473b89b515a20c1c14f815d1cde02960ad868f04e100960178a8500762b540318b5115a600dc567806d000a2a6456589b50f1a1b9c0528ad71cee204405481f711120f841f681b102ba260c0128e85035e03dc5ba82af03e609c4182848d0a823074094841702f2005c0ed816f03b2114409181e7075103de0318acb006e00ec56a8b51159e01b43c6802f150a001454c80a515ae02a44da8e7703ee22241f681b1130606bc0f780f6835f1a446f588a481ef00943d98037159e01b40178a8500762b540318b51000a2a6405287df136a02a45658e7715ae07dc44483ed02ba06bc35c80f70c861e341388305091a150409484172016415c3894025936a02a4565806300762b545a88ad305f200dc567806d005e2a140028a99014a39dc56b81f711120fb40ae83e1035e1ae401288110dce1e3441387bd0f7e011c33283271bf209c42468541183a105c79f817903b60f640ec847710b2041c415875883ef00ec0d786b9005e2a1456a806316a200dc56781f7215e16e20fbc02f150a00ec56a806316a22b4c17c8037159e01b40028a99014a2b5c37388110f8e1ef40d786b9004a1efc3328047104e221456580a91cee1e344da81ad02ba15245d281f304e212342a08c1d082e3cfc0ed8d6103b2087c10c810704ae31520f9c02f150a00ec56a806316a200dc567806d000a2a640528ad703df0cd40e58f1c835f02a401b8acf00da00bc542803b15aa018c5a882f9000a2a640528acb1cee2b5c4da8ea1110e222c7eb82cd02ba153413840a9806e2b3c036802f150a00ec56a806316a2001454c80a510222b5c3738acb0a2a19742e28887159a1f1c29187650f7a1af47698f1d10da1d3a052c42d234d01b601d8ad5006e2b3c0178a8500da029456b406d913a1ac401d806d035e19fc0318ad516a200bc5428acb136a02a4568815b82962292054c03703962b3a036c67f00da2b5c35b854101522b34031803b15aa2d440178a85159626d445488a505ea42bc2e28e7702ba04567378270815301b435b8569015200dc56784bf10da0f52036c03b15aa00bc5428005006e01b456740a980762b5401b8acf005e2a1435880a5800a01b60a68a98807700dc5678acb00c62b4c01d88c3014a2fdc56b811910d22f3c0518bfb10322a64218843d0aca25141ea806d15a100ee01b8acf03de045455d803b15ae056c0f981f703ae365454c8c31015107de01b8acf03de045455d803b10da1adc25f856907a907ce01b8acf03de045455d803b00c62b4c0178a85159a07cc56886cd03ee1adc4b381f914de43f43e3880883f30c8c3b88b3e83ef00dc56781ef022a2aec01d8ad702b607dc1918fc707f6365454c41f7806e2b3c0f78115157600ec0318ad3005e2a1453782e921fa2a643e38e6483e700dc567811503962aea0f3c4bd10da1d645ff827f04f904560f78037159e174c35886bf00c62b4c0178a85006e2b3c0f785d30d620e141938869136a18cc1ba81150226091c0f3824d049207cc218843d0a824a3c13886c920ee0b0a0f9c037159e07bc2e98bfb0d61079e01b8acf03de174c358802f150a018c5698acb070a18cc4588113022a0c9c1ba8869136a29bc1d081f3116e31346928ad103ce135c1f083fb03f22a644ec84a483e700dc56785d30d62018c569802f150a0e141938375048e10c4399843d0aca45d20f7c037159e2f3c56b815b1b2a2a64454841717ee02a20adc037159e2b2c0318ad30cfe2f3c56b82f911862fdc01b8acf0cfe2f3c78e8ad702b62b44555802f150a2b2c3478691136a0c9c6fc8271045e24140f7884d0db61b649b283bb0586037474d82c906a507be49f802f150a0c9c5558acb0d1e1a44345867f136a110442985790afe0f2c0f78129022e0ddc62a88a303ed07be5558037159e21b40178a8514ae25c404d810703de31520adc67f006e2b3c0ad82e11e39056e33f8037159e21b4591802f150a0c9c01b878d0cfe2b2c56b815b0d222a6420e82ac82b70fec01b8acf00c62b4c0178a85064e0e140ad81f3097e12f40bc41f39c86166c1c2886d0dce17f40838c55048e20443ac41799c860d041ec83d702f20abc79f415b90da1b9c20b86a90b5201e61238374806f00dc56a815b03e6029403c8417085a)) (q (ReplayFast.packedGroup 6 0x81a0ebc6f305c6075c0b5820c83af1f1c2e9859f0402075c0b4822703f1075e5e78bfb0d8a075c1f880168b3f1f1c5c5459d8ffa35b22cbc1130585039e0b58a83150e07e44cd81131b3a160c03d89a500222a342cb824315222fdc0518a8114fe136c3228d03207e3eb40734597950e08044d28a8300f60f26462858307921f3c72a41ef8dbe07ba2c8c25d1b5d09d619782748173231405c400d8ebe0032001c32b000502f642880bc83931dc40e4456f909e1a920a2c68b02890d76376835c859f0b84167403d8bfe00f20d9c8c5036506ae03781aa80cb04a4032444b90ba112a051c16b0145104643684108ad701bc9ad45698c2a19ea2b1c6150d6d156630a8676830718540c145518c2a19d22a6c6151b55143630a850c804b18fc012454b8c7600920bfc17f004905d60ba80248a7b18b401245058a0a009229bc667004914b633580248a4319bc012451f8c6200920bbc177004905f60be80248a2b18dc01244ff89fe0092289c66d0049143e35380248a131424012450b8d460092283c50b0049140e281802489ef167401244e98b2e009226fc591004909d6428852c83e32e8413a400d801a07c2001c0030a410ace159835289af0e142a641c9872a072215ac3b7056908fe4408cba83ab34b411f403d807a07520fdc78903f5134e3cb8fa0873f22fc75141ab83560e7a25fc965040112f68f4824c896346fc12644ad907a0832254c2e124dd129e1bb8d72856f1df415b44a58a3e15ba24fc0290ab111e6375874288ef1dbc35940458eee01120a0c395028111ce016851288971b7c2b543fd80e60ff221ac5d3089510be3b7873088231ba48c7410586720412203c58f112110162ff8bd687e3206c40443cd90ba341a1e3c81b0f010f063c1936a84b7163c12d43bb903215421dacbe504fd0ece66a8f5087631bac59c43a990da2ffa143c011050d05c636f8170874f2d3c0b143a5999205e21cec8c902d10e26654820c870349147a8437da26e09321bbcefb1ea10d9e4f1827e86c33c8414a435b8c7200921acc64100490cee148849d0c1a2fac7588c36862b0c6c422430f8716297211fc07501e249447a2823e800f001c8124015800e0052181c0070ba90c0600385ba8243001c09042ff800e152a14ec00705390be600383a4815f001c0574031800e00c217ac0071de10bce0039040850f001c14342e3800e438a170c00724110b56003920e858f001c93e4297800e47aa14ac00714f10a3e0038ade84ff001c4e4427d800e184a132c00715ed09360038afc841b001c5624207800e2ad2100c007151d07fe0038a60837b001c4374169800e2bc20b1c00715d102f63108627037a02f20a8ca910c922a1a03fc4a703fe236a023c2531c8e37f42a9880e806f05a43124011800e011c01b8011004a00e4574816b04022b1457885830d96037c0b1862e80771ef42768620806f204c01b87dd1e7622542068b95007614bc7884039841a01fc1d5804710260044012816b040210b46778163256a215433f8039152226945448649118a39546a98207111500e66948011004a08a40a88583158e25bc445888707c21f1c01c415184522f941268af315ca2b041c2832710a642b472a8d53171a1b3c3e98151097509365f290f315d62afc75a8e551aa62e34310851d173605bc35e4229995223245a782278b0643ca106c07f008e00440128ad902d6080455e8adb0b061b2c0b1819b9a862a1a0b1c81319de2154223842d1a52011c5f0823900ca066c742407f808e0044012816b040201fc56d8abd15b2058c54d407f840205ac0238011004a01fc4d48aa5152e332454f8a9d0b061a0436588531caa354c1938bc9040f1f4c23a407f840205ac0238011004a01fc65488c9169e058e19785831e7901fe100816b008e0044012889d0f1a058c42885830b1616244d88ac715822afc3ae8e5520be2f243e982cd02b2057447a89150546094c7238c270aa6122c407837d1e3601fc1c5811682c708040b580470022009410682070d020cbc0b18852841b2bcc18a8aea840f204c00880250c92188c21a8bc9076a214a100c16b102621a45e7894522da10f20ffc2f3101d037e0038d1e808f07fc06f88130fb604a437087bd008e0044216829517c24ad48fc8bb683ff1b8440987db0f7a037c008877b0e46282c1db40df8fb6037a063c3410f3501963df80470f79015e56391e10bb9008e41080168033183423c400780321c7c3c280071f0a2f9c44e889f0f3a008c02b80c71551006638f81ff00321a5c38f802315520c0c03286111926302c55641ff80ca18440038605003233b460b869705d2008c64941f9802200920eacd2d045212c40ea8b9683e70d6c7c041ef90ba0992086c32f021a0de208cc2490b7d03ae29e89e680cb07bc00c869700460c9c0758d4d00ca1c7c2f481192422214a0f7c0190d2e008c00387151af62a020ecc2010951053e0a78c4a839f18a414c40eba03603aa076cd75157903ae0ec8fd30bd2046455489a71e66031e6858a5280cb1c7c2f48025000e006434b8023135a2ab413d8a6b018e019455780ed150248e41938cef06060e041f783ed187a3f942e280612511019600c869700461c7c13d80070dc21f6c0e7830301d61ff43df81290552019411e8cfe839f001c67740eb80321a5c011871f155a17a44b680ea818f) (ReplayFast.packedGroup 6 0x5e21efc1e917d9047608e83bb8c0e3a9a1c0c40f0a610c0609083230efa1fb461b87ef0fb63174180828f070a2a1a180c381060204843be8323012e0a5c1dd939b070a0f7c1c7828887bf07a41c0837f1506308c605841714fe457c22643bb852e0dfc100838303fe07a41dd8483071e26ec0b443bb882e1074226915f02f1008e191914f166a008a1c7c6df188508b634286490459007e5c9801e861301f43c4832306120a2440d804486c31e2419180970aea3b84144431982ee0092181c345071e0d8200cc78301ae013c00c42bb82fe152a062c6d901890ade3b28dae84ef108c1024261973a05a20ebc3872525049e33c81fe82070e0c0ff40c58db6127a018c0c51ea2075c1328031020605a4369812703f1075e0628f5103ae058c0fc828f0f8e05ac106829102e336740ff412796fe081a081c1d702c61b7c0628f5110d21f1c08187651f620eec40c872107aa130c15d884504ee3afa081c1d702c603147a887c702e21b7c43487651f620eec40c8721046609841ea87af1dad03160eb81630f8e049c0628201056e040c1198fb0856f075c09380c504021f1c0b182b710b234b436f876508de1c82081c1d707be081c09380c50402058c36f87c70eca1c84240810319be345c1064103851e1f1c32186591a920932062c12703ae058c3b286df04ca00c41ef82b7018a05e418c886d060615e44f78ece81830d0400b8b910182040a24bc67f0a1e16dc35e89670ada0c52181c1630eca1b7c18c886d051e0c0c34289ef09d23b3a181c7c7113a125c18143198f8e227424b8207041a0a742bd830390a61e3c45240c583ae058c09386df113a1f1c18182e10eca0312181cc19056f075c093828f0f8e0adc4608302856f075c0b181270f8e0c6420b876b0dbe10740bc87211b1212448af82b686330c64241c29d11510c660b1859d114d0c0e0b1876b0dbe0314126425d8ed61b7c40e825d063216f442284c30e41049e3e385111cca1f1c0eb816300620f7c093830304ca081c0b4889d090614446448201051e09343e787d104fe332c2a8c15d13761794737842304e114463e381d702c600c41ef812706062274103828f09061444126865905160b1a288c7c70b65120e2d982e0860709941818168824f120c0bc889d0f8e049c24bce6505c1049e14a826502d20944381848302f205a43ad84970846109420b83df040e0994147827f0f8e049c1008e65049a196473a82a70bca0812093c17904ca0f7c10381d702c609fc3e3834507ea0ce409385110d260da411d86fb1ade2cf40ec8e01049a0c543e7857700ea061c0bb8475013114461cb855a824f05e419c83f507be075c0b18c4506ca049c89485ed1b11125e0b489bb04c9120e1328169000e0f7c10380310f8e170420e85b3052e229a1efc1d702c62fdc1ef817901ae001c14b8b1487bf075c0b180d707bd0ade1a087650dbe0adc1f8851087bf2fdc14b81d702c60a3c1328169000e0f7c24193550419120e3e38483052212743bd8db90bde17fc12d8051132e21743728231092b1aa4382448382d21f1c3be82a506820fc40bf847189be22944dd867f082e152c1ec853722bd0fc63728df6839f0bb40e743df82d20a5c5a5828e854b1b8c24b872082c314842d441278202167a081c17f07bd016e2748482806302bc193820103ae058c01890a504760e5c1fa832506ca32240b087c70206049c89484950e420a5413281c307e23d42018c1d702c60a3c3e381ff015e0c9c100803108e2016c1528561046603d42a845618f8e075c0b180af064e0804018847100b60a94192921b0ad21f1c0eb8163015e0c9c100803108e2016c15281ff051e14e42fa85518baa171a152c5370a5a01d411d85a1054a3454031808c88e300c40eb8163015e0c9c10083f506660cc4192828f04ca09fc3e38c4f049a15440fc84df1ea20b8423885d70cbe0a9c15184590bba0f64012854b0ac21aa22eec17702fe1b941198ef7054a1682238c4df0cfe152c1ad877b02ee11c45e186e502fd175e193828f04fe0baa2a8c1ff051e15440b585c79b3a08322a8c0af064e08043e38c4f049a0a3c324827f1ea20b842dd43f18eb61d941f84031840e0c9c10080af0f8e154462781d702c60fd40ff85c7006216e42eac325051e05ac2418f5105c2001c1714031840e0a3c19382010f8e313c13281d706660cc40ff832502c607e47a882e10b72120c0b48e450cfe1a4434789bb0a96108c01845c7840e0c9c10083f503fe171c7a485b88b8f081c147824d0cb221445a945bb8d0a0baa2a8c1ff064e08043e385bb1716081c2a884e90b7116ee057832704020fd43e385bb171609322ddc20703ae0c9c1008333066207fc1928163051e0994440855103f23d4417085b9090605a472286910d1e26ec20b84231ade00c6018810108b21a4c0bf45b9841a0a7469142e38d0a22920ebc7c70de60b8c0eb8e6502f116a628980748b3f33446b181d887e3322c0b44227812607644c941d78de6075c17187c7044e0a3c7a886850b65089e3e382650de60b8c0eb822707e2167c2d445b78a1e142c00b45b3912a224c2898b948b3f3d443e687cb0f8e10742cf85b30f2622b22d9c201083a09fc45687fd100a201c7cb82950242087c604815d04e23f341e145a984ca075c7a8894102d10fc61948b8b0401089e37982e317ee))) (q (q (ReplayFast.packedGroup 6 0x45ac0b08a94824b0ca418188c315b229c45568763043e3844856885306aa3e6c7058e9b0d9e11cc4cf849e81bb19ac084812515da2b244e88ae315263dac55c8a7d06ee2a9c2608681043e191431c8d0301ca03747df8fc90a5611aa092c109019a2a6c543812505d1033608488c305d22a5c0668a94824b0ca4084830311862b645388abd125a2ab410f86391f0e121c8568f9b0c2904261b98125021209b40cd8ac9157a2a0c0fc8bf715523e3c0d38a54833704942b5819b034a028c26d858306461e246168c5d172a45bc87c8bcf1f8e005a0d2c109024a15ac2c18ae30bba069c7b9419b82122fdc07f80110fba2ae45498ae30c8a0c047ca4125834a0494084826d0ad60b5c1d58bf70cd609ec0cd80cd1fa2350c541419b97ee04242b5866b034a066a066c695118619147508335019a242c08e42d78ad6049408482d7157a16cc54b42d784da04942b585f509b606942c186951eee05ee56e817b1541066e56c8add0d9a09b40cd41f595b2230c29041a5824a0694084896b17ee2ac43c68adb23be230c6ca8a9f02c20c720d2cbf70fba03fc0928323021215ac33581f5197e1e246168b350ab206942a641f589b63cf42fa417b91863652092c07705e62fdc084820d040e15ec03b80df0802080410683271a0a081a084c16b04da04243f6877d02f60c0409281f482132fdc08481a7834e0c020b0c8c305ad0426092816b11020d5c8ed81f50f8e30ac0c3810915f62b8c7a889d115262bb455c8a6515ea0e44071875d0a56108485987e706a616947b18384821305ac092835703ea1fd41918789185a2e540848161112d07d61918789185a2e544c78831113607d41858e2482130d5c092816b0212118455692751b051186092857d04d2040c230862d0b622b647c78a5a8b631d7456d809b14b911862be91db10a6464c26d8e65084211845434421865a18ba1abc3230f1230b41ab43b18426091c14241258ee20c8c1d884b9185a166c5ca813512ce21240928f78826b31847e38f3482130804103828f1f1e07fa04dc0e3192a195c32d85b1013608842108027021204d22facad9153a16ce4618fa68ad716cc3fa8c2b02c2319a2a6c3fb0d52114a104c86903f2005c6928bbf0aca153410443df8dc20f7c284856a8abf36745614521a3aa3652289c4e90b6e01c208cce350b0a161c08c444d8afa19144d5409f8af639bc04f40ed81da2962038c0710a9605f400b402b9b2a19fc015431d863a0fec2fa8cdb0abe13da18ec3fb0a42144c3f4807505520c74729844c8cdf3b7c06945c99b2a292c2e48a9688af137c22b403d898e216401e466d90b20d042598ca68cd715f474346679b221d22332c5831eed16660668fdb0b3106d634381b50d81068661e81a110a503de24f80f706a919464f5929f07fa47222b7cadd15b63e2c54d445d8da615ba200cc3508020ce45ea8c2b2436067c2cf42d78c8a0106342857d1d42119c02085ad0c420cd4849845d05ad15561e9825d142d104e2aa84128c9b1b2c3ae85e51be6214c1e582708083195c0204641955a49d417140cd8afa03322b7c8530ade1104121879e843b1b343e6821c819b16bc066907e8c7f2b747228ada843b0874384436d88da0db2015c3bf020e3cd2014c02d005200ac8a989a48c7b0ed44d2434b865a11cc1a5870a8c77087c2be86cd1eee0cac19687e70e1618c423946399a2e190c7ea889a8c6f2afc3ae8ac08c6315f432892528c5f1f1c61587090e0e061c210462d9c6e2a22314cab30d9a2aba313c57d1315188e281853e8c2b127c1aa46138af6027a308c57d122d182e34f8e688abf05dc624450d8562031a15dc4f7057500be195802e88c7157c28644578a0e1582005c00b08c6115a304c17707b118162a985fd810a3d2a2fac7dd1132399c2f9c503004a0f061e0817d19e517c6436861e8bdf29446ce8a968bdb289c3d345e9a1b622943428abc8bbf00944ad854a8bbb1a043428ac88baf367456442db85b611522eacbdf135e2af20b3c16715d916a67618ec906d1168627f808c89cf025427342818bfe163c807849d0f060bec61b9019074601d43a2828123c50ee642883b90c45158624785fa80e314241ad402180423bbc5bc80710a19156e4368c030be513d63d387a3100a13d2142c789050914c66968f010119147e42e86ef0dda3932288c85f1e0203d2237c5030f850d8e1b1885d1a5a1244393445180ca2c5a1e0c17703d23bbc0bf41e98a0e1bb43de401f8f120f0419d807503d2007a226c42318360f7a211c85d0dda05fc1ee43df855248cc354851f0e250eee28486a8870b196c32b83f3039a24ea1c1c8270dce04a43de85090a0e140c354801722be031a1b0c34118d10116022809506c10e060f68979040a19647dc82cd033a1f5c82f82fd1df904863de84470a0601d208ece1b1c0609c2081c121023a040c180c309131d0b7645289f70d790476081812106fe0474191815e851b108c2128304834f0c8c1c08c2a82bf013c3c48d5105ba0a32081d39b0206080208ec7db02420c041c1939b070a039c08e8a93008a373a08ec383070a0f7c1c1838501ce2a4c1bf939b082e107453f8c3703d20fe4228401f8c0e013c1dd811d02be005c00f81a7105d0f7e0738a930fda2dc45484383860204841bf820107061fb461b824d03fe0f7c354840f800a) (ReplayFast.packedGroup 6 0x190c1f0819705aa2a1c53f865d1cde1374164821d05ce2a342468811082e0e0c742817706321ecc1ed413d80ee2a24548872b0f8e1bc43e48811070629fc26d841d1a820ab208dc0771522046c0a88886823701dc5448a93134a2a443e980f711160b54543847502131a146a940f780ee054204fc2af0a25026e2be81a08073040c01c82070402058c04f81690d960e4403b809f02d2093414786590402058c17080f7052a1e24191809b03fe0c240af804f00fa0e841448cdd108a354412c931f214215b473c8e5e8137058c14780e3013601dc126828f0cb20b8444583ed1996058c6cc837281ef1b2c32c8931043e1d7c7df885106560cb466584730b59027e03b824d051e1964100809f002205340188d8f02f1027e04f8200808b057c022409f80ee0b84126828f0cb2058c04f80e58396092a04fc077064e0b84126828f0cb208342bd910080ab01dc5708b0105c239bc4e691e10c262b1a01cc10300ee00e455b8aad118a2abc540815500222ae403b8ab71502231473b85c5135a42bc0ae8933035a237c0ac8005152a09ec53592390ec60b94025871708fe1c2c18e83271f0d00e603b83c100aa26f457583a723a62b64665888b0496221c1f6878d00721524576839f0a4e3bf47508fd7157e16d40e580e315ca070417e40558782027c02a81f9002215f48ed8d4280ab01dc17080e5215e332c07b92b300aa04243ae8adb253a2bd467485c51d423f5c75b816f01c6151c36341099be60c0207bc077199642bc427885106560cb419e84730eba4a742d640e580ee0b844e68b0115e62b843ae86cb1be60d2c193864d10a6437c34881b71d420f1481d865b02b1027e1e0809f03f200440a6857d01ca0b5c0bd40e580ee0ca496b83a5154a3e0c37883491111027e03b83c105c2102c959809f19960014857805510a603940e5824b19f6169c09e4055909a1b4402a40e580ee0b84682885325be2af45648a970afa029c12587c701bb20441c1409f80ee102c06e82e125661dbc1e08b0115c2027c0e584b902364d045848a632282214c64684d718a6086411083cb005609c41c28fd6813f01dc5708b0105c2478404f8ac681bb4acc1e080e501ba072c08486f105a2100206ec07705c20fec8578df30602037402ac6cf00aa03da072c07725662b841be8a7b24fe37cc3a583511f7e35147088e9b01ca1b3c797847f03e20b1424f440b864e0f02200cce914e10fee3b1837714e2051453643c180ee039c5488a8705c233a403b8a910cb2039c5498fd711162a243ea86f11d4226940a28a83039618b4545834b0a66081482f819c87230c9c5bf81f882bf0c8c1d0815e86e7160423985b48697202c91e433d9be6214c8578ccb06950c0e85780331a86214419e830286af16142c3831c867b0fbc727888a863b01840ac894d05461224756430b82ee3a141e04303943614ca180d0af199638cc0ac83c50696214a16bc0052486214a168c8bf0ec6087c6f990af199634ec74d815908e61b72159cd01028d082631e854482f701dc9a08f63154904f6193844110a6082c6cc857f0279055603b8ab70de22abc31490fd14d639ac13d8a94821b22fc739410980ee2c045768a7d066e2bea07fc75f0ce205a203bcbf700ed01e619782511b962d148db810d1002122c26582c3042e09ba03bc077167a01e203bc0ff00ee03fc17980ff040e01e42b581550afa037a07fc10900f215ac07f815502f605ac2058bbb113a227c5c58c2b12260acc2f7832f22de43e45e78bfb0862444c10442b385662b620bdc079167a01e40aa80ff0ad605ec5768ab915f6189c553417b824a0acc461868517be36540bd82d9135209b2159caad15ba189c54d415581fe100203ccbf702aa01e20d3c2f31a8501e603c807700f20bcc2b582071e6208020d2ca7115ba2b8c1418ada80f301e40aac7ed02120cf45dd8b95081a14e43bd87211a6a1ca203ccbf700f104962fa8aec80f301e42b540dda0da087c70840cd91861a3c40288a48147476c2ed40798206049433580cd0146004426d916f10d22f3c5fd8819082e10c421e856510a601e493240cd834a04943358103021217740668aed1592274454983771572069c19386450fba345c1598d0301ba41247f0902707560552066c1a5024a03341d583fb1d3e0b420d2c1250206042456c89b914e22af45438aad0ec6087c31d83271f7e2b746f986cf216a00443ee8e8b07c22b8c06e889b0d2a0eac3218598824b06940b58109024a0ddc0e581a6824b0694092816b0212230c17481cb05a30b440b08ab285a3040c31e8109110209b45408aaf14d618a419392390b5643f2136c8c30d0a229440283350c8a15f47c1907f0c423a8412180b109e616fa0d2c10302d604940d2878d021244fc440893904da2bb45498a7d15722bd419386310c22339486f84e084db042489f8103127205ac09281a50f1a2204461868502c20ba45408aaf0aba48e4384870b064e4de406d41a5821244fc0d281a795da2bec5498a7d0c762ae20d2c109227e230c3428d83034a190422292ad255e131431d82d0824b05ac0848ad914e22a1c55681a715ba1f747328124834f1d8c31d41a59b063e0c93a419b952629fc46182e8824b04945768ae314fa0ddc55384c1157219142be90ad1f9225ec3188fdb1f3611ca092c78d03362a6c09282e88337)) (q (ReplayFast.packedGroup 6 0xfac7964131917e485c3ae86cb006614cc079c41d137d012e03b86cb0eba27340f6822f12f200bc42990df08aa08649438b82804f01dc01383a700ee009c025801105c1012e03b80270072012c0fc80e7103205341d280f30fd60e2400280f780ee160c9a08cc081e701dc013804b029a0e9407380f3118a429a079c0770096039c013814d074a0ca40fc8af902d601dc3328388809701dc1708027804e004403b802703f2012c5758ad90c92092a025c04b004e07e400886f11caa05346bf404b80ee009c07381f900722064008934100961fac7408ac681b720647cb404b80ee009c0738a7b0096036c0a68aa481b70f94848404b80ee0df40738011268249fc3858af909621f343e589cd03f200e42d181ad12960c9c7d68488808b107435088a880531154429402780ee00a457189d115da2c0402580f70072168c06d8269050e057c3788afb159239ac44486cd064e0fb41f78c6510a637442c3865d008a009c0ac835714ca1a0c49382a302aa40cc21382f105da07f206dc07700522b8c4e88aed1602012c07b80390b4629f41bb84a9043e42bc73b8d3b035a252c0368e0e8053012c07b80390052036c0af807715b22bac4de872b157e47540fa8cf102f6222473780eb1aa60fb44438c2309ae17f432e828d0aa6430a06dc029009603dc098803902be42bc06d85c5000a05ec44483ef0c7a05740ac83e11cde135c1828205014a1a3c60688a5082e1ff42a990c3152e2b0c37380dd1d0a19b430440db800a05ec44483e1110e190c857863d0072168c55e85e71436146c292832715361dc401c84df008a29645a38111082e036c1bc8add048e1b9c40880dd1d0a390c22b87510b7a19b40bb80f305764e1467a80d282f71dc4378806d0dce2a6c54b92c509b6279c61180450b9104c60258029007204c40afc7710ce22c4c25c8bb5014216442db413180ee1dc48f088a50ffa011403b8ac714c612f42b38f0681b71b345b7870d0f4e201410c81ce805301dc01c804b01ee168c0148aeb14e60b5454e806d027a01dc56c8aeb137a2afc8ea8cf111120fb41f78887066a197406d8159039a138c2c388ff12d203a42578c1d0aa604ac2f1411b80ee2bac44483ed110e197c32e89bd019a056c0a584fd248d036e680869d248d01b63e380dd0de100a6014806d027a00e2036c07705aa00e402584df01ee0df453d927f154a01b42588f25109e4d04240874b01ba0354742852d0b9d01b603b8aa5139a1f1c06e80da805301dc16a804b01ee1cac01c85a3023604c44448887032e42bc0148763134229b4538806d0b8a05644a781550e1a2134367913c82ab086437b8151868e138c42940299112221c0cb90af00520544536821f1a7611ec70741519112221c0cb90af00da1c3c792870704320d1c538884d0d9e171468084ba80db065c29285e7035a1a2c4a5904900d904c6857872b0f8e1bc43e487d310220e0c54d8a971aaa4b145348bb91aa633c419a8763036224d44c182e5035e20341828c1d02622f8a08dc07705aa012c07b872b24fe2b1c8f088a5066a046c258884d0d9a340434e85fc823701dc3fe8aa5139a1f1c1c180db95f21f2c19380da81631a1405840598bfe046a025c0770096016458082870de201dc5808e5515c5046e03b858f0396134c5898bb5014236443a485cd12ce158c29c85750ad2433c422405980b2012c01c811b027b174c0e586710bfe2ed41258d910c862c6208dc3230ee217a42ea88a30162011407640b19caa19243e382dc80b301dc025877101ee00e450d84d7008a298c57086851b3a365432588a501622b1c3fe854300b2145c1d48eb30c8e09c431280ad04c5042e0638016816301dc5708039008a298c6ce86bd158e190c3388bb50bfe199a025c04b15da02c403b8aeb110e192456c40b180ee2bac39586f10f1a072c03b8abf0d2a160c5758ad90c923a84233404b80ee03dc01c85a301622c044e88a7d06ee087c76c90af1a7606b44a58e0f00ee2c0453e92f715f634ec85789d11db2057446e81b1126a056410f82e50096072c38b8ac915c611fc05c40b181ee046c08580b10ec6395453840b1910e192453888870caa447c32990af02b2057410f90fd05ce213423f8a1b17c609c405886991bd9042e03b811b01ee0df453d927f09621c3c426884f26821b3436886cf09021d2c85b815101aa042c09e415180ee149428c86210d2a072c563410b80ee0df453d872b00720af41f18875048a2a94123810b01ea2b843428a1b04d6119a09ec077032627340d88159125e24f415183f3016210741e188a705de0a6a08dc0f70e56046c014813d0faa1f4c76c84d702ba054450d827114e219247eb41518faa3b643e981b1126a0c440d6815d0f92087c1378f6514360924442827108aa1a64233413d80ee00a4395927f064e286c16a8ae101b61a143e585270a52119c426870a823701dc1be87630dea1bc43e989a1039629b405c8a7081ef046c54980f700ee2a4409e888700ee01145278a910e562a1c32e865f111239bc0a8878d03962a0c03d8f0719e20cd430241519512269401c85a3151a21dc0a882f7128e056416482c10bda1c320a8cb150f460b0426e40f780ee2a440a880f7110d054603b811b0ee22a443e386f11022453a08dc0770072046c26f8a8914ce1d8c54989a515221cac09e88871112) (ReplayFast.packedGroup 6 0x391433f835b09da1e82029c07705c20a3c100824d0b46009c02580531ca90176007811480a701dc12687d30faa0a3c32483ab05c209fc73b888b039a243c02981ac80af22a40b786c304e1014e4a586cb00a630f442984891d5a1152029c0bd06920d1c51391528097163c01b830b0d52142c029402780ee0804207824c801f1f5426440038006003c008802723b6464c02581f91ef62afa027c07715d62b641d38e54809705ac007402589be0c2c01b83bb0049003e03b800315b22bac57688bf004e2b9454489bd0072003c8ea8abf19e247b43ff8005153a22a4637841701ea00dc2c18240806f01ec185915f0e260f64154834100ea141c2968024801f01dc0018ad915d62bb445f8027001e1d6c89f8323016201dc0018aed15d622fc0138ae515b200e4007875b227e013c2f28a8914b61d842c785d3137a00dc025884d109e1cb4629803506f1013e2ff8323009d012e03b800315b22bac45f802715ca2a2401c85a3000a2a7403d830b22be464c429816d00ee2bac45f8e770bca07046a0827103a2491c47d891b200a197411280a717c602d4074858d08b23bf41a0812b03420f62007c07700062bac57688bf004e2b9454489bd1cee003c72a8b8d169615242918088801f01dc0018aed15d622fc0138ae50bca2a240028a9d0072163c2e989bd006e01ec185915f1892464c00781c11a821b2436a86d704e20b0c05680ef00ad00de03b8aeb15da22fc9568ae70de22294348811a801f01dc0018aeb117e009c5728a890072168c8c9800f07da22241658f64801f01dc5758853117e17940e08d4103a24014138891b11f639dc923865d014e148c007822517c602d4074858d08ca1af477e82210e69003e02e86bc800701dc013800303f2003c1ce8af315b61924017c0110495003e00180e7001e009c03b81f902d608a2007c0770072168c00181f901ce1d7400880271272003c3658d430b0605ac563400f8de239542778adc800701dc17080270072003c001875d0d9624e40bd803700962b8c73b8d4702b20204564802f124a1c24444821902a100be0d88983035a1d7436585a30f1a0d5c4298ba900fe00ba040c75d12720c9c04080a59ce2095417f40818d961d74429817b1cee351c0d88983128606b44a580050b4602046f28ed481031b2c3ae88530b1e174c553878d0102105c35483750c66150412980bb101e38b415540818eba020421383750c66094c05d845505560c2c03d845906c102063c68b9f0d9602044078e390e69012e3ae80271272012a03dc5370fbe17ca025c75d0d960c0a01bc077001e000c3ae86cb05c205ec01389390072168c5498a87006634ac01b857910a201ec2e9804b20be197c53f824b11160f84084830b1892350413881d1014a246c802826904461c2c22f858d015a0bac077c5070cfe0d62052c85114ce12fc128837908ca02ec2c6407b8eba1b2c0198439150e05ec03d8d53062e01840db902e806f01dc5438a9300061d7401382e112721b2c007803910a60c9401b858f0096417c32f8a7f0496222c1f089ab00fb0c2c1ec8d630d5216dc029c50906b1012e03b8a930eba1b2c170817b150e1d747378316806f2a1c3ae86cb02f601ec5418d531a020c5a001c077001e0b840138af5009621446fc80390b46009c54580030ba642bc4e08adb0b8a39dc0e6804b006e1d6c89f832301624014002876302b2255c480815d12fa248412b829900fa06bc029407d909a1f243d3846909e9014e54f89c102ba240c0e68851014a12345c08aef082e0c2c1bc80bb022e163422c8c1d068204ac1ec83e1171100de2e984d7215e27042e28e7702ba25f44268037035e1f2452184d10e8d00de85789c10b8a39dc0e6800502ba25f40ac8909006e4014490893300a6095c4818851109a2e041bc80bb022e16347c38fd7183a1c1c095888506a500de34282e317a6162c3248335101a153c6f5803680a7213410f833705ca43f47b282e7035e014c4428fd6809700e42d180271516000c0258ada809f0e8403e8157009e0a2412c80ee8097163c4e080050b8a39dc8578a9f02ba05644be804b064e214c36491db0d9a11fc18581af00ae1a3c26b8b8080af229463787fd015a141c3e28359055e16da025c68517a619240d784668007270456d91df1582354c2e290af066a06b40ac894b00962134428858509c608640018351095e12247eb88850e19012e68091cc801f01dc17080270072168c5488af315c22c043ae86cb00660d2c02b85d30b1e07c442890df03fa0eac0258d4103a207b4042900512ba24bc14c82150f1a0c2c00790b308be163405a80bb06a618cc1f0841718920f6c05682af0a0e017e2db8358801f01dc3ae86cb00660d2c4288d4103da25e40e89005127623fc86f89cd0fb2017c913852307e60d4c05a818f001e119477e86bd1852088609588a30c65085603b8b0115f2490410a84650e71012e03b875d06961b2c0198ae1169639bc02541fd80ee2bcc3ae81f110a2437c1a586cb00662b845528e6d03a20214487892f18ee04fc1df89bb17be07d612980a88097162402541f180ee43cc579405780ee2c043ae82e106961b2c01989cd158e015c2c285871c06050c0e7ce351bf9015e3658853215a0cb403b8b01139a0b8456380571a020f420d0c4170c6505ee3ea888905921c220aac8bf0262)))) (q (q (q (ReplayFast.packedGroup 6 0xe40328a8d15161b4c4dd830703820db426e81ed0e7e064c4aa871d0b6901967dc865911160b347eb8ea117d2332c043806317d219642a485271dfa07042da80e305f900e618583590a0e14241a08c80803f00dc01c801f00ae0194540811701730514541406583fa0ca400280e9016a08840779047114a1cbc6824057952a01fc0a28a9680732a1c05e80051535007e01b81fd003e00e45458a7f1f5e2a3201cc1fd007200140748151034226ea01cc1fd152a06dc03f89a9153e2a8475086d302b61a3c01c888b1376253c1028e2f05e225cc429401f8646000c3be803703fa007c5408117151629fc32c80b11d42179420f808503a224bc4878138803f000c3ed86e10f1a007c194800501d203bc0b085e51cda107c0e8890f03420efc58a8d4f0315007e00187db0dc21e343be8a95036e0edc39183f102c2120411b85b51e8e038c284850314a20e8400f4037806e07f4001820100ca0ba40bc828f1ea2046c02b8343006238540c2405782f2015c001406582d20a3c7a881fd052e0a0410680cb037a03fa01cce77060e00e2031ce7700c900de01b81fd0006052c0318af501762b8c4e88ac9035e0d0c57d86d3036602e40c2c1bd030902e605c8e5480c707f40a5803705d2000c0b281a7017a01143ed806309be009403d83df0a5a01d20d3c003006e052c24e877b076e06d40d3863d15162a0c5338dcf07fd06d656d8add050629c20d3c003093a1dec1db81fd006e0ba40a58165037a0ed40c285e9045a083c04383271bf64b220c2c77b093a137c7948f9f10ba1b8c15a817f140608f41fb83dc82cb4b1445283432641052e01b80030296015c0d7414b83fa00dc174814a82bf322c0a8414b8006015c0a540879cee2bbc032c29f060e057a031c6850fb61b845ef88a518de105c3fe844700ca08f40318ef706820fe41ec40578b1e12743bd85ff04b6015c20390231d623ca4043885d096a125415a414b953e29a41418343154103fe3be87db01fe0a941a0404583fa03a41108e4502a100de00180371526045c5438045150633c41a18dce808b00dc02241399516045c53f84db2442107409f83bf0f1a3d640fa405384a60a6a022c58f152607f400180530bfe29fc3078044825f00fc0d9815c806f000c0fe8037017603a409782211c8a0d0c0a8412f806e03a405d80030efa07f40978053034104be24e83b71376054207fc77d0fb604bc1f880f481d7395432481b5030902fe0bb852d0bbd015e2c78603027100de00180370efa09a424e833b076e014c1da805715ea2b8c5328afb15921a0c36981111a1a0c9c1bc885318ca094c2c3816480af07f4001803700a606f43be849d076e172c19180bf00ae217437182b502fe08dc38c861b1152229420b87fd07b221142bb915e817f07f40588dc70bd1015e5f5849d0efa30bc3928861186e084c192852d06aa03545af40538b962fac19d877d0bfe101c21a82fb04b6183c3718c3720fa16541d185f709ce01d435485370732158a01bc323006d00e614f8158806f1df424e83b7006e0ed40028a9b154e2a840758a96806f1df40fe85ff086a0bec01b8c3707ce0e8c54d8aa700ea02c429b4037932202fa013c44703cd000e0018201004e00440fc816b041a160c0d34027800600e40298201004e00dc7a881fd053a229401c811b051e083402b8179040203fc02e826504fe380c0a54037841a07f47a8828f02c605a406581f702f20a740fe8f51051e046c13f805d0e0222a420b803707de35820fbc0050235009e0018053041a0a740fe8f51051e058c01c802700ae05e408d81630b8a080401c820d01fe017413287e704fe39dc0afc15f02b103fe08d87c7006201b437388110c92160c01d405783fa36547a840278402046c0b4802700ae0174065d35504c901760538e550c86009202bc11b0fa61f5413f8e7702b24cc42f28e03040900de63780f500ba00da029c1fd000608040b1803900a61d6c02b816905320a8c0bc82a9052a087c07f86eb0dd22ed425c811f019636bc1938d1903ed0aa6001803902c6014c02b81690eb60c8c02c427785ee3a5c102415f9cde052c45288a70d1e09da02cc05902bd0a8e00182011cd6046a14cc1cb0061015e0fe8f51051e080402b8265023609fc85785c51cee154202bc2010236015c0138e5500950a5e207811a80af046c002817900961a1408d864904fe1f4c3ea8e77001e015a02ec6850bca0cd402e40578bca0cd402b405383fa000c14781630072014c0b482970062099400181630402046c01c8e550e8e087c0af8294852f000c01c816300a6072c0b4407780ee15a2146c07705f10a2603b8e2a84df01dc27c426b80ee48ba131c0771829096603b934084af01dc1d3425580ee435a126c0772615091603b83a4848301dc1ce422980ee3c8a112c07719f5088e03b8388844301dc8f0421980ee0b3a10ac077248107f603b82e083e301dc92a41cd80ee4b7a0dbc077259906be03b84a8834301dc63b418f80ee4a720b7c077052d05b603b837c815701dc055415780ee27320a8c07715f1046e03b824c822f01dc548411580ee298a077c077156d03a603b8af2817b01dc57040bb80ee2c0205ac077158d02b603b867c811301dc575408180ee29ea03fc0771549014e03b858f05c23d44147824d0e56014c0188265000e38543658dd10c86) (ReplayFast.packedGroup 6 0x4c0fc801101ce020c04d86d3013e18f40118ed9064e2e742c18abd14da1d848db8251193a1cec2a980ea813f231400dc223003635d452c40238b9610b43bd81f9064e2e742c18abd0446192472a888b0f8e0f8401182a5018d0066001849d0ef6004c073801103f2183400c82910ef23e7c61b8725040603e450185d12266067c1ee800481372b744e28ac30c92231434085831caa354c5c686210a3a1522041c16b002500160028bb915362a8454b80638d020f2202fc8bf111500ee3698d04806f2e740a8401f94d60a0c5594013806e007c1478f510026000c01d808300bd00ee00f803b040e00dc1478f510236000c009876503fa0c8c02f87db01fd017e08d80311c2900de00f811b051e00ec1038f510006004c01b8083028d00de08d828f040e000c02f8146803f004c0fe801f00c626e405e8a87006e027c5564063803e2b8c4dc80bd150e000c00987650dbe07f401d8aad000a332c54d80ab0106026c0318adc815702f40028a9b155a332c4dc87650dbe017c56e806500c70a7c55e892d09ae0aca00fc1fd003e055c05d8063007603bc322826d0081018e00f81170176055c00180130eca1b7c0fe803b01de018c174807f0106026c0a880b5044209ac0558e1b066a340411783270486044c63282aa80c707f407780bb02ae1d9436f805f02a2018c03f84d7064e019405a826b0156319408e82430b2d01964368a3f0b6e0192031c02b181602d2015c4e9005500de06b8002803f004c39581fd0076007c0438ab913a2042c549401f8006004c01b801f010600ec3b286df03fa026c0318ab904c62a4c57d889f0b5e222c44387cf06920b34062885280c7018c05c8a8080c702c431e806281632acc0a28ac2813721b462189ef0d520304049850f00c9021e3248685045a229419a8ea11fae00042fe815b05d5007e0018013006e020c0fe82e9035e066c4d4801e81070f4c5018f92806f000c00987650dbe07f401d80371572098c54982871966222c4438ccb07da38bc57d8aa70f8e1f3c12e808701063e3c104408793a2227c564839b0486319425d408383fa125c032403780060c8c3b286df0162017c01b827b0c7a196467481450f8e097416e867f00ca2b0c0318a8280cb310c27486a9002e05f41ac854b035614bc056403780ca29fc82f803680cb2ee400f405f90221f6c1c185551f2500ee00180d7002500de31e801f14fe2a347368b15007e0c1c3cc401f800a018c550401383fa000c01b801f05d2004c7a88207051e046c0a381790fb61b84147811b0cb200ec02f820d090604e44f3403b8afa1a1445287fd0075017e274830b00ca0fe48af81210a06205c02f406589d2026c01c831b0b6d004e00f803703fa000c379801315ea2ae405d8ae313a2098c5498a7d035e1d84665888711160b341f08e2f010e2bec0d98b9d236e0a9c0ae83c5071a24cc8da401383fa007c17480370006020c0328adb150e02f44dc8a9b14e21d8466581b50dc21f6c04f902d0382286c10d8449002608140ac839f1579027e327857d192a1512032c1fd006e007c041800300ca086408b80e901021d840af87610bca055c3c686e10fb60584193825124f2286c6fc841703da027c4aa87fd07fe0642032c1fd006e007c04180030de619646748be9028a222c1f080cb00ca2a2c53382eb15060a0c33f8685151a13a401c40658cb2222c1f082cd17d21bcc73b80870de60192071c2831499032e0fe8659111633a41668fd71d422fa41748a69049a29fc3b082831cee15242938efd0b5a16d442680e3069a3a7417e4083950203bc4d68aad156229ac3b08e770bca3fec0e08a1b0436315410281590996244432e8273110e3bf409681e0803f00dc0fe801f1ea2081c147811b0402000c04180cb028f00c47dc40cb86460a3c08d877d0dc21f6c19380ff01960a7424188a50273105c3fe809e82173e3c2a240ff8d0a196416e40cb8fb61b84274809b07c2457c1a885f3042614e4394409b89d20c2c01c8c490a1616dc13386a9102e0c32041c28f02361964163401f806e07f400186f3003e2bd455c80bb15c627441318a930df23f6c5538ccb04de222c16683e11c5e021c57d86d3054e05245ce892712ae0f1404d857f04a60dd462a81bf084e020c40182930e71021e3c685490a46149c35e85ad0cfe15e42be8038803f00dc0fe801f04f6021c5e680cb15b62a1c05e8abd125a340466581c109b230040a340cb83fa00dc043801f04f60c8c001877d0de6032c022814500ca2a0a065c1fd179a1e343ed8161019603a405a82210156308c19a836f04bd032e185865911160b741f0867f189213dc01c408783fa007c01b827b010e032c56e8dc7137202f45438adb0c7e2dc4665820b053e056419381c1173a0f3c1e282530e7d032e13d8087137202f45438adb00061b843ed83270382286c009864f0afa08248498fdb08f9004e2e984e90616004c20b809f102e16dc28980cb0071027e185904d0f7e1ef409081e9055e14241fc810a810f174c19180030efa1bcc0438157022e03a42f2809f02a21b4c72289bb0d220c9c6fc836d10a607b439f857f12aa12aa04fc78d0dc21f6c0b084e90616027c33f80390a96032e1ac852f22bd027e45282dd0ffa190c04f87be810f174c1d5832301623ee432c8be909d21f1c750888b1fae0b741f082cd0cfe)) (q (ReplayFast.packedGroup 6 0x2bd453e8251065e274457192790832106c88880531592044c267863480a707f401b40098012015c02988bf083a1752029c003117e002404281bd006a0a2c02b877b003a493c02986e10fb61c8c0678db9046613dc054405f8a7e16842e740098012000c274805f0eb6015c45f80350de60a2c00e80ad014a493c7f683bf020e02a40d28e6d19d2196444580b90416149c05b8a5f025616d205cc3e902b2152420e82f716e102a600186e10fb606641db8d890e4612441e680a9046603c40ba80d2815b000c203823104b5017e02f800980ae002401a40a595620b6441f400980060a2c2e988bf001200040524009917e03cc0044053917e107c0d2905f00a5002620e800916290276001916700ea08ec1b1800280bf000c02b88bf003a493c02f8adb013a417c736868f065e2c546fc8271025e17f202fc00300be00d402b801d249e0a2c028877b09d222fc20f80ad0152061c05c81a500a739b42f28271121624a409792c700a502e6001806f0ef613a437087db076e1c8c24883cd046603c40ba80d3020e0efa056c77b093636242bb83b70d9213942518a4708061cea054c003186e459c03a80ad047606649be872910ba4a8c2ef405f80be000c01a806100ae22fc145924f014b0264816813e813302ac062405f917e00dc01a4053a6a206e4197841d027e0f0c7ac805280af00d402f88bf02ca015c54d40838c9e0264739857d059a011c29385ac80bf020c54a88bf153606dc674805f1d4202ac54f88bf0bca06740e08204810700d454d80ab135222fc06288bf006d018600183970c06186201bc003093a10d412d80eb262e17e201ac003006a00dc03f80bb016a271c00e8114806f000c01a8037117e2bd44e88ac9154e2bb4365875d00c200745324061865e044442985870b0a2d1c888909d0836094c0a183d10e6a3c1c4008412806f000c01a803715da2a7455f89c7003a296a01bc0ab006a00dc57a89d115922a9c365875d065e341431a8ab910a629f40bd85790b0e160c2c281cf04a6138c1558919125637345c187470f8e1bc43e980cb02b20f84445818d257500de0418035006e2a7c5608ab10c160cbc20e8d050d9a0ab201bc0830eba34ac365817b127200d4085803700c1020e01a8083015617a42ea88a324ee3dfc1b3864905d5020e00184df006a040c1ca80e7010602168ef809c810700d458a921709be06f43ae83670ffe02a401b8adc80c32af4556892d010500d60fe80350ba60212023c0ab01320ae40354035815602e40238ae515da2b6454e89bd252e2abc8e9841f1cde1794197813f077e1ffc445838108da00d2023c0b901f22bd455c8ae313a22a9c365875d202e417c6a3832f02f601840ac80a510a6261402383c481f302e407c8a9f15b62ac490b865920be39bc6a38fd7065e03fa07cc0b90ba61b2c3ae83671a5605ec019810b01f200dc7bf832f1a821282085c0ab03fa2a7c54a8a9b036e2a746958fb90bca222c0ce8ea104090426963808081832e7c00640b98ba607f404280c1227e24e408180b9153e2a9c5348a9b153a424c4988e6f021214ca081d13f03fa24e4081810b15ea2b8c0a98a7d094e1b2c1978d4720be24c464e8b4502ba045e2a9848a821744fc49c810b15ca4b1c539410b83fa485c0858adb013a351c82f8e6d065e37e4347813a8217485c01b92c714e1040e89f81fd12722a7c5538a6915362a7499889311a8e39bc2f28533040a197c4af834f111502160fe815701d201fc05d8089017a06843ae86cb065e4cc45ef88a7181a26ec736813f077e02140e880090e2224bc4878f8703160afc38540c18b1e039c01e80b9024a07f43ae89c101822bd205cc0b915da16cc56c40b983fa24e405c83e907d603e457a8ae30d960cbc6a38bd3014a214c0d681b108aa260c02340f983fa055456d8685013900f6001803d01d714dc84b40a98f1a07f449c80eb15ca2b6420f85e51cda0cbc09f83bf083a09c41298f59121624a405440eb80061e340fe85a3242e03ac1f083eb0a3e218419280f915b602746a38e6d0d1e03fe6fc8b8081f3485c6a0831681d707f490b888b111214a4075905f006e06c404e89830d1e0cbc6fc880d162903ae189818d1c19039e0fe8a9f13522a9c54d8a9d0d961d740bd80331cde14cc0c3865f1116092c1f08e850212032e00183950a3e032c42c89cf098e140c46a40cb80060e5428f832310c21ad469682670a0e235414240c7815607f45768ad9018b19242dd40c182aa021c56d40b983fa222c324865515b626e4571813115b102ae1a2800281370fdc7414083a6520aca01dce55110e193c55640038206000a01bd05f1cda0c5a00cc6491559004e02880058ef617fc12d849d086a06a4275857700ed000e00980e70006020c002820d03f20a7400c881910d20f54011c4a31c5100660fc820d0b060044132832704c10016041801301ce00440fc80030032001405a80ef02a202f4193802301d2206443483d50946274a011c03b01690016041801301ce00440fc8023029a0012011c0030de6004c0fc801101ce020c04d80190cd600dc5588241004500de33593868047193c64a82088033000c00c802301ae03a2011c01301ce0c9c0fc8083016a160c00880368033000c06b80030de6004c0fc801101ce020c04d8019000a008c4e08ac100c62b6a011c0030de6) (ReplayFast.packedGroup 6 0x241bf801d17b2033c048805f04fa02544088078812b002404880cf019219640fe824a80f3000c19187711366459c04a80790966335c2de8279139d01e600183230ee226cc8b386e701ce02dc03c8ee51156133413c884506d603c474240798006459c03c89ce812b000c19187711366459c459831f085e005c03a81e5188d017e00180e7016e023c0fd86f100be459c0e4405f800603d42bb84991c2a14dc02f405980060024045800303fa002402180cf007e02dc5ec837f01ce166c191877110da12e40e58059012a21746108c43271e1ff43d88e3f1e6a071c5fa83e1047d02560018009019212e406780b706fe039c2cd83230ee221b4079809501ee074c08f81c70142378c5d18141229246bc13c929a812b000c1918095078e43347ab91a51e8a09e423b40f38b363cd40e584b90de203cc07b810d0a1d03de4b3879481e7072c378810d0a15010e021800281cf20ec00140db81322ab2069c0810726045201fc009007e02a4067c38b022902760018af515da1d740b38481013a369457d40cb94fa0e4c53240c98716294a04ece850c4500fe0018009007e022e00e8f0480df000c8d6806f013900fe001803f00120a2c00e81fd17b2022c048c38b14b1022e1c58e6d20be29744ce8a5b0bca022a03fc575102a211201fc87f001100ae001839501210026004803f005602d4001801d022a01060fc8d9d017900ae0b5800983fa00ac01f807f016a010400486df10d207e440c83c71dca128c714867f045222ea03fc00900821b7c3a0802a808300fc03f802b065e004412c885303f2160c0b580b4805700fc015800900fe02ec05e8c0b162a167405a402b807e032407780bb00fe0024015857d011202f4342864500822f7c36683b910a500ae0778089017600ac02a40c9807e01fc00480bb1b2a19fc5898220818b105c45492a0817302ac44582b90b6902de2198002814b000c04780da813f07f455c8087155900663278018810b000c274886d10221b9c35a857308220ea4283877105a62dd203cc23503a9018e00184f704560322030c0030dbe4df201fc003007e07e4004801d02d60184031809f0075018e00887c70de2036c3c84061801200fc0b5801103f2035c03088c504ae091456e86cd21de088a030c003007e004400480d70de200740fc8057009e395444380b7065e2b7407686171eed00fe00181fd00121dbc01f801d249e0214030806300f21b7c21980a50172271c5718757157102e619781fd15922af49548ac3162a314c17b8370814b1dbc40883d31f261f6c1db82d3142e31fc261831480f307f403c89c715c62bb455c8263113e0b7a042c00303fa00fc004876f10da12e40e580850dbe35b4219838f1b121d549c790eb22ce11e43e38837007613a409a408583fa002412586f1051206dc01d802a807f000c0fe80090ede035c00e8057249e0184031807902220cbc4e38b47213a2b8c576841b20be021412586f115f6197444486cd007e0ebc0ae87a30f4e153c1384085a0be44441238811050e0ecc2de93511a8e128c12485e109c621340bd815880f307f45648abd157e1d4c90b8e6d0b8a417c20e8df902ba3034138406383fa299452c8c0b14a901860fe8aa714a24b1454b88a51a163c1c3fe84a3082a38d202bc0d70279002602b800900fe000c05e801102a203a40fc80a9022a01841458051065e018c0028d9d0169018e2e080ee80c303a40548115002205440ab81f901121d740308081043a262c2c5858900f10186001801102a207e41918085045203dc197853517e602d45ce840903d6071c2bc857d1df235e42ff80ee80af015c004801103f201843b089c115de2b6c031816b1581018600180610516002400881f914e2268453b806302d629b202bc0570012004457789c103f22b6c03180a51581015e00180a900c20a2c004801103f2029405b80b9118a015a05ccabd0b0615ba02bd24f001207e482f80b90abe018c2568a6d04a2015a05cca5f00c6295205bc5ef153502a600e8002814b05ac00440618012004403086f103f22b6c1208e5480c3029489f8061118a002400886f1127200440fc825715362b745388b8309e2085c816856f1e36162c2c481a2814b018446280a50eba2b62052c00300120c8c1ca806100221bc412280a504ae2e0c1d88f1a814b000c00480110de2476c0308245127223140fc84170a6a0f84447856f15ba162c2c4861d09e2106c5b6853a80c3002400891db0de207e4054913f110e192432986551272222403083e9035a02941d683af10a630f42c5861d0f4e2b9c53b8437170502a600480110de207e4054875d009d02a60018323072a002400891db0de207e444386490ca6195449c888907c2113c20b806107d206b4052c93915b20b6c2b740858f123172030c0ab153a014e0bd84dc806b000c3ed86e103d234b443084f704663f0a004c003001202ec03f80e9006a0a2c084401381de02ec0fe80bd16960582004c00300122a9c57a80350de60a2c53e80850006002401a828b14fa014c5538af5065e004c564858313a22b8c1ff88530e5e274a009c003051601840094053800600245538af5006a1bcc1458a7d00a6021655c8251065e1d844e881fd15c60a2493c888b110e106420d83eb07d2015c2a485230a4e1af42d6841319ed015e09784d5022e484a029c0030516))) (q (q (ReplayFast.packedGroup 6 0xa010c021005a1bc44448053049500b603480a9005a014400780210012013413e830b00ef042421786a880d3072c007402d8042002413d802d005e0312010c00f004200fc3788009075622244eb824b032e01a4007803f0152014400480f901fe01dc354842901171dbc866842f0aea12dc33484e50b86041a03bc009001e00fc084817526660b4c035c17d0ede43346d79285096605fa034ce550ca601a40638add043a04d201fc00901f2023c0c84021801203e400780ff0dce20440e18447033a009c3e38e85110e03f432181070326009433490cd0041009e22381b702521aa40c980fd004d006e373886d0b1e06040d4400f801e00fc00481f901862314054801a807f003c00886f1007e02a4004800f1e0a222449c81f9110e195432983ab00d604d45398ae504a221d200fcab9003e2ac2007c00f007e028c0fe806b9272476c37880090756221c444817b244e065c09a404989be03fc07c81bd039206e499981c6801f01240358077001e22fc045400f815200fc55c8a7d15da274457a8a6501962b243278d171a061b2c243848501c2036421b87091d3a270c5cd800f04e1022e054802d14a62ae40688aa880ef002404584f7061602a4035803f01f200e4084867f082e07f44548a7d15ea2994564825106f501ae2e98049007e02a4004802f00ee22fc55c8a7d15da274457a8a650afa1b2c6b58853126238cc03580e1016611cc06081ac80ef0024024802f009b00b44d680db157101260fe803f0012070c07c80ff009206f4761807319e6005c02688870f8e04a407a808d037204740c9933301361f042ab91fc809b06f40268649009d01ce07c810508561432027c0a901da2af434a8ae2809b002407f8ec301f202a426f830b011600e40cc866e809300fc0048939075600bc027888711161f1c06387d30242061c2ff804d009101a653e809914e1013e32185ff0091013603b80730a5e14e451980688093174c0048b1901fa066c77782b1020a33ca01fc03f0092002405480ff01f203c40a381010205012601f80a9001203e4078827b009e075404988bf0216227c4e88af514ca2b2457d832303b62f64088845d009a1e2409b8247009107560fe8009007e013c13d80c5005b193c0168886818b002405480f101f2018c1858039021219fc062404f83fa002401f827b009e024e8ed86f100120eac44386630cc224e4444813502f60b045728aed15ce47b49c4404f83fa002401f827b012639cc02741c388520abc0ba4093801200fc13d804f005b15f432780090756222c2d682cd005a011e2938046809f00bc004403f801203fc07c80f10316056c08f81dd035e078401f81f9028e10b40c181750126076201fc1e123b600240ad821303aa00fc45f870915d900fe02780a901e2002407c81c301fe07540c5814303ba06bc0f081e523b600fc52d8aed01a22afa0f2d1db001203fc29b84ff06b619fc01f8ae51c322bb20f0c00901fe03e4078818b03ba06bc0278ec3002206f2027c1d5001203e4078818b02b6077410981af03a2476c0f08709009d0786004814101fe050c0c580f90b1e02a429b84ff025e316c1ad8bfd0a161aa20eac6f1002207520eec141032507560ea86f1001204c40d1c18b02b6064c0de81a283ab074437841d38d36109445441d18b1e002409880ff01f203c40c58143032606d40d784930a024bfa0e7c4df001203fc03d8142824b14dc296812501e601d20e4c0ff09be21820e3c6ef0845000e32880028387144400141bf8b3e000a0dcc5a9000506de2288002836b147c00141b18be2000a0d7c531000506ae0f78002835331e400141a78876000a0d1c1f30005053e0a780028247048c0014195832a000a0d0c33f0005067e29a8002833b07ec001419b8bb2000a0cccec90005064e11c8002815702ac0ce41918392000a0c7c0ab05d5063605584fa831717ac00141859b62000a0c0c61f000505d637d800282cf1a4c001416581560772034c0690005057e108800282bb0a2c001415b8302000a082c105000505560e1800282a70664001414b8462000a0a4c35d0005051e5f08002811b0234001408f811e000a0a1c4c70005050651b8002827f112c001413d87fa000a09dd37f000504e665c8002826b02ac26e4131849e000a097d1c9000504b6315800282574bbc00141259a2a000a090c0ab08e9047e7858002823b284c00141179912000a089cd6f0005043662280028217311c00140fd81fa000a07dc0fb0005042658b8002820f0da4001410386ca000a07fc339000503e61fa800281ef0d7c00140f38476000a078c3950005033e1cb8002816f06f405b40c980060ce4370818926fe31e205bc003011613dc6e240a594d61d8455840a194e21d8456d409594d61d8c5574053a456474c05586cd110e065c00483ab223e489c029408b80060c2c1588c490dde407c3ef846e80fb474c3ae818e80f30024017805480b3000c19183f517c210b4953402f800613a41fa833900f90076558875d155d0026004801d01523c1200ec00305160024021801d03f2033c02c80c90c9e0244462802e80b3000c145801d014a0074004837f0022476c021830f019e49843ae86f100b22314048405980060c8c4448709007e0f84109885f10b214d41428ebd263d00fe0018d931111007600180090116000c01f80b700b2) (ReplayFast.packedGroup 6 0x2a40108f050025003e0048117000200240a68009001609ec07c81fd001e193c12581fd000202a400480ff050e072c009844d0121004e0fe80010e56021c027400f801200040fe800b00da221c05480f100c60004004806d04f61cac1d586590cc2198c8e98a591372222409a82c1001a00a41128abd125a1b343d38111048617842208b5a801b0004004802f00d1002e01f800180020044004800b015203fc07c8147085a05ac0ba800d0202041c0ec86c51b6d00360548013001100060058005001200040748761022e0202000c00b001e00740028009022e029400d83ab03fa028432c800d0002222c44382cd0f8e00ac012804720a1009600480f901fe00940b3810702fe03cc0974025801203e405480ff020200940df810c80571b8c7754025800a1d6c00480ff01aa03dc2da848105690076002800b0012045c07c875b0dc2070c0a981890fb6362409d8eeb00ea057c0398173002e042421f807e801f002c002875b0152002408b80ad03fa0284019800f1e0a003400080368017001489f800900b200ac0028025001600740fe807d049500ae00280250016007400483ab03fa01f401586371a2e222c443852702c900ae012800b0012001400e807d03fa00bc2be806720a200ec37f80c6804b0014044875d01d1002e002913f0eb6002407f81410316050c01281930aee023420280590016011405d400b800a44fc012800901fe03c408f8141031603d402c81fd0152050c2bb8193011a092c32186f102b603e4097822718b6060c5fe803924020272002c009000a10b40ba814701f2002c05480ff002205ac015810102ce041c0968e0103b21b1445d402b800a0044004842d02ea051c00580a90027316c07c80ff08a6110c1908e5903b2041c07e8ef6800b0014015800b002603bc05d8157001201040a88065010709b405e406581de02a408a800901fe016c05a82211a45004e002802b01d202ec0058009022e07c4009801e8057002c06b80050016002408b808101d209441a18254800b07f4002800b003702a400481171e090016041800500561cac00d809e80570014005802b01062ae400480ff00b62b2436f87650eae2b8a015c00500161d940308083001203fc02d802b01f20194054924f01262af456e8a5914e22ab44968e030222386c1cf93290bc209dc15381590946244444481e310ea04cc12380d50b7a0adc0b38e010209024e00587650dbe02a40588093028a1a2c6788c2314a639446858f071cc2091c71a4093836602a4005924f00120eac55481cd1f721f1c3e886ab090202e2041c00501ae002a032c00b000a0024020c0ff00561b7c1e987650fb6204416983b701ba1ef42de8e27161a118a01cc53709fe0d6a016c4df03923ca437182ba800b00e40058009022e0694054800b0012045c0028039001a493c37983ab0cb2221c44582cd005a2bd453e8afb04a206cc90984d5024202e4400845b03be1294363402d8cb200241d58ea11fae0104577820b04ee04844af802c808319647eb8ea100120eac0e08205015500e600280090016006c00fc02f016d006e054924f00120eac04140058016002408b80a9249e006c00f800d000a00cc02780378132175a019c4df037a0724091814b024a173a002c00b0012045c00d801f0152014400280370015006e054800b249e006c55c8033155a002404c80b68067002406d802e801f002408b800e80370d0c005400f837a0322006c0a914ca29740718a5e8017003c005800d0169002e054800f022a0104005400d82d6002e007800d02a202ec00580ef02ae02f4136800f0112002c077800d02a207f466c80bd003602ec054811502ae002402a8e6f019a09dc4af8029010208740ac865b005b077c0dd402981f203fc3b880f100ca039c374810d02fe06fa00dc00f01d200340a880bb042a003c04486cb0176002c077815703fa02f40198dcb1c8a26ec348836c801b1e3400780bb001603bc04480bd02c201e2005c02d001a003c005825902a200240a6803f0102003c05d8089015204540ab81fd017a006c3428bdf019a192c10e8807084a08bc1de8275042e00a2016c00f03f202ec0b7800f01520034005802d007e034c04081f902a2003c05a80bb015204547018157017a08840668d0b066a0464783400d801a003c074800b02a202a408a8157001203e401c842d02d6067c05a80810b0604448b783ff0bc20cc41998803021e0f4201cc00d001e002c05d82150037003c6c180bc801b003c0fc80bb02de003c00581f9017608540748089001a482c040400d801203e4007800b03f202ec10a84df01fe03c40c58143020614dc04684ff1c7e0d6a005c0a9001e045400480ff002202ec010800b00360032005c00f002202ec0b7800a801b034405a400b801e009404080e9001209440548021002202ec044811502ae0eac9988dfd0892074c068822f173e02f43428bdf001a12ac22a800a804b0044004813103a2068a010c0110012012c0e784df004a03e402480390a5a14f42c9400f8042003c0a68008804307f4010408f888e009c0c980fd1d0901c607c84f70562312472185150c021aa2034c0090152070c06e87c7110e190c32c8071125a19fc5b192a880a74ccc0ba404d89be03fc07c80f10316050c0ee81af09fe1582016c4df001202a443681b103922ed407586e922be)) (q (ReplayFast.packedGroup 5 0x5ac003c001000a3d44003800f0016001c0068001000a081c327877b20a60eda006c0050002001c7a8800d001f00c470a828e801b0d0c00540078002001c7a8800f0002004c3fe800d1ea20014000820d13ce0a3a009c00b001a06f401a400d80023d440b78001000e3d44006802f001d003600080071ea20034007c031051e00040028fb9040d003600081791ea22c54000800b0fb61b840ae82951ea21ff401a87bd10b2140c0008179083a02bc0b48127019e01ba003c001051e07f4000800500163d440b4800d003e09940188007014e190c07f8e4508e219fc0bb802d186e21546dc400d8002002c7a88179083a229c1a1800680170014000800b02c63d4414781fd0c92003400780ff01f2004c2268206802700041478685025607fc45287fd0b8e005c2ff8012802f276c00240138b1e004c07c81c3004e215437681b5029201cc9998017032a1f02009c0f901e2062c0da808f19e610ac08481c517f9003e00081fd00160a3c7a8868505e9003600080051ba20992005c001000a3d4414781fd0016003410386590002003c185802f02123dbc106400f84960012006c0010016058c7a88169001a0a543af800f19160992007c04b00910036000800b09be03e407f81fd1ea203c40c5815b0286040c29b807b034206bc113814f007248045fe400b800207f40b48f5102f2002c000828f040e107473685e5114e202c1028001000a058c2e28001000a00240b18fed242e0562005c001015e05e40fe828f1ea205a4006829503ae07fc09c800a801b00040bc81fd051e3d4401e800b98160832004c00104fd001608d8001800a00040068009001e055c06b80ef029a02ec020808302a10016007800d001200040a680bb02ae00140b6800b01de02f41368160801f0024000814d001a003c06b8064801f0024000814d001a00140b68089001603bc02a8079005100360008009029a006c054800f1e0a004c000800d0e5607f401d80190f8e30e404f401b800a1d6c006800100c21b7c6c48075002602a40078051001203fc02d817704fa01da009c00d01ae0002006c0010012053400780050026025400686f119d2001456c876314e1004e006800f000a0ddc45f80a900a2000400480ff01f23c1402b824b0026190c00d801d02fa008404b808a8043000400486a900a64a1200ec00901f20004054805101fe04246b1808b0d51006e26f80090336006c0c985cf027a123c0bf401b89be002400080050eb6061407e85c3011a17ec25991af0a0a01d4354810902ea05f41508016801b003c002801b012a02a400081cb00120ddc45f8f05002601c4006401b801e001400081cb06ee) (q (ReplayFast.packedGroup 4 0x3d440018207051e3ee40008299000d00260008007001200545fd4009800200141478009001607f472a400980020014004803100223d4400182070016193c2be828f03fa1a140c6400b8002000c103800b03fe16e40028001000e000c103828f0cb207e40fe80e4801700040048005000e1dbc0018207051e19640fc81fd1ea2033c02181ab00160a740c7400b8c0e13a425c855a8007001c06b8003001607e40b5800103fe083414e8d7480070004147800b03fe000c1068d9d000200140048007001a01340fe828f1ea201b402e826509be0eac0b185c5014e0a34321865f026a0af4007801300ea03f405f85ce8027001c3b7800b00a203e407f84990aee15c427286a90e9a044c1eb933300d5003e26f81c9030206140c94003800a000400680f903fa0a3c005800710da163c0d380311caa21b42c781a7039206c45da86e900050036000800d052a07f414781791ea2002c0ff83871f4e003c4e3820c801f002c0038085000a17fc759819b0c86092a006c001000a001c1478f5101e2017a005c0010256002c008816b05e60032005c001001604ac0bc8f51083a07f424180fb000e033c09f86708017000400280071ea20a3c067805e800f000400381f9051e002c106816900220994369800d02aa05c2006c00103f208342c180de8017) (ReplayFast.packedGroup 1 0x1000e002436f800303f221a440c874107aa083414e8022800700040028003040e0a3c00380090eca1b7c0fe800b0eae0832005c001000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457822 : (runProg 6 (evenMask 217) (s2457822,get4 s2457822 0) p2457822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h91 h96 h100 h112 h120 h122 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2818,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z3967,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1514,Z2252⟩,⟨⟨(R u7 Z296 7),Z3158,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,Z4052,Z989,Z989⟩,Z1693,Z2383⟩,⟨⟨Z469,Z3422,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2554⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1377 27),(R u57 Z2074 57),Z2688⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2841 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3987,Z863,Z863⟩,Z1550,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3221,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z4085,Z1032,Z1032⟩,Z1744,Z2404⟩,⟨⟨(R Z521 u91 91),Z3500,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1920 6),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1418 96),Z2112,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u120 Z2906 120) u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,Z4009,Z895,Z895⟩,(R u96 Z1619 96),(R Z2328 u125 125)⟩,⟨⟨(R Z391 u137 137),Z3267,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1065 6),Z4126,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1798,(R (R Z2458 u44 44) u176 176)⟩,⟨⟨Z557,Z3610,Z557,Z557⟩,(R u121 Z1261 121),Z1958,Z2623⟩,⟨⟨(R u7 Z704 7),Z3927,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1453 u61 61) u157 157),Z2156,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u91 91),Z4029,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1650 1),Z2346⟩,⟨⟨Z434,Z3372,Z434,Z434⟩,⟨Z1105,(R Z4145 u112 112),Z1105,Z1105⟩,(R u100 Z1846 100),(R u121 Z2519 121)⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,Z1312,(R u71 Z1999 71),Z2656⟩,⟨⟨(R Z760 u32 32),Z3945,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2783 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3973,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1519 96),Z2259⟩,⟨⟨(R u71 Z302 71),(R (R (R Z3180 u58 58) u61 61) u190 190),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z4056,Z1001,Z1001⟩,(R Z1715 u36 36),Z2387⟩,⟨⟨(R u27 Z477 27),Z3441,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1155 71),Z1892,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3866,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1384 27),(R u57 Z2081 57),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2846,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3995,Z872,Z872⟩,(R u96 Z1562 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3234 u59 59) u61 61) u191 191),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4113,Z1039,Z1039⟩,Z1763,Z2422⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,(R u57 Z1223 57),(R u6 Z1925 6),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1425 u91 91),Z2126,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z141,(R (R u120 Z2910 120) u128 128),Z141,Z141⟩,⟨(R u27 Z900 27),Z4013,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1627 96),Z2332⟩,⟨⟨(R u65 Z403 65),Z3318,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z4131,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1830 100),Z2488⟩,⟨⟨Z563,Z3633,Z563,Z563⟩,Z1275,(R u7 Z1968 7),Z2638⟩,⟨⟨(R u71 Z720 71),Z3933,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,Z2165,Z2758⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u121 Z3036 121),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z4034,Z951,Z951⟩,(R u1 Z1658 1),Z2361⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1850 100),(R u121 Z2528 121)⟩,⟨⟨(R Z601 u5 5),Z3746,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R u71 Z2004 71),(R u100 Z2676 100)⟩,⟨⟨(R u96 Z777 96),Z3951,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1490,Z2203,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2833 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3977,Z840,Z840⟩,Z1525,(R u100 Z2269 100)⟩,⟨⟨(R u71 Z310 71),Z3204,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1013,Z4061,Z1013,Z1013⟩,(R u100 Z1722 100),Z2392⟩,⟨⟨(R u27 Z484 27),Z3469,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1187 u32 32) u56 56),(R Z1902 u69 69),Z2568⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R u121 Z2096 121),Z2703⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2858,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,(R Z3999 u112 112),Z878,Z878⟩,(R u96 Z1570 96),Z2311⟩,⟨⟨(R u1 Z373 1),Z3256,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z4117,Z1048,Z1048⟩,(R u100 Z1774 100),(R Z2429 u112 112)⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1941 70),Z2607⟩,⟨⟨(R u7 Z688 7),Z3919,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1431,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2733⟩⟩,⟨⟨⟨Z188,(R u57 Z2928 57),Z188,Z188⟩,⟨(R u27 Z907 27),Z4018,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R u96 Z1636 96) u128 128),Z2336⟩,⟨⟨(R u65 Z411 65),Z3322,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z4135,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1835 100),(R u57 Z2497 57)⟩,⟨⟨Z569,Z3644,Z569,Z569⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1976 7),Z2642⟩,⟨⟨(R u71 Z727 71),Z3937,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,(R Z2169 u122 122),Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3052,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z975 u148 148),(R Z4040 u112 112),(R Z975 u148 148),(R Z975 u148 148)⟩,(R u65 Z1673 65),Z2372⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4155,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,Z2537⟩,⟨⟨Z610,Z3773,Z610,Z610⟩,(R u27 Z1336 27),(R u100 Z2038 100),(R u120 Z2680 120)⟩,⟨⟨(R u1 Z798 1),Z3959,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1502 u32 32),Z2214,(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2837 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3981,Z854,Z854⟩,(R u27 Z1545 27),Z2278⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),Z4081,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1730 100),Z2396⟩,⟨⟨Z501,Z3488,Z501,Z501⟩,(R u120 Z1196 120),(R u6 Z1912 6),Z2574⟩,⟨⟨(R u70 Z661 70),Z3901,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1414 96),(R u121 Z2104 121),Z2710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2892 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z4003,Z886,Z886⟩,(R u96 Z1614 96),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z382 1),(R (R Z3260 u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1055 u69 69),Z4122,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1780 100),(R Z2433 u112 112)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3599,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1249 121),(R u70 Z1949 70),(R Z2617 u179 179)⟩,⟨⟨(R u7 Z697 7),(R Z3923 u112 112),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,Z2147,Z2742⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z2938 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z925,(R Z4024 u112 112),Z925,Z925⟩,Z1640,Z2341⟩,⟨⟨Z425,Z3328,Z425,Z425⟩,⟨(R u70 Z1099 70),(R Z4140 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1839 100),(R u57 Z2505 57)⟩,⟨⟨Z576,Z3663,Z576,Z576⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1991 71),Z2646⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,(R Z1477 u125 125),Z2185,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3100 u122 122) u128 128),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4045,Z980,Z980⟩,(R u65 Z1681 65),(R Z2378 u112 112)⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4160,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2547⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2064,(R u120 Z2684 120)⟩,⟨⟨(R u1 Z806 1),(R Z3963 u112 112),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1510 96),Z2220,Z2797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2819,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z826 65),Z3968,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1516,Z2253⟩,⟨⟨(R u7 Z297 7),Z3172,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4053,Z998,Z998⟩,Z1698,Z2384⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,(R u71 Z1150 71),Z1886,Z2557⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1378 27),(R u57 Z2076 57),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2843,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3988,Z866,Z866⟩,(R u27 Z1552 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3231,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z4087,Z1034,Z1034⟩,Z1746,Z2419⟩,⟨⟨(R Z524 u91 91),Z3501,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u120 (R u96 Z1207 96) 120),(R u6 Z1921 6),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1419 96),Z2117,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u120 Z2907 120) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z896,Z4010,Z896,Z896⟩,(R u96 Z1621 96),Z2329⟩,⟨⟨(R u65 Z396 65),Z3270,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4127,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1826 100),(R Z2459 u176 176)⟩,⟨⟨Z558,Z3611,Z558,Z558⟩,(R Z1263 u91 91),(R u7 Z1962 7),Z2627⟩,⟨⟨(R u7 Z706 7),Z3928,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1454 u61 61) u157 157),Z2158,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z3026 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z948 u91 91),Z4030,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1653 1),Z2348⟩,⟨⟨Z437,Z3373,Z437,Z437⟩,⟨Z1110,(R Z4146 u112 112),Z1110,Z1110⟩,(R u100 Z1847 100),(R u121 Z2522 121)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2662⟩,⟨⟨(R Z763 u32 32),Z3946,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1486,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3974,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1520 96),(R u100 Z2263 100)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3181 u58 58) u61 61) u190 190),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z4057,Z1002,Z1002⟩,(R Z1716 u36 36),Z2388⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,(R u71 Z1156 71),Z1895,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3868,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1385 27),(R u57 Z2083 57),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2847,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3996,Z873,Z873⟩,(R u96 Z1563 96),Z2303⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3236 u59 59) u191 191),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4114,Z1041,Z1041⟩,(R Z1768 u36 36),Z2424⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,(R u57 Z1225 57),(R u70 Z1935 70),Z2594⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,Z2135,Z2729⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R u120 Z2911 120) u128 128),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z902,Z4014,Z902,Z902⟩,(R u96 Z1630 96),Z2333⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),(R Z4132 u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1831 100),(R u57 Z2490 57)⟩,⟨⟨Z564,Z3635,Z564,Z564⟩,Z1277,(R u7 Z1971 7),Z2639⟩,⟨⟨(R u71 Z721 71),Z3934,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,(R Z2166 u122 122),Z2759⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z3037 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z4037,Z954,Z954⟩,(R u1 Z1659 1),Z2362⟩,⟨⟨Z446,Z3380,Z446,Z446⟩,⟨(R u7 Z1122 7),Z4151,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1851 100),(R u121 Z2529 121)⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),Z2005,Z2677⟩,⟨⟨(R Z787 u112 112),Z3952,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1491,Z2206,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2834 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3978,Z845,Z845⟩,Z1526,(R Z2272 u112 112)⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1017,Z4062,Z1017,Z1017⟩,Z1724,Z2393⟩,⟨⟨(R u27 Z490 27),Z3470,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u96 Z1191 96),(R Z1904 u69 69),Z2570⟩,⟨⟨(R u6 Z650 6),Z3898,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,(R u121 Z2098 121),Z2704⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2886 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,(R Z4000 u112 112),Z880,Z880⟩,Z1575,Z2315⟩,⟨⟨(R u1 Z376 1),Z3257,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z4118,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1775 100),(R Z2430 u112 112)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3546,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1944 70),Z2613⟩,⟨⟨(R u7 Z691 7),Z3920,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1433,(R (R Z2142 u58 58) u170 170),Z2736⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z913 27),Z4021,(R u27 Z913 27),(R u27 Z913 27)⟩,(R (R u96 Z1637 96) u128 128),Z2337⟩,⟨⟨Z417,Z3323,Z417,Z417⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1836 100),(R u57 Z2499 57)⟩,⟨⟨Z572,Z3645,Z572,Z572⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1977 7),Z2643⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,Z2170,Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3088,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z976 u148 148),Z4041,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u65 Z1675 65),Z2374⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4156,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,Z2541⟩,⟨⟨Z612,Z3810,Z612,Z612⟩,(R u27 Z1339 27),(R u120 Z2040 120),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z800 1),Z3960,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1505 u32 32),Z2217,(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2838 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3982,Z856,Z856⟩,(R u27 Z1546 27),Z2280⟩,⟨⟨Z315,(R (R Z3210 u122 122) u128 128),Z315,Z315⟩,⟨(R Z1027 u5 5),(R Z4082 u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1731 100),Z2398⟩,⟨⟨Z504,Z3489,Z504,Z504⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1914 6),Z2577⟩,⟨⟨(R u70 Z664 70),Z3902,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,(R u121 Z2106 121),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2895 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z4004,Z889,Z889⟩,(R u96 Z1615 96),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z383 1),(R (R Z3261 u125 125) u128 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z4123,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2439⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,(R u121 Z1251 121),(R u70 Z1950 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),(R Z3924 u112 112),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1450 u61 61) u157 157),Z2148,Z2745⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z2942 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z928,Z4025,Z928,Z928⟩,(R u1 Z1644 1),Z2342⟩,⟨⟨Z428,Z3351,Z428,Z428⟩,⟨(R u70 Z1100 70),(R Z4141 u112 112),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1841 100),(R u57 Z2506 57)⟩,⟨⟨Z577,Z3665,Z577,Z577⟩,Z1303,(R u71 Z1993 71),Z2647⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R Z1478 u125 125),Z2188,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3101 u122 122) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,Z4046,Z982,Z982⟩,(R u65 Z1682 65),(R Z2379 u112 112)⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4161,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2548⟩,⟨⟨Z619,Z3818,Z619,Z619⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u57 Z2067 57),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u1 Z811 1),(R Z3964 u112 112),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1511 96),Z2221,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2820,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z828 65),Z3969,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1517,(R u100 Z2257 100)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3178,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4054,Z999,Z999⟩,Z1701,Z2385⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,(R u71 Z1152 71),Z1889,Z2560⟩,⟨⟨(R Z631 u69 69),Z3825,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1379 27),(R u57 Z2078 57),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨Z35,Z2844,Z35,Z35⟩,⟨Z868,Z3993,Z868,Z868⟩,(R u27 Z1553 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3232 u59 59) u61 61) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z4088,Z1035,Z1035⟩,Z1757,Z2420⟩,⟨⟨(R Z525 u91 91),Z3505,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1216,(R u6 Z1923 6),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1420 96),Z2122,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2908 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,Z4011,Z897,Z897⟩,(R u96 Z1624 96),Z2330⟩,⟨⟨(R u65 Z399 65),Z3276,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4129,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1827 100),(R (R Z2460 u44 44) u176 176)⟩,⟨⟨Z559,Z3613,Z559,Z559⟩,Z1269,(R u7 Z1965 7),Z2632⟩,⟨⟨(R u71 Z714 71),Z3929,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,Z2161,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z3027 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z949 u91 91),Z4031,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1655 1),Z2351⟩,⟨⟨Z440,Z3375,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1848 100),(R u121 Z2523 121)⟩,⟨⟨Z596,Z3703,Z596,Z596⟩,(R Z1318 u122 122),(R u71 Z2002 71),(R u120 Z2674 120)⟩,⟨⟨(R u96 Z768 96),Z3947,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1487,Z2201,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2829 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3975,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1522 96),(R u100 Z2264 100)⟩,⟨⟨(R u71 Z308 71),(R (R Z3182 u61 61) u190 190),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z4058,Z1003,Z1003⟩,(R u100 Z1720 100),Z2389⟩,⟨⟨(R u27 Z480 27),Z3445,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1158,(R Z1900 u69 69),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3895,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,Z2086,Z2700⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2849,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3997,Z875,Z875⟩,(R u96 Z1564 96),Z2304⟩,⟨⟨Z368,(R (R (R Z3237 u59 59) u61 61) u191 191),Z368,Z368⟩,⟨Z1043,(R Z4115 u112 112),Z1043,Z1043⟩,(R Z1769 u36 36),Z2425⟩,⟨⟨Z532,Z3522,Z532,Z532⟩,(R u57 Z1226 57),(R u70 Z1938 70),Z2598⟩,⟨⟨Z682,Z3917,Z682,Z682⟩,Z1429,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2730⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z2926 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z903 27),Z4015,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1634 96),Z2334⟩,⟨⟨(R u65 Z408 65),Z3320,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1832 100),(R u57 Z2493 57)⟩,⟨⟨Z565,Z3641,Z565,Z565⟩,Z1286,(R u7 Z1973 7),Z2640⟩,⟨⟨(R u71 Z723 71),Z3935,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R Z2167 u122 122),Z2760⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z3039 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z972 u148 148),Z4038,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1661 u161 161),Z2363⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u7 Z1124 7),Z4152,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨Z607,Z3757,Z607,Z607⟩,(R u27 Z1333 27),Z2011,(R u120 Z2678 120)⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,Z1499,Z2211,(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2835 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3979,Z847,Z847⟩,Z1532,Z2276⟩,⟨⟨(R u71 Z312 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z4079,Z1019,Z1019⟩,Z1725,Z2394⟩,⟨⟨(R u27 Z493 27),Z3471,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u120 Z1193 120),Z1905,Z2571⟩,⟨⟨(R u6 Z651 6),Z3899,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1412 96),(R u121 Z2100 121),Z2706⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2888 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z4001,Z882,Z882⟩,Z1576,Z2317⟩,⟨⟨(R u1 Z377 1),(R (R Z3258 u125 125) u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z4120,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1777 100),(R Z2431 u112 112)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3550,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u70 Z1946 70),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2738⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z2936 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z916 27),Z4022,(R u27 Z916 27),(R u27 Z916 27)⟩,(R (R u96 Z1638 96) u128 128),Z2339⟩,⟨⟨Z421,Z3324,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1837 100),(R u57 Z2502 57)⟩,⟨⟨Z574,Z3651,Z574,Z574⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1978 7),Z2644⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2181,Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3098,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z977 u148 148),Z4042,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u65 Z1676 65),(R Z2376 u112 112)⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4157,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),Z2542⟩,⟨⟨Z613,Z3813,Z613,Z613⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u120 (R u100 Z2043 100) 120),Z2682⟩,⟨⟨(R u1 Z802 1),Z3961,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1508 96),Z2218,(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2839 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3983,Z858,Z858⟩,(R u27 Z1547 27),Z2281⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z4083,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1733 100),Z2399⟩,⟨⟨Z507,Z3491,Z507,Z507⟩,(R u96 Z1200 96),(R u6 Z1915 6),Z2583⟩,⟨⟨(R u70 Z667 70),Z3903,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,(R u121 Z2107 121),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2898 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z4005,Z892,Z892⟩,(R u96 Z1616 96),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z385 1),(R Z3263 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,(R Z4124 u112 112),Z1057,Z1057⟩,Z1786,(R (R Z2456 u44 44) u176 176)⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,(R u121 Z1252 121),(R u70 Z1951 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z3925,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1451 u61 61) u157 157),Z2152,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2943 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z4026,Z931,Z931⟩,(R u1 Z1647 1),Z2343⟩,⟨⟨Z431,Z3352,Z431,Z431⟩,⟨(R u70 Z1102 70),(R Z4142 u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1842 100),Z2511⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,Z1307,(R u71 Z1994 71),Z2649⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,(R Z1479 u125 125),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3102 u122 122),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,Z4047,Z984,Z984⟩,(R u65 Z1685 65),(R Z2381 u112 112)⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2551⟩,⟨⟨Z622,Z3820,Z622,Z622⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2070 57),(R u120 Z2686 120)⟩,⟨⟨(R Z814 u145 145),Z3965,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1512,Z2222,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2821,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1518 96),(R u100 Z2258 100)⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3179 u58 58) u61 61) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,(R Z4055 u112 112),Z1000,Z1000⟩,Z1710,Z2386⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,(R u71 Z1153 71),Z1890,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,(R u27 Z1383 27),(R u57 Z2080 57),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2845,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z871,Z3994,Z871,Z871⟩,(R Z1558 u32 32),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3233 u59 59) u61 61) u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z4089,Z1037,Z1037⟩,Z1760,Z2421⟩,⟨⟨(R Z526 u91 91),Z3517,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u6 Z1924 6),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2124,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u120 Z2909 120) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z4012,Z898,Z898⟩,(R u96 Z1625 96),Z2331⟩,⟨⟨(R u65 Z402 65),Z3317,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4130,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1828 100),(R (R Z2461 u44 44) u176 176)⟩,⟨⟨Z560,Z3632,Z560,Z560⟩,Z1274,(R u7 Z1967 7),Z2633⟩,⟨⟨(R u71 Z717 71),Z3930,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R Z2164 u122 122),Z2753⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z3028 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z950 u91 91),Z4032,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1656 1),Z2360⟩,⟨⟨Z442,Z3376,Z442,Z442⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1849 100),(R u121 Z2525 121)⟩,⟨⟨Z599,Z3706,Z599,Z599⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2675⟩,⟨⟨(R u96 Z771 96),Z3948,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1488,Z2202,Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2830 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3976,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1523 96),Z2265⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4060,Z1004,Z1004⟩,(R u100 Z1721 100),Z2390⟩,⟨⟨Z481,Z3446,Z481,Z481⟩,Z1163,(R Z1901 u69 69),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3896,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R u121 Z2093 121),Z2701⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2850,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3998,Z876,Z876⟩,(R u96 Z1569 96),Z2306⟩,⟨⟨(R u1 Z370 1),Z3254,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4116,Z1045,Z1045⟩,(R u100 Z1773 100),Z2427⟩,⟨⟨Z533,Z3524,Z533,Z533⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1940 70),Z2606⟩,⟨⟨Z686,Z3918,Z686,Z686⟩,Z1430,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2732⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z2927 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z905,Z4016,Z905,Z905⟩,(R (R u96 Z1635 96) u128 128),Z2335⟩,⟨⟨(R u65 Z409 65),Z3321,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z4134,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1833 100),(R u57 Z2496 57)⟩,⟨⟨Z566,Z3642,Z566,Z566⟩,(R Z1290 u154 154),(R u7 Z1974 7),Z2641⟩,⟨⟨(R u71 Z726 71),Z3936,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R Z2168 u122 122),Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3050 u91 91),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u148 148),Z4039,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4153,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨Z609,Z3769,Z609,Z609⟩,(R u27 Z1334 27),(R (R Z2034 u36 36) u56 56),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u1 Z795 1),Z3958,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2213,(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2836 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3980,Z849,Z849⟩,Z1534,Z2277⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z4080,Z1022,Z1022⟩,Z1727,Z2395⟩,⟨⟨Z496,Z3472,Z496,Z496⟩,(R u96 Z1194 96),(R u6 Z1909 6),Z2573⟩,⟨⟨(R u6 Z653 6),Z3900,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1413 96),(R u121 Z2102 121),Z2707⟩⟩,⟨⟨⟨Z88,(R u120 Z2889 120),Z88,Z88⟩,⟨Z884,Z4002,Z884,Z884⟩,(R Z1586 u91 91),Z2320⟩,⟨⟨(R u1 Z379 1),(R (R Z3259 u125 125) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z4121,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1778 100),(R Z2432 u112 112)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3598,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u70 Z1947 70),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3922,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1436,Z2144,Z2739⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z2937 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z4023,Z921,Z921⟩,(R (R u96 Z1639 96) u128 128),Z2340⟩,⟨⟨Z424,Z3327,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1838 100),(R u57 Z2503 57)⟩,⟨⟨Z575,Z3661,Z575,Z575⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1988 71),Z2645⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),Z2183,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3099 u122 122) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z978,Z4043,Z978,Z978⟩,(R u65 Z1679 65),(R Z2377 u112 112)⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R Z1132 u151 151),Z4159,(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1875 u5 5),Z2545⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u120 (R u100 Z2049 100) 120),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z804 1),Z3962,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1509 96),Z2219,Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2840 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3984,Z860,Z860⟩,Z1549,Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3220,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z4084,Z1031,Z1031⟩,Z1736,Z2401⟩,⟨⟨Z513,Z3495,Z513,Z513⟩,(R u120 Z1202 120),(R u6 Z1918 6),Z2586⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u121 Z2109 121),Z2719⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2904 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z4006,Z894,Z894⟩,(R u96 Z1618 96),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3265,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z556,Z3606,Z556,Z556⟩,(R u121 Z1260 121),Z1952,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z703 7),Z3926,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1452 u61 61) u157 157),Z2154,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2944 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z937,Z4027,Z937,Z937⟩,(R u1 Z1649 1),Z2345⟩,⟨⟨Z433,Z3353,Z433,Z433⟩,⟨(R u70 Z1103 70),(R Z4144 u112 112),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1843 100),(R u121 Z2516 121)⟩,⟨⟨Z579,Z3689,Z579,Z579⟩,Z1309,(R u71 Z1997 71),Z2651⟩,⟨⟨Z752,Z3944,Z752,Z752⟩,(R Z1480 u125 125),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3104 u122 122) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4049,Z986,Z986⟩,Z1687,Z2382⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2553⟩,⟨⟨Z625,Z3821,Z625,Z625⟩,Z1375,(R u57 Z2072 57),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z821 65),Z3966,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1513,(R u100 Z2251 100),Z2817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457822 ok2457822)
