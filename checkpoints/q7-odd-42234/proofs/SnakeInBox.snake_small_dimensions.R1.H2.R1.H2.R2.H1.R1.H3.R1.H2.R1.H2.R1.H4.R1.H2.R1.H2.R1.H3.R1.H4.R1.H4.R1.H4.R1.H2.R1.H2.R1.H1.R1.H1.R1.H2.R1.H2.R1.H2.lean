import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16107044871) (lf 548883) (lf 548883)) (lf 3288719399) (lf 129207314784459) (lf 1925227)) (node (node (lf 116560313385109) (lf 128654135607336) (lf 116560313385109) (lf 116560313385109)) (lf 7010591510958326464662) (lf 119311307530437) (lf 131407411994831)) (node (node (lf 12684861589) (lf 117661971955796) (lf 12684861589) (lf 12684861589)) (lf 95509714816837451367415836) (lf 122610245066955) (lf 141304358756543)) (node (lf 125905692598437) (lf 141300197744825) (lf 436900846807679008) (lf 3309861))) (node (node (node (lf 237585) (lf 13422960712) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 15906480325) (lf 68727060930661)) (node (node (lf 117658348617879) (lf 138550545711156) (lf 117658348617879) (lf 117658348617879)) (lf 35737953542169) (lf 135804653084887) (lf 141303419347121)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 68725987057749) (lf 141304224686305)) (node (lf 15503646887) (lf 1613893) (lf 1876195) (lf 3195211))) (node (node (node (lf 1302673) (lf 16107315312) (lf 1302673) (lf 1302673)) (lf 7084346957107568115856) (lf 14966972615) (lf 132507057823917)) (node (node (lf 119309428007063) (lf 109963645616186) (lf 119309428007063) (lf 119309428007063)) (lf 101716973658265) (lf 48934106603545) (lf 17114783927)) (node (node (lf 123708011454623) (lf 131956697071716) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 69825364451415) (lf 3350935)) (node (lf 1342104577880981547) (lf 47833655337027) (lf 7449927719) (lf 10200743941))) (node (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 132506252353737) (lf 69826572574799)) (node (node (lf 120409073901723) (lf 125357211287616) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221082) (lf 119311441764553) (lf 68726725247036)) (node (lf 1859751) (lf 140200551866527) (lf 122610245099679) (lf 3195157)) (node (lf 7315267629) (lf 119310502125765) (lf 6913040425) (lf 17046683653)))) (node (node (node (node (lf 303109) (lf 10201735192) (lf 303109) (lf 303109)) (lf 7449468967) (lf 128657491869899) (lf 130307900137643)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 9076653869361651826838) (lf 118761551708308) (lf 140203773452495)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 122060489244874) (lf 1153061708850118878)) (node (lf 1368103) (lf 141300197728433) (lf 141302345490641) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 14362484822) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 109963377180726) (lf 1253401) (lf 1253401)) (lf 35737953443865) (lf 118211661586583) (lf 9445818464107209818288)) (node (node (lf 1318945) (lf 128657491050586) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 1157564759124345056)) (node (lf 26940786663461) (lf 46734412161093) (lf 1876069) (lf 3277149))) (node (node (node (lf 1695903) (lf 17046839422) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 53331750412361) (lf 139104127590573)) (node (node (lf 119309428007061) (lf 123157785346106) (lf 119309428007061) (lf 119309428007061)) (lf 833265998702641304) (lf 5973401673) (lf 1144050110474928310)) (node (node (lf 123708011454617) (lf 131956831289446) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405487) (lf 105785658228184424664121374) (lf 3195149)) (node (lf 12550774955) (lf 56630687883331) (lf 131407143526599) (lf 12482723845))) (node (node (node (lf 46732801122323) (lf 139648178307096) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 8855446076609906933904) (lf 69826438291503)) (node (node (lf 119859250970779) (lf 138551351017536) (lf 119859250970779) (lf 119859250970779)) (lf 1548349) (lf 119311441666201) (lf 17181941948)) (node (lf 1351717) (lf 9371810785588751548590) (lf 140202699579551) (lf 3162391)) (node (lf 11879686315) (lf 119311039013061) (lf 843817) (lf 12080021511)))) (node (node (node (node (lf 319495) (lf 12080783412) (lf 319495) (lf 319495)) (lf 12819243183) (lf 6241787981) (lf 1071986469458690218)) (node (node (lf 47832447049751) (lf 116560312827956) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 1761367) (lf 9372026984762097385646)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 139100906021037) (lf 999919527894007962) (lf 9445881518900173848766)) (node (lf 11745435815) (lf 9445602264933595545760) (lf 1153045214564909264) (lf 3309873))) (node (node (node (lf 1417373) (lf 15033573472) (lf 1417373) (lf 1417373)) (lf 132503030849709) (lf 7449862223) (lf 132507057873069)) (node (node (lf 3246879176145877778440) (lf 123157516910646) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106115288719541) (lf 8191327264458147414166) (lf 2023635)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244535) (lf 53332690034767) (lf 1157563658807279808)) (node (lf 101716168319113) (lf 117111747322053) (lf 125909316706469) (lf 3342701))) (node (node (node (lf 139273) (lf 102264782405656) (lf 139273) (lf 139273)) (lf 1532083) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 7969822186296669536392) (lf 131953878499386) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279256166205571098) (lf 53332287332377) (lf 1024059)) (node (node (lf 8265006124671624741008) (lf 138554169589866) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372703) (lf 123710025195679) (lf 3326221)) (node (lf 15772016811) (lf 127007486189767) (lf 1108016365720846502) (lf 14362001413))) (node (node (node (lf 83417800140907063963435012) (lf 105564391079976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34088619008038) (lf 14698602707) (lf 132507192090831)) (node (node (lf 4093878293) (lf 119860189937736) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 123709622395033) (lf 2089087)) (node (lf 10773348923201055662084) (lf 1581121) (lf 9371954918371161129118) (lf 3195163)) (node (lf 11879686309) (lf 936859236700815496) (lf 7584129065) (lf 13422362631)))) (node (node (node (node (lf 110512261243017) (lf 12483436602) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 13758980293) (lf 1941613)) (node (node (lf 118208171548823) (lf 125356405981236) (lf 118208171548823) (lf 118208171548823)) (lf 4362543159) (lf 423386749323493398) (lf 132507192107217)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 139101174472885) (lf 53332555816989) (lf 141304359002305)) (node (lf 127005338443943) (lf 4765294659) (lf 9445746397715736690848) (lf 3162439))) (node (node (node (lf 253969) (lf 15436226662) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 16040730831) (lf 139104127639757)) (node (node (lf 101715094462613) (lf 131953610063926) (lf 101715094462613) (lf 101715094462613)) (lf 106115288719513) (lf 9076798001593970114710) (lf 1728691)) (node (node (lf 87045020344130017658339344) (lf 138553498501216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356211759) (lf 53332690001951) (lf 3219847)) (node (lf 828755251310133384) (lf 116561924391109) (lf 125909249589412) (lf 3252619))) (node (node (node (lf 1187977) (lf 117657945423896) (lf 1187977) (lf 1187977)) (lf 32989107363860) (lf 132506252353743) (lf 62129856929895)) (node (node (lf 10404368998033204142098) (lf 116561118134336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399583387) (lf 53332287234073) (lf 876635)) (node (node (lf 1466533) (lf 139654889193596) (lf 1466533) (lf 1466533)) (lf 105015911309487) (lf 140202833862863) (lf 3260687)) (node (lf 3288703019) (lf 126457663258823) (lf 9076870067985174806694) (lf 15435874309))) (node (node (node (lf 117110136316053) (lf 119858042454056) (lf 117110136316053) (lf 117110136316053)) (lf 34088551759894) (lf 50583441154116) (lf 132507192058031)) (node (node (lf 10537361557) (lf 128656283091016) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 1008925627905540248) (lf 141304358953183)) (node (lf 12148121765) (lf 292768064666533920) (lf 53332690051105) (lf 3277089)) (node (lf 15906218149) (lf 1663051) (lf 925769) (lf 15033171975))))) (node (node (node (node (node (lf 1161964988953313284) (lf 16912449543) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 4228259887) (lf 129207314800843) (lf 495455339819909162)) (node (node (lf 116560313417877) (lf 131952670539816) (lf 116560313417877) (lf 116560313417877)) (lf 9076653869361651925158) (lf 119311307530389) (lf 131407411994799)) (node (node (lf 846764701413228692) (lf 119860995244116) (lf 846764701413228692) (lf 846764701413228692)) (lf 106115557187765) (lf 122610245066907) (lf 140204310388959)) (node (lf 125906229469349) (lf 106115691323553) (lf 436899747296051232) (lf 3211559))) (node (node (node (lf 368657) (lf 14227767313) (lf 368657) (lf 368657)) (lf 1450033) (lf 1062963875027697860) (lf 68727060930637)) (node (node (lf 117659959230615) (lf 139650057355316) (lf 117659959230615) (lf 117659959230615)) (lf 4362543157) (lf 135804250415303) (lf 1153054011731837136)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 53332555767837) (lf 141304224686273)) (node (lf 127005875364007) (lf 55530236715075) (lf 15772475619) (lf 3178833))) (node (node (node (lf 1433745) (lf 16912449553) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 16040714439) (lf 139104396091597)) (node (node (lf 88520954912905) (lf 116560715481146) (lf 88520954912905) (lf 88520954912905)) (lf 106115288604825) (lf 53332287348809) (lf 16577781975)) (node (node (lf 106113677893785) (lf 138553766936676) (lf 106113677893785) (lf 106113677893785)) (lf 69823216705591) (lf 52232909938719) (lf 3178761)) (node (lf 11745468587) (lf 47834058006599) (lf 6912794663) (lf 11274616837))) (node (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (lf 103915996881045) (lf 8265082710607389065360) (lf 69826572574767)) (node (node (lf 102265185861787) (lf 126456722931776) (lf 102265185861787) (lf 102265185861787)) (lf 855787295844155546) (lf 119311441764505) (lf 141304224653501)) (node (lf 1466539) (lf 140200551833775) (lf 140202699612367) (lf 3227925)) (node (lf 4094009381) (lf 119311039013063) (lf 925799) (lf 1187847)))) (node (node (node (node (lf 565253) (lf 11274616849) (lf 565253) (lf 565253)) (lf 7449600047) (lf 1679437) (lf 131407411962059)) (node (node (lf 47830836387863) (lf 102266661453876) (lf 47830836387863) (lf 47830836387863)) (lf 9076653868811560468630) (lf 972894631594852500) (lf 140203773452463)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 122060489244826) (lf 1153061708850118846)) (node (lf 56628540153895) (lf 141300197728417) (lf 141302345441489) (lf 3195179))) (node (node (node (lf 1286289) (lf 14630469649) (lf 1286289) (lf 1286289)) (lf 91882494582086001678942224) (lf 5302214727) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 116560447045686) (lf 18143619768341) (lf 18143619768341)) (lf 4362543145) (lf 122609976533143) (lf 1153054011731607728)) (node (node (lf 35736342749209) (lf 131956025983066) (lf 35736342749209) (lf 35736342749209)) (lf 9298010295745849426076) (lf 105181121517887267174711324) (lf 1157564759124345024)) (node (lf 2066251531580122365960) (lf 55531042054213) (lf 6778560549) (lf 3342685))) (node (node (node (lf 1695919) (lf 92369177608216) (lf 1695919) (lf 1695919)) (lf 1482931) (lf 62128917192783) (lf 9298240007368016167116)) (node (node (lf 6789122479188201341064) (lf 125356808634426) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 864792845495894168) (lf 5973401625) (lf 1040509)) (node (node (lf 7084274890716363292816) (lf 138553901154406) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 123710025195735) (lf 3244301)) (node (lf 15772000427) (lf 56630687948871) (lf 135805726941383) (lf 12885426181))) (node (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 8855446076609772716176) (lf 110620845065368920025317422)) (node (node (lf 1286173) (lf 139650862661696) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 123709622493385) (lf 140754468831420)) (node (lf 29140078370853) (lf 9371810785588751548574) (lf 9371954918371161194702) (lf 3211543)) (node (lf 11611234469) (lf 114912455598217) (lf 6912811049) (lf 12214255623)))) (node (node (node (node (lf 581639) (lf 12214255633) (lf 581639) (lf 581639)) (lf 16040468655) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 84022336846697872777953286) (lf 117659824472116) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3825655861) (lf 51682952798278) (lf 1974385)) (node (node (lf 10805829787) (lf 119861129461846) (lf 10805829787) (lf 10805829787)) (lf 139100906021021) (lf 53332555817045) (lf 1148553160883421374)) (node (lf 12282306727) (lf 9445602264933595480224) (lf 1013431976446263456) (lf 3277117))) (node (node (node (lf 1679517) (lf 15301640209) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 14027448523) (lf 139104127639781)) (node (node (lf 3246879176145877762056) (lf 125356540198966) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101717107974313) (lf 9076798002144061571222) (lf 2023603)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244527) (lf 69825498701915) (lf 3162371)) (node (lf 6789194545579406164104) (lf 125907840344261) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 270353) (lf 105563317338136) (lf 270353) (lf 270353)) (lf 1482805) (lf 114912858317001) (lf 9298226494919463764140)) (node (node (lf 7969822190145161576584) (lf 138550948364346) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 5973385289) (lf 1040491)) (node (node (lf 8265006124671490523280) (lf 139653681234026) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200686117047) (lf 123710025162959) (lf 3162383)) (node (lf 129205167055019) (lf 127008023060679) (lf 1071983720075411622) (lf 14630469637))) (node (node (node (lf 83418980732527781374738436) (lf 109962437656616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 34088619008022) (lf 119861130461395) (lf 132507192090799)) (node (node (lf 6241361941) (lf 123158724870216) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 1008925627905638600) (lf 8523604031)) (node (lf 11611218085) (lf 35738356260897) (lf 9371954918370892693662) (lf 3277083)) (node (lf 12685025453) (lf 972888033719779464) (lf 827465) (lf 14227767303)))) (node (node (node (node (lf 92369178460297) (lf 12885426193) (lf 92369178460297) (lf 92369178460297)) (lf 12819226791) (lf 15906480331) (lf 62129722712165)) (node (node (lf 118209782161559) (lf 126455917625396) (lf 118209782161559) (lf 118209782161559)) (lf 3825655849) (lf 119311441748167) (lf 141303419363505)) (node (node (lf 10671579287) (lf 128657222615126) (lf 10671579287) (lf 10671579287)) (lf 139101174472877) (lf 51133398294605) (lf 141304358904033)) (node (lf 127005875314855) (lf 5033730115) (lf 1153045214162190496) (lf 3227975))) (node (node (node (lf 385041) (lf 15704342545) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 13893198023) (lf 139104127639725)) (node (node (lf 119307280507029) (lf 138550679928886) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 1777753) (lf 135255098540210)) (node (node (lf 87046200935750735069642768) (lf 139653010145376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211743) (lf 69825498701903) (lf 3227907)) (node (lf 828759099802173576) (lf 125358017413317) (lf 1062975421309026468) (lf 3187075))) (node (node (node (lf 1319057) (lf 119856968712216) (lf 1319057) (lf 1319057)) (lf 30789882642452) (lf 123709085556937) (lf 69826572574827)) (node (node (lf 102815008792731) (lf 117660629778496) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 6510288921) (lf 876603)) (node (lf 1859749) (lf 105015911309471) (lf 140202833862815) (lf 3293455)) (node (lf 4094009387) (lf 126458200178887) (lf 7584145509) (lf 15704342533))) (node (node (node (lf 117110136348821) (lf 123156577386536) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841255) (lf 50583441154068) (lf 140203907735759)) (node (node (lf 12684861595) (lf 131954818023496) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 1008925627771322520) (lf 141304358953151)) (node (lf 15369347237) (lf 292768064398032928) (lf 53332555735073) (lf 3293473)) (node (lf 15906349229) (lf 12175256455500821782594) (lf 925737) (lf 15301640199))))) (node (node (node (node (node (lf 73733) (lf 17046683655) (lf 73733) (lf 73733)) (lf 3154468903) (lf 119860593524939) (lf 131407546245323)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 9076653869361651925142) (lf 119311307415701) (lf 140203773485263)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 122610245001371) (lf 140204310257855)) (node (lf 125906229502117) (lf 141300197744817) (lf 141302345490649) (lf 3227943))) (node (node (node (lf 630801) (lf 14228267092) (lf 630801) (lf 630801)) (lf 62126769446959) (lf 1695823) (lf 68727060930605)) (node (node (lf 963870386419859607) (lf 102266795671606) (lf 963870386419859607) (lf 963870386419859607)) (lf 3825639465) (lf 122609976631495) (lf 1153054011731837104)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697964) (lf 68725987057741) (lf 141304224555201)) (node (lf 1035927981531660455) (lf 46734412128323) (lf 1892579) (lf 3211601))) (node (node (node (lf 1695889) (lf 16912621692) (lf 1695889) (lf 1695889)) (lf 8855301943827497320592) (lf 16040845519) (lf 139104396091565)) (node (node (lf 119307817394325) (lf 117660227125306) (lf 119307817394325) (lf 119307817394325)) (lf 864792845495992488) (lf 6510288983) (lf 16577781943)) (node (node (lf 123705863938201) (lf 139653278580836) (lf 123705863938201) (lf 123705863938201)) (lf 69823216672815) (lf 69825364418639) (lf 3211529)) (node (lf 102816082665643) (lf 56630687899719) (lf 61029808136231) (lf 12080021509))) (node (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 846777897163571364) (lf 8855378520966094717072) (lf 69826438324327)) (node (node (lf 119857371906203) (lf 128655746220096) (lf 119857371906203) (lf 119857371906203)) (lf 846779546229620890) (lf 123709622509769) (lf 17181941996)) (node (lf 1859755) (lf 140200551833759) (lf 140202699612319) (lf 3277077)) (node (lf 7315234853) (lf 114912455614601) (lf 7584145449) (lf 10200743943)))) (node (node (node (node (lf 73735) (lf 11275477032) (lf 73735) (lf 73735)) (lf 11879702699) (lf 5167996997) (lf 131407411765419)) (node (node (lf 47832447000599) (lf 105565196386356) (lf 47832447000599) (lf 47832447000599)) (lf 1515577) (lf 117112082825364) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 131955623329876) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 122060489179290) (lf 1153061708849987774)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 141302345441441) (lf 3211569))) (node (node (node (lf 1417361) (lf 14630920282) (lf 1417361) (lf 1417361)) (lf 97318524526761) (lf 6375989319) (lf 139104396091627)) (node (node (lf 3246879176145877778452) (lf 117659958689846) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4362543129) (lf 135804116066455) (lf 1153054011597390000)) (node (node (lf 53328528793625) (lf 138553095848026) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808193998979228) (lf 1826911) (lf 1157564759124213952)) (node (lf 101716168335497) (lf 55531042086981) (lf 59380406452260) (lf 3318163))) (node (node (node (lf 113261375897744) (lf 98966247473176) (lf 113261375897744) (lf 113261375897744)) (lf 12550856883) (lf 62128917192781) (lf 9298240007368016167084)) (node (node (lf 7969714099905612644488) (lf 126456320278586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 864792845361676440) (lf 53332287332425) (lf 1024107)) (node (node (lf 8264866511433774596240) (lf 139653412798566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 123710025195727) (lf 3260685)) (node (lf 129205167038635) (lf 98531217785703672605851654) (lf 131407143297191) (lf 13422362629))) (node (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 14430150867) (lf 132507192090855)) (node (node (lf 2214830101) (lf 116561655005256) (lf 2214830101) (lf 2214830101)) (lf 35738222026797) (lf 123709622493337) (lf 16980476092)) (node (lf 55528894308389) (lf 9371810785588751483038) (lf 8265145767599913156766) (lf 3227927)) (node (lf 12684992683) (lf 972891882211819716) (lf 925797) (lf 12482723847)))) (node (node (node (node (lf 1122313) (lf 12215001142) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 7315497029) (lf 1062978719843958954)) (node (node (lf 84023517438318590189256710) (lf 119858847760436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558569) (lf 51682952798230) (lf 508967238280806448)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 106115557138605) (lf 53332555817037) (lf 141304359002353)) (node (lf 15503532199) (lf 9445602264933327044768) (lf 1153045214564909216) (lf 3350935))) (node (node (node (lf 1679533) (lf 15302008932) (lf 1679533) (lf 1679533)) (lf 132503030849705) (lf 14027448519) (lf 130307900350669)) (node (node (lf 88520954929301) (lf 126456051843126) (lf 88520954929301) (lf 88520954929301)) (lf 101717107974297) (lf 9076770979996205891734) (lf 1859795)) (node (node (lf 53330676293661) (lf 128657893703776) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 53332690001999) (lf 3187075)) (node (lf 828759099802173604) (lf 125908377215173) (lf 129757741859012) (lf 3309935))) (node (node (node (lf 401425) (lf 109961363914776) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 123709085573321) (lf 9298240007367613317292)) (node (node (lf 7969822190145161560200) (lf 139650460008506) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559963) (lf 5973385241) (lf 1040475)) (node (node (lf 1368229) (lf 138554572243056) (lf 1368229) (lf 1368229)) (lf 140200686117039) (lf 140202833862871) (lf 3211535)) (node (lf 15772115115) (lf 127008023109831) (lf 1108012517094375590) (lf 15033171973))) (node (node (node (lf 99516339658901) (lf 116559507521576) (lf 99516339658901) (lf 99516339658901)) (lf 30790016876566) (lf 1744981) (lf 140203907735783)) (node (node (lf 6241624093) (lf 125357748158536) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 1008925627905638552) (lf 69826371108926)) (node (lf 12148088997) (lf 35738356162593) (lf 9371950412022486253726) (lf 3211553)) (node (lf 15906250925) (lf 972891882211819656) (lf 827433) (lf 14362001415)))) (node (node (node (node (lf 109961364504713) (lf 12886089792) (lf 109961364504713) (lf 109961364504713)) (lf 16040452263) (lf 14027432133) (lf 68727060930667)) (node (node (lf 118209782210711) (lf 128654940913716) (lf 118209782210711) (lf 118209782210711)) (lf 3825655833) (lf 119311441748119) (lf 132507191877809)) (node (node (lf 12819095707) (lf 131955757547606) (lf 12819095707) (lf 12819095707)) (lf 139101174472861) (lf 68725718605909) (lf 141304358904001)) (node (lf 12282355879) (lf 5033746499) (lf 15504023779) (lf 3342663))) (node (node (node (lf 647185) (lf 15704662122) (lf 647185) (lf 647185)) (lf 132504104607917) (lf 14966972619) (lf 139104396091621)) (node (node (lf 88520954929289) (lf 139650191573046) (lf 88520954929289) (lf 88520954929289)) (lf 106115288703145) (lf 53332287348821) (lf 17114783975)) (node (node (lf 106113677910169) (lf 126459138850916) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 69825498701855) (lf 3260675)) (node (lf 828759099802157192) (lf 125358554316997) (lf 129757741613220) (lf 3219847))) (node (node (node (lf 1450129) (lf 123155503644696) (lf 1450129) (lf 1450129)) (lf 270246767524872212) (lf 132505178579145) (lf 62129856929839)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 5973286937) (lf 745531)) (node (lf 1400999) (lf 140200551866551) (lf 122610245099727) (lf 3326223)) (node (lf 3288703013) (lf 1646665) (lf 843877) (lf 16107044869))) (node (node (node (lf 98966516727957) (lf 125355600674856) (lf 98966516727957) (lf 98966516727957)) (lf 105015642742935) (lf 48384216432660) (lf 140203907735727)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 1794139) (lf 141304358887647)) (node (lf 15369412773) (lf 292766964886405152) (lf 436900847076180048) (lf 3195173)) (node (lf 1433647) (lf 120410416455883) (lf 7583899689) (lf 15435874311))))) (node (node (node (node (node (lf 172037) (lf 10200743953) (lf 172037) (lf 172037)) (lf 4228243495) (lf 128656686547147) (lf 131407546245291)) (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 9076626847213796245654) (lf 118761551708356) (lf 140203773485231)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 120410684874907) (lf 140203773386943)) (node (lf 1026919682631073957) (lf 141300197728441) (lf 123710025179297) (lf 3309863))) (node (node (node (lf 630829) (lf 14362001425) (lf 630829) (lf 630829)) (lf 62126769446957) (lf 5436465223) (lf 68726792429613)) (node (node (lf 117659959279767) (lf 105565330604086) (lf 117659959279767) (lf 117659959279767)) (lf 3825639449) (lf 122609976631447) (lf 1085498367919390896)) (node (node (lf 8191210140627843104918) (lf 126458467762266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697948) (lf 68725718556749) (lf 141303419248833)) (node (lf 1384489) (lf 55531042021443) (lf 1925347) (lf 3342673))) (node (node (node (lf 1433759) (lf 17046683665) (lf 1433759) (lf 1433759)) (lf 12282405043) (lf 1712209) (lf 139104127590605)) (node (node (lf 119307280490633) (lf 119859250413626) (lf 119307280490633) (lf 119307280490633)) (lf 864792845495992472) (lf 53332287348761) (lf 16577650871)) (node (node (lf 123708011454621) (lf 128658296356966) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 69825364418591) (lf 3178765)) (node (lf 129204361732267) (lf 47834057990211) (lf 60480052314150) (lf 12214255621))) (node (node (node (lf 29138736029715) (lf 138548666662936) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 8855446076609906966672) (lf 69826438291535)) (node (node (lf 119859250954395) (lf 131954281152576) (lf 119859250954395) (lf 119859250954395)) (lf 855786745484361882) (lf 123709622509721) (lf 140754468831420)) (node (lf 1017911383730471076) (lf 7084410014100092207262) (lf 140202699579599) (lf 3326229)) (node (lf 7315365933) (lf 119310502125705) (lf 843849) (lf 11274616839)))) (node (node (node (node (lf 188423) (lf 12080021521) (lf 188423) (lf 188423)) (lf 11879702695) (lf 5436448837) (lf 1071986469458690250)) (node (node (lf 47832446984211) (lf 109963242962996) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 118761551593620) (lf 9372026984762365821102)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 120410617757850) (lf 1153061708313116862)) (node (lf 10847144907794660253702) (lf 9445602264933595545776) (lf 141302345375905) (lf 3260721))) (node (node (node (lf 1679505) (lf 15033171985) (lf 1679505) (lf 1679505)) (lf 106114751783085) (lf 7449731143) (lf 132507057873101)) (node (node (lf 3246879172297385738248) (lf 119858981978166) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825541145) (lf 9076798002144061571270) (lf 2023651)) (node (node (lf 53330676293663) (lf 139652607492186) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 53332690034775) (lf 1157564758318907584)) (node (lf 101716705222821) (lf 97926681079912863791333380) (lf 130307497681093) (lf 3342687))) (node (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 1499315) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 7969822190145161576596) (lf 128655343566906) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 6510288981) (lf 1024091)) (node (node (lf 8265006124671624773776) (lf 131957099724906) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 140202833862875) (lf 3293453)) (node (lf 12550791339) (lf 118211393167559) (lf 1108016365720846534) (lf 14227767301))) (node (node (node (lf 46732801187861) (lf 102265856147496) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 14698586323) (lf 140203907735787)) (node (node (lf 6241394717) (lf 117661166649416) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 119311307448473) (lf 140754468831420)) (node (lf 55528894341157) (lf 9371810785588483047582) (lf 9371954918371161194654) (lf 3277079)) (node (lf 15906218155) (lf 7969930299079227113608) (lf 7584129097) (lf 12885426183)))) (node (node (node (node (lf 79791760605864921497911300) (lf 12482723857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226795) (lf 14027432139) (lf 1071985919098699946)) (node (node (lf 100615985504407) (lf 123157382692916) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558553) (lf 48384350666774) (lf 141303419363565)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 106115557138589) (lf 68725987057755) (lf 141304359002337)) (node (lf 100617059377319) (lf 9445602263833815416992) (lf 1153045214564843680) (lf 3178821))) (node (node (node (lf 112161730035856) (lf 15435874321) (lf 112161730035856) (lf 112161730035856)) (lf 132504104607919) (lf 14966989007) (lf 130307900350637)) (node (node (lf 84122774184073) (lf 128655075131446) (lf 84122774184073) (lf 84122774184073)) (lf 106115288719529) (lf 9076798002144061472918) (lf 1859763)) (node (node (lf 53330676293657) (lf 131956428636256) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956091) (lf 69825498701911) (lf 3195139)) (node (lf 792726454291169416) (lf 125908377247941) (lf 129757741858980) (lf 3342703))) (node (node (node (lf 663569) (lf 116558433779736) (lf 663569) (lf 663569)) (lf 32989107363876) (lf 132505178595529) (lf 1957999)) (node (node (lf 1269787) (lf 109964048269376) (lf 1269787) (lf 1269787)) (lf 103916399648923) (lf 6510288969) (lf 1040443)) (node (node (lf 1400997) (lf 139654083887216) (lf 1400997) (lf 1400997)) (lf 140200686117023) (lf 123710025162911) (lf 3244303)) (node (lf 1053944579064430763) (lf 117661570236615) (lf 1108016365720617126) (lf 15301640197))) (node (node (node (lf 117108525703317) (lf 117659019165736) (lf 117108525703317) (lf 117108525703317)) (lf 279253966913847318) (lf 51133264076821) (lf 132507192058063)) (node (node (lf 10805813403) (lf 126457259802696) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 977398781112287384) (lf 141304358953199)) (node (lf 15369314469) (lf 292768064666533936) (lf 1843297) (lf 3244321)) (node (lf 12684992677) (lf 972891882211803272) (lf 6778593321) (lf 14630469639)))) (node (node (node (node (lf 109962438246537) (lf 13422362641) (lf 109962438246537) (lf 109962438246537)) (lf 16040583343) (lf 15906513101) (lf 68726792478821)) (node (node (lf 100066162573463) (lf 131953475846196) (lf 100066162573463) (lf 100066162573463)) (lf 35737953542185) (lf 122610110881991) (lf 141303419347153)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 53332555767885) (lf 141304358772929)) (node (lf 15503581351) (lf 40686628405315) (lf 15772459235) (lf 3162443))) (node (node (node (lf 9961593105864873607174) (lf 16107044881) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 16040714443) (lf 132507057823949)) (node (node (lf 119307280507017) (lf 105565599039546) (lf 119307280507017) (lf 119307280507017)) (lf 106115288703129) (lf 5973401685) (lf 17114783959)) (node (node (lf 123705863954585) (lf 128658162139236) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 52232909938767) (lf 3326211)) (node (lf 1400875) (lf 1630279) (lf 1892455) (lf 1187845))) (node (node (node (lf 1712273) (lf 125354526933016) (lf 1712273) (lf 1712273)) (lf 103915996995733) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221098) (lf 123709622509781) (lf 2072701)) (node (lf 1466535) (lf 140200551866543) (lf 140202699612375) (lf 3178773)) (node (lf 4094042157) (lf 114912455614661) (lf 6913040457) (lf 16912449541))) (node (node (node (lf 116558702772373) (lf 126455112319016) (lf 116558702772373) (lf 116558702772373)) (lf 135801968320663) (lf 414379549934518292) (lf 140203773485287)) (node (node (lf 12684894365) (lf 139651399532616) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 6376104027) (lf 141304358887615)) (node (lf 99517413531813) (lf 141300197744829) (lf 436900847076180000) (lf 3227941)) (node (lf 3288719403) (lf 129206509478091) (lf 598057) (lf 15704342535))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c3e4804d0da21b6c2b387df0fb61c644cf870894271b543e984710a96142a508c7190dd1283e3248036941b1afc5004a0b8cea1c2a504c00b000e11f2503c46d096926261a68988940b091c35d4a03848e0ac41424a0188da137c2aa84b293ff27d43e249fd93be1f324fdc18304c917363df85cd0ace1c462b4804c8b9b1efc25c83d50b9a01341ab871093f311bc28549f784b61f1218dc31b006d27d6004800704b527ce36b87e093e311b426f84b30aaa152c3f086d50fa527be2af84b88f0b1ee43c249ed8e321b924f5c3d313bd27a61da83f693cf18cc37349e587a617523cdc7b90f35278e39086e493c30ac44ec49df88da138425a49dd8cea1aaa4edc71f09ca15542cc49d986320e5a0ffc1ff03811e7e1cd840d07f60ebc3cf87bb0f2d274e2dc85b70842190401b49d18b7216dc21083b892eb110c4ba49978d16110c026499583aa185a4c7c66d0c2d25d610f804c8cb3037c07081c9039e00dc1fe804c85af106c0f78036838b265449a86d90d9a248c49c89d30cb2263c4ca89350db2248c32c80df0d9a24e4369893b05ae07144e986e90e2a24dc38c88df12ea1ac435a86ed0e260cbc1ae82dd11620a6413889970312059a32cc995126a1b3449c86d312760b5c0e289d30dd21c5449b89750db2248c418850b0a1a0b8417286b10d6a0fe44e881bf02ba1bb421d86190cb1274e16b81c5132a24d4369893b0d9a24e436c892310620c4c188803713a6142c28686b107fa274438949d3932a24d4366893905ae0714369893b05aa1c4c38786bd0e2a26a24bac2d7132a24d436c8923139e274a16bc9d912ea0b5c4ed4975932a24d436c892313b2037c369893b106226bc1af81c50d9a24e44ed8311006e25d438586e50d7a190c4d44975932a24d436689390db2248c4ec85030da624ec38a86f912e9276e4ca89350db2248c4ec85030d9a24e44c7c98f0dd927664ca89350da624ec41886d9124626bc1af825113ab073c17346598c06176432c89329327106c28741c5932a24d4369893b038a1b644918831135e1b3449c86fd0dd20c4c18880370dca191c498867d132507164ca89350da624ec36689390db2248c41881c50dfe274421f850d134f0b5437441c5932a24d4369893b038a1a2433d89a8838b265449a86d312761b3449c86d9124620c40e289d5062600dc4e789a70d621bdc28489d788361b924e7c6b905ae142a4d3c995126a1b4c49d86cd12721c344ea86e30e2a24dc0e28831062600dc32b86d91246269c28582e70a1a1ad40df83f90832055c4e749a7932a24d4369893b0db2248c41880e1009a1a2c4d349d5932a24d436c89231062274c16f82e1043227520e2c995126a1b3449c86d9124620c418889d305be0b840e289d581c201324e9c995126a1b3449c86d912461ae4376898f0a1527461b0835f0099273e30185bb0c3624c24e6c1c905bd272e2d086ba939319ec38a8708930b02440478984938f072417249c580ca11ea4e1c16904ad27060b485ba937f1afc1b085690e2526f6032825a93770d2c170499583aa26524dcc08d04e526de0c58270936b0b84359870a935f15942b1804c93471af42d186ba933b01a423d4999800605bc4cc4995932a267435a89a3135e24ec36a850f124526be4d18995133a1adc17282e70d6a20c41b0835f133e013430989b312721b3c49185630a21268e4ca899d0d6e0b941738831134624ec1b0835f009a0ffc20189ae933b26544d68831133a24ec4db899f0c2e18444ca89b312721b3c4918403009a0d7c4da49b7933a24ec4ca8361136b094417349b3862626324d7c9230d9e24e41898311006d26764ca88310d961b5449c8923133a268c4d6c25105c9268e36589390626268a4cec615131a0c4c17286b90a1d2656418899501f6267407085a71356267c49d86cb134624e44c689a09357184430b81fb083600da4cec99501f620c449189ab0d9e26724cac8310b4e265407080df04a20b7c4d686110c2e26342018939009a1b2c4d749958b4e248c367893904a20b7c4d686110c5a18cc4ca49b18436059a4d7c35f127526b608e8831043e0134342843f1276268436586d51272248c06f898c9357248c36a893b0b4e1844337867f135324dc4d3c5e3126526960c4816902cd268e41886cb0daa24e44918311080200da4d0c5a70c29267e343868500991d563aa874980521ce639c8748933b263449c47338e66000a4cdc003133300a439987bb0e8d265e41881f9006e191c2f68930931f1b4c49d80df01c220c44c7804d0ac614241fe80370c9219144cac931132717b449b499193221d4a4c7c6d312760d7c0e7898e93231eec3d1498f84a20b7a4bac6bb12ea24da4c6c63b0c7200da4c5c4030ac614224c4c24906060b824c3c3d3095d26160c68983800600fc39b87bd0ea926063aa803e92ff1b74464497d832a17524bdc09b096925e60cd85d492ef01e424549758bc617b4499859d126125ce0c185b892e3226c2f1889e92c7258c4b049698546229a4b1c96312d2060c4b7c8a712db0aac436496b9212178c486496992c60a6c14c818310e1259e25d895b090e0ed44b2c965122a135c4774965898a13244794963851a09944b0c95f114e0a8c444495f85260a64446495d92ba24f42f1894092bb17742f6894892b7256c48084c51209256e26784bf1229) (ReplayFast.packedGroup 6 0x9c24ecc28d1536276440847578eae00fa5a1c08d078a125a5a0c6750bce20e24f0c2ad053a0a9c40e881513c2204259fc6bd0e112cf631e8ad495f3017c02e8af8953f0abc54f880c9677179c2fc883913ba210259cc71914e12cde2978494966b11b44c34b3387de2082598c6b3165f075416f4b2d8d9e2112595c3a108f12ca60ea8610951f20345478838964f075430a4b258da22062591c66f15292c8636588489527017402d871915252c7e1978270963b169c4ca4b1b889e135c2be4b1984961aea58bc24b1395281e04d8a0695eb136c57a4b15858a01e41654b138b4e183a588c6d710312c3e2cf8b0d849e1aea585c5a31613094435d4b0780da096a582c16d04ad2c0e02d805901360ae40694b0189aa2a6257fc5a30c1d276602e805b051a0a644ec881c95fb026c06949e180ba016c4f04afb8d96211257cc6ab0d5a19d431e883915ef177441a4af5826e15fa579c4c115312bc602080a095df12fc24a4aed810a1252575c08d09292ba61d5847895cf0efc1f84ae582aa06ea571c3a108f92b8612e8adf85d21bb254fc05d00b20a3414e8a9e95bb06842ec4adb8342175256cc51308f52b5e553884895ab1c5437349ef8d7e27ba569c7150dc92b461588396959f023456146ef8e421bba566c52308f52b2e2728aa295931c8c3774ac78c321bb2562c06508f92b0e1988272958300ac03f826c957f04c403580ac957b0bdc12c4abb80fa123239bc7bd0e6d1d563aa803e95730a7413a4ab7877e125a55ac1e303ba0df2559c33b012209ca54dc05d00b60a8c1498a9b10392ac60358258955f01b423e4aad85d60de2555c30f0dd12aa615182eb04ad2a9e369883c93bb017c02e871513b92a9628984788e8f1d1c0144aa38be62082550c34d07252a7e0dd819b10291cd61d083f08e671cd43994a9d878a124a54dca9310292a66036847a952f17b44204a958d9a20f2549c35307292a460368258864f10641de4325864e00c419246458e461912522c45f14892a3e15b8a8d833606ea18dc31d06352a2e20f841d0b692a2633c8a87833e1742542c2b705052a065408a838c8e1b92540ca0f0dc9286e4eb84048bfb0f5450d45f78bee17f443985f111e917f62fe85ef10f929fe33c86aa94fb19d441c45f78bee250253cc6e50c8e192453c4a7b8b3a16e2322c6e50c8a190c53cc037063a1ba22fbc8fb0bee220a2efc5df11ee17dc43f45df8bbe17844394a7789660f8c25c4a75822a04841c94a738cf6115c3554a7186a61c32537c2c30292034a536c31904cd29ae1e885ce940f138c5034a6982fa09a2533c183049609a2532c23f071d298e3e3829313e929860c9828694bf093c1434a5d849e0a1252dc4e3133d288e03c8488943719dc2e74a0383121762500c3bf0bb127fe0c4827093fb06242e849f78b3a0ed44f9c17d0b71267e03c87d588da12223e5c4610cda1a8a3e1c6190d29173604287bf0b9a02343e387c3054e0ab43e287cb14861f8451186d70d961b5436987c90fbe1f4c3ed830f01be263437647c38b9a02343e38a01010a002400389f713e61f8436080a90f7e001c002899f0f96282405987cf026e1f543e18a1b06ca0d741b187df009a1f2438b85590db61c2434287da93e7002400386d70d961b4c3e487df0fb627dc0058009061e1bb430c86330b5a1f5a4f8c1830b6d267e1a98a0313fd1f3637482e904b91f0e12387bf050a0acc3e1801b0bf617fc2fa87dd0f9a1f5c275846113d11f462cf86ba8b9b02143e885cd051a0a9c14e82ad0f8a1f1c3e586c71482280c3e4899f13e517363e88085140227c43e585cd0d861afc3ec87e10bba1b5c36586d30fae1f243ef87db0c660c2437645cd8fa227c43e580a900160024003800504b611f405987c50f9e11b452d87e114ba1f642e689fd0e3a1f7252ec5e90bba1f0c3eb82bd030629543e486d114661f7a52dc6d70da61f243ed824914b3169c35d49f18012001c4f886c30d7e1f643f085dd0dae1b2c36987d70f921f7c3ed863304b6293c3e249f18016001c002847d01661f3c09b89f10fa9295e31585b693d70af450e45cd8fa211b409487bf0fb227f43ee89eb0f9a17fc00e87c3057a08fc1ca81bb06aa17324fec5f913fa0f4c2fc87cc94ab0924181826494a70af411f838c8ebb1ebc3a0c03f0e821d72528c44f0b0128c635b8610942711c45184a01899612ec05480850f7e1f4426a84db14021f3c3ea87e108da284c36b86cb0daa1b4c3e487df0fa61f6c06f848900fa2634527c30f0dd9293618486e8949718fc01b4a498c561a9a523c3b50b69291631f86ac945f190c5174a438d820d4c5014a41868e285a51fc19b0ba128f6126835d05c128ee2b38a398d121c2251bc3d30b9d28d610d804c94670c645084a318a9612ca517c645006d28b61da85b8945719942e34a298762121a513c24905c1280635f84d509b61f3c50087d4944b04941b747718f7a1dc2511ca2306a60d1c3f086d70f91288e3df8a250fbe1b3c36886cb0fa61f243f0824d05ce1b04511870d051608544d74a258f7e28843e486d70db61b743f087db0fa61b0438c870b0e1a1a1c4d74a21849a2882511c24d0d820a141c382e094430c241704a1f86321ba250ec23f0729286e36886cb0f920d743f04a19861e0b8250bc24d0509285613185ba933f1efc35f834d06aa)) (q (ReplayFast.packedGroup 6 0x28de48685ed120e163c2ce8a3712221ca45c5863317a128de2c780150e3219fc5e04a31803203522c7c8251212163c5188307060a00dc4b585dd047e11745d989069463163c484882512d6177411f890707262f0c4dac38f058609445e4458f979e25aa00ac58f002a23b42f38909183224442fc85f3121a241c11f86a50c7a2e9a2fec6c30bf900562c780150612243c518823f136928c600a8309121e0c144128307006e163c5fc89b5983625aa0d8c6c3146d00564128015047e08cc11c890d12d6094417085ed120e16740ca81770ba629ec1e883b301b7013406d8036802b163c00a88ab104a0e3c1c982c310ae26d44888a3104a22f245dc8147121a17b4483859d181e2ffc01b86b10d860ecc54589010b6a29ec04684cb083606c42c384950a12309a518c90912d6177460b458f8b1e08fc4868a3118392cc61d986509463163c11f890d0bda241c610859d0712303411c8a310e4a2cc46098177076629ea598c59d166128c6488872914622f425e2c6090a1d163e2c788ed0bf22fba4d7c28d05262fda2c7c9af12222f2c4d789111752163c1618857184224342f689070b3a09444d78911002a22ac41282df178a1c946118c0f17fe1ac43618901011a304c265849500660ecc29685410b6a240c16b8508982719445c54c0f84a20b7c0f78c24978b24344888c1317a1196636186ba8b1f24342f68907071a3084128882505c20b7c07b8bc50e4a16342c78c230cb207bc32883b307da073c6074c278a82240a32cc25105be0b8461280370766108c1f6843b0cb21022612c59d030216da611c251165d2f164128195178930864d78911175225aa4d7c71d0e3224344d7890e983f03dc1c84c1d8bf223b260dcbfd18331af43854c17920e1a9431e862b178126d61c988250e1626d435e8bad177225aa5e2c1bb00322f1435b86b30ba12cc65988bfe946318cc5184c15876616f24d7c693104a25ac2f686bd120e1c4c2ce85d1033226ba609cc0d0d261ca42f68907182318cc3764c0f87a20134128811305c13036349882512d617e42f686bd11da241c389859d0ba2173c0cc83d1009a0944605c11f05c130263178631006d301e0e682de980b293448747538ea600fa601c6bf0aaa1c32105c5c504e10826105820904e1300629b8aea97ff2f6c2e84a3183aa28c25fec6cb12211d3e01487ad0e9d2fee28b890297f31a9420f86aa97ef2ec44484bf5810a09d25b6cb6d04e92fce5408ba68e6f1cdc0014bc997920e4a5f8c2510fa11e3606d8bb48e7300a439c878c97df24345e7c71d0e462f3a518ca3105bd2fb6101820104e12fae0e982de97bb1c7c5ee4be982ee16e25f3c2e900ca09625f2cbbd03792f8e07c808297c300640654bdf83aa292a5eec725179d2f6e0af815d05bd26be4d7827e97b3023455c4bd78cfe1c4a5eac6c30d6a25f25e9c3f507e610741de4bd18da6242a5e7cba712212f3622d859297970c245d34bc9975a0b824c8c991007d2f1e35884b0978b0b845d6838c977b0ba44e14bb584a20b825d8c18314a92b9657281bc975f1b6448549fb8abe1c4a1c5c4710d7509fe3678902802b209412682b7177a1abc36286c70d8224244808911002a25ac2ee85e7175e08fc48388ed04fe2ec44fd8bb507152f0e230814717650e2e0948825120a16042238bad05c20c1c1c58bb2975b044c07b814c93f708fc00c8143037a19040c08bac84ff240425d895b0996215c00c8a6e802b0adc5de86c712021b1448486af010a09fc4b585dd0bce2ebc11f890711da04a40dd89fb00320054448885709960a9c0584bc192161b344874bbf8d9a242a5dec2b7049a2eee0c9828297731c9c23086aa976f14dc24a4bb1904a14dc5d88905176b051c39384611767190435649fb856e093418189fa976320942968537120a1c9c1c88307060a00dc22f8596975f2424412896b0bba17a42f3890710ea23b411f838d060e0c143208bad806e2eae1d985b497531c8c5d3c6cb121d292e17382df01f626aa326c303071919063208a4a8c97192c01a864c974b075417347998f761e625d1c19b05052e860d0828a973f00cc018864e86d714240fd80fb13ae00da1b4c59d07a21752144c36b008e0da2140c2890d660a0251fc6c5147d2b6e2d286c515b52e761eb843508861a9a5cdc35b12e906c60d883f6973314d42c0842709252e5e019803506450db6092836c972b12f423c4b9384d20994080807e97230d4404b8284971f107c2314b8d866209c25c5c1770b6d2e2633e835f0e152e1e11a867d0d5513362668ae8970b0d943864b8388e2142a5c0c1f306452dfe1b285690e192df6203850c8ea71eec3a94b7b820228ba5bcc7130e120d343984b7782d62a4e17a825693b31c6414689d915262052599c05f00b20efc1e28b3296eb09341454a4980be01743368a4896e719fc3844b3589c22cd25b8c29304e51cd639a847896df169c5864b6d810a12e25b5c6db10792da612686ba96cf211435f8b2096cb16945844b6382b609aa5b0c32f06f52cd63618b3496bf05b412d4b3f8e2a19d459f4b5d953a20825adc3db07e92d66066880896af17e44f4882096ab14bc262849293d3017c02c89e896a715042494b1b8a5e2c6a5a8c6bf095d2d3e23684ae92e716744b94b4d8d7e1c225a5c17d0b752d2657c8b478bc621025a2c273130a) (ReplayFast.packedGroup 6 0x1604208857e99ab068c2ec4cd381f201f2668c4e10965333e453872311712ac631985ba85e30bc45584ccd80ae014c2c14ccb88e231da664c4ef1975331e20b8462998b04dc1bc4cc390220132660c4c512412fee2908bfa821b167452340d981361b1c1424063821a018c06c4cbf80c2125265ec6c701362972002c007000a17340574c798d8e31e265dc3b5090d32e609c8b9898bb31741678c1a996f10bc2494cb38ea632cc4c04c5d98ba32d636b88a299171ba42378c8b06d532ce3a383a50e6d32c61e984b8995f1b5c4ac4cad990a3202655c59f0b6d32a63a989810eae1cec3a38c850749329e1758bc8994b23ac19888bc99471b1404d8ca189d20f4c25a4c9f899e1d4c3ab89810e8e32141d2899d0e750e961d2847898ef1b1c63b4c9d874216ea64dc9410cb624fa64cc5a70396184264bc2eb192b04bc1bc4c9380de096262ec6d70db6221c4ac89530dd21b9462e82e90c660a7c58289448f6b1ed4349866a94af167452b4c918b3e18dc2dd4c8f8b3a16da646c633154d322e18e831b13ae2ff4287436b8dd21b941b5850a991310f45e74c878cda173a642c5230a3e1d22641c5131903134454c497b8d8e25ea63fc8370ffa1d5263ec5ff11e931ee09b80b098f311b42718c77813612ca63ac4e3090d2a2e545846298e708a41bb4c7181360a123ccc7990f2d31be31986e498db0e840b48a7a98d70d0c4db4c6984520a7c1bb4c6788860f5a632caeb1171318e2db863d18c317ec4ab4c5f8d6e0a1239ec73d0ec93176424895318ae23aa62dc05700a61602416c82d0099316636b86dd125d315e37286e918ab0c744c6476d8eda1d5a215c1390e7e1de2001c01308560ebc001879c98a7147c1d6847898a322542978892989f313c15582a310d5313e43882a511193136626829b054a2222626c86b052621b23dcc2eb0f71312e36b86d5118d31266248c4b1246150448a4c4b8a6614dc4894c4992762484297892e988f10dc22083f4988b0cc4177837698871134225875498831b3448d4c3f87d21a9a61ec07b062e099a61dc9450bea221a61cc641006e30de1db85ba986b086410e81669867067c2ec4c3183aa30243084c2f9812183a616c6d10d9a233a615c44107b530a63678c278d9a24a2612c3370686229a610c6d3116d2ff608f80e28c3f2ff44a7861f1281307602385728adf169c58c456b8ade01242b54c1b8da21b2c46a4c1782460282609cc1309ae137442e4c1391e6136c42a4c0f87620fba606c123014d301612586bb02b609925ffc24b04cd007e02c801e852b0a54436829710950a561548295109d2ff630e8621127d2fde42d808d115d2a065408915099621725f9c163080a185a5f7c6cf17bb1b444634ba183d21842540c4c509b62162510c60f0f5a19523dec6110f77055c2dd47b9853e2c123d9c331052a0dda3d6c60f03de185a3d0c331052a26da3cac72515011e3e3628ba08f170d1c510401780a2003400b40298f2a00a2001c79500051d9e3ca8766807f1eb401f477b8f5a1dea3a6c7b30e991cfe3d9873e8e7b1ecc39e47898f661e3a39dc7b90e751dfe3dc877e8edb1ee43b647638f721d8a3bec7bd0f411da63de878a8ec31ef43be475b8f7a1d823acc7bb0f111d463dd8768807f1d6c01f474d8eb200fa014c75100511d2e3a580288e7f1d3401440038e7e000a39ec73d00051cee39d800297470a744dc4985801e261255fc2a1157d282e35e8a0a9743093c5d04b918d8a2e8a57cc2b9172128661248a1895371c5457c4a898b4a2a224c7c28d153502560078094879b168c4c7422b80aa08aa09cc053027104ee029813a80e7001c0394171801205c2049c00f0125063e008818e875f004c1e6400b80160eba3cfc00b0f3d114602b8450802f001400b4071800e01c25d8c2bd17612e3e02f8b8e96731b0459c446980be11a2235c05f08d5118e02f846288cf017c233446580be1192121c05d0485090602e82408297016c0a5415180b605420a9c05b02a507fe0ec81fe829b016c0a6424580ba09120a7c05b029d2eb602d8bac979f10642034bcb89962baa5e4c13705420de25e1c03506592ea63918a4c932b006406940db8806142200ac015069a24444128349069601344ca8015069a036c3588347122220941a4834b009a2ea43644bbf880618525d4c6d30daa242c48184030aba1422598c3d50bb1265636986d51216240c2d18681080626524d7c4030c1d181e35284390d59036e30380db1809181e00a834d12222ea400a8607104a0d241a5804d068e22ac1978a37135e2cc25d9c9ff0ba12cc62ce890d16620f4460e4b3193fe175251bc9070bda24324dac4030b461a043074607802a0dfc1a68911035e241c36986cb12163044487458f80320fd20d7c5dd1211036e00a834d17f9005606d88ed0bce242400a85f9177e243206dc1af12222f2c06d41af81b60c24487858f146e005206dc825002a163c3038bb3136a08fc48685ed120e06bc11c82330dd2036a4dac8250b1e181c00a8393177e24342f689b5120e051c5988bf312212cc63458b30977f19d43368bd1122126d6303882513692ece41280150b1e181c1c8838f04662cc448886e9174d2cc634486bd009a04643864a378cfe2efa303cbcf17ba28da06dc59d17162cc431b86070c6a1a0406d82e2966316745c58b3114f5))) (q (q (ReplayFast.packedGroup 6 0x16c02c80411c49387670d884900be016470e88410bda17e441a882113d20fd441283bf1c3f12fc24b4e1d8d7a017c02e867513ba1aac422871b106213143668497107a0efc6434e1b953e12fc26284c9104a20c44108d1513d220d42f688410e422bea570c05d00b2066c15d81ba953f387c41c8a9f0b462a9a54fce2110422a7c2f98834953f2bec6468e1f107238740428a9f0086010402285b50b6e0e840b48e2719862d644128e1b00ca2b825acc05b00b211f4032806d16b1389e0be85b6953f016c02c8a9e9c4b029c06945d78d5e175a70ece1d0929388e36286ba9c43017c02c83f5077e017c02d84930a5a14dc2c98830953f0a340698a9f1011387e24885bf00be016402285e716b6208270ec5371062016c296805f0b25386e2448043008201142378e198daa20b2326c05d00b6193270bc23f0d4938561878e1384920b7a6ddc6bd1b753846379854895d3134c57441e58d9a148423c899d00de07943704e0b84d209940808e0a9c1f0924132830b86160c3401b4e0d8496168413482650b6e16e408084211c1707ec01b49b18b4e18140fc89b1149538262d085ba9c0f1ba43728313145d38164c683210dd1380e24685b304d5380623084eb0b2137fe0cc85d09bfb0d5c3864dfb8e321a2c6fcc3550e1537de47488d3171a22ea3d8c07904cd18a623087270b35105636281a10ba107960f28999082a00a43d88628940709c432b8a029beb01ec0724d4d88de35344fc4df3897a37c26e4c28f04e11136226851f1b9137c609a85230afd37be35c86b11bdb0a0c1438121014135261fb8d4907e537ae080807c9bd321ac44d8889111a1e844454a9b95362a5a6f3c2270ea936de0b78db69bcb0e642494de38d8215ba6d8c0430082011423784930a5e20b2656c06d026e36c40598cad0e8a005a4c7c80900da263c12c82e90dd1378621083ba9bbf13bc03e4ddd89de03326edc419080937660f982449baf0a8c12c4cc5855a33126eac0fb01c5374e07e83929ba30a4c12b4dcf8b461b142ec4dcd8b461af42ec4dcb8b461b0c2ec4dc98a6e15f26e3c7170dc9371617c86e093330eb41d389989b871bb45f3cbe7091937062d1866d0ba510b624b842d092936fe3928c569b7b02340564dbb8cfe1c2a6dcc7150e1536de17e82569b6b046c0504db3823603926d8c2f502de09726d7c3c50a5e124a6d6c2f904ad36ae0458543092936a604e828a9b4f147423c4da5888e0fc26d1c1370159368638a870c94e31b045384d9f8a4211e26cec6710c1d366e28484450c1d366634285630e25365e10882449b2b026c5204d9386ba1c4a103c71d06a61c2a100c20704020dda558c59f156136462c1842908a1363e187826a9b1b1afc35d4d8b851e27fa2e2c6f504e217142494d8986be0b7a0eec2f504ae07741bb4d878a5e16026c2c2f7026a0de26c1c66f0e613606271846d091535fe0e982e68eff1dfc0b84d7d843e0dba559c28f1565324e17b8c928a8b15146bdc3c309252ab61478331155935e62978bca95230be454846218c421b826bbc46f0919299639f879287f71c8c532439b87360fea6bac79b075d35ce35887089ae3024424a4d6f8ab61c326b6c30905bd084e1098242992f0cd464b4d6b854e2a426b4c6610a8a1bd26b3c4bf08f5359638b87088823103c208847881eb03c41bc80ef01da11ea078c0f501e211ea6b1c4e90965358611982209abf1c943744d5d832e0d3c1404d5b82de2a4a6acc33d04e1355e33681b09aab05241ca4d538ab227223d9c2290f6535462608aea9a9f18b43074ce787e6339c1fb499b80de0eb44cd4d4d887a143a2c3c1530296161c08b870c9a9704640a746278c4e0bec37047d589be1f5231bc6370c6a00da6a4c43507b5351e1e483cb1305351618f8321006d350e1888313006e350621086e49a7f07bc1724d3d85c207b417341c1840a070269dc2731a520cec3a94d398232052a69bc35d05bd25fe0e2897e9a6b060c31b863504ca09a408080369a671b44698c1c51191321e2d18c8685e70bcc12c4d2f857e2952696c6bf0ace1a243894d2b8236027a694c273040e09d21e0c3c1092d019e03382589a4f19b42e84d25876e16d2691c23d0725348639086e89a3f17b443e4d1d80da02b2687c06d015d11de03484771a1d346e25f84928f0307ec191477b82e204ec3bd87809a330e845624d1780b6017c2cb4a0f8c8e283a68ac05b00be166a4f3c013001e125a3cac9e7063a1e52689c59d0361146e28d847896bf01b45af4ced89d633b24c3c4e5130d344625e84929a1f024c24a42a9855204dc1bd4b05960a32d2686c63319b7336c3084d0b890e33e620c83ba98c7142c62eccd309192c163688b0493370e9c4cd4b058dae221c152895918ba33e439188eb05d62c144a2872311d62aa40b48d050b3e318a684c13501e615fa683c3c10925341636d89529a070ed467e4d0184b20edc67fc065091933f623684e1090d33ee4fc850f087a101a67cc6d718c331844434cf780c2025267ac169137933ce271848899e313bc2474cef88de1222676c46f197533ae236846f189133a663c88269887015c6214c6985d631a2673c43508cd3396174825899c710ec2034ce18c5616d266fc5bb19bb055c30a4cdb82ae16da503c6c7140d33662ce863d0b6d28060c48a00827304e43a6877899af) (ReplayFast.packedGroup 6 0x5545c94b4981de20c42368db110512a161a98a84968f1af433a85d09683017402d82b7068e0e32326c2b10c992cce0ef822a965b093457dc4710d8e1aea578c137055a3472570c4bd176d2b2e187862d0dd92b0619e89b6939f017402c8ae48edb06246ac45458bda210457b86cb0da61b5c422883d103218b40ea86110cda177441c410b8c5a1b92077c76d01de211402d805f021620942a2882109d638aa408c06504b201e440847398e7208aa2a2c9cf0a8a212438d87ae9547010c020804508de387254dc6c716d12a6667f8258939f03bc422805f00b6165c4e7854f1641273e0208043008a273c416464d868e19323b6c5451091042e077884502162c823aec05b00b200ac04180d482171d74077884500be016c3b6871b1082042c719859309e217e44104a97853209da50bc7e3009e1efc3bcc2251bcd0ea61ae8a1682171db43ae8a9b15461c6c4208ac10742042c1d48a9910710ea61d488150bf62b8440643a98922016c02c804104de2d5a085c75d15362b041d0876d15461c7c40e871b108202a407788450aee013c3df858509e2208436683a9075620f441a847b0da22a5c40c88390d7a19fc389832f06ba205414c80f515962034114837706f60be417d874b0e7e1d8c3bc80710276042c65f4acb95ee010c020804512e617446c58cc2953720a42738a9a958311e4551c4bb097e2a6e02f805b105215542c94a9980b6016425f8b3308f6125c032808501992a5e3b6871b168d1db63ae8d1509e220843b687af8bf221023b6c75d1a2a13c4410805f00ba2d04355475d8eba1db42968d168edb1514424875d0eda202426080ef108a2bac40a86c10f5e1c341ae8b248f5f151442480ef1c4221122a4c7410f5e1522548c2b717212a3e02e80590bc617ec5474431886232da4f0c17d04d51d763b68809098203bc42285770fc6013c0218041008a273c41686cb0da21b344248819107a1c6c2a7871f103a0ab44f08a91102a02345758d29137210b4088875d1c212a4642086c10e2619fc2f1883893c30cbc1ae89b91029273e0778b2c931f0e842da476d8eda20d441480ef108a017c02d804300820114367882d0a962b2c2c9476d9052202423a80ef108a2bdc0218041008a273c3b6898f0d9e1b2c416884908e21afc38f881d16322a4466149cf905203bc4228af70086010402286cf0d961b4441688491032152c23889cf1b19263e41480ef108a017c02d8043008201142cb854b1c391db6404828d054e0abc408880d03062b022a2cafb01df017c02d80ef0e421c5c2a288490a5a164c3b6882909ce137c404882513c220d4646898e93c303bc390871700b6017c2a2852d0b261db45658828931f1bb41748d6b131d1db607787170e4215144248841008601040228541105a1db42f6883489ef092c13540ef9a2a1b9427b884901de278440484f1104217cc646883481df13dc424805f00b6165c0218041008a2a5c0778e18952f13dc4248c8d0dc903be27b86e9109203bc4c7c8110e8b0c3c58840ef906a3454077882509d62a8a077c05f00b6165c2968d150976125437482e90be612ec3f1804f0f7e20842788809010e01b454c847d04ba0e9c4cc816d0e6e03bc3a28017016513de37484f7153620d227bcd1509ee13ac4c744f78dca18f44208a971c5e017c02d85970aaa345427b84f1131f2cec41044f7904a1af4174852d09762bdc02f8059101213dc4c789e110220c6440e8aef15d6124c40a83bf07e217541d0819b08fa2034055822906f92a5e5a488388edb016c02f85450a5a164c392881d10921db441284ed13f2137c553863318222024156882910922bdc0218041008a1b5c40c82d505b2028430886910f1e20543bdc33d13711db62a2872510922104553881d109215dc60882e90eda205414c833d06ee0de4113822902160a6417485a90086010402286d710320c3c6618d6b04ae324c3bd476d903a21245888c1105d218cc0218041008a0c3c66182a31c891516392881d1092010c0208045152e20d4720832f067e0cf419b8341102a2064369883d0c663044174830f19860a8c5788b5d104a02a457b87e3009e010c02080450daa096412b882d02d216ec1d08e350976139c27884791052208423b85450ed938d602f805b1c7e164a5aec05f00b6010c020804509da38d2578c043008201144048d6b104a1b5412c882d00ca11bc24487d510522bc441c84bb09d62d72722caf70bc617e42fd85b7107220844068169021a2b8412e88251c8701b44044e4190922a5c41a8af70da61bd441e86d70cae18cc59488189c7f152c70d882895e32bc43c74e358b26386c70cc8290a963862573cae709252bde57b8e349c7b2b4c4244af78b422bda0f0c1e106ed38ee38b86e899cb33943764e398c5a278a71bc05f00b20ed41f84e358b4a20e2591cb230d5138860218041008a38823d2c7a508a138ce0218041008a148428e88310a9e20b2718c06501652a8602e805b154138be41485551a2d16ae2d5880d1c3621244eec9dd1c5b17ec4204e2b8086010402285931c43153c70ec6cf10592d5e23d8065014e03322d5c04500860104248826f1c420b0466182c3103a0a3470d884900b6016470e8085019a01942d5882516ae2114714c2f904b12d5e4ee8a9b10822d5c41a45ab897e2d6412d83a10b5605a453d88349c43)) (q (ReplayFast.packedGroup 6 0x12a42568a490d7500be01680450086010424d8cc301de20c441284cf06e20b1423e875d1c8500b640e80450086010424d8cc30e8a20842a2883515ee00b4017847f104a0ed44f48e3709de2a7c2dc84bb077e20245f88b4302d20a9c41e86510da62d24424848d0e3201943e6447f933e203440e80450086010424d8cc308fe21144ec88410e6a0a4c54788148e6b03bc418881d0a8a20d44cf880d08fe211426780450086010424d8cc315ee017402c873502d206f42dc82c307422abc4044735808a010c020849b1986151441a825705d21ba4608871915ad11fe0778831099e1d1441080450086010424d8cc300ba016c02c88110a42186439a8aa5102a11fc40482c3037a06ec0b4818904b601945fa8be088ff011402180410936330c2a2883500da2c1c23f8169074216f2552c0450086010424d8cc30da2206402e8059056e2f945a0473581de20c429080450086010424d8cc308ea133c3a2882100be017402c828d05260a9c0dd88151012066c3ae84e916ba1cd24cfc99f108a2a8607788311022186454f88250a42133c2a2883515ee2cac2da4a9f8e8a20842a2883515ee291a4cfc81d133e20640d38a9f13da2d0c5b54a9f89362c124ecc05f00ba2fc439186ac933f2074550884906123884553498f8a6a124a326c5211601126e24d8a9f101a1934155881c8c9b19340428a9f101a2764414898f133e1252326c49b153e203414d88150c9a206452186d710912a7e24d828d0a8a20d402e8059030606f24ecc49b0e8a208414d82af102a20242748b02931f126c07788310a6e21244ec8b3b1089128e15883530505126e251881d133e1d144108545106a03bc24d8829131e212470d8a9f076a209427a824b057e2c8254fc545106a2bdc54f85b4931f126c41484a3103a28cc4c7449b8946207457b824b09361aec35f884916462d9a24dc49b07423274412899f01de20c40218041008a11c4552449b8e8a208457b805f00b2126a64ec74510421514681883495830d0c13849dd80ca099a251cc9d10521d144108af700be01644ee849b87ee0fc4251849b1631277664e88290e8a20842a2883515ee0e841da882504962b0435f88490da620f45a189f113ba2032560c99f01de20c457b8043008201141c58aa5954a20b24eecc9d1052277440a86bf0d8621245608838967703bc418899f0a8a20d43a2882115ee204430c85b507420ed459d498f931e2112716c5211729346609b8dbc993b346464e88249a33151441a8af713e6277440a899f131e21142a2883515ee010c01683a108fa092c032817d0b6e09ac5a1830f1032075c19889ff02cd263e40886190e8a20842a2883515ee16d44c783b5104927764ee899f81de20c426d899f101127764ee8c9d8a8a20d43a28821076a2bdc4f94a9f96862a9a4eec9dd108a204430c882501de20c42908545106a2bdc23c8e2f1939277641280ef1062091c2a2883515ee010c020804513ba20a4363838b105a144c23c83a10b7216d40c18bf11c5a20324eec0ef0922091c3a2882100be01640228d19056a0acc27a880d153e0fd442489dd07b534664128545106a2c860be8545106a2bdc2dc8d1904d1263e2a2883501de20c457b88110a4218644c78b94962305f45c94a7d85f21ebe14782568e8b1d144228b210f5e2fc402f805d0bce29f435347458f5e2fc471e87af17e22c443a286ec9623010c02080451622330a722c18b1b912c462a288350f5e2fc457b85b702d22c4440e87af05462fc4720cadf04ad38fe39786e49c671afc23686ba9677367c4124b238a8a20d418c8c11154d2c465918845167638cc42288490dda0c245884e3590721af42e74b2380be01744088619164217e4420871d164536b61518dac9c672fc43d74e2f8a8a05f441a4b438a8a20d430c8633168538ae360824d06ba0a0a710c545182220d270ec4c31539347612386c701360ad41434bf18a8a20d430c863d168720444224b2582ae1842551c811108a2c944208aa3165f17ec4064b2581de20c45ca83a10a8a20d457b863d0b692a8e0778831172a0e842a2883515ee2fa2550c71906122a82408c0ef10622c945518811104a148437082e901de20c42908545106a133c23d806513c12c9659280450086010466180ef10622a8c40888250a421b2c3668849107a3714370881d05d20d345974aa38da23472524c545106a017402c817702be06da408cb4310222a8c015807c902329242a2883502ee011402180411686330c524805d00b22a8c0de828d0586207417c881095472a8c5f888390a8a20d424683b50bce20825a1ca490a8a20d40c1824b1686386603c82c104d12d0e2a288351492060c57b85b90a8a20d4077883117e220e4551880909b60ed44108af70d962c6442486c10d7e20545a188289c23060c6f3c2bd04c92a561da8be89493151441a880d0bd220e42fd884114922a526d8c6bd0d75362e19e8dc89a3b094440c4bf18a8a20d40218041008a1b2c42486bd0d9a1b3c368883d105a20642378bf094cb131459b430194ca0c0268bc09b148534562778488996f01e42464b1f83122c7c5ed45458a8a212457b85dd0bda17d441c8841101a32360ca8b46933f03bc41884bb099e1314412899f105127be23889ee976f0b04277807914612da62378b1884070de41be820304552d7602283da96af) (q (ReplayFast.packedGroup 6 0x1ba43728313141d079e23686b50bf2079a61bc6b5006e283c61b4e0788da11bc4898e071c1b1b544904e0788da381c48f8d4308da382e2f6891c934b26941384e0788da11bc702c6cf122537360ea8dbf8db2246a6a1c7151a8528b63908d4283cf28b447741e183ce07826b0cd6110fa17a449e4d618bba17d443f4c55928617d4442402b805631526aec02b1c15351e0158e0e9a8b00ac7024d438056381a69bc02b1c1934d60158dbe9a4b00ac6a14cff80563512507c02b141d18de01586368f2b00ac3ca4ca1805634d21b5c02b06d5322e0158c8a987300ac61c4c578056315a618c02b18612f7e0158bde985f00ac6174641805619025cdc02b1735292e0158a4a981300ac6044b7b80562dea517c02b145d29e60158a78863700ac18d4645805619124cbc02b132d0b5e01582d693a700ac4e9401b8056006a00ec02b003925d60158974806f00ac01b49ab805626aa4c6c02b131926ce01589b2993b19dc63fc3d10b552bf615d8afc8c2718b43094c7180f203fc3d886b9091130ce17380fb01c9302e15d8c7097ff1c6c6014bfb8e161d141454bf58056060c4f885b90842382a5f9c957067a239a5f8c6b119752f96015855518062d341b08975013e12da185c02b06152dde03a82bf17fd2dae3ad877496cf1b3c43c404d80561c2c384849b024a0d8c0264b5d805626343084b59895e12e4274809e8ef700ac36282870baa1dec2e84b49887e11c42844b4586be0b7c10c8712968704946054b418912123427583ba96770cf437a4b2f96462564595c6cf125d2c8e36586d512592c864aa86cb12ad2c0e1988afb85322d1257bc8d10dba24aa571c02b1c0a1b9256bc43b08092ad60158401006e03742854aaf82ee30d2553c68b0e252a9608d80e295471b4c4514aa181fa052a54fc125142d2a3e36a88a29493037c1724a3b879e12ba51ac29d1111285e08e850a93d31b6444e473d8e7a01c24ecc0190365273e36d888a93631b7444a422785f6089c1bb45998292166227ac01909e9267e366889c933319ec384484995da0a2a422c6d711152106369889c868710cc6634279868609e241ec6cb114520e60ca81b8906b068c2e8483182aa35840c348298056100406f89b1006d209625e852f0af92086465816d10dd2076015870d0ef61c2240ccbfb120a147449148158a122046219841708cd20360cb82829013053c0a880fd003203423e6c3630f991f8e2b387d98d0a1c223e6c6870e151efe10f868c8eff0a3c4dc477b824225d23b5c01903791d7600c81ba8e8b08740204711813a12ca12ac02b0e21079612a81e48e6b0a5c3bd45d7852226e22e9c02b01f200da2d5c5d70ba5079600381e4801300244cc45458026351a09cc053027112b635b8bf289531f6463f429f853e2dda1cec63f1a49000e1ce800289371afc51d447f8cf237fa23bc6c319410dd62d28c3281df169c59340a58cfe373202fc2b71ab901761268d3680b710ec1ec40598b5e3782022ca6b0081010e0158689132e00bc2ea404180560132017c02b146900b6487895915c2247a015c02d008a010c020849b19860a8c0158aa1108a151441a8af7005e21045f8847f0b69013e39786e8805f00ac2a2883502ee2cba015c0ef005a011402180410936330c017802b154221141b88545106a2bdc02e80590b6e2fc45548841049e206412b82e90dd21cbc69b815d036e2cba017c545106a1d144108af702d216e41da8825005a011402180410936330c6498545106a1d144108af702d216e41da882501de20c41d084cf08f2011402180410936330c2a288350e8a208457b81690b720ed441280ef1062133c015824f0742144c4168afb105211f412a8af70a8a20d40b485b9008a010c020849b19861d1441083b5104a03bc418802d0b6e2fc442084cf1ad6147c015804f0f7e00bc55a837d0e9608a43bf402f808a010c020849b198601a4137802d01de20c43f187bf025e15e42498477077e1dac56d8737079220e2015caa1108a00b41b880450086010424d8cc30e8a20842a2883501de20c457b805d00b6016440a828f005612ec0528825192600bc27488291566017c1d083e108fa2e54032851f08fe16dc30c8bf11686210441e86d3109212a412a84ad0af215ec577808501960b140db81891b920dd434a85e30cae38d2256c02d01de20c45cc8a1706f912a602280430082126c661802d051e03bc4188ab30fc6017402c804f0f7e095c17a85fb190a20340db81891b920ce41b98b99130111fe02280430082126c6618545106a05a42d98e4080bf011402180410936330c40a802d051e03bc418802b09761d1441080a5104a00bc27488291566324c2a2883515ee1f8c02f8059009e1efc2dc85b507e205a430c8bf1077e095c551884109260bd428f8c850a6a15e450b898106720dea052c02d008a010c020849b19862054147802b09761d144108545106a2bdc1da8e370b720efc0b48b4919fe096a017c02d0936202402280430082330c40a828f005612ec2a2883515ee01b4583816915c616e2015c0ef1062011402180410936330c40a8aa1108a1d144108545106a017c02c83f707ea27a41d08825099e00ac1e988290b5602945ac402b8a8a20d43a2882113d2017c02c83f7074200bc016804509360fd41b8805b00560f6c4e782c708fe020c066447f95ee) (ReplayFast.packedGroup 6 0x2c227c6c55d00813db61248f6c9f171b3447247c18f8224827c4c35700813e1e14d89b69f0b1b045024f8384d6099415a807e9eaf0acc7ab4f8189aa12fc42c4f7f8e3229e27bec2b504c9166638f85989ef70ad47ab4f79983632ba5dfc1cb0082169c5df4f779176252c4db88849eeb1b444654f73862a099a7b8c6c116193dbe25f847885a73044188831305a600dc20c86149edb0c2c1354f6b84b2228a7b4c8cb0da2250a7b3c21f16253d964ab8f638bc625327b0c4c9097e23b21dcc419077132be65788d28f831b5c4624005800a1f027afc8c5179621427aecb0511a93d6e1758d6a9eb3012c1b34f57848e09a27aac82111153d4e14982589ea322ec450891f0bae219a7a7c8bd0526228a7a6c6d111a13d2e46585ed11a13d26160826696bf071436988f9128e387448d496996be218a4afc95f12d13d1e1238a6c9e8b34147a1c6d70da6233a682cd0511a93a2e3618e8a9e8323e4269890a893f127c1eb4f3f985a3bfa79cc125023a27e230fc61f1e72250a79ec1cf02cd3cee1af836100813ce64a8861b12a93cde4a28f358bda255a799c6d3127d3cc67858f089e5f22ac4db88749e5b230c6b588509e57087c10b86109e531c9c3544ee59dca2442793c125023a1432792c179006d3c8e07c80e29e43093c7114f1f8d7a17640af86ba834b1aec0b386c103493c7661688d30db62542737c6c106a639ba78dc31b0dd93c6615882649e2f158c2864f15857e1ec26cfc9591222367c49d4f138da60714472889d1792218a788c943129617844424f0f92b2247c29b89389e033c0448b4f0d92ae247429b89369e0f3c1c4904f0b8d961b344a94f0992b21b4c4a84f07927638b44884f05910617d44a04cc1998224ea781c6ed0dca0c243974f018a6e24c2260cf010982215c2638904898312f4260885c9e03245448084d110b13bfe4aa8efd8bc6252a77dc8e71df3178c4714a398d7a28e277bc3e91deb10741dc4ef38d8612d2778c0df02020b92617c037080230ba777c2490c2218bc6048a4986162922776c12102360b9a775c11b014d3ba64a5851d124d3b9e39385989dcb133c25f893b0a962482771c183057a09b2770c5570aa6010276fc23f0375363e1248d8e9dbb11bc6a68bcf0a1d3b6e23786e90dca18cc50780fb020235342878bcf09193b6633886730081399601b83151cc93b5e0ba88389dab13ac65d4ed38b4619fc0d84ed18b3a3b3e0bb89d09d9b2d4425983d501320102765c0ed02713b2603c8d809d8f16742e84c73855631ca762c3d30b553b0e36888a49d830c9c1f84ebf966a3aee2b48eba9d7b1c547284ebb8ace010275cc59d00893ade1b2855b0e253a0e04b82cc84ab3a0c026c567009a1c0437e82551d6b093c0d1828b09560dd2026c04d1d06159c34582549d073a0c3898e990f1d3a0e1b183651d053ace1b18eb186ca0102757c0e100813ab604d84e7096e300c5a6836512e936e633e8db89477138451d4eab891a02ec2434ea98b0a121a753c2bb1d3d3a962ac8d649d4713545784c7f8d1231fa750c3d315b53a7e1b28e9d812e0a0274dc06d117e0bcc4744e99813a39c274bc4d509a621526d4c3651b513a561ac835b00813a4e09b893a92f316744bc4e9181fa0532727c6e51c9e3482747c4451d1b049410f8040869f0d441a780409d1716942ec46798d061a0402046778cee19e40204e89813a0d943c74e878cea1c743874e85848e0acc5c84e8383421694020868916613a0607f814a9cff091c1598bc68e870c5c0a640178e86005a725c67d1c9539f60dd81b903e2091273dc6850e25203612382b3101939e601b83b7090d39de36888c49ceb07c41214b9d886a0f5a120c241173939ce27684889ce31a2434580409cdf1cc438440d1803e13cc0684e6d879e12da56cc4cf15b1163600f80d1019616342794ab58aa22ad2735c15f02b206da734c2b91481399e1ab870a9ccb01d41334e63861e293c1338075145d2f1e0cd86c5050d12de5e384b6862b0c5c18a80369cbf397c2854e6188de27e472fc50901be100401b4e5d8d6a057430b4c078622301a72dc7171805396672c88530532213a72cc2ad053a229a69cc59b1a72164272bc6db0db2231a72ac6b515290aa611482a89ca70ba40ba82649ca31ba43728e4f8c8633fa633c5d118ce1752725c67b008135be38e86b11c9619f433d804106ae35ba726c1d10081392e3588d730e16391e092855906aa0102721c6d31235390635c8e3d82f20c7c13541e788da11bc48981e70dba2312706c68b0e1530de706831f064230da706ce4b1c0f283c37641e788da11bc48981e71c193736172811d01c9079e236846f12261ae472381e71b9a0b7a0f3c46d1c0e245c0f38e3d0d7211bc7238e41006e0cbc1ae834d115a236c721816902fa224c6a187af05f2247a721c46d08de244c35c86b51b9a390a725c6b900f609aa721c2e502ce03e40c48e429c8f11b4703891703ce38f423789130d6a392c1898e469c97190401b8e4982f616da71ec46d08de1ae435886b5006600d461c816902aa055c0be8e3d11260ba46e888ad06ba0a2c6d982e69c8f1b3c48f4e4384d637244494e418062072471ec2df05ca0d840724e37860e0c1401b41e788da2474703891703ce05dc2fd88769c6b1ad42dd83b71c5f1bb4710c313062200da70dc7171c1f))))) (q (q (q (ReplayFast.packedGroup 6 0xbe4820502fa05e25426c9c6c11b2544560329113a20e1b34888c8e9127222ec48f8d1910cd441e883891aa2172724360910aa21f23344628a9d1181443633e8040a2170124025867b06ce1c3a884c3630e15441e472893510c6346445b5105828e165a881c35f17bd1f3636087cca15742ac465510188de43fe2858f23091943f63598266a1f71acc03a8f48a1f3393430b50f79ae6262a87ac6e10da24042879c55f169943c61ab85650e1d39de73b891ea1df01dc68a4f6b91aa0bac7b550ed820e04ea875ca4d191543a623786e90dca0c3c67f842108363ebc6bb50d9857a05d486c50e793661ba2872c4db09aa2412640c88b1902214242bc857099e2172871c88b054e2142870c46f21bf13bc2434d1588de345286ec98d0dd9436e47182a31135436618c8bc584960992524c0df178a292286bc3fd07b543563768f4921a701d44c650d18da6253a3d6c7ad1cc114a601487ab0a51433e0ea8166a19b07dc83550cb8dae21425bdcb7b0dc9288e2778a22a1930d1c61150c782d21eba862cc092161430e10b82e0a1831ba408586e5145e2dec07d8edd1aed42fe0b4825ca17b0a8c54c50bb8da623e285cc401163942de17582a306ed2eee1278bba9b2b1b1c6ca50b58976121a84dce37213542ce2378486a163169c6ce8673808219cc7d950af858605241cb507b81be41ec07f8596949309245248036a15b33fc3744bdf8b4e09445ef50ab8bea21ba854c4db100d429e317840108ba0ec421150a580a601541bd50a399fe1bb2850c7a308a1427e7f28823099e20ba84ec6cb1085426e17082df01be425a84cc6d710dd34c636b8d30a12f073401b50958802108a849c46f09d6121a727c7211c9d424608980f70295423e6bb84ef19a5423604280b09d2f3a5c42b84dd11d9422e15582ad10954226024855116f912c6238854b09ca12c24bbc4ef12ed32860c1859f194216ea843c4bb12b62a044bbc46f12ed421644782931151420e448829311554206237807b091941fe437829b114941f645d8e45067a23a283dce5f0a1a1ae430482e4a0f30c1483bc1ef05bd41d606f832c9333158c4cc46a98cf61aa2839c40101dd3e4e23d891096bf2d7c3698f92a0e3094417382211d5d41be36989469bbf11bc2468ddf090d40e618290389ccb0afc732506d8d720b9a835cf2b17d536762018d9ca0af121c246807909f123ce82b84cf11e539164a5888511d222ec72288a0a0d307dc19645119d5e1442831c6d320c530966128ca49fd7007c7f5503399fe40ca691cd23006d40e65ed9038a0cf06447e3506591f2135c49a50638a6e246a830c8750be2241a82fc4450d1d417612486baa0b722c429088aaa05f40bc49a505985be08341c74969910222744b4890a9f5b37547d6505791da135c4824e0d8d7a38327cdcf9b119533563628cd4a0ab22f457588689f831af47e048f389a623ca7a0c8f9128e246c7a08a9c92df25bc829c299053621c2828c437088a1aa25d2c2511749413e0c88220a09b058405c504b839e064411a8220a0931424285841901be00da823c8b7067a2392822c25103aa410e02080e105cd410649f889d110222dc0b6c16d1ba140fe22084450bb140f612885a51e7a067c020503b86221bb281cc1c902cd2fce5f988b8a06f238c19e88b49883310448f4fe99fd222b24e6c037060a273281ac24906063c52819c26b01920992818c6b10a1140be290890aa05b03842a8850ca0571b344a34f3d9e7a010260ec04b183940a60d18282a04f11bc7d78edd179e40960248f229fc33f8448f4f83863e3e0a811c6db1215408604b80409f07091c7c1501f90de17a446640b9850602e4145485590aa137426588eea03b13b4511501b81c6143280cc4710a9614226f3c3151bcd405e2f48886a02b093c14550138dae233a652cca511a9404646988c90a42230a807c6d71185403636b86cb11a5402e03b8488a01301dc7394d9b8806366a635c29b18d5401e46485371189401645182a311d5400e12382b304c9400646186d1121d3ffe201854d0a113ff64668ffb8bc623427fcc8d10db6253a7fbc91915d621827fac6db11893fce46486db12693ede46488df1f6e22c27c0cf811202132c42b4ff191723fbe2f188b49fdb19bc3874c1f81f6307a7f5c2c501953fa64548a9d11693f9e0ce828a9ba704046e94fe598b620ba7f1c6d111913f8648a852112013f7e34380409e5b3cb44454fdd91ce0cc445c4fd79fae22aa7edc37500813f6604785449ebf3d7c4524fd7866223627eac8db1796214a7e9c68b06e93f4630782190c293f3e14982a7109d3f3636b88d09f971b5c4664fc98d0e3eca7e3c17302cd3f1602386909f871b444664bd78d7a2f5a7e0c68b033217627dfc7131f7614227dec17f04c93eee21f8bce9f731b5c7a54fb786620b427dac8bf067a22927d9c5a71c9a184264cc0dd193200da7d8c6c714b13ebe2848fa30a1d3eb6791826a9f5725947d486d11a6623044628e1d11993ea648f894b153a23f27d3c283033a01027d2cedd19de3e8e08f8f2290ab216426488549f4333e42844f9f8ac615940204f7791a6221445d88e905360cc47bb4f9d80922f3a7cdc33111c11996332865f0cb6251a332c9490cca253a7ccc6c3095d3e5e459829311313e561268e229f27246c29b89349f231b0c5844f8f8b4e) (ReplayFast.packedGroup 6 0x37fe3418dfea4471a0451052218d06185a90fc27111713f4e02083d71fa525a62d2825100823cec3458968a43b0d7c553521b9512010290cc8e9067a22ea90bc493115948564508d8b11d1484e22084450b9d4846249891ca41f25142f988fea41b22642ebc9171166175c42f520b9242228c45e85d710d148260e686310c21481e47d865b11f1326e64d8944a40b0f1c399520396fa2f0e0198bc2a40310fc21d8adca3ff47ec01789750ba147f610f868e8147028c0a981268bdf253c2f7893ea08717542e7821d0d1d25a62e8819f02ba410a14ac8e5052a25a22f7c5ef11f147ee2ea87450b9d47e621f843b0b9d47de2e884430ba9463e83a80df141e16d437690778766388283ac50d16fa10648c7507184a241c416f82e703e641d2328c249061641dc32851f58aa2397a83ed07d12b117ae12890c2870711642a686ab0706165a2efc5df0bd623d24b4c969127d17ae2f5893ca3e71acc35781d3149541b60e7906d0a1547c6358850aa3df47a42da91ed883600da8f5c2f9114547a62dc81f90b69479e8d988bca3cb0d3438647558fb61ffc41d87548faf1f5c3fd88330ea90a461488b06a3c708d40cb81ba8f43232446f88b10f4221ea861d0c305c947862d08b08a3bf027402051dd8f4e11428edc18902d206da8ebc47123ae12ca8ecc3f507e6107423351d79a56142a150c4d105414186830890c851f0a3c13951d58cca1b4c82351d383ee061a8e8c1fb0659298604d8a60a1cf439c37246658cca1bd28e7d13d2379264e4c98654a39b117435651cb8c7e2eaa8e4c033006219428e3d13d238b3664822457b86ee0dec174857b0f861bb200bc0170161470e2b291c186c21c32099c523026615fa8dfc12f0b0146f602091bb86c246e60708ba4a36f100c3428b1ca36b0e5c1088390a3671b2c45d4ce18b3e33828d8c363101946be559854509252e3e3558b8f0d4946b633e870a8f7b18cc3de51ab8b3e18ac79551a9883e119a8d3c23903021daa8d2c4f1027e1652879c3b3006d3ad6315871b0cde1a8c30787bd08c20ee2566c06f15990956361825485a718cc1694b5788e22d5a5bbc3631d690c5e18b8b7695bb1b1456e47e38d7e1f8a656c67f21e6168c6dd849b0d7e1c242b48041042e185c795841b005e2b5c2ec4a838e4a357c541831a85430a846564f8380623e0a524ca49006d43d636f90f4a0f700c483d483182ae20c25fdc6c117f541661a49058a073094481c4fa59f4a42ca75ac68b1d693c7e2d28f1e9d9b1b0c7664e638492398a414c60910512f9635f8be4889b12f4226510b8e2a442a79ec2511e792096289882480871af40214c01898e30028bbc2a31b0945462368a22a27b1a1c88150298ab644f275bc6c520513ab63608eb6930f1b0c4c34add8b4a2b7251dc46d147536a635f8da89b5f15547564a858d822a12557c5a1155d302e3638c0a8987130c6d74aa78d7a2a9a4f2c6c313c930c62d38c30984b0b3c612512b8e3a44aa7a3c5a122ed37ee2a7915092bf094c4af4a6985623d1a24fc441093d25e63628978881b092c534439b881a0e6a64ac6bd1bf50e762ce839c8f2b1c943ca44a7894e305a3b5c2c30ed50cd619a8c94a34701bc2918d66a343014c02a837c995718cc655519f8d822eec0c983631cf919a629c812f0afd0cfe19f86690de936b60f28daca24f18ac893519d8d821c4c142867d0cf640828c4c59f0c6616d48c485b6a3370bac3d74e278b3e18cc7134da58d6a2742632c3bf1b4930563718c1519fd1306260891d10ca3c346324ff79fee22d28ccd1970dda03ec19151978836193a8cac6ad0c0e118a8c9c63d0dc946461ec89eea31f106c2da4a058b3e281269bc17d1a6d46361258bf4a31705f44e85189877233726f7cf590e252b3e4298331109d0a5e14b8ace96af091c5ab8dee80ff03e403f518797c6032a8c2c3db07e117ae2f5887ca12b425485151839216246c57089349f8b01247e251819222248457988689623092c588517f875623fa80dc033006a100489d901aa2fb11c4257805b0a1145ee024803307fa406a8bcc46f06d545de324817b0b7545d636d88e4a2e7227455488e4a2e31b6c4404af19192230c44588bf15e221428b7c43f080d45b66bb9081141e285650a86eca2d7283c37685bb03ee0c8a8b4c935026e218a8b3c1831ead459638b91512282459c35886e90e1a37548b287bea2cf1c5c1b55165887e14328b1c7bf0e19458647385ed11c1457e4728299116d457672c9107a20e1b6c8adc8c9117e22944628d1910a145665cf86ec9eb301247ac51578d820d8c38951559822142c0fb80fb006d454e3028dc6a2a31c5c8a7cd7306d5423e84790b2a29b1c6462b514b8d7e15ba8a4c225193d451e47382eb113d45164a791438bf62202586c5a11619450602480470d1944fe273809ea27b1c7c6fe49af8d0a26ba89dcab50a1144e606e850ca26f1ac44c54e6f8d8239bc3894a2188062882194c9ab03da0ca27b9c2bd1ee544d61278282a2670d547c451318d7e28ea897cfc3129544b6019901aa25719f41aa870ea25301dc27c51278b3e3672569c63d15a544961fe8036a24727e46bb811d1e451ef62cf87bc8f5b100c3d651218c5a2b4a4fdc6bf13f5081e3608206a23f43c4880511d8d9a247a88dc2f921793ea63668fa8a233429440d511791ca)) (q (ReplayFast.packedGroup 6 0x157c2b2852d1f56273689e804092c70ad414248f584f6177a2fbc6331f65177e19685df0bc623ea2efc5e7065b23dc2fc894885ab1be42378f8e82f7178c2f388fa818b09ec06289470bce23e2062c6cd018a05ec927827b1296179c47e417b818a09ec23785090a16016c0bd90c105aa1afc8be84b909c6046c6958e4b1b263c7216ac17b21820b5478e42db91d2228485e88d285ab05ec23780c50a16142406f82d508de33e4824864105b3168472442d588de0314284850b01be2a2c0bd846f20ae0314284832d0a16038406f827b1c960b5416d804107fa10cc01b85df047605cc35586fb05b10b762ee85e711e90b662378d77090e1aec6698161018e06da16ac46f018a142428580e101be09ec38986af0d6635dc2438cd30192031c02083fd086600dc0e4925b05be474c0d2417b865a09ec23780c50a12016c285817b0d7e45f425c84e302360104695843f049e364c4e58cf9220105ee062846f0a12142c196817b17863c741a680df01c2094402083fd139905ee13d817b05b23cfa0bdc27b05b21cc4196846f018a142428580df01c20944020843f07fa2de4737870f006e1abc19782d505ba17dc67c817b12c6059c0c482711fe117de82b925085b30cb423780c50a16142413d82d90bee44348138fbb179e33bc02490330e262c341b346518bc61942819c4f908321abc35986c11dd63f4c01880f703ae3bec88d817d2065446e4b08feb02ee059c0c48ff1171a3ff27e9ca0f006e1bb40fb85b68bef33e48b742d9818a45e4196846f0a16142406f80e104a20b647e986fb05aa1aec3768059141e415c6bb90b319a6058406480c71cfa17da7e9c2df1c420ff402042d985b20b5c376432d818a0cb45e18f1d08de0314284804b179e142c06f8a8b018a0cb48958fd297871c648bc432d84f611bc062850900b6142c88d867d065a1afc8be84b909c627ec1b18d2a865b446c860846f018a14240258bcf0a16415c78e867d00960d7c06f81cf0e261acc16f91d1065a2f0c118923aa237012c062827b24be1cc488d86bf22c62d3288dd25f08de0314284804b179e09ec82b8efb1dfe446c4b8525f809611bc0628509179e142c13d8d7701f2257450785a10b69495e03c826c87531b0458640c5818a43041d48f1ca21b11bc6bb84871f5e13e403b8a8b8b4247ba381c6c105150ea61d492570e061be435780c50a9e158c2378a8b0d4618fc8868640a4af03142b1854f04f60ea437c8703171e15942ef823500810ea606285650ac60ea438e8b8900810ea623783a923c2031413d846f24ae092435d8f9f0776016433e841d0d4e08d42ef5257818a43042b2856324ae0eea1d4c46f23c20ea2886c56301be3aae203850e8753153c2af846f20ae031413d90c10aca158c6bb848709f23aac03b80c9018e49341d49257006e495c231910d133e496e11d81bd03f21a9a92bcbc324ab094402081cf1e760b7a926c94b162f17744a140c5818a2c5c78e524185822fd281cc6d112952c5e7e98edb0df211bc58b8fd3018a3dfc76d86f90dfa1c042b2856304f611bc02089cb161a057c0b18efb0442088c7fe8ff1066242dc4b846518bf223da062cfd30aca158c92680c5076e3b7406f803704a205ec02081cf1e76168481c85b705be19448e840c5a49a09ec2af854f08de415c92086c10e0a1be435986af1aee121c27c80c9018a158c2b2925107220e5417480411fe211bc82b820d041e059c0b48dd112e149464b08eff12e23bec17c8a98a48349047e9524d9fa611bc76d92438df247823c0cb9f0f0145666ea915917f945be82b8ffd12e242f477d4c8b8e32322a85ec2eb21793f4e13d895c92d33494374427b84f625a42af8b6597ae168c35e846f1316142c08e91fe92d309ec4b48b650d7a157c2ce846f0d7614247dd916e96cb09ec5b28fd2a46706547634fd393f611bc2af85090a16495408e923f008125a64b48f1d0d7a09ec2af89690b4a0e2c125924c92d309ec2af846f1fa61a244b4511791761b3445b49698d7a25a27e9c55f243a11bc4df9243008109ee13d867f0b461af4237898b07ae173a13dcb650d7a11bc7e992510b3a1aec13d9257249e496a13dc6bd0cea1c2438992330ba21c7413d9116a4af495c35e925108de3f4c92dc5090b3a47e45e785b5239247ba92bd2510b3a3f4c5b286bd08de3dfc284925723f22f3a928cfd316ca494492d525d8bf223d288bc6bd0e260d9c6f7821b222d48ce35e9232a4b72d947e9846f0a1233e482b924d1e3949664aa85ed12854936237850919f2142c59f91790e324934880516f82b245bc20d85baa4af11bc2859057220203748b5525588de14240258047179e4402929d0c11e39494678e924f8e2e45e2926d199009200d4203524b8e3a4892924c6cd208142ae36890aaa1831c54860511787ae16aa4cfd117133d491e12892458b4a36c27e9c6bd0ac615947e94b658d7a2d92921d23f0a112d962378b64a22f1b3488b523f8d7a48fa920c46f23c148fe2d291f892d3142c0708968a47b0384285523b88c61a9a91cc5f30bea21ca91bc8e10be221c2567cacf10a148d628484070a1600cc5525233942e1c4a6f7c6891bdd028e07080a2a46304dc4284db59b6a0a2a917c46f1f5e1222916c6d1117d48ae3688dc5111548a642f88b311960a5c48b52278ac628e2912c3551c19) (q (ReplayFast.packedGroup 6 0x447a5b2c19b18fd23d606286bf09c2475a0e3c14d038d0b5600c81b6829b03140a683b105aa15942b180e32182336c78e414d8aca158c02082d5210215940628977029a038c6bb88f50e3a08dc1aa839504c20e4a47ac2d51aee03144bb855f182e421c07190c11e3a01941af824911ea1b04142828b04c2085416f42d58aca158c02080e30cfa0b5464480c507620ed48608b650e3a08dc1aa86ab0e161a941f486b30ca641e49174b6585aa038c8608b651e392f0e3608363033a40525b2cedd01c619f406283b50aca158c860835f24aa037c0e782e920d241c481e819d032249247884a87857600648f14967a4a6038a418c1b502ae0882325cbfd128d0b562b180c508de377c4188d7701f23aaa0afc4870976259a071c64b02be153c4fc80c519da493c237898b01c6010479c8bd702be0314676895c81c7011c34382d501c528d61358267139b05d416547ad8df215ba382c01916b519562fa888282bf03140af83b50caa1c144ae45d78bae2262382cb650c951956062864b02be0b241da895c859319fc5438f9e834b0b1c0da415f82be192c062846f13161424285840110220b24511908119fa00dc0718eaf22462f5c2d3856f049605e40e583db0d8232440d281671bce0fc40d68d5d21463eac16dc5dd225d038e023913d01c50b260af81c797f603120afc9cd0abe192c062846f02be0b2451190811aee3ebc2008811185600dc2b285630c9603147308041038e169c125906685ab00cc01886551f650b262b285630082057c4e682d5018a28d435786f90d821c143d68d7700ca11bc24384ef1bbe37ac07e8be905920e4462682db1bd21b4471488be946b192c23787ad0b3e1aec0ac85b88f5b192c34380c505aa15942b187ac93273f3c51a884c8f5b11bc24384ef1aee334c4c98dde85e725843d6915b05e644424c9c03113263eca0afc64b0cfe168c35e846f1346057c2e849cd8aca158c4e6864a85ab157c32580c508de42cc6bb84bb09de0b547d78401178642044c690a2978701948a6852d060a259e4b0915b0f5a42f47ea88a68f5b225c42688891126346444642d585aa439a325c0c508de192c2a784eb13f214243d68bcf0092115421d85910b260fd438f80f70296030c67747ad818a424c32543ef88aa10ec2c980c307dd192e0628bc3076a192c4b387ad07623c74237850b0a123e746454bc39c1203143d6897712ce192c237850b1786440467e8d77210e01947e18dbd0d8245727e1c46f1aee01940628cfd210e2f0c4bb86bd0b4a1aec123915c9f5748a447047ad9c1203143d683b512ce192c237850b178614245e79199009200c40714e0992ce3c726ded141023a1c4a3d6c0c508de192c3d64995858626525fdc46f0f5b437c3d649678c962fec4b380c5076a11bc284850b1aee36f42e9841b02fa38227d0c28d222936260e78d889f371abc3864bfb97f6259a69ec24d1395259e3258967018a0ed469e4dbd818a0ed42d091e89a7b11bc28580df1bbd2dd61b080e11a792a2e2f6893e92cf11bc325850b01be14240628ddf179e3eec21d8f1f12b9192e3258b751b7a3c745ba85650ac6259c181925492cf11bc3258b750abe259c6de80c5197613bc1da8c171aee01942b285630e622a2c0204d19853a3462545c24906be2a2a7b4c59d1b6136f606283b50b4245b25bac64b08de03141da8d77197613bc669850f0ac603144188406815b24dc48e889f10ca239c15381371b7a02b445c808516e9322e8518b9f01c504b60968c428c9715942b180410c961a2c4ae4bfd8d9a252a543c6bd0b4a2a1a325c5650ac601043258f1d0c9615945fe91591db92ff623780c517fa43a437c87011446192c645855f182e35dc7b482471fcd3da65118e5900ca2a04883440f8826103c2be4f3f833216942e845d791663e6c2eb4e6f972e1bb25fec64b0aca3cfc76e8bfd1baa39ba79fc0c50c9635dc6ef81011cdf2e7c3768f1c9cc3006c1f8464b8aca158c0208bfb0c95336e185925497f711bc124924512b92a2e5fd88f59cb2444a325c64b12b920c601988f48c97192c1af85650ac6306439888311c6e4952418c731006a20c481e464b8c96031452786ed1c420c4c47ac3b11bbd192e1af864b11ea073c70a48f58aca158c06288f51c42495247ac46f0762106c847850e84f70d54343870e818b2a2c062846f04f623d4337871b19321c243578cdb18c639ba66dd2091cc118ee8558c5484f7031413d866f19b62a2c237863b19331424285840101ba302464c463b84f618ec5458e6f88de3e848804cdb8b3e318e3158cda8c770314545866f1cc246dc90486af1e761c4a13dc0c508de18ec8a5817b04f50c163608b6e84f709ec1828fc3018a2a2c31d827b18c605ec4a54c6388de389c7d090568f5b11bc631463b84f60c1479f827b1516031423791790a162f0c2848e6f0802037401b898d0b4e1bb464c82d905d207cc0fb86f719f21aec5b78d77090e057c4b0807d018e2a640db8de8860b2a2c0628e610c760d341828c228c7703145458e610c763da439880c50f5a1a148de47ad818a2a2c730863b16f21c3c35783610f5a010231dc63b20753da613d80c5008e2a2c89e8e6f1e7f05ec8974e6f88de44047d083b722aa32aa725c2dd0bce17a42cf862b13e221ca724d12f0bba3da2545c0c50ac6153c47a827b2182) (ReplayFast.packedGroup 6 0x24429181388a0b157c07180c512b603440fe852d052a141443d8967929e1b344aa487b86e221ec3ff8935128e40bc23d8aef092615fc05583cb020e3b2a43dc5e317f9141606880e31efe2572164c71914990a56062896a81c7157c0688c95033e3102068c0e30abe0a540688505059239dc0628901118a236c48c867d0e2a3af447a8893115a0bac1988d6b1f0e21648b880191552372411a91da85f714846f886690ea60bec3a342c98592141478e42c9852a157c062850501c6256c33e81fd0a5a1c5475e82c911ea21ec3ed883b11ca251c44e88b715de023c8d748f58d82442243dc0e3052a141438a83eb23261b6c329c5dd119514160718d430abe31040718d4301a20a542828653106349343eed02b0d9a1eb62ee893e8ca715942b185a12396336a282c0c50a5a038c349855f12b6350c5e080d107ba07f42498aef13ce427c0e285050a4238b42be857f081e109c22881071321141614a855f01c6350c062852d12b62f045048493213e2bbc04281fd114223a44a58bc30a0a22ea068c0d1018a038c75e86528d3b0b7447b85f31279034634e8f1d0d3a038c33e85630e2a2e3c11a82111b721b048c980d08f031b6c461469d818a038c6a18653852a14b42af895b1f523d022ebc4931ced0a5635e8a8901c5034606285ad058a034436d829481a3007c2af80c509e61594712814f01fa303406845ad919608a62f988c082df08a444240e38abe05bc07183759232178c48e40e386ea157c0b780e3018a256c0fe852d0b5a25242f488830bae25243ee883f1172125431dc215092516b62f185fb10fe16b42ebc6c1236116b67fb8511858234da1bac16f12b908560488fd882df1a2c35e80c50abe256c296816f06ea246a0b7c0e302de157c7fa819f818a157c4ad852d0d7a1a2c1ba416f86be092410a40e38abe05bc062895b0a5a25740cf890d123a253c473889f12921b6c2498aef11a20d7c071855f123a1f7441f81fd0d9a255470786f91a7a22e4282cab31fb11046208857c833f05bc0cf85038bc6251c1f5c6db11990b2681188c2833f05bc4ae835f01c6178c815894b2486383a0b7c2c90d161af4062855f02de067c76342db8db6232a0b7c16f1ff1064636d88d082df14b44ad909f0d160b6c0c8816f139e22720b7c1fd07d61f6c3ff891b11ca24fc46791732346124c15182eb02de314c3a38749192e09644c0806924090fae1f481990b560efc2498ff487d317b41c9c5fb10f90dd624983bf06e9064648a819105e7066424983bf0b550b6e34586bd120e17c479f887485930d7c128821581c649120c8c9310be221ea0afc8fb0be625020a6c6e90f021b92071c6b90a062752062c0c501c605342a7871b1c010536237814d131606440af80e30cde3264020419182be038c0a6866f22ae44ac89e8047018a429c237850b1e46085451191010912064407d856f049643f44e6826a842b053489e804708de057c2858f23018a0854118c4e109110856062821501c643040af814d0cde455c118912b227a0ed402382f305b6175a118c04700961af45eb85a323fd08560a6913d008e11bc87f815f829a158c2b2815f0082038c38e80c5214e19bc237823706aa0b243558dd31aee0fa4244415f8aca158c020814d227a057c06280e3214e19bc860846f144608543e682c900f6420424483a1076a0fa41f086a30d562e1c30c820f04220b2c052870b1eee1acc6ae81690da216b4465421588de057c3d6814c8323302401b8231187d057e7cf80e3018a0534853866f042a0b2487780e3029a031410a87cd21820e4c0af83b5058e18ec5c3823503220fac0dd42c9981200dc11886a4842b159406280e3029a057c179815121820e4c2888701076a157c337846f0a0a0b242d3830504291416071814d0aca4312179d0ef218908561638a81064a0bcc03281030a0a185c10a883121563dda0afc14d0ca60e4c2af852d08de1234032830502bd194e87080c48a231a8485843938ac6473c0a641c78162201a0a6c0e321820314237814d0ca6071c1da83b10a2214220e3c14d01c6194c38e8a71018a071c4bb88f5210211bc284850b175a0e4c60b91230cea1a7418a8d228d3b117420d90d70d5a0fc411f801a872703144bb80e30e3a0d341818a531d0e1c3c1c9801b0cf61a748c24653838e0534062846f0a12142c5118653179e01240258967204e29cc7df83671baa091c5b18f8494e7409c5e780490d661b0453982cb1baa43f2539cbcf009205d47d6496788de071c0628a23029a14243298bcf22622a0407190c11f760ec412490491b260c2c0bc826b1f420992329c46f029a142c07190c10ca619f433d8eaf1e39194e07190c11e3a05346c981c7049235dc032846f090e12ec0628cfd2102288c28480e32182194c22b83fd08760fc401b830b00363ef414691128ca711bc28580e10ca60d7c020465388de142c0708249018a33f4511850901c61c4c35e80411b12412c185801b08ba435c1f845118e3a3eec5e7845714e61a8c11e865283e700646ee41c792ce071c0a680e308de07cc7dd867d0cf61442645c5a5008907ce0a68d93018a071c1da80e3218211bc284850b179e10ec91f84572262322c66981f3065e48347a885dd205507ce23790490392094407180c505be07ec0f98c3f0911322e27783f50032358260bc0e30e3a)))) (q (q (ReplayFast.packedGroup 6 0x11e43cf8ac70c051ee641b8c9e8f0b2164389843f0a1a16843dc465d884a20dc06886570cba1c4c3ab832f0f0a063c6e448598d621abc28587b99716037c50742958d260a522afc693003e257216dc68d008203841b091f10e25007e01380d10d7a007c38c80a78e1a28e47c4401f81a22cfc00f80a71ff1075e1238872814f007c2af82db0f72029c00f8027048e167406281a102fa059c7c181d68f730b6c053801f01a2009c3dc804901f91ee635e80410d123ae430d83e983363b1a16dc0a7004e03441f482ad05460aac3dc836510b20b6c68f4859989e330c44c8b650be6223a3dcc28d0d7a1c4c34480410f72091c7428285012e212a3dccc4f10b221321f4c0c5014e007c0688b3f004e0fa4020858d0f72408a439c09712c51ee61b286db127e1ee444e8e8522891ee63dc8f5b1102218c42cc19b1d4d1dfe009800f092e1fd22c6c5ed11950fa606280a7003e034459f86bd004e1a24389832f1e96408c2c683e905b72cfc062817505b516364ad90a5084a3fcc36d87db0ffe227407a8c9703ba452485b42db848e39fc0cd8f5720060acc5c980b71bb206ca053c01f01a22cfc0538ff8815b1d4c399808f0859029e00f80a701a2009c59f86bd1bde010416d80fd015a1b6c8a242db804e007c06886bd1bde010405380fd048a02b62ce89f1015a41d2122c5fb10dd03f62ce907501ba283c7378fd2815b037450740a7803e034459f8ff9003e2a2c2f682da8147004c0078e1f0fe9007e0688b3f0d7a03144ad8027003e364c1ae824d0d121c3402080e1143228f41738e210dc6055c0ae85a50f1e143420c8e2b010a025c2dd828d059a028c486889f10ca01b405640a3834e256c2d683dd05a20efc24b8005104e240448a88db122e224c1508858803f034459f86bd004e0314051832f06c20914707859d0dfe3ae476887df058a007c30d891d11ce22e444f877f10c9007e00f84f31c4a053c07e80a70b191f7e062918a8c3717e42fd8872848b034459f80a306c2091478280a306c20fa4122c6bd004e01040b6c5a5032a47da051c6bd01a21c4c34487df0d6a294c8c78a530fbe1ae435e80d10e26195c59f80270ee603845ba850d14320b9c170824507f206fc0ab815d05d20c4c05182d502d90e4e1f48f0482db0e4c45c8941110605b444f4393a082180c30d839294a71af406887130d121f7c1eb86b90d6a009c02080e105ce25de0ae85d48fbf1af40688713004e48f43b9c6890081057e2d6815e89eb17cc47d43c59186133c464402795122d8c343802712ee0f1473b89fb2356294a168c32710220b4427a83ec8bdf178c4a345e58bc60faa2ebc8c911620cc446f4215842a17ba2d6c5ed24b9085636d85ac83b3179443b40278922085406283c512b6034427e897714a640045b1867d2256455c89780271a661b4471683a10d9a33844674027892207f442187df100624e446988bb11d20a6419882730a7203d404785450bae14d43a9874d004e1dcc3a3806380c607625b1c3c5042a25dc8978b030bc63d32581c5e312a92a9e920886695130f144bb8f1c94a708544bb83c51c9127362ee8f7492ef08541e280d1227a0d7c4bb867d0e261abc3588a53139929ce32080df23e1294e025906d0a12037c5e791ee939b44f441849918d9a253a4bbc3c5042a44f432585e312cd25b67c588e88cd303145e045f793a6060401b45398a7235c22b1c29912d9157e8ba88be878b034417d855f078a17dc2b18ff88bef011c02586870bed158e10a85030abf44f410a804b01a20f142d085058a0a463c0bd4505929217e48c788f6878b08544ae42fb8cfa1c548a742eda0621c4a168c8111d810766176837703b20b42013c0270a3e32ca10ac0d1154e1af4023804b033f16948ff40d18aca158c02080d1227a157c17d914d1cee14b41e2897701a244f42af82fb229a39dc1e280d1227a157c062819f05f645344ad852d0a0a0dc40fe82150a421b443f688cd114a11ec2498aef15d615fc1e580911d950856421894b0fbe22ec10a84928a0b034417d914d14a5067e17d80d1229a157c89e819f1ced0f1606882fb018a453433442fb8abe2644068913d1cee0314296855f01a244f44ad850513220bec1e289771399294e6998938939b03140688669a27a40021e2d0011cee273c34981fd078a44bc2eb801307960f24504909f13990f1646487ed102e233446990110bae0f2c1e28e2d0cd215f43a0840f23b90bee4ad81fd0e621f34897863b0bae004c73b83cb07920bec4e7c8bf0da223a217dca09213e0bec4e6cb030c4b1b4445d42fb9412232446888d3202237c471686690afa103c62182fb0c4a43d231dc9010c76230a4c8c0d12242034428286870aca158c2fb895c92ef2bbc0428bc2842b0854577463b91b2208c3e788ab1fae0a6431d82728a0b03142af895b0a0a03444bb83bf224244f42af852d0bad25de35e8c8690f70314800450581a2168c062855f12b61a1c89e852d0a0a239c4689211077e029466a81891fba22e414c921e8a0b03442d186bd018a157c4ad85650ac614b42fd91fb1bfe0efc249887681c70a6413840d18abe038c48d80d1223a0b247fa40e38abe038c062895b01a207f429685050c8a19f438e8237040e1aac2238bc110f624d4817857c90f70dc457789e709261b344a5893911760f2c2be858115d6) (ReplayFast.packedGroup 6 0x1892031ca090c4a1dfc2af853906622e3485280f504e606344c0808f0ee2018c65442ed8bba24c2071c0c501ba064400f895b004e034435e8bd70cfe168c020832f06ae400473b85d1139e062417682530b82038c31245c191921f2440b88d32022229446582990c4e11ea176c9611bee09c476140dd803e0374176859f0c6626ba176c01f22420bb44ae456382ae09aa2a2c4030d0a012430b81570a0b3eb478b42ed803e037434280d10322453420182ed1eb21b04168c5a30c2e08960ae85d081bb037400f80d12242247401382d107460892168c0dd0322231400f88ad05a23dfc46d8e271956224c281c16923350b4606e8917003e448470540dd803e034401382d10a06141431986e50dfe031459c859f1c4e32ac31991890b6a0ecc0aa86c118223f4c8aa804101ba03fc35c8127050605dc7414505803e0344890802705a20e8c4ae450381a21b042e143a39d622f5a168c01f03220b4433f83a31efe389c655896102d23044174825702ee37a21d1c01f22420b4433f895c85a3007c16883a30b3e34321d1c01f073f44844ae42d1803e168c686801f0b461af416883a3229a009c0c883671e4e10041979121018a256c28188a7116222e445288b318a617442e783bf092614d41cf81950ac50e7e40987c70fd6041407a8779216e0dec1bb8889026e0ba4427824b073d140e2d186bd229a2ecc4b08e5920a633fc2b786b921a90f6e4ff80a4873f055437690d304d50b4600f83a3229a009c0c883671e4e0fe4082832f224203144ad87cf1046241446c88c311560a6428183db12122e341398f2f031a023c31d85450a6a26141cf83a10f7a0b42281c5a30d7a031445588c311b20a644fe8b8c8747007c068912117ae1c4c3578d0d12b90b4648382d1074623b20ffc6c106ba47120c8c01f236e06441b085028323007c0ff86b11316064400f4503804e01020ffd1c7003d0646013904482db1b342f1894e803f007c0b6416582aa1daa00fc0d1003e05940c8834d03fe140c4c8871d0e1a1c3c35786b10cf614143ee8a730b6914165e785088a07007c0c8850483ff0d3401380d11296178c4aa871d0e1a1c3c358867b247a01020c8c01f03223c720edc8ad0526224a0c8c1db01a205940c886bd003e2de434480d10322009c0ff859d0082038483a439b91720a4c44f41ff8d9a0786545894e83b7007c0ed8164815b1d2c3a3873b015a023c69441db9e3a03440c886bd004e2de4344804101c2169483a925883231af433a871d0e1105b600f8f1c82cb007c78e816d0d82007c01380d11b260d74126870d0e6219d433d804101c206441739203061a055c0ae816513a638ac1598d6082db007c78e801f02da31020c8c0e106c20b820b6c01f222e03144ad801f0a0605b4334896d1062259c3bf8191038a1484716847b0742019466686cd128e17a44408dad113a060c2de863f1ed9064614c82cf01a213f44a8894b0c9617a44428191065e168412881db031a372413b88a1011a2a9a0edc2990efe210c49c865d0bd2221429c855f141226040ff87690efa3214888847d073607840ed92410c0622842e08dc88cbb0a6423d81ff031a09c20ffc29901ea14e42af8a0913021d6c57d89b9000201c40ee8ca8832319ec38985a10321076e0ff81db06ed192e01380d1008203842d090748c4f03d431345e581be44920c8ca73171505b600f8f1d003e310435e80d1032219d43898361065e031400f80270cd205b475c8ec70c9606244b085e50d9a09c445b45e58bca23a20b6c0270cea1af4068871306c20104197816d0d9a24d445b893f174617d42f98863110223e400c83d108ae0fc41d08e2c82db1af40b68c548c4f314c313873f0eca09cc4dc808f00e1192e2ce87de8bcb06242ce88bb1b92462c4504503803e140c282c5e30c95140e00f86931e3a064600f873101a21af451c80272386010200fc1910592007c3228ff8803f007c0c88f7f0d2625721f5c43f0a11064600f81910a06034436085e513923fe428181910d82034400f85e513920fac1ae85e90a0a220a2f2c0d1004e1b0432e8eb11b410fae4a385e507d515ee1468d368a07007c2bd85028cbb1b0434685c39d661c4a1ccc39908f915ee0c8801f0bc61a4c01380d11b261a341ae86930bf625743c2887e840b060c16082648323007c1028191129e251c56987ac832308140c8891d1a863fd20c8c205003e15ec1f581910db62b4c329457b840a15ec6a188b88af708142bd896105323af4473457b81a2007c10285e5018a256c2bd81c50efe17a46a188e7110625742828e0f0b860cbc37f818d04ee02343c045c3804e17942f385e90abe14e4504883f11f6220c282832f01ea09c40c485c3092e023443280191cfa0b0432e889e8a0b257401380d10f0a1a342824781910625744328505065e3724288889e8a0b25743c287130d5e141232ec1dd193d17966a189488af703144868d430f01081600f82050bdd157e1e5898e852b063419c8270840b007c2f2801f040a08962f18918840b1a4c00f80c512b60814124830f12ba178c2fd89a911c622d443f81831b1e099403282c11a322182102c01f1df2007c4b080d1018a256c2af8295038a1dfc50485a90d26009c27e85e30bf217ec4b888b510fe468c29c82db084a216432e8785065e37240ee87b9044a0804102857b05d2)) (q (ReplayFast.packedGroup 6 0x1b4407bc5e311990346060801f0e3e1c5c8e780d11d86007c060871f0e2e473c068922d0532007c2a78bd7065e168c33f86bd176503462d1867f0d7a22ec474829913fa37da060c2fb0dbe030478e40bb81760102060c3eb01a203042b28041244e038c00f854f08b2266433d86a30d561ac40fa85970a12142c07b912482771b041ae870c81a30bec36f80c102763c7400f816d01c2010416d80d10876406216dc01f0a9e0ea209dc2fb0dbe04ec78e41e190e20abc429413b803e1c6c09d83eb01c504ee17d80c507160784344801f0a9e364c38f871b018a0bec1f5890b0fb61ffc41d894f116e246c472915f0d12007c2a786bd0e260cbc07a84250aee169416d808d011e04ec3118527074a11ec6e2873c8277089c3a4877502750fae36682fa8277429416d8091011a1de409d837a85b7125c500827683c3007c38d80c10a9e078416d438b8d9a242c25f891a83c30bec060804101c21694366838b003e1c6c0f042fb85f60fac78e80c105f60fac00f854f07f215940208459133219ec35586a30d6207d428485e50a15159600f854f01c247c48e143f99dfe007c2a786bd244e1c3402083611e390fae1fc81910182007c2a783eb0aca45946a980408acb0fe40608041003e153c0c8870d1bf610fc4d38f1687d70fe400f854f244e0fac3748dd50a1a275c5be43f9803e153c0c8870d023a3c9c4eb908887d7007c2a7922703223cec38642fb803e1c6c38b82fb1dfd0ea66c9843f20310bee00f871705f63c721cfc6bd003e153c389832f1d5a234c1f4888518d22284123920102fa141217dc0c105f6007c38b89510e36153c1ae8d93049a195c344804101c2169417381bf20ea143430f839e85f7007c38b871b01820bec34480410b4a03841c59258873f0fe4301438b803e153c83a42fb803e1c5c38f88e911760a6435e80c10a9e1c4c1978361008209c40c48c7f1d8e23f42f98942843f007c2a78dfb0322087c38642d19806087c5a640c185a230b4060801f0a9e0d7c387867d05a2264400f854f06d6178c81542d185a20bec78e436b8d7a1a2c38442fb803e153c6fd82fb0d164592168c0c1003e153c1af870d0e1e064400f854f243a252c33e8b0283231ac400f854f06d505b6238801f0a9e142a071c5ef129d034635f8471003e153c4f7913f095d030600f871b018203440b6902a81b71abc2db40d1803e1c6c38b8eff0183007c38b854f243a3c7205dc6c10aca2e12031c67d11e9009e2d18bd707460d94201912d2445007e0688027003e11c406d80bb00c63c7205dc027003e11c406882d1003e0e2c05d40bf8b3a173a05dc027236e018c0138049003e1afc23880d101c602ec1a689fb0cf62d640c840bb803e034423886bf01c6018c013804916b202ec33d81908177007c06884710d7e038c25789ef004e01241cf809f0176030405f806313f60cbc12886bb02b605840dc8269133e3912071c02701c6007a1cfc01f08e2009c1ea86891e3d018e00f8063073e11c41d4439f80c63dfc013801f01a20e7c5a48f5913f50e7e031801f07171afc23891e085a30fac6c9406381a2009c00f86bf1392018c4ae427d8492099a071c0d108e210ec2844063804e007c69683d50d1227bc031827d1d15018e00f80d10d7e009c91387191bde11c49234027803e034401384710d7e010403182d1018a46ec07185c307160d5c2e0839f10f6167c58c863b0a8a178c81c463b9192404464045c9a1ca215a2e1c06301a2009c02080e307160d5c2e145459e9a25521cfc6bf08e2026410a919087170b4400f847101a2009c35f804100c6285c17642d1803e018c35f82d10b3e32ac0ac838a85a3018c071839e842b02646b140fd8f4224ca071c0d1004e007c031847100822a7c5eb406380c6034400f8027008203f40718f1c832316b44b340fd88e2285a071c027003e27ec06886bf1b421a34386871900c611c4020923513de0f4c2e480e301fa0852071c24b0715037679d8c2280c70344013801f008203845c1401f8322007c06280d101ba018c34286251b321c2407183530e62093c89382d101b61ad44d785450c3249343689011245622fa168c4030b4608941e640e38322037473b80d1003e064406e806301c61a1431287090e3a36641c2838105a20cbc20180c51dfe18ec2cf861702ae05740da8d37189a44bc2dc83a11fc638b4797463b803e064406e806301a2038c16886850c4a1c2438e8eff139a44ba313c15d0369189635880da85a3007c03184030d0a1af416840e39eb244dc6cc4063818a03740c8801f004e034407180630d820e8c31283530b8239dc800912f16063f8c29086d10082189c4288af3111628141588b568c4f0ae404b8a5c8c4b034400f862500c7009c0318f89003e064406e80630c7603440138627225e1b442e08ffa8c770344013862722661704581912e8c4f3e245eb4063803e038c06280dd0322256c27e8e772002189c897863b127223a446988bb0532018a31dc6d1225e232471683a119c23fea313c01f01ba038c2cf80d10d7a19fc3848c630e61038e00f802701a2038c1d1862706a6170a313c0d1003e038c312c6c101ba3acc176c7131b061c32071c0c501ba064427e80e305da44cc07180c501ba034400f84fd03220bb42e1c95d0b831c747f642ed92b639dc89782ed139e400432980630532) (q (ReplayFast.packedGroup 6 0x1c9418d8390879b168c38e86bd01ee10f481f815d079928062d18d2693fb1b5c36e8921003e244a4fdc71f244927ce2778bb7058231c46a541a585aa06924f7c1e90485036615a80d893a71c6c2aa870e939f2e5c1dd49cd8dae1b744e3c8eb003e23724bcc3990e6d25d61b1836516ca0102404c01918ee026c57e8119101121ce36183e910e6066c4bc89750242297a4dcc00f002226be13a87ea934f0b0c50e499f898a15fa3ecc0410ab21f624cccf590e161114386499181d205460a88102931f1084243498b80960dba32fc6f50daa197c49545d3890e122421085d2930b09241878dcd1c29136609b84d90b050b462aa82d092db18cc2cf8cde92cf023c1cf496383d206da499c23f177124c671d81fb1b8d073622d8c0e806300c40e68b5c8f7b1ef448f48fd89ca0f4c25b48f7922214844ac48ed848e2fd243dc01b07ed11de23b81b1013219da439c19b0d8616748fb83e9049e1e3c55791de90e31acc358807b1c05219e18c863d1591216603280791f25215e0f38488840f007c45788dd125624a43378206906320ac00f8846903314dc29788bd003e22ba3efd16911c91f7664e80408f7b1ef443347cf91be22c442e829711911ef63de88ba8f8f416c45d47bd980225623dcc2e505be04746be47a1994a30947da479f97ee244a3c3c8af067a23723c2cc2504e11e062aa8590829f065c542411381fe044c0a7477d9c422ed23bacbf311ce227c14788b88ee31b4c36a89288ed309444e347659f7a00da3adc19b13c91cf60f384868cd32b8c37683190e5d197640c892d1272144c48746598aa639b2325c1230ad918ee8d390f28c4b11f448846238b3a28fc4bc835112e9187e01b8a0f1755020e04180ca8bcb006416181951dbd170e16180191dae149a2b9c71906ae0e42293c2c31a6e149c11f895c8a4f006416185268adb15b400f857284ff09fc487457b80323b5a2b2c1990a9f08cc0dd445387a2114c1f844858a2614bc2424165847e05943ae45458096011c11981bb005e0e32293c165037514160ba8193037112b62ce85b4890b12fc5ca8b550afa0e8463243f98dca107c2cd43eb9caa32ea1d2c24904ce351c03d81f9006d0e8e37486970dd90e7e0c787830f0e1cdc01f8535078e124a17dc1630d6e12b4308841b0c2d0bce37e86ff024d09ee24280f919a6263484a41b58e4238020b6c59d0cb103062f68944804f06d40608027003e05b45418f0882db007c784827b004e030400f839f0bf217ec2f182f307460e941f5816d12b60bea1f5c87f07530af469b42fb863215ec7a186d305f50e9618c85f90bc6186c47b89731762060c7718c891b4a3eba1d1c5e30bf617e417990bb0746256c0b689a9099e25aa1d1c5e30bf617e4179906f21761b4c44e82931e860c2417d42f3803e2534443859d05e60af48c642f3803e23fc7a782f2873f308445e416d8b3a05b21c5cd31099e2f4217dc52d003e16740b68c1d1236417c24983bf163e16aa179c01f1dca254c296859d02da3074490905f09260efc2d5818904e20cbc36d88d506122f6a0b6c01f02d90b6e29c892082130424083827284f7007c78480c104f6007c2378f431e06283c32380df19f509ee13d801f1ec509ee00f80c1004e167416d8f4f114617e413d88fe85b711bc18c916d0dda322476e8a0f0b6613dc06f8fae84f716741da85b919ea35da10fc725149a3d0a0ffc72521d506d64a7801f0da6255a013c0270a5a007c0da91d512ad06d6013852d003e178c8ea894c81a3475479b4027803e009c00f8f3101a203120b6c55d0d860f4c82140d181821674068801f1c1e1cbc2c285890a9615342a8852d0bf617e40b686d3121622dc472891b0082220459d84bf0cae0bca0b6c52d003e3b94490888711fe124c82a83bf0b1d034600f846f1db61cbc2c28ea91f4a0edc76e80df1fa5030600f80c1004d031600f8f448183007c54585ed0da6251205dc91122fe2512013d0d112ad007e060801f0a9e009c05d868521ed02ee060802702da007c2a780bb04f6031433790f10081031600f854f01a2031413d804123763d32062c9552266170205dc0c1004e05b405d81b5003e153c07b91cf01a203147a6866f0e1235cc38786af1d6a07fc89d836704221aac23082dd225d07fe3188ba10d4906d600f854f0182009c07b80c501a205b44aa894b0cde1c243578eb5162d05b6060802702d906460c285b681771f3405d416d81a2473c00f854f02da03de35e8b7281a3007c2a78191043e1c34020801f1bf6454c79340278182007c38d871701a246dc2a280c101a246dc00f871f004e48b406080d1004e1b4406080d1236e03dc44582a3036903de8db801f0e3e012c024854f0d0a18946cc836722f6100c38b871b01ed06d606080c5003e0344013871f009646dc024854f0d0a18946cc8367065e100c44582f904ae31cc1bb8f2d02d221bc11182bb036a397428440f783fe03da013c01f0e2e1c6c38f804b236e01242a786251b320d9c47480271df907fe8db824f080601242cf89af13e616cc28240f794421ad42844027a36e1a14025801f0a9e0e7c01340d1803e1c5c38d80c101a207fc2a2801f0a9e030406881ff01ee1b4400f854f0e2e0b6c77e40f781ee0b6e5eb8363074507fe89e81fe81a3007c38b871b0182473c0688545003e1c5c8e7816d9dfa) (ReplayFast.packedGroup 6 0x25466148bad12a11a36126835d02761c2c22291410d1a086402e82e7062603925fec77112a61b644974bf98aaa2d325fac33d06ed2f6621c85909783045c2ca4bb9a19621a25dbc92b176b1b644a74bb38ace19ec5a64bad8db224b25d5c8d910a63a6c4464ba39c9a289a5d0c6851fbd2e7625285690dfa3f6a5cac5a11d9d2e4e2208adc971f354c7588b78970b18b43084b7b8dd22dec2444b839aa62de40318eb096ff237419b88c696f336e45638da096eb1c2c092870896e7395c46786dd12511a961de83ec841f087410786a4930b09241878d8f05ca03e44c24b6582921c9c1cb4b6380c62c7a5aec23706aa0e525abc01f16ad2be638c86c116722be4121cad70e1507a6126838d048607a416f4243849a090c10682de96b31b444374b578d96221a58fc6c114e240a458f4b2b945e2caa5a4c14909e2166a598c5a31c4504b62bf812d0af92cae18c87250dd52c7e2ac8040962f1f8c3e68b7f00812c0e4498c510a6e007c4514afd8b42462a579ce3b0642283c6e3464980ea0ad413341918c9206421efc3df1de92b1e2ac8ac695af11142b64ac987220e5c1088242958f156c0204ab58882048c0204aaf8336093c5578aa7057621a42d2824f0d8a0a2c04285d50ba20efc33b809d1242132c24b4aaf942e066c36285a50baa17445cd8f44954f066c5448b90953f3a14544c5a50ef52a1615d8e9c94e7169463345b18b62123252fcddb087e184220acadb082a110c347498b8092262a52ec24905c9294e35a8a498c2210fc30a4a398d022cc2513c6b508e2106e308861708361012510c43b0c2d2876384870b1712049402049c38926125c2978bf6935b334c170496786b235fa266c8fb099a25024b1c2e505be04741b747858b3a29ec2db84211ab91dae0ea89ac8e731c9c882417382e6258c7e3472d822a040a355c59d0d4f484c8fd46a18d722e4a0d8c5a308362b5c0d8469f803e32bc00f8c1a8a4b1b7446144fb8d660992231c34b05bd105e1a5804087cb05d480143d7897212cc1e984fa86872494171c5ed125507ae15e8c3d062a1d920d8c6050b9d0666247848d08da13e205dc1eb0c5a256460d81eb033202ec1eb866d047e1aac3178e370c5a25646048a170b461b3c49780df163a18241a185e51dde0b8c0d8832f24150f5e0f580bb142e22f433681a711d60f5c58e862d12b2186449d862b0b4619b44a282990d9e24bc60480eb0d26211c3f086091dde228c6e28db717da149439c43d783d619b450b88bd11d60a6458e85a30cda18b44ac860916563bbc45182f906ee0cbc5ef41eb8332285c45e866d1c2e1a944758223053207ac4ac82d5144223aa16ac5a30cda2ca20f5c66d03321a9411d86a31c2e02ec50b85a30b7e18443078417068600dc0d88cc108c6057450041998332168c1f2862d0cda183c39180bb142e07ac1a186a704460b54019869f114638bc1eb469f8066428a1ebc8eb11aa1e8485b42d587ca18b433680bb0b46183c0f583430d4e08ec361803707fe0f5c0ca8dc083d702ec3618cc11242285c45e83e50e4623ac14c862d0b4619b4308893b0b7e118c34f886900321a8411d803103d61e844ff82d48d433304490862d0c1e00dc6178419082e3124573469f8c5a184437681ed185e35e44974631852e2352231c4630dda00cc1908e210f42482a231c033124222f447582991276069c42388050fc2118c4518ab30dda0ba471088d50f0a2b0c100896688c700cc67f90fa87cb02ec49d872d07ca18643158c0903321ac435986c3241e248411f863112b21b3c4978463122223dc6b386e100ca306c1748f7301be0b9445181570ed64602231c921047e18c450b88bd21de21a414e808d08c61a7c24483e104ea06246e0469f80f6040490586d1065e308c46a4463a102482c368832f0d3d0f9611f86310176285c45e866d0b461a9c1f281890d42173c21a84630bca06c44348bd912411a8605d83e5031208fc33686a7142e22f42d186c30c1e24842198cc70bca2f64434469fa13623521f2c23f0cda1a9c31885a31b8210d4231861107ca06da318c66d0b4618bc35384170c1d02ee3368a1d0d4202ec317845f0d4d02ee05d8199832a280205dca1d0e42256433685a30d621b0c49081990b12162c34f845908c2183c47f84c9017632647d940bb925e376c6708487122202ec6d341998d62287439086a112b219b435386310da223540cc91f5165d066650e872112b21a8433686a70e4e23ac50b88bd05321ac436186310da223542d18a27008206646e081d324422b5c52483d71146069417c89c2944f1ac47ff8b2e8d431c9c39086a1142e22f4475829912b219b42d18b29044623ac50b8a2194a622f250eca17117a19b45108223047e08ec11a88eb0532297401b8a1d00820dbc22c86a30c5a256462288d5144e165c2a68b2e944f23ac09481451d0242441be8a2723d52876510823b0cda297450b88bd047e23ac14c82230b4606546e085d10d622874307862d12b2311451c88d494bb18bc22f86a294a7311446a4a218cda1a945fc86ab0c6211642308a210082294c0ca866d0b4637042e886b1143a185a529c66d0d5611842d1815d1b8217443618b9c947340b45974a218b46066423f8dc10d860f5a0dbc157036d287655a8ad6932b05242788994942f1b140cd8a0094130f4c7e08ebe940b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c36186750e2a126c6568a1d01891cd644a8cdb1112213400f88a30e6a223266dc8951126007c5d68471003e228c2d18f911089335612880e505cd331e385870906be2b1a661cea516ea23d4020481d903a2832659c6bf1d76259c10a8040995f00642824a3b8aa628ea388c6c70aae1c4240ec81d095d1ec615a87b0994b0adc64ec6c713a11aa622c86a899331c6c5c48c91958e1c221eac6c307a9321e33a89be990b1b0c2d285fd243532061ad8c0c8d531c743544c778ac23e32638c2bb18e131ce3618bd51de612bc04c85a50d4d31c604d8c69849e2f1a632cc651e6108f611e80368e1f2b1c3874c65803e254262fc6af18bd0f5626f83d5095d1dee3bd828298ab222c7a988a4934f052439389a69337359c23c899d133530f62e783bf16a930de29e91be97b30f4c238854b1f312d068d487cb8b42291a334c14905720e522c5c58d0b1603160628b728b1b234c5ec8f788b17162c46a86691b8d162e69a86690f961bb42c5888b0b1a389c465458b84a62e5c2c547cb8cd21b92250c6c1094119a631988cb0b1b17b42ee85f311a2233446087210c5a1f2a2c5c6d7201a428c44586f11e8a1c9439088bf11a20a8c2c68cab177a304213dc6d711a21bc47a28c4b201a11bc33488c91a6a319437686e504f6162c65583b722aa300c2c284888b171bb417486e51a6a22fc2378b411f5e30dc20082a30b152d062378b410912161480d4c3780ca3ebc12c84010b17428c445427b88de35dc8598ea909da162c13d850a8cd3312c806846f0dae23443788f450aee30f43348d771f5e10046328c368cd323447a28c650cd21bb43728c551116438c174872f04ae0c6c1c4816907620edc00e81bd1ea93196066858c987b15dc625900d11a21bc47a28c3d1a2a318e2fc88c098ab1bb437283870e5d30f623780771f5e26342008c379e3638fa521c19b0d8a40524f5c6d511a91d0e11f871d06a6290c61b89eb022a1d0a61bc353056e0e3a619c17d186d2e0e3608b8297b3007c5f74bc38c462a423e6c2bb09d22022250c71709421f345dbcac70e192eae36b88a4969f138465d4b118e3e2d22232c48900ee283c16c8e78886b119421a8553169d2bfe2738c768d1b007c3464a61849e3ec2528c11f1b7927ce2e189f28abf135c52844bd897a157a263c4c71a3127461278a6089a3392c0bd413389a204ca324c2470c9126462378a2292cf11b4898487f849a259a06cc24701b1127633f8afe864b0d940174269879e13a425b40818d721b1c24e828702ba0a14759808104d20d745d542698c6e294a040c6b90d8e12741428365003e0d741438bc31d763acc1a9815508da1ad4134826513a219641e784b709d202044c842698d721b1c24e828717863aec1428eb306ba0d4c197815502ba064c0d082e9020209a419286df139226c400f8bb70bc621fc63988e293632554529449d8d72007c04e849d06ba38ac0ae8c3317b51276236809b162226c4428888b11862c0423688c3003e231c04d84a7093a1b1c28e851311a623245ec8bf59d66396a4d8c09d0136129c24e86b90d8e26c43898fa70d0a2eae00f8b72936311b400f86c706a63acc4d886dd10b526c600f8bf513620a9c61e8bd91eb62eaa5ecc71717b2359261ec01f1eb6237464188de97eb007c36e890297d31afc25b84b50ad2159c5d14b958e3e2cba58fc07712bf13bc48749558c6618ac77f49398e3e1f3458f491f80ee243e1da848e8fb3024457747bd925a24e4297891e8c6b48644ac4609828a3092250c7cd06ca1f621f3cee912110f8e1cb8c3d07210b1e3628b6e835b1b1c5dd416f908a228a0b3c6d71ebd0336319869f0197032c62a863701be007c2cf80cd0aa2153402081d3058a181412885eb1496259c174802f02ce228c45e8f3d02d237420b3c0cb019a15442a6863701be0104162825103a6167c3028a4b005e18d42f58e3705d2259c62a86330c561b2c4aa88a1117623a44af8f3d02ee05bc5fa40cd835a033400f86330c6e186416380df02cd0b1e36586e111ee0712162cba51d1e2c720d6c0cb0c6e037c0d640cd98aa18cc06586370c6a167c06641ad88de143c6a6860904a20b9c77887d1024a1224250856c819b228406f80cd02cf0ba43b540cd81be2e943b581d51d1e049471b861711d210f474a802f1e7a431c45d40cb98aa18dc06f801f0c6a18cc30c859f13f209445d2876b03aa0ba471b810101fe142c28686b108e2100c3028e95035a059c487891f1e1e2bbc04280cd019506b631b80df174a1dac28684031d2a181428586b1003e18cc31589f90c6a38dc39580ff05d20cbc62a859f20f6165423283e31dee2fa42e785b9189e39140b486cb04ae228a065c1670f7a033c06584f307ce00642e7907c82cf1b2c49d88f70dc1033616282c702ee059c0c481ad019a2e542dc84f10742318c45d921512b1318e3658f0698ab18dc06f863506161daa628c4ef17e1310e17490be988305242788592987f010434080448cb3139432c4c21892215dc2978c211e190d161a282090de92bde00f8af6987b084473a4c2f80f229a2616c647076e108a612c5950b3615642324b2192aa1b3c5908c21803e24aa60ec0791ef5305e1a68390981f04948ff4c0d8cee16aa3dec7bd1271206645888191159300e08081f704c60c8a600c8e50da623aa5d6caa31139) (ReplayFast.packedGroup 6 0x203c15388070526204c50f88430e462d7453cc03d007600e40128021004614b459c88470a6e14cc413882b199629e42748e090fad287e50f8dc096bb316c534c187101613146528826943f1bc4367883083d7117c4178c8f03d61bc44188a1f06a2210a50fc71d143d0d4628b8ccc83d7061c405828d08be2d74403829d10260d44421882f191e014c02b83fb0a2e148441588230d9a20ec2c0852d03d50fee22f8ccd105d0d4611f8a6906321c8c1fd839706a23a425aec84713b6061c40585c3103e00f401d8039004a00840118bb115a317cc3eb445f851a061c4058ad110260a4c14e8299101e201c40d81491afe08fc5b283150632210c6e0845f0e4e2d74711cac70b2d35fe0c3880b0b86207c595c5f9107d2b466bf8807054e0ab4407881b1c3e1c9c0c3880b16c6211c84e8727047e0c645688147165535fe1468afd101e0a8c40d8d7f1c3f20fc70cc187101617b42f18833106e2f0e1278bc29aff0a3457e880f0546206c0c3880b0e4e269c6bf834713b6211a57ec18710162bf435a8caf030e202c70488ed10652bf680e8e191c122bf44194e19830e32bc4054e098be6207a701c827097e38064118dff82ea38626fdc24706323c62674cce91045276e36b8816822b137426584d5103e209c4118461141a15544b389db2256045402044a38d82091c2514187807200ec011803d004200940c385e9095137de28985829bdf0be48d04de78da2205a6eec71914ad31462f6883e830f008c0128039007600f401081871bdd06ae4158533108d061e0c385ff103d061e011803d004a00ec0108039030e1d540d586bd14af1b4c42341ab8356061c52b859d0b9e19d44238023007a009401d802100722b5636987548357295c1e9882707a20efc2ce81872396101c0d586b10d7a211c56a8d1b1046314476a8a811fc92b5629685410a1220aa0d5c1ab0b3a0f4c4138de715aa211c0aa8b4695ab2b5425d84eb105e14dc62d4ad5997611bc36a882a8357061c1e8859d1bce472c20383d3104e0efc41181ab108618f42da83df1bee00dc0f881f70d5a2b5439088471bba346a6fbc3d3104e0f441df921b02aa2d1c4238d1b0a5a150489c882a8357379c0d5817d101d06ae2ce8de702d2015402882a5035606245a38dc09bcf008c01e80250076008401c81870eaa379c2fd883f004600f4012803b004200e466c8def8bea1f5a6f4c59d0c3d379e3668842832301d40c8861e9bbf1b343aa4ddd8a6e20ba6eac3150762123a6e9c46d0add2da64178c8f16d137362908ccc991f133c26b84db098a208c40f8dcd100d2da64178ccd0a2e14844158b691045061e0c385fb0bea20fc647883299eb02340584c8f8c5605f46474187830e295e2fd883e830f061c2fa8a571065061e2d181a702ae374c0c381f90bf633d441f4dd382ae168c2fd883f0c5633d26e6d151104d370636588469b7b205c6c8c6d1108517662d186790bb1355e26984c903ce208a6a9c6d50fed02ee05d8f349837168c6ab4bbf9b2215fa5b2c2bf16c90c1e49d84cf1221033636f8c1b1e162cbc18380cd04a22efa066c6df18363c2c1838b2f019a302479b4bbf81de10042d38e37006e354c4dd8bbe860f2cbc18380df0ed536e62cf80cd148d36de11c80369b5b13ac3588a289b4f28a401b41eb88de1424125840103d52f662728bd89b4b40243204d9f8bba2532334c23f0e4e19a240ec5550d7e137c40e47818e36367c26f86990f01367e38d8bf89b331c6c33e8ac71f3616da384c70b1c8e1c22607d213181d36262d18cf49b07209c6c0c5370b0135fe1528293054e202c4098807047e0d4c3344d7790662f0c41b4d2d803e1fda3ccc00b0f320eba5bec04106b646e24ddc0e1137523de1a591b884df23dc48885210aee09bc6968f350612251460880271e06283c32380df16fa142c2868251087e10ec35a86b105ca05742ec8f648897112c298857c9ae71ae44f04d7186323cd4608894493bf1b1c4ef4d6598b223526b1c24b14d935760bc84f687af1b0c1eb4d5386923f44200909a9a9b255c6a5c5f911fd34f64ab8d3d1a9623fc6a68f35128a35746a983b51b3d354e4a28d5312b135764a289590742354e367892f1e16167c06685b49a9b256449d84db099e33044348911018223ac1da8d811d92019445190051c51352e2fc8956996f30cc65b4d4780f6283a69ec72f12ae34f463780c09a7b34b40624d338e5e439a696c72f1e6a383c4a24d278d8a3adc81082849a471b5c4634d1f83ee040401b4d1988b60ecc1fb4a5f8b6a297c30a4d158c22185421f8404930730d4348421b85be1ee44b1821b0ba1022e74a82de810f022c04389829a1b25d4742465b9256196c49444cd8a26133267dc077091d33d63368610817716a461d85dd01762532676c6d512ad336e18c83e304c9271e2978537138d150e29f85430ead28561288f6890e330cc4388a0f00f60c8424685b309ed21c666d88710b42285266dcc33091a21c61db90a28b6309246198a4f141e191c03d88711eda16c435d4b4d89b614bc59b80ab133d21ae43587350bd2226a50ec6bf169a1c2c1af8eba907b1b3c44a801f10791cd639a8a1d0d9e228250ec735109a22344448a1d11260a5c4458a8f0d7a336c44b8717198e1a243458cdf958e47040204cdb9af2224a50ec86b143a17ec44f4a1d8e6a)) (q (ReplayFast.packedGroup 6 0x210c0a78c070a4f3f9436a852d1cbe20aa0bdc17b00b2204c0f581871016015402984910d921bc41bd883110362d9424588070032149c2788a6f101e02145b8432581b61acc35781eb00aa014c35e884706f61b54369881b105620ec84d8401064a3f444da804113761b2c1848842901b00f401d8039004a008401184bb097e208c5f88b5c82f707ac88c817b105e207c26b880910860c245268ddd184620ea404cc5b16d220220bdc81f030e202c0bd81c71036053c421880d100e269c595480d8916202641386bf1b811e162458826838f07ac852417b83d619a40e3911881b701644098187101600f401d8039004a008401180db0cd20cf440d82830f0a207c26b84c909ba20bc41388070d86269c0bd84a88507016440980db0cd20cf440d8187101600f401d8039004a00840118823099e12fc26a882f104e201c36189a705051e1602c881301b619a419e881b097600f401d8039004a00840118bf10fae1e14421864518a11e1606d86cb0cd3211c41886bf104e131425f84c9105e208c40f8dad0c5e174e7108e3a81b700f401d8039004a008401180db108e20c400f86bf0d7a209c25485d316ca371c317c6cf1085174e2ee88330c4618f431589508917016440981eb00a2014c67a4325806600f401d8039004a008401186370c5e31443eb40db8d661ac402c8813007a00ec01c802500a6008402b8023067a206c192882f0b0214b45b48533104e20ac361850b01be142425480db20f247b206dc6b10a12142c06f86af030e202c2ee883301b647bc0c09048864b0164409833d1036071e84e814f8e4a293202cc1eb00aa00f401d8039004a014c0108023064a203c0a7881b00b2122c8d0837b1bde0bac1978843102e09342e981c70d8a28b4141c6230951071e0c3880b00a2014c141828b0576071a2e9c187101600f401d8039004a0084011819b0952174c311c5e3107d174e0a7881b064a203c0f591a105d6205c6f78843145a0162245c14f103607ac0c3880b0916209c26588070576174c35881ab1775174e2458827097e208c25d814f10360c9440781eb00aa014c8d0837b1bde0ba4175832f1086205c376824d05be0b842a2c1ef0ba5122e25d8059029e206c19281eb0d8e122c40384d509ba208c40f846d14761c440208545102e09341ac91a105d226b42444545829e206c192880f03d60bac8d0448b8d8e061c40581ad857627420d5c32f214901660a78187101620bc02c84bb09b6135c26784c5100e207c4118827057611b44044059829e206c192880f03d6061c405805500a2014c62d852d16d2209c8d0837b1bde1b1c17482eb065e210c40b824d05c2302c6698807016202cc042806d104611b424684890dda1aec25c83e100b1053e0d58827035a053c647882e829f06b40a78325101e07ac0c3880b00a2014c2a288070c4602cc032806d104639541da84eb0915188e0c3880b056e207c00e85e7106e066c76f8e1e8a8b053c0c3880b0a8a207c2f388370c4619a470f454582920adc2788995003228c48d380971a3200dc0808545008211546238c40835b06ac413814f030e202c25d84cb097e13244038823103e247c72a91a71cf106ae0d6882f0356093c40641ab8d8e061c40582b703d6014402981ab10861b4440b8a411b2a071a0d5c1ad105e06ac70f41c7810a071a0d6c18710160adc3c28843035a0d1c6f347859506053e127814e835b061c0d6880a829f008c0128039007600f401087d7029e211c84e86451c3d053e3c2882f030e202c38f86c1029e2b1c8f28b391b791e1640681eb00a2014c02b8785010a02c4403809b104e2cdc6c088308f0b061c40582b7007a00ec01c80250042008c5e38784901b061c40584c509ae133c413881f104642a404d8c0b13be31e4220834e8357014c02b87230356201c53c8a690b0106ae192880f03d60144029805709b602cc2c0806d0a5a208c59c917903550c960c3880b101a0c9440d85c3103e091c2f385f31aed0c960c3880b05660c944068afd105e07ac123805500a6015c2c091a106f60ba419787b101b2208c4138825143d32761598a9f83362a7a647cc5b16d314bc50fc537106120364038325030e202c0f5805100a620344198e3122cd2036403832503d60144029908d030e202c01e803b0072009401080231cfe1e162ee84a888bf0acc69b43fb8bce12a2192c187101607ac25d8325100e136c26a84dd099620bc411881f104e079c38886c714760104406832f069e4462192c247030e202c701818710160acc64e41eb830e202c22f882f03d6206c15682990546201c409880f048e0c942678e00864b07ac40d82991026287c42386c1003e1e1441f82a3101e0ab4403845f16d2209c06c8d1d06c60c9475d89c918f219741fd4b69943e20c422f8b65905e014c02b8d86943f117c417805300ae360c0f5881b0532204c1568a1f100d1e160f5881b0532204c156880708be20bc02980570b02333429687851062144c2978ce88f0b117c41781eb1036014c02b85810532204c1568807030e202c29b85e3104e31c441b41eb830e202c0f5883f0f0a210c70c881305264364407478583d620fc3c2880f05263864409478588be1e1435b86b316d11e160c3880b03d620fc2f6883303060a342f18785106d2d762f687d6943f061c405828d193907ae22f882f03d6) (q (ReplayFast.packedGroup 6 0x200438a83838d9e200a108c2110fde178c40087230d96200a108c01100260e0c3fc83fb0bc6200439082110bba1fec2cf82830fea200c36887ed165a116636787f687f70a8c4dc4383854626e42ee87fb05061fd436383830fe6079c1fd8b0f0ffd0fee008801314550e0e14187f5001e3a8c3f28351835a0d2e2f487e6835b1b1c0d643299356075419442838bba1fec2f487e70bce1fc411a87f3076a395485a89e6846b124425f877e842328ac3ff420f8996279a0f5c5dd0ff5071e1258dfe836f167436183d30baa055453d418794fe0844505414f86aa1ac438e91ac8283244c68889028167091c64e405991a61b3c46340578b1601565f786dd1259014e7b088ef09a62402028c361184500f65818896807716d44ae4039808e01240458962804b206490b40239d763b32010c057030e202c0118025007200ec01e802100a21f5c2ee805280a3015c0c3880b00a2014e0ca883680a3188c02c881303d6061c405805500a2208c059881b00a618f431f86411086468462282f9102e203c0c1807b1ed9014e059881b029e015c0f5805500a606dc4238b61028106de05981b682831c6c1078ac71f36122a059c14f030e202c02b823f0e4e02cc42381410d52385c3a2835702aa36620a0c1871016053c39380b3108e050440f8051104635bc6d281c7100e1e043c240b3829e061c4058727047e2914059909c838f0144411814f09ba355c6d28806816718f418d86ee80a311d40a781871016015c0c48059102607ac0288053038e206c11f8727148a08d45608817176238dc40790af100e01b426a80b2846b053c23a81c7103620c4541862e838f015c0c48059102607ac5c690a50696205c1978283064a211a0a7c82f046a206c1a58831029e0e0c411414f905e08d440d834b108e0164409814f104e079c35f81c70662478440b4235905e08d438e8723108e210c1a8814f1046209c0f383fb169e207a1fdc14f104e015c0c48059102607ac01e803b00720094010802309ae316c296853310562b0440b89f901c232141fd4235807a00ec01c80250042008c8c98843046a18ac6ef4351899e373211ac82f030e202c11f9193108608d40a7882700ae181c70b820f0d5a46543a2845909520d443578b8a89531ad4245c1550b6d116675d8dc086a329dc53a8e371bcd08d60c3880b0c7e1ab420e81770b79082e10586f481b71ad4633405780ae207c01e803b00720094010802315a2015c40f80db007a00ec01c80250042008c2f385f9106e20fc2ce8a01168e295c3aa41ab89da119208ac48d076e33fc27b4057822a20dc02b882f029e209c2d289e4829f1314647405780aa00f401d8039004a008402b8023029e20fc11a865706a2012402381ab0eaa1a3c34a86190c3a371c42141ab829e20fc11a86570bda20cc1a88115106e036c02a80570cfe168c42389e50baa209c1df87c300b2204c0f584590356206a22cc795021a210c4118d1b0a821b4441588f7102d0d460a7883f046a045441b80db06a220ec2d18683187d0d460a7883f046a0d4440d865700aa015c2f688330d2a1874541884286a3045441b8459008231fc1a844598d160d461a58846846b045441b80db007a00ec01c80250042008c7638b5c836f0d2c40d414f804600f4012803b004200e40c3880b022a20dc06d8a010eaa295c230871b0cea2e1c648414188c22e1c56389330cf601040a08596822b045440d80db029e20bc1a58831108e061c405862303d60154029837b065e0e0c411835109b61314403882703ce006465982350cfa06dc1104351905e3f941a8852d1b42210a1c1c05300ae133c6fb434b80b2204c0f581aa829f206c02c881303d6053c42381ab867a42920a7c81b0c46053c42181eb03562de2192c71b19322e2433d8cde829f016440981eb00aa014c1bd8c45065e0cf440b88470e362e245db41158c4611640c3880b029e201c1a5881703d601440298383010a02c41928115105d0e0e0c3880b029e201c06d805300ae0e0c41783250b02160c245852d0a2e1484413882b104611c466843838dbe201c3938383022b04546e04383900e0164245882709ca284c5f28b2e829f08fc0a7434b9b2212a41a5831b063a0e0a254c7230c450e0e0c3880b0bc620fc11f8a2f23990d2e36b8a11108d05ee0c18bc481b7036c0bd88310dba205a0bdc9db01b700f401d8039004a008401180db065e17940e3881b06920d2c1a68041108e0e0c40f817b107e178c41b83d10b561a0456a417b81b60cbc0e3881b069a05ec42344598c8a210a1c1c32f038e206c1a6884706920d2c020805908b21b2436a882b0bf220fc32283831086202441743838cee1c9c1c14459838e206c3578187101600f401d8039004a008401186c30952178c41f823f0da620ec76c92090a4e154c22c8f290e723022293c6b10a4d179606d832f030e202c32c86c3104e1324265881f100e203441f85e50cd1196606d832f0cb219a60e3881a8cb300e401d8023007a008401284a90976036c02c834906960d3402086c90bc620fc192882f0aa61164773880709ba207c04f8658864b061c405823f09ae136c40f8807029f0b0c3ae40db83d6015401e803b0072009402980210046036c19284a9029e19a42f1883f06f6206c0bdc6452139053e0f5817b104e1afc42391190d661ac4369883b0d96) (ReplayFast.packedGroup 6 0x92c278805f1176007c36788ae8103393c05140118b860044124886f0102221c00f86dd10f102062e1808081471b9c1cb81f515910206124909880c7052415f859507d62d242a9845b00820c548da405f8292170c15f87250c52336a008c5c3002221f402f88850c8a17b4441405f8b862d5c5b340118022008e15f817d04c900462e18319110a0c0c5ac400fa2560102006c00d07f6200a006c00d0fde003c3fc801103fe1fdc69a86d90ffd003e00687ef0022018c00787e7055e0a9414d87e50fd230bc3f5400f80be1ff404087e5001e028c3f482930fd631c401140a3801a43643f7408180be1ff414e82a70fd602cc3f4406380c626e2007c05f0ffa131400740638022017c3fe806309b6131426b87e50fea079c65187f080c700343f7805f0ffa191440085f90fe23a84011c0630fe9003e3fa84d703d61fc2006c00d0fd60a644dc400d80be1ff4008800f0342079c35a800d100a0dc401184c909961fc43f28b47100202042fd87e68103006415d919e8047004400789e703cd004e0ba8c1c801f02043f280230fea003440280a300be1ff43628011001e004c276849709921fc465d82830fce066c15d8975226902be2768717126238ec80e84872016349419140818046083c3fa4023801a201404087f900461f9415682768047017c3fe86c50022138c63c8b7700450206006880500be1ff40088555141a0f5474c809d22ae0102006c00d0fce02043fa80b10ff202bc02f87fd17b2354a058c00d0fce0aac05882770fc902c6008808103ce1fd400687e700be1ff465180af8bfe1fc2051c7f9098a018a040c9e7001a1f9c14184cb0fca13243f884bb0022017c3fe810d123e19042fd8800801b003402f87fd0b3a004436b8d530fda11bc7ca400d8ff600342f987f0801b017c3fe819b049e020405183d1001a1f9415d8a891a4d00363fa8011001a003c00982ad04ee132c3fc84eb16a602bc3fb806519dd028e02f87fd03361b142ea85a30469020602f8ea10ff9004602f87fd001a003c3f98081047e1f9c16e87e509aa09e43f782ad04ee1fe405180af01621b0c03287e900221fac0cd91671cfe3a143fd809d0be61fc41e982111d8a17642a9867723f90046040880504f21fbc008800f08b109e619282790ff50c963f982dd0fca017c3fe8011001e028c2f987f11d422ae43f54279847e1f9c3f9805f0ffa09e405182b710e50b7611f87e7010220143f9805f0ffa004400780a305ba31c43f784590fd50b763f9805f0ffa08fc3f380a303d61fc42f987fb058621cc13cc7eb137208fc3f38081100a0044007827905261fb45d887e8847f020440285fb100217fc3f887f300be1ff40518c1b046b1b4c3ff40b1801a003c26a8d0e810302043f380b10fd60a6c19240b181021f9c05887f500be1ff411a87f1047e0a0e2fa87fa847f0f4c35e859d1a261a2474491fa846b02042ff87e6810308d43fc87f3003e1fdc28980810fd202c43fa805f0ffa2c043f28c710fd60a4c4dc42358fe6017c3fe80b10fea155410880810fd208d435a8ed1191a057a11ac05f0ffa155410887f1047e1f941538234847f1af427380230d163cfa11ac4d3001a003c687421187a62f544c3408181621fd402f87fd01020f4c5ea82110ff215544c3421180be1ff405887f501023a843f581eb0fca0a7476987ff04ee1fbc86c86cd100507ae1e984e918e502063f980b10fea07ac3f884d3010211e20f5c01f0fee017c3fe85130a3a1fe440185550e2e396c372836b093642b4020841f022e165a058c2350fe5020602f87fd07420eac4b987fa80c7003c0098499166e14dc696880480bf084414187f503d6201424580b10fca020402f89b914e2018c75d405f85061fd402f87e705360a943f58d170fd1017e14187f50422017c3f5829305ba1fa202fc09b00be29c2040c0b10fca07ac402801f0fee0a0c3fa87ef01020a6415187eb0fd203641ae86dd0fd9020605887e503d6201411f85dd0ff60c943f5834b05061fd415d80810f9a117a192c011095108fe3f780b10fca122c14187f503d6201435f82110022003c6d783250fd61fb41988a968163122c0f588050422137405887ef04ee08fc3fc4277801a003c26d8c7a847f0a0c3fa81eb100a122c5ff81eb100a122c00f87f705061fd435f832f047e1fac1b283631d7601044e48382847f08440f5880509161374008800f04ed02c610881eb100a122c26e8011001e02c411f832f06a609dc3f5423f85061fd40088013047e274a058c21103d6201424584dd0022003c2f487e7016226ba11fc6570b8d02c60f5880506a61fe426d821109161374006800f056e08fc1ca812901611376054829d054e0ab415787eb0fd21fbc3f38b630e85017e02f8eba83d707ac3f584f70fca0a7426e44f783d61fac26e829305320a6c3f487ef0fce0b762e183a905b9137600881eb0fd612a6007827486a3154c57f41eb85061fd41a881ea87d7155c8d241eb86961f940f587e90bba12a43fd84bb09ba13543f883eb0fe512a61538011001a003c00985dd0ff6178c51580af10021ffc036859f0c561fcc523845f8bce1fc20f5c45f03d5084610887e907f6200c2ee87fb0bc6179c2f488010fe21f9c31e8183182a1bb2245c5e310010fee1fd86cb1009116619e8a9687f7007c22c42118422201400f87f70bc6)))) (q (q (ReplayFast.packedGroup 6 0x249c1c6ca9d11e10e0e3e789148427084c051436b8d62263c01b4021804210aa006c00d0042150a043c00d0042021a1a5c021001a266a193c00d12f104b6006812c864b0034010839e815b003401080ac860300340108ca885bb0034010854885430034010877884fb0084294427780420a82136c00d00422bea11ec02106010796006802103c900260068021001108de010800d1a7508d60068021193d08be0068736842b003439d4213801a1cca106c00d004226020c2c00d00421d5a0a7c021001a1d4a09cc00d00421d02093c00d00421d3201fc00d004200fa08ec0210e7d02f6010874e8053008401440b780421d2a05ac0210e91028e01087468133237c4e388da810311142ba4075a47231f443e4063823a03a202fc617087a106a013c8c51a36230a011c5a51631004615e817a80170afc0058011010205242749151004e152c5e6824b062a008c02f84b104ce02dc1f983272031009e005801101022e5427480628047092c01140118022009c03a830300a901d615f8bc502b6055c125809900163634008824b00ea00cc013814e813301d401980270022002c8a885c3057e1ac435c826504ce05f40ab80b5013204f405180e5079e0b940208f7906aa1c4c3438b728133055c01a8033017a04e41ab809908c6039c0934139801e061489981390719061627483cf04d202dc5e9400f8e3a2ecc00740bd82ae00cc0a740b582ae1ae405a80bd029f053c2318f78829f03941728f78817b159c75d8569029e0f8c37e8ba312a102d625284e901862f4a03ac2bf00ea1ae413281791cc901d6013800b09d20afc10680b5030a01d409e8571188e02f406190fd096901d605a800b09d20afc10980cf00ea12d2109c185016a002c013820d22a213a415f80990ae210dc10a4185816a002c27485c3057e092c7cc82651cca06146b040b58016009c106801109d20afc1e78213045e050c01b80b5096605e427d40b5816a09b2117c2bf1ef208bc04c804106920e441c682370e5108be06784b300eb01d479284fa84270afc2b884ab027a04940678391071a01d411e8728841b13a48a882bf041a159c75d8355046a050c01b822f071e1c74233826d0186084c1fb426d82f209b211acebb06aa159c2749151057e0e441c6871d045e119c01b8075019e12ac10ac3ed042734dc1de420d8d7e13a48a885c3057e2d4410a84b3079e010469b912b06aa0ef423383f7017a0e34117813984261c4a013c00b09d2004400f802702720c5402f9151057e092c69b83bd07da3de423889bb046a31dc02084571029017e00f800b04963de44dd805e8273009c008801f0b860afc01a81390e522b241818f78827300d4005847109d20afc22e869f060609244dd823500be31dc82483ec80b3169423b40278022009c00580590d3d028e274824b096e02d41334059827a017c02c8c770082115c05140598606016202fc303079e010402cc349039e384a013c13d001611c400f8011057e1ca402c824b102a028c1e7805f004e0102051c4e9096e02f41fa405f80221a7a02cc00b18ee007c0088729057e1a7c181824920b1009e18190588023004415f8d630c8a002c2388319057e01d4013824b04ca381c37683170a1207e48cb40278c8a1b7c18b802680230c5c5198bfc8017002c519800b0022007c2e182bf00be016402a802d8e3a007c15f8989069a00b460f813d01c901664ad801f0cba028c09c8059060609241a682df041a0e34094857f04df25fc491420d841a27ba09cc95b003e1ef4702801f0cba04e40ffc47b00ca1634181827c8273240c297890481470b3c02ac05500b1017e00f82bf02921c7c02b802d8606305a008c4ef00f23754051400b84ee264413b81ff00be004415f80a904de0b7400583032019002e5d3800d00420f741b8895b04a60c947f086cb1a624034787802d0a3e148c29c8345011e0d2c038847d1bca0dac3a981390f2e1e8c2c0800b0bda11421b5c249137610945cc8041025208d21a5c00d00421d7c3b187530eee32e2192d00d08f609244ee42dd85ba0c5e18c831721b90b7613b864503fe0c6402f826f057e0b744a786d7119e092453680751c0e2a2a16ec27703fe017c369826f92b60afc49d82dd0c8a0c94062824904de216453643258c8a35c216ec0cd12b10a0e571877084f31b4c4944277857e2cbc18c823f049229b403a90dd17f908fe6258d64841f1b7446a41ff83fe0206392808083ff2cbc0a481ff09e2083c5e683151abe08fc02084550b2508fe18a8f79049226ea107c4f1029207fc5e683151abe0afc0a484f1179a0c5411a8f7883ff15342a88041041e07fc0138d3512b21b5c46983030692074c70942358692384c106838c841f13c40a4862880bf017c086c0b11175028e1258f1481030c642e182bf0292020202fc319057e028c457810d14da3c5403288ab15b222c4278805e821b028c12488a50dba22ba051c01f117a028c1248baa81470c64107864511710046008829b0496043405188af046a191414d801f23cd08d600f88bd117246cc107c2bf14da01d470385ed1165028e1258f1500220a6c45580a31162144c267824b057e1b3c23d88bb00ca29b20ffc6cb019902c636788af003e02c2086c01105360c6445d85c306061b4483f40a380220a6c12584f100be22ec05180b18d9622f2051c0110536) (ReplayFast.packedGroup 6 0x444577400181420f7448889930002003445e859d0d86344c1e984710baa062410e8c7716d9003645e886912420234451806d09aa264c2df920b1a5241542168497022206143cd8399075d000645180a1122221a403684d5117a264c3f085bf07ba24bc13a8921011a41546d58d29085a125c006820d0f360ebc000832684eb0284488859d0d86344c1e985d50312087413a80851602144c49d8ee111f9056612890ce8087167420a804306c2056406244158d7a48ca0acc6bd0cfe48ca050c4ff0b3a028465d84ef076a29ec5238415073a18ac0be815702aa05645a38483091a334c68f82e4894f14b45fd8c48882b167405083b514f605646d8859d014232ec5238415141e0ed424686330c8e13bc53d807b02b2055c68f8cd305ca120e7a18f5c882b0ed453d817d0b3a028465d84ef00360ed453d8a4702aa055c0ac841523922aea20ac59d01423b541da8a471b7210542d583d10835105634086bb2352172c1f840a1876a120c24784eb0b3a0ed453d86b102aa175405084ef09760efc23781e706d2270c458436988de079c2498497011a1372050c6b1076a29ec0aa8ec708de167452380a10c7a19b44a840a18d72176424186b10b3a39541da8a7b13ee05541b4815708da11bc52384cb121e13ac166834f05160284776804700aa18cc25384148997257c241c6b11caa0ed453d81551d8e0da435c859d148e120c30385fd099601dc05c86371d6647f2265c6b90b3a291c72a86b1076a29ec4fb81551d8e120c30385fd0bb217541df836902ae11b400d807d19a60fdc08082e51682132c6af82cc8997472433f82cd069e1f041458085092e132c5dc4607876a190434c807710f517f62418e55076a29ec4fb81690b3a291c2fe85290c8e006c6738c4d150626f439a45fd8d6211bc597848b12a117662ce86c503421dea2c6c6150c223f1421f874489ff168454a44d982ee20e223fce0d158d0436086844f916e007c36c88ae821b12ec30e886d021a13b427784e31162206400f88af115a2d547f483bf032a0292086c84f0c4e11fc45484f91162007c457858d021a22e422786cf1176453445384ff09b1163600f88af0bfa22e42c685d88bfb007c457855f0d9e04dc2fe88ba88ff11fc45a85a7003e22bc303862f8bba22ca303c607148d17f68a688a688ff189c458861d10da007c45786bd0cfe168c23f8a09187a22b223fc5a30c4e187443688a909f232b423f85f9117111fe35e87150bfa11fc45d8041190e3b0a314c7171a89189e00f88af016222ec38b90e70c471b74452461d8bea22cc2cf861d0c56291c2ff88a88c3b17ec45c46078c6617622f2c71715c50436086858d8d7e19bc38a87e30b1a1c2a2ecc6cf117517462d1905c8b8f0edc65b42438d82090c53845bda0a2442a2dac6bf17662e240208ebb2381163600f862d0cde2dd40208a1b1ecd078684581e082130cec084837887cf19fc2f183e68b071b7c5978c290e3619bc0b8430382920ad4181834707221c9c0f445758d0e3aea2b8c52f133d155e71c8549945a03122a1c03f0f2114a667d8a0e8a4f227403688628a3b018413943158082154c2c840cf8252033a0bdc17b12e60ecc18a451b875a146a28bc1390f4d139e0a790a08917007c2d1867f0ba2173c1e8815d0835117e1ae8bde8867092c4f04425891624da1e4c0fb1b65084e150837c80d301a4037821286ff239c14c88b8857f0afc92b4107820e12521b5d14d047d0c062718c5708da126c8a68d350dda122478182e906fe0e1c0328301197a2c1462a4301858611b42d38c570dda121c1c4831b0832185466e8626839b16d408cc3b709cd030e371810103f600dc1fc841f0b2204641b580c31d0228cc03e40c38b2204640808037162201e40618323039a331c4cb8c2a85f3030c1fa423b891e019435a85bb18861bb20b9c173098a08ec137c01f04dd08ee0b984c51a6233020f8c6b5091105ce540895b12ca12ec18082f90e7a0c0448b8e0b0792246400c83b103e200dc11d8e6b032a16940b943c98602177448b432993fa2312180c1e719750be643b85f5122d07c603b8856837706e40f881ba85bb311c325856d0232034a13fc5fb125507fe49689031246197426786d103fd05c65978951198e05c48f9870e84db169c19442278bc6249a0c6ca7d112905c636f8b2f12a22fbc1b0835f00821a1421286cf06ba22bc1a688dd065e1f4c59186af0d7a1afc37d892712260a642ee892505f22c840b8827f097e09cc138826d044e03d40478091031a0f2418082dd1a350be6315860f08661a8a0b8c6cf0dbe0cbc5978bef069a23741ae88af06c20d7c02084250d7a249c35f89130bba24947c38879053209cc13882270f3e02440c6845f041a22543b082f902e2095a27dc04b008e15b227bc4730add139e18d8c1089bb216c297885c89a7093c6f644b5876a3522259c56712cd12c62368cf2894f1ae438c835314e22be4253878e895705d47ab44a9848e1ec2252c35d1b6a28f2206c0790819126e805898c8917308448e4017846e005a23bc6b91bfd036e362846d0342036a22fc0790582299a22cc6b10855115e01f8791045510ae0ca8a7287f71b142e843f3980616ea1f6c07702050fae1d88cfc87d31b141f443e390c2132c48c43d5913a0a4c45b43bd9b3e25121cfcfcf04ad0e5e0be8d2e872b)) (q (ReplayFast.packedGroup 6 0x6120d1c5dd1249062e2ed892a821304242de80810316240a084c1091205062e0da82bc830f24b436888c71b2619fc4a84109830e240c04081b5021224b2055c0ab1259061e05083428213028449280ab8bda02461cc892a8103068c1cc892d010224bc05581a281030424489808111e213240d1871b012214b4505839481030d8c45782af11ba0a640d1871b158e02042308b87030e21e4493818b171a231c516817112590d8e0d1871b06c5073e366892c8347073c0d1892f158e02041b68717125a1b44463845f12a10db647a892e86c72b1c04088f4839f24ac0e7835f8bf223c20e7c8af034624bc2ad8ac7125604244898091010214b41af892d0da2231c2f6892506c61ac45e58cc710b616242c281cf1206346c1df836d0d5621e42f48926839f247c0e78cd486c724ac2f689251daa068c457835f125a24ac49780810da2231c08489130a5a240c6a88d1b10b60efc1b18cc70b120db426ac5fb10f10db6278858e86c724b40d1892f01021b4446386f902e10d7e0d1892f0e2e0a2626a834284f338ec6e384eb01861222009c0131129085615a8a1900fe363a0d1c6d3034624a20fec5a31f29068e36b88c7010202445ef41098aaa24bc0848b22830b393c44a410982120abc46e8185112a018451688c6830b04243908555050624ba084c555125e348c4958555125e3b840488185115e1b1c12681a3051604240e982788347068c11341858aaa24bc15788dd067a154c77080810a5a2cec0fe81d30cb50246040852d055e2374197836d0096085c0488185125e172c45781fd9676197c32d89270b46106a0c2c09112560db4380835f118e0b7c26a84ca81230db419782890e020d8c457809111e211845c3818710f23e1c493409186da0a242aa891306be231c1b188af055e237414c81fd0a5a1f4c2648ac30122023c68382151af60612144c36d055e24bc2e58289145a2c8a2e5c3591a450db609282af158e0db41b785cb125628b459745cb81021a4c2fd83430bc621e41f489268b87060c1a14081888a3a34040892f158e19f434585bd924e160e2f1892a89ab0abc46e8af31c1e225403088c6815728b4625408198962c8c04090e70ee1020637e8b2f0e4224bc3b8823f088a195c29682af11ba2cec457808101560104251c11f1749020636386c51f8a020222bc92b0bf2178c1a188f1124e16744f243c98db6231a1d4c2c901890abe1d4892b044e0f241574417a12e34521e4c6cb125a0ea454183428753191415e438f8d82330a0a3c725063628141c781471b6d0cee1a48416864f1b7c59743258c5a2ff215ec39912590abe157892e856317fc2f485f511e2249c050892482f71a4c0bd8342855f1af438f89fb20521dcc384417b8bf617e443c88f1057a05ea155ca33125d0a961d48878843b0ac410e8a5517dd087636f815509462cba009c2ab05320ab443c88af0026216a0ffc6df00aa07fc152828d055e08744928bb111ba0a6445785a111d908760ff832510b60ab414e821d11b90c9615281ff055e0c94457833b06050c9615281ff055e0a3465783038be623c2157c879055e0aac14d885b11ba0c0c45741ff854a0a3436f832510f20abc15588dd03fe237442d86df064d0c9615283c9124a0c94457829911ba2ec45f74325854a0f244928923064a240c26786df0cba27148b343c9854a0a342f985dd11e2249c19d88af048e2a7a19dc299053a23742e1885a864b0a9436f8325115e0a6414e88dd10b60c9e81a8054864b0c9447883270bf224aa193c2a5048e0c9c46e82ad1bfe216a193c2a50dbe0c9c3a18b2e864f0a9481a8bdc864b0a9436f8bef0d9a2cbc192892b064e237410385c3053a216a193c249051a0a6415688af10b60d744f9919c864b1b7c5978bef054a1a4c19288dd0e620a6415688af10b627cc09d432597de0a945d882df8bda2492152c28d0dbe225415182a50526237443c88af17de2cbc1a386c11775087619388ae811302240a7421986760832100c5e910f106a6611892882130b7c17383131b6502ae1268219043a21fc16f83c90515025638b86c10942331c346870d0d162b1a030caa902d21b444968061059e03142f68cab12490186167823f12560b3c030852d064a248c2aa838d1225018649582eb059e0a8c22b84d5115e0cc41c68109155209645c68ac303ba0ddc10081a900c202ac04a44d5859e0dc424b84cb8da224b222bc2cf06e21b444968aad092e22ba1c6c8c70da224b417582a306e21a4c1c6852d047e125c59f84cb115e249c491833102120a547c3853503ba115c1bb44cb918e1b4449687210216132a1c6c8c70da224b419289230e42042c0624325918e0e3419286d1125a1b5c26a892e871b12441c644dd83d6249a1c6c8c705d60a8c34986d11552096449686d7192e24bc26a88af06622e3456181dd06ee329c0d4820100c2025604a822b0f121dba192c57705d6094c457833105320dc43e9891302e60cd45548259171a0ddc0b48cbf031206a4100822310f20c940d2838c89ab1c5436084d50e1619bc06244d58e2a1354728889489ab0dc4759832f0e2a231c15182eb06ee088c2de862d09971b6c49444978d8236848858eb2890717d42ee8879142e249a1ccc58317dd0c9e36f8c2912722cba108c21111e1002e478800b10b509d6492801f128904460488273001b) (q (ReplayFast.packedGroup 6 0x492c38e83cd1cce20b20b1c0b3165d042608480b3816606144948163030e24bc18b818b1206063411f86c30b460c6461181d5067626140aa8a38831b004c49189130f3e2b820c5c18500c624a20c3c18512521c6457140b382c605ec49580b310f217d44338924801f1afc38e800f1d7619f46fc400f8e3a1afc6fe800e8017004c49184d709b6002a0c2c60112a21b4c1554163924e17742f482a51249045e0ea8a52814b018c4a8806312520294369892e814b018c49480a511ba1c6452683c8814b02944958343044e02841af40a583ce3af444a8d430719018e03180a51129018e0c28187022e453446e86df02c6018c03088c703aa3cec6a189b10685061e08b8185229a23740b185a7030e225403088c716121bec873418795c61bec2b74185822e058c031892702b324b40ff832f0b4e01541ae834d115e23747c3827110f206240ac816902ea063208bcb2f047e07544978163065e018c49385a70026439c0c388af036a045c23681e719d605cc2e241178026169c0b1823f03aa439c0c388af030a045c4924187868e0d6c3978ed9170906160318927047e169c58481d5125e1b240c2818a822f06d40b185a70c66045c376889505a62f9a0c2c5a70026248c322862d11ba1e1c30a86110dda10fc6ed82e9090e138c662885a82c7018c49381a302c606144638187112a015408bc633022d061e03088dd229a132a0c2c1630b4e09445ef81d518462e945d082e901f63bb431b8417076e0d8c2dd889502d205546e88703115d058e03185a718b2231c5ef8c23174a03ec0728637082e3f141db8ce0822f05f485183b715610296031892705621774268887909fe2492031c5a703521af433f806317ae089402f4063835219fc35e85a7030a0cbc0d4867f014a073c58e88c70996169c0d4867f02c60cbc0c380f7014a073c30b81d1163a018c24e83bf009a22bc009914d131a1b8c1b38369022e0fb20e7c1a90cfe1af42d3843b044a106a052c1a9009a22bc0528189032a21e414d827082c719fc2d389a31e3e058c51082fa83532cbc009892f0b4e06a40b986c308da090a0d4c1a9065e004c49785a7039e08444578213043a244c36182439612348a10ec0131246169c49781a9065e073c10888af0a6e1bd432b849304e20efc0c485aa84271ac40f38ceb09261bd41df8a0284233c840f38ceb09261bd41df865715b9073e009828d036a22bc362824f03423c8414381e719d62bb20dac299053a0a6c14988dd10b621e444a831902ea0afa0d4c92f0d9624b40098d2304a22f7c0ea90e70cda35b439741878026248c26b8173166a23c20c2c05f024a057481f8e4c821f2f7c4a8404d821e231c1ae804d125219fc5ef404d809a073a087c04d0995042610e892c809b1af4084804d021e23741a987191b7624a4009871906a6090c08f878b1cad043e08480130d7a013427d810f03420614463824d0516048c55a8e7115b906160d0810f0026042435e804d02e6244c2968061112a091c424411b8e2a282a087c1091d661c1c5c941098212066c43c8187167e09fa084c10f118e04244958b3f0995042608788c70212237459c84ca8213043c463801300c2225412386bd02121c4c197811b10b6347415a891302e60a1c0428ab715b9046e00989230d260aa443c83e90685042603088950d123acc084410f8d7a004c49187d3243a09341ae813b1b261a2433a804112560414744891302e60684715828b051a021408d8097147a216c174838711ba1cc409b830f1c422254205842d157e084a048c30f1c75020636382470b4606840ea8a390115004e0098185010217ec2f185f910f208444934013830a1a4c1a18013112a043c4968af3125e1b4c49486330121041e1748c108123293c11f4013821e24b40488013122612fc15788dd030a1f4c1518061118e03d40da8289124a06a470786470e2e1bb449782e91ad20de41bb82a10a8e041a144c5ed030906d60c2869308160d0c0d4c2af11ba0184463810f125a38843748717125e05c63698c111251043e19381850bda249404085fb0bc621e44938043021d024604881850d260abc0b8872b125a0cbc04085e3124e043e5eb8c26801b043c0064171855e024438b892f16fe06a4188831302e206142f185f9124e37a447841a981221c5c0b88c1117f905c616f818482133a1426a40ab81f2363a048c091125a061434980ab051224ba055c091125a0abc0c2869316fe383c1a14091855e237404882e905de231c19786cd0351024636f8013030a244c34980810d9a24a40488f6f0c421b841d08925165e18642cf80f7007502460c280130d9a24a436f847517de2cbc1f3817080af027425c4013802624b4048810906bd004e02b88951206004c0da892f01020abc46e8dc71c761c5c1748061118e25a42e98313083e16442cb8a9909da1ac42c340579206004c0da892f00ae249405583999b8e38ec3148395861e031202bc903002606d44978af300ae254412483950c6e0c3403d89e0872b167c124890306c605f42dd826b076e01ec20b436386160edc5a54013855e23741518012836b240c1b189250de208fc59787710b3e18cc6088a4f05d238840da889481b7167406d8f9486db0ad4206436382120c0a15ec03309da01dc1dd848e836b095c1db89c0830b0abc46e892b012224b451688c700c2) (ReplayFast.packedGroup 6 0x17402684aa80bb22bc02e80a7009a0084496800b11ba0cc44638d8f0306350c1a1405d801623740098923115e0a64053804d004224b4139808500ba0ba41878379018a04a409b8ae310b61c541608be106be24aa02ec0a70de2008449688af00ba231c0978925018a0504571405d80ba240c00588dd0026248c14c804d099e008449682530fa60b3c1248d8f1e92060c42d8925026e314c1bc837b03be03c411e40a780260084496800b014d01360098021125a002c02680a7925e08fc5fe828315961cba026c04d0016008449680650026248c02e8903099e11f41d080a7022a249405286e902831c5417140a5861e33fc31c80c4809b017448180650026248c267800b11ba0134457847d004224b41d080a7022a24941d588f10532293c37688c705d209846018b8d066202940c4837906ee04dc11189d910b5045608a8a4f0dda03146018ab0822b283c319864701f20314856824914321bec4e540a780ca004c491805d1206133c23e83a1004224b405280a704c21ba438a892b0bda24944b98226814f1ae405280650026248c02e8903099e002c46e804d115e11f41d08299004224b405382e9061e300c46380c50d422e341988ca103120ddc4928223075606cc00c88f0814f008449686e904ca1c542e140a5809a22bc010892d10f2029400588dd004224b4174830f118e03143d98ae30e2a24aa052c6e90e2a09fa026c04d124e00844968ebd0b0501760528021125a017448980a70912041427083031249029e010892d00f6029c11f8bfd061e4372053c05d1226029435f856f004224b4062830f149e16c408a405d814a0084496800b11ba050403c807b10b60ab40538bf702b20c3c86e805d17f9056611f8de3018905060528021125a041408a8a4f047e3af41a14115868600844968ebd064904162468115076e16cc851402180421abc0a08927030e225461481050bd217740c58878820b05042de40218282249c36f8b2f185200843378582804305640a0892717de061c44a82490dbe2cbc61481ff0026248c00588dd004204144df8361122605cc176870b0a5a2d0c3988af506161a4c42d840b1c3a124c2be81d7079622bc22882950a2d05660c3889518521b7c009865d014a15ba010c1590041063605a87a482b306340ac8040831b2fbc36f8b2f220630a20acc475030e2254614815909ed062e492862b13e105660a089270dbe2cbc614856702b239ea0a0c6df165e30a45f7800b00261af433f818b120619740c68141034628745d181910e61068e36f8b2f031630a435e818709ee22520c8c0131246133c23c83a10b4629ac4788ae919c224920a0c6df165e002c0098923031630a433f85a30d7a2fbc4df836105da14b40a083bf0b9d063636f8b2f18521af45f781870ba222520c5cc290b461b7c59786bd030e22545f780a520b9061e61480130dbe061c031865c830f061c36f8b2f185219fc33785bc830f30a45f7800b11ba371430c81858b4e2ca20bdc5a5153505c61238cff0c921d92097c24b125e2cf4495812f10b6081426a40d981b23acc04d856704d1058e2ce816d032235ca097cb3d1256002c46e82ad0bf621e40c19003115e0a5c4898b8d0312115a08dc2490d820ad41ae8649147a36cc142400d825e00341bc410f80f23d2202ec04d0d823af4187805d147a055c6c78df500a22942053c00b11ba004c491806500f2216c26d8da2805b1674007c6bd167e303c08d400b801624b4614800b125a003c493802d0da2231c0538b2e81671b0c2e740a7869a2f5a016c00b125a30a4005892d005a1b444638125094500b60058b2f001624b4368800f124e00b475d868b06aa159c361800b125a231c60c8b9d1616309a016c013001624b42b58ad70da2231c1a6810f0017002c0078927014e058c489817b125e348c18481708017002c322892a8017249400585f110f1002e0b18913001e249c053817b125e002c44a86d3125202cc4578293047e0c24016417b992a3aea0b1c0a7001e249c00984910ad61c640b1832f14160d0c053801309223dfc2b5416380162254009800f124e029c248856b009a22bc14982710312058c0bd8013001e249c05384910ad61c64505892b0be23dfc492417b801e249c00980a7092215ac026800b112a22bc5b8879f0d7a1c6443c82c302f61c2c6dd8ad7027a15cc18480c482f7003c4938013092215ac02688af0016225414982710312058e1ab8e8f0ada11042d5410986124322053c109001e249c053892f0dae231c18486d3125230441a14109801e249c053892f0dae2ea446340a78e32325435e80a681671b0c2d1819b14720d3c1278a90805b308c36185a3065e0cec4ff8a38801f003c496802d061202cc1a6892f0da624a42ee8c11124902ce007892d005a02cc007892d005a0c2461140b385922ff2016ce571252003c1b5892c801f2f740078021805a240a007c5e31256004c0ff86df001622541b889230fa6133c2908acd01662cbc4a886cd0c9a11ec103800f069a17040f289130a5a095c29c899f05fa0082059c0131246148426785e312561b7c597895108f20d342e0852d081d00b60318c288017002c49580b302f6249c2ed892517620802005c0b30212002c45781851252058c007834d12261704016852d15d6216a059c0b300a905ee0c2892902f624ac33681630d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a108c46f0015030e0618e3a83d30ae40f4420789e20fba102c5c915e1080612684a483ff10d423541e58e422dea0e8c3e31fed046e2758da6803f007c08d40698d7a122a003c00700d100e62318038810f17340434125824a2f020b8c2b502e102565168094839f11b422c408b849a022a0d8c2b30a0906b636288348347168c51c413b89d62f32052c717071d026638a8b82812f029402a402d989e2584146813b05460a9c46f88530362238c0cd802d0346235c26b81ad0132025c4758e2b0321025e0d688db03361b4c47281cf010a025c33c8499077e373a0e7cbc7049a06a636b88be834700640d4402d92c2313c09d82a30362238c0cd82a710a60a340d18677005a2a120d8c13b054606c446d813b0546073a0d8c1d102760a8c46f81b11c3a235a0efc6df00a9074609d82a30132073e4b082a710a606b462741bb8a12002a0dac50d001506c66278961032606c20c8c9cd117d00b6016835b245a06420d8c28d189e04ec15182a710a600640dc817702760a8c2ee88e08277313c4b0828d111a0ab442681b5036206ec4478019027606a48f187dc8377073c0dd8892839f2584627888d055a06b442641bb912e135c248803d1c3a226c6278961051a12540428c68836b313c4b0819b21b606d42f3888e836b313c4b0819b111a0ab4426813b827625c20d8c96105460ab44268097051a3a7c14082a312c20d6c0b7402d854606c400f802d22421b6447241b192c20a8c1538853012e011c14690050daa002c36b88bf0da60d6c4728c5f036104ee1468961189e01540da813b200a06b40b786d3113a18b40dd87050ce206120ddc45d1c5d04ee54380190d821c545c781ad05ba04ec24b41b5989e006427884e909de225c4498891036a228c00f8485005906d64208961189e2a1c42286d50016169c0d8c62d1b3a2df20d4c19b049e2a340dd8d971721068e51f86b7154d064645082a311d102ce2d180b283171afc1e78eb3202904e6244848d09c2378207bc4bb11e60f3c35240cd9d761c045f540cba2420152058c01f0b4603dc56382170835015663280b1165e002c36780550cfe252c33785e31641017e09c87b680ab02c400586cf00aa2cbc22f88bb17be0d344748299163a07542d3841b08760cbc02f818501960f6c4aa40cb81622cbc00586cf1286033437d81b101950336058800b0d9e2cbc07b80cb8bba252a058c01f1ef202c4070825103aa169c065861714960614414840306763a541b740cb8162007c7bc825101c2037c06680cb01de141c2d390731b3600dc02090cd1869033627e80cd003e3de405880e11db217b459040cd92861b2c13a40b1803e3de43b5818b003e3de40c886cb019a06d400f8f790316064436580cd05d209445d281a3065e02c2066c01f0199064600f81a903163de40c881b5861a09b20d4c18b003e3de485c8e368323062c00f8f790322068e58e8ba508063a520c8c2e9003e3de412886350163007c7bc85a703aa02c20c5c01f1ef209440c584010806182c306860505ce0b94795832f06760ba4185804106b602c64b0801f016222840c888ba8163258436580b1114606464d282568317143400f82c51ef1061e27784b4818311b443480c1117a31e4503809b0d8e2a6c220824d02c23a5414540c192b203044ab864511d621a414c8a5b1146061c032807704b228bc56f4187896221a20acc30f0b61030643484e312b211b43498159030e228c7a780c1128a062c69e83090602254c0c88cef0db2002a0c8c0771c0d062e3ea806500ee09645078ade830f40d480e8d3c82b311b41268c7901361b1c54d8e691a7a1f547708359209903062d480c08283007c016412f85e62e8208ac8db1af2214a031c84b1af221da030c4450872164a026cba11af900a62368f8e80270c2c1d2400b8026248c0168bfd00c6002a010c1691561002e0168bfd00162374026889500c2231c014892503aa0084496802d17fa18cc2cf8a5e8053004c00588dd009a2254010892d005a2ff403088c7005234ca079d06b0c2a18444b1843f011500a600588dd009a2254010892d017a00b45fe8061118e18b4014840b1c5d02f61518d5a80531a4c2f988f10026248c00588dd009a22541518021005a24bc07887d3014602f401485f50f221e9c3d5887901e6050442d8115025e0d043c38373029e06b45cc8912828304dc13b852b177d04be0098923001623740268895054600b449780f10fa6028c34988f1022a04bc0c68c37029d04be016892f0026248c29d86f50862199c26e8912822b00b45fe892f0026002c46e8115115e285c0d6892718920cfa08ac02d125e013444a800b11ba0a8c0098345052a137462440f390f21a4c02688950016237415180131246095c1018169026e216c00c80f306ee088c11581bd17da0aec45740f3801600b45fe892f09061e1a078c2f71b0a09643798d08805b002c46e804d112a0184463802d125600846a1892c805b00b416f4063899e018c481405d99ae15fc05180f3157900b60168927004224b402688950016237403088c71a86160a021c6ed05d23404710402d80162374026889500c2231c010892d005a24ac2fd887900ba191c5078e2100861054344868b0f1a20b202ec021125a00b449585fb10f216745c5404d809a21e402e827e814f0c3c219405d814e008475e892c809b) (ReplayFast.packedGroup 6 0x3aa20efc211091212342c284190375076e25683b71e35070e85f85ba80e7147403941878672086207cc46d09c20fac125816519fe05fc13580f903590596327809681f30fac38c84e10d7e11b407c8b150386061c0fd8164830f009403480650ad212cc92a8187119621bc2f088cc838733fc60241ad966a1c544ae418784b20bac91b914681f33aec11681c301f1059623683eb13da371c24486ed214601941748069005a096207ccebb0e021bf48274097806e122408086ec80271b5404b8013061209ea009c6d5012e1bc400986f50da6059413d80f9027219944a780a10bda326a09cc6ed0422437431c80df019e10f419d877c81f3004c13d81650daa1bb409c80f921ba18e406f877c81f31b4c37a92070bf2253a009c6d50dda08442968537037609a40c380f91c86004c0d68a0e8027084413481bb012e2e7c67c82d7090e1234271801319a6385413d40f98422437460880f919f212320c3c21104d2061c86e81ad81be09ea0c3c6d31236340c59a895c82cb1b5410886ed04d21bc437a86d304f6037c50790dd193617b44a7411d8a5604743d441398daa025c10886f104f63c0c19d843d019e283c0af409784221bc439786e90dca0ba404b827b005a25a48738a991759004e378827b04223c0c19d8349149a0e0409c84f90912263c0098cd304d210f4005413984220aac0dd8269043a037c0098a0f00fa04e20a4c2170c29051e06f8c30827b148c28f82ff023a1e4a091c5a30d02051a017c52d037500ae3078217006d00960128293005e22844b08025052601a445186d711160c2401586ec805f0094149883c805701540178025052625844c6802b024604f4090888a827b01a465a412380d22a3a090c0df0ed500be012829300d22a8c1ea402580aa009401788b912c20dc46679192805f00943498121005e3d3c36983d50d9622ec31986d71e062292090c961035a009206ac0df04d1009601290850be63e5a017c02f12c2077c50888ba81070c7430f4025804a00be06a8f4f12c21b5c36588a5061222ea012c1230736264c626802503d63fba012c961132600940a1813d189a0064146802f234e18ec01b8121010500be4c9802f103205cc4b08025028604f40948123073622c406a8f4f189a00641468f970da615fc2c083d5088e176c45a856500820f4486e83f509de1f1a012c123073600947f74083989a048c4c9802f116200640b981db1032061c0418ae6804b264c0178c4d03d605cc0a483bf004905264c98c4d03d6048c0178019051a05242778e25009247620a4c0d5132600bc62681eb02e6048c4588f4f03b60064146908301062b841f8808507422b145f04147844a183a091c961189a264c146816481ab035402a41218aca0a9206ac961229a0a6c1ea402f989a00644b0828d029213c409080d5005e116c0a38123117a1c7c14483910472040471b832a82471bc4626896102420a34017845b028e479a090c99312c213c409181211e9d048e4c98961053a2b1c2cc412189e205248d987250b3500be278828d189a00644b0814914de048471281231882154c0178ee0824731344b0828d08aa0104017c02f0a9d033e06f800a810731344c98577005a0a342238811019e012409e846708d200cc00c82330246020a119d0831326131424882df1dd60b72067c5771022111c841839b13260a342488241046610dc17184f3210a20940a081b51e9e2f8c29b80cf0abd0b8e1198437088e15dc4088241189a264c262801905bf420c146882502823d3c29b85810252461c0da42338aee31344c9802d051a11a4020801904662b9216ec8250369090626284910aee0214120829310321252120c491010a2c0c24a40e389fe028407141ad95060152071c0e3035a1b4c4a641ad8da6405a05fce2f04f501162ce86c50cee28fc05f81ad008a0902169c3f508862d6a167c22b0b250b262d08b8a857711b463a407f80fe0aea162ce3502ef05540bb82cd09a505b6109816c857f168454d42bb82ae297215ac15700710ac61878e15143201fc2b142af84261b0c01142ab847e088c020428783763e8c005428599122f3c8128268842b13bc51441d78b4a3e420a9c2b5048e11ec24a8065010a3dec0aa8286825f1b644a34047808e012c7e440e78db224fa04ec6c1013a11b45b7409d89420a0475d8b390d82091c0a082ab0d0a2e8437f8da903ae02741428155042a169c0ae861504ea00cc0a980e7025d0aae75d86c10e263acc18286b50c1e0ffc85142a98c36220c2ff88fa85471c5c35e847f0e1902c633f86bd0e2e3a940588dba80d3050415182a9111e01a44f442a982820aa44f442a78a2a0a9a154c0cb0bf2227a038c3af00e21d9c3ce42a382820a8c4b840dd822e0372153c51905410a9622980408547032c4f4429d989a1c7c1aa823305110a6e36c8140852f1b740a04289851a35544c941e589da08440f242838bba238a061c0c31b8d07a61a381e8840f10f410342018d820802082cc33020902561ae809483471b0c0d142818d7e2c5a073c4fd01cd039627e80e481d313f4074427f89fa11ca13ac4fd080909b627e84088017143c00542698a16002a06fc0df00150386070800a84871404005423f8ac2002a11ec551001508ae2a6800a844f152c00542258806002a111c55d001508761fe800a842f1004005421388e2)) (q (ReplayFast.packedGroup 6 0x3e610880cf01be33e4754826880f7006c03d807501890276108810101f60a24246407b82be006c02486e90dda283c03c80df1e8604ea03cc21104d20a247544075842238840fd89d71a4a3174005404984221f541138cd304d1008e44e8863116e254c046904716e1006e00d8cff03c2008c0cb80491d7a057a030c6dd117d012600d8cff00920c3c0828ae30e5e099431c8211042e06ec005811f1db22c4a024c01b19fe008c0cb807903c201d410089e301a1008e00d806100463af40f08049072634344ae40498036052c011c01b061e064404e8023003633fc02483eb15020f74205830f05d205fc03d8233018a2b8c36a872f11aa248449d869306660cd411081371732139c2c0409d803633fc02483b1061e08442468287042e0312043c4490a621602024c01b061e01841238049018a1b1c2368a588093008c00d8cff061e0ba40bf84f900920644609807b04661b5446a88ff124224ec199852f16aa299468383c3010d01ee11986d51d260de2024c211006a064c244402380c2006c67f8321063e008c1f583b109d6046c6d68049091e1ad4727863904c2134c0d0815d0b19008e727806100360c3c04e807b04ca006c187821100463bec7b283371ff9027600d8061061e0274062407b803633fc20582e902fe2154002807b19da043c06b80f90daa23aa07cc37701f20de2087c6d510d103e6095813081af1b5447f8921078614fc249407b861e043c0624061803633fc18782e902fe01840a08ebd01ae05641f58a81022a056c2eb8acf01f204dc002837d00f620644568af51b562e641534115914e045446f415b87060de409b823282b3006c030814b9d7a07840af407b866201ea07ccfdd11a1035e1cc806180c2006c18787a105d2035c36a80f91275035e030810515c61cbc00d8cff061e1e84174817f0422085c0dd800b023e035c11c81bf1f6e03e40d486d724620de2030c10500360c3c67f810f00c20fac0a54061803604140878e3919fe18e40f08321061e052c3ea8c0304be01820a5c6d50277071c475410f99fe0c3c1088217050e01d2082c395003503e64758cc510d100d610880350911012667f8321063e0ec4275811b08b6084469c86e3084609b421e8049029604ea03ac211091a077c6a0401b80ea092c03c810f00360414376862d072501ee4288d79118901d600d86ed21ba3044316807b02c206c400dc07500363af40ac80f9049601e40cb86ed1c7a193a07cc01b02b23af40ad80f902c3091c13382b30725056e07c801b02b23af403a81610dda056c24641618d7228d20adc3b11aba193a07cc01b02b23af403a86e90dda056c0b080f882b7006c0ad81ad0189056e00d8e3b089e01940a0897f022a013e36c8863098e246a00dc01b00ea092c03c81f50306043c51182110daa30ea00dc075003607d40ba804f03060e8c146824704d605540ad83fb0daa0ef2146c24b1469013e0fa804e82eb01d400d81f50306084437486ed09121234397869707c2092c135817502aa16ac6b042898016322413441f589d607d4244848f1c820ec4727864f0dd907260e487690072039200dc07b00360a160278a2f0dd907d66198ed48037006c062403584220a1c1428486803701d4275824b00f6293c51681f5006a0f9400d82890c9e108420f83f6851307243b48039011642440728455059d00d652781f5145a01d403d8035023605e610880d18daa3cda01ac24b006a05e40e487690072258c072804b0422101c81e81bb0a5a0342132c6d5041d098e36a8218848314cc1de42218a5e14cc490407580ea3044376862d02bd01d603a8ebd02b2057a0ffc41d03fd076648e81d91231008e362802280eb01d43768e4f03ea057a100c07909da378424741f59a8e04120e3c8bd10d218c449040758306483c0c186ed0dd21cbc517807b038e07d423b807483eb07d40c186ed0dd21cbc517905719f208020fac1f5044211b426f822d890e378437642218faa01ec70341f583061ba4376872f03ea190c1dd4201818a1b5406741838dd2060c39741f588da1234243807b09be09020cbc079032d02763638dd2808f011c04e41e199fe0c3c6198647076e16841f9848c835b08041ae8bda82c3091c1f584b31c66193c75981ef03ea06b40b086fd04423aea0e3cde1033106c612590dd00f628d20c9c217050d018623684df090e33e42d3856f0c1e1b0c4c18fc50296018204fcd2b0e5a027a07cc6e908da1afc07c82cb180903e623686bf1d7a008c07c4159820a16840ac807b141e428c37683b707e5060e31e90a3020a16843768033006a098c61c417f851a071c11681e103061b040c9822d03c2071c0bf83eb003a06c211cced90c25060e11c817f030600cc1878a4f0dd20906517872e847308b45dc82ad032108ce36e8850845b071c60e817502fe01e40cb85c700e9065e1d88cf08307071c1238e4f03060db46ff83928307393c0bf80350066071c14681e1045a046c0cb818302bd065e0bf8033006a0a340e381e1045a046c11c8e4f003a08cc0dc81971bb108e672781c7048e0a34254826503c2060c8b082ad10ca17b442f417f838e091c1468cff0952099c132807b006e05fc0f04233803a06f2116c6b108da11dc0c9c19309a5071e72c81c712dd087636c821084331b644a9413182620a820fdc21103be334c00582690832) (q (ReplayFast.packedGroup 6 0x3882019c01b0a5a09a406f82851c420ec425340298052084401980d1041d00ce017802908da259467586b5006634f447f892100ce07543168a9d0c2219b44a6403381a200a600d802f006600a402e88a311d6401446a894505d6096405e86dd127623fc26b87e1114611d436f808700ea21a4296813700d601f202ec0330052017453080c4810f12c415d8cf9050d017600d8029004a031413d816f0c5a1bb44e78dc2805300cc00d802f0dbe022c04c88a3200a030469e80af12a618b402e86c7005101764a9893b09b623fc4758137010e34f44a287e1117a02f416a894d052a090402e8089046d02be36c808a81331b54045d20f005e00cc00d8075047e0aac04590e703a61cbc11c862d042e38ba045c01b005e00b401980750a5a11d436f8c01175a071436987db127e419405e80f100fa1f7c258807700ca0a14174810c80fb15fc66b811c80eb047c13481bb09c6334c67c8198806701d4019820f0daa00ce03a80c500ea00cc017801b0c5a1bb41748b97017e0c8c5c081f707761234243806509f2031c06481bd160a3d54445802d04b901d6019802f00ea18b43768e21001601f449d88ff1242130c16a894c80fb1b54005c217001601e60a380e11db101d690786d5003600bc024828500f2122424684f919f20a240dd811301c2127c56b807515ba1a7203aceeb1fd601d45af4079805e012414282e9003601940864075832a16aa025c4f919a60a24243404981be0a242469129090d00ce019802f0e5e34f402486e90dca263436a80be8093006c0a64033805e1cbc4b4848d00ca1ba417490e700360432017c01b005e00cc04c8e3b012a24c46e38717094202bc5cb80370c9e040407f8049009613ac487404b8d6a2e5c3608c2509da12040bb85b8809312342d78f708067155c01780750d8e00cc26f846d12f6093c388835100821f540ce80b906b2012402580c48093067c1ec403380ea1f5426f846d090e00bc38886c70036334c55080331daa0edc0ff824f0b261f4477080c506b21df2019c01b005e01d43ea80330092019400d86d5018500ce3ea84df08da121c03c83bb006601f203ac02f003601d4275824f01161ad435880d7076a123c7a380db163e14a48b580371c6a116c0aa8c2d0172081c74a40db80ea13ac06b83b5091e13fc04586b1005e093c00d82cd19a601f4269810102ba304417280c481af05e4045c01b005e01d403c84eb0912019406b407989d6121c1d884891daa093c7108079007201dc07c81650116072422a822b0376164c67182f880f3121c1d8810519a603e203ac0750422057c01780ed0422036c087407580ea00bc0af80790b3e3c84328895680eb01d413d4079818a01d60af81ab005e057c03c801b021e01d203cc59d1f2901d6707807518221bb403c811b81be283a087c6d51ec904366008dd71759022e3768545011503b613d820e81af09ec061c8a311d640147b540bf820203ec2468cf90015019e10e8952805f00bc38b80af0aae019a057c46d1039019e01787171b8e24c471d814100ce13ac13c80c3091e07c435883b5076234944cc80370c9e09d407f85950ab62e8487c4067805e371c71d814100ce26cc054c6dd0b15019e01787171b8e019c27680a9141e191c30440a9815e1ae427687171b8e24c40a0801b0c9e05345cf841f07f2164409f8559158e039479d89d480cf00bc38b806700e7383c0624067805e38ec1748717003601a46e38931004a193c0a68b9f0842107c69c810d1ba22a640b486b50d621ae46638587186a388a017c06709da01cc017872108c2166c0a28a2f0dc9012e258807707d600dc23684ed007226342d381cb0c2a18445248275044e2cd41348fc51e4500be03980670036009401788a31e6e13b476a83b5163e283c11d4039842a126c717402f80ce01cc01c802f0daa0844739821500ee263405f403981a23b52017c06709da035c068807300ce13b47398215090e01dc71081650dda07e40f782510072258c0e4804b207a2f3c01791d480e701cc51680671c72341436a81e480e7353403384ed021e01cc13d86331822006c01284651c4208440f383b7030a195c11d88a3111a22242a08b3a80e7043c03380a9003600942bb84750236228c47588bd02561e8446a828f05d62ab412c80ed21da2dac039412b89da0af486e898d05d20964032848f03e233e4593411b821e019c08d827a823f084468581ba82370af486e898d1c421b5408ac21701dd043e03384ed02be043c4a9821d08c9043e068846481af1b5401a40d18daa0842033c06709d6034439084611a72166c07f8d2081a3019c00d80d70092340c06840f99c4209440b28d3f0dd9035e03384eb0036009406b80f91daa0ed427f8633047621aa07cc0d701f202ee05d894481f31b5407c410599a637ac3b540f981ae019c275801b04221224669800b04d2089411e8041020a01d42f540d780ce13ac00d82630422121c03dc48919a60a22033c55700f603e4033846d0faa137c24380d71822167c31983b7020200dc0f68615149209d206bc01b1bd611b4116406781f201ec00d802510aa00140af8c1105d21b5445188eb10d223fc45e89212416019c04680d7078208bc0c340f984c601ee00d804900f603e40878c1081f3006c02480f9021f01d408240f980f6006c02486e921ba03e4082c27b0275) (ReplayFast.packedGroup 6 0xac2cf8633006a12b465583b31c4209440ab80f280033004062802312ae3d8c00280231222248425f89530db200ac01a80051222383c05f801b141e1b8c451800101be0514081806504b631b423e4023804641bc2f190d080471b5401580351c1e15dc00286df003602fc50786e301d6037c3698bad0fb6242c48d9047097e07740118145020601946b3847d082609f205fc6ed20ee12b200dc249061e006c5278a192186191c512898b080e06d205cc213044e12ba059c3d31b9502be4ae83d3016502861bd8b3306f100ae0158f36813b109c2148d1a805700ac03b4099842e108a04bc005146d00ae04086d500562572040cf3721a201f62f68f3280f7385415881571ef900de160857a80631b0c2d18249061e020403d81d50f7100ae2d1803700fa08f411580310056010418980df0bd5024e3a8814f0672024a045c2172145022614c8b8c806b00d46a64081861e0202043c6c704262c3a03ec0370d061a0411e8040806b00d40af806700ed00de2d180370d061a0402080e1036a085c3028e2e80f741745ef898b03aa289a03bc6d70b1501ce2a387d880572634015403780622c7410b8e21024200da033c6d500c718cc37680ef042e388202fc1110412013e02f866a8087037c70340359a9a4344019c5f9217500be1268e0f141e1b8c06f82e11d2a08ac90081b48037046c527400b8d7a3cec3448cc6800b001400580630c66167c523400b8066006c002802f005a002c0a088df11ae00d447184c303ce013c4728043032100d60058033000a018c33f8035052e22fa031c03311ca013e14d800a8067002c0028033076a0284569804f007718cc2cf803a8067002c14b803318c6013c00580cb00662bda027c0c50067006c0058069005e00b40028e0f00660ed402786330b3e00d455887bb0dee2e8437f816902aa016c031823b00a213bc174839e80c7167c70780350dee2c2202dc24d1dda0a2a027c00500660ed4005801b00d200bc016804f00b61ac42368e3502d208ec37684ef05d20b146e8844e80b7013c0198005076a006c0058069005e00b46e1404f80b600140058d43006613fc0508e0f028200bc3718d0302e6013c35886b903ce14bc59b808500ba019c22781d10bd2018a033c3b509de14a2027c3b5028232ec24684ef00ca06b4027844e80b700140058d430066028401789a88067001400d800b00d200bc01680330c6600d45d080431c6a2ef402840358c660612019c0050016016c0198d43028200d4039806703cd01ce6a1806706ea1afc8f040678282130c196405b80161af40028d43142a11b421582a8808701a42cf86330dda0ba471083b7091a01940e14033805e09bc005c00b11d606a4005804311d5002e00280330c7a1f2c039826500e6002c002805b11aa2aa40b48cab0189016e00d802f00ce01cc00280330c7a1bb403b807b00b608fc11186730189016e5cb82e9042209a40dd80fb00b62a9425c84b70d5e1b1c27185f70f422c14662885080f705cc00986d7221d01de0178d31127501ce00280330c7a1f2c033804311fe179c4a640438daa002c00280330c7a006c017802d0422010a005c00b003605ba005c01b11461b54017801b0422002c5d64067800a00cc66c816900e601dc0338aa913d501de002863d073a38ba039c0050066006c45186d500cf18f466c839d0b3a028410886ed1fa607dc04e80fb012e36243368269093e05742d54033805e00143978c6f00e5001601980050282019c03ac6dd1195019e0338033000a032c0a085ed00d71b744684067818a00ce03380330d621ad40028d4312ba19fc5ef8b1d23f23cea033c0330d621ad40028d43028200bc0f3803916aa0efc4ae897d072501760a0835d051605745ed82e706262944072403982821b6449a40358db223e2019c0051a86257400281410db200d40198a8a806b00140a08d4312821b644a780330bba2522019c6bd1f1d00a609a85190ae100160148005006623544a280350dba084201ac01b200a228c46a88eb05d6096403282310036401445188d511d60bac017825900ca02f469e86931eba069c49d892119821b7464b82eb0fc211d436f848909de21a409b8ca705e201f410183330a6a150a019c0d10daa00a401984e1003600bc0168005006a1224032827b0dae18b4672888a80671b5400d802f005a05cc002802908ea1b7c062801302de27d413d8d310dae18b446288bf11961bb424a80f1017a0ba4042807d04ae09640948137104201940f9885080271b5c8034005805e001410880131a7a1b644a9862d030a19b41de401381a20016002801303ae0ef2009c02f000a251449d802902e6004c36c8953006607f46cf40338442248482a84ef0071004e490802f02e624ec47587e10036228c23a86df006601d44348137002622f4126806b065e45dc03b8bc8802704dc04680bd157e01f2002c6d5005200bc00d800b00ea0014270807b19f90016017802900ea002c00d802d08ea1b7c0b9803300ce01740028013049a01ac19786d31e26300407887df00ef0bd403e407589de08542448e2100ee0a12035c01b00d6388418983b1042a2aea035c28501be0b82009c01b005e00b40b98c010da6246c45b904709262acc1a286f50026082c217803f0f69019e017800b00362eb2005d0e70e5e18b400586ec80bb00bc698400b8016)))) (q (q (ReplayFast.packedGroup 6 0x1804349805b00c618bc001801b0c5a18043498037136e09cc14a804f007f14ec29e8127007e1dbc3c880a1026e15e467b847a80c7015c49e88b51136314c01b8271159a077405a89190f0617d41098063068a063a031c52d04d1016e022800500b306bc483404f8dea195c0c2404d9c421daa022c005000200d4016801b0006011480787a10c021a4c69886d7114a232c01b85f3118a306c46040458006006c31682d4806b006c0018acb006a00f636b88cb0bba233201ac01b000618b433685a30116353a017c51f0821000e001802f0daa254a017c6d900070014000800307160c1a015c90b099e24d2001c0c5008a000c01e8045000200ac49a8005121623944a987db0036000c31e891b006a14dc4a38a4f005a227468d8df307960cfc006802f009a2202022c0c50056000400d869312a600144858935208e22dc8af80371236000c0228947005e3e1c440404584a205b201bc53700e61bd468d84310412082c02740358c7a00dc66c402b800600ac01e86d3005601144a6801b006a000a006cadf0019013614f8234808b006c001863d19b200dc062403d84261b1c58640378b3a1b140d082d902ae2b6c1fd80451736016a015c00300361b4c015894d006b405c017c63d059100ae47588bd0036000c31e8cd902d200ac4518adf0f5d00ae52780c4802f1b0c76340038056254c36c802b128a367c015803511460004002891111d624ec4a287e10036000c10985f30bea00ba001c02b006a228c0008005122223ac49d84cf002e37c44a289530fc2006c4908c530db62bbc68d88d5187617cc2fa8aaf11fe09dc45e82db011e02f40518759016a0efc36d85bf000200b400d80ad00060f1c128820d01262fb41048dc906ee06240e082e9181a16ac30182b50c32069434d86ea806b00ac4a28d9f000a00ac48880011276133c00b80c500360abc490803520aa00dc61d40178056251400b8d9e806f0b0473140178056006c00b8aaf187500d6362894500c617cc1ad835911fe19dc6454017800a00ac488800112762514475801b002e084c1578bad0bea1f842f9802f91fe09dc02c8868802f00ac47588bd0532001448880011276133c4a28c530fc2248416d8535002e00f456680bd014602d40a7818717da0dec2bc834a802f00ac47588bd0532001448880011276133c4a285f3187623fc0d38017006e21a200bc137011a005a015c6d5009a300479980350056026401786d700ce084c369817b119d019e26780350002006c00286d3123603148c18493010a0efc2fa888103363204521402f805e1b4c8af9047116e1bd432b8d590be6062476288f8805f16fc00d8693099e1b4c48d915f208e22dc249802f0de9018e126830f00f500d636a8035009b3ccc36985dd128d00d67998035042614b400d8001000a0abc01686d7009a1b4c82388b704e617cc04288f900b20f5a026c17b009a328c114404d87ae02141024035a0c600ae0008d3080370004397801b18de257400d80010e5e31bc01540318c661844307815707722ac2015c02b0002006c3978d3d0dae439c45f402b806a006c2d180011a7a1b5c015804d119600c401685ad07261d6c4f2876d116501362f680348057000469e802b0dae025c01a804d0d8a17b448b8f0111961bd4126832f15de0214145819b072501360008d3d0bda22cc7808b3a8057006c2d18657009a00aa02fc3bf15b900ae01a80011a7a195c00d872f005617b44598ae31132362c0c480b302bd015e53187c4805700d40008d3d0cc619840158097099e006c39785ed1166245c19e82990a72113407a8ae30fae077444c4035800a250400d80011a7a00d436b88d100be00c403384f50d860f4c03186830d021b5415580410426015a033c6c317e61dd436a86f5010a17cc109852d196223ea02fcd3d0dae23444868425123a1bd41978bf30d8a093457780850516066c32a403580560014486801b0cae00d402f8063099a084c1634063834202ca02fc6571282006c02f8189016613d202fc37f17e6487a01ac657000a243400d85a30b7e18040008425123a00d4026ca3f072500d645c837f1a3600be217805e805700046988d3c8047236426788de80370314000872f1c1e0202000c0010e42042c0628a2d00030004015801b005e008c0438077041d00be00d8001005600d43d08023005e013403b88bd129a3e1c443404d8056008c31982c8805f167c31984e51a260f4c36181b70d0232ac05c83b304ea3372011c0c5003700040158035004618cc2cf801b01823f14017804d1e562a6c08b8690805f018c611831301ca2e92011c02b0002008c1318213057d008e0118f6521a202fc011c035000200ac0db83b304a238841e9859d0d8625dc10d4001800200ac01a800500ce255c0178f630186008a017c0c500ce255c000802b006a00bc00d8f62805f08644ab802f1ec5019e03380768187167c31986c5095a32ac1d98cdd23f209d2011c63300461bb42cf84ad19563f4c66e80ff049e2cc41218adb07c20f7c2c940678056019c03b86d5006a00ac00090d1005e02fe36985ee813300145e8402f805e02fa000c02b0002009472c851112dd008e22d83b30131000601580010046030c47580c7917a23547138cab0a06228a061c0770047000400d80231ec903062cf86330c221eec83b8c1080470004033802a8037) (ReplayFast.packedGroup 6 0x4c0b3400980020c2409090dc800f000418486d5042204e406a90dc800b000418c8e108007000469a80010e4a000c4a980010db6293446a4003843e0006003800115a6002c00484bb000e00040a080050006128431985c912b623cc04d801b03160f3c0ae815513422ac420c827480070314000800b0d8200240028095049a17244ad800301360172005c00900020504002800f00161b741e2400b800e000438b8c6f001e002c00087170012050400280290d7e396c5fc89990f7d003e004800700020014007895b11e61afc00b86330b3e478406e83110626187a007c0071c360002004c009000e2b4c000400d820e095a004c001003e0504006851308f20e84004800700762ed42f1812e801b00144b58009800e00042ce800f000205040068009000e007c28984790742009c36c8022804f001c2ce80010c6619fc5928ab080472b642df85a9129e149c011891b0bf617e444081eb11f1007e000801f04dd00260028001004e0024003859d0002001433f8d130061009e0008005003e2414003859d0d7a0504480852f09260efc2e7867f175d007e0008717000e383c054814080372fa42ba84b680132ebc0a04007801a007c0008141000a00240038027099e25fa003c0cb12ba032c0139161028225fc034867f0b7e032c00389410046006c48b40238a26112c23c852f16aa2c6c6f2802f0f31001e4bf851308f22b6428d83a7017a001a00dc0af0b5900260008005003e002400bc0350281002600b800d003e00040348141000a002401180c4801300b45d786d90f5a002200bc01f000205040028035001a007c0008141006e006c4bf80c50db2144c00b893f129e2ba423d88f90a4e07ac8a140378b7e003400f802d000201a40a08005175e00264bf86d90a261f6c472893f12362ba423d8f6f133a14bc03783ad074e002468d825705ea209405b809d1ae900a65d784bf1b7d007e0008141003e02a438b90e68047005c4ae401f801615244ae400b800202c400580c48007000400282550006256a005c71700160a8a00bc7150b6900360008005002e003400f80230b92036447940238976000400287171cb636bc5fa82d106ca3a5c22a8314803f003400b84bb000200144ad80531f02393c5798003003e418425f81d8803f000c0528dc7003205c420f82d2801b005c0008005001a17942e488f312b6008c01e80370a22007c319859f00520f141988038806f001400b8001001a1794011803d053223cc2e484bb006e00fc1e2833115860214020803981fa133c01c40418582006406981290496394c1bc403f8002005c002800d0bca256c35f80cb061e09240288ba1143a03345a28041163a0ffc40880f6806f000400685e5000a005c01e802312b623cc33f803701660f140c48088807324247c38874803f06dc1d9824b19fe058a006c00d002e12ec0008141000a007c01ac6d90055007e00087171cb60b44048812506cd003600b8001000a00344ad4017802e389c00f40298d7e0c3c06e905c803f006c00b801f018a00040a080a700ca2b6200fc001002e2bcc01c401b800a242c14d8000802f00a400f8247002e000400d8141007e00d423d8065008a0a0402386e3131a09ac32481551b5203a40a84045809a00d40008141007e00a400f86c10dba11ec462852f169a054c428403f802e00040a08045006b001400081410052007c29240298002050401f8075007e005c000801b04a605040028035009e018400081410c4600040a080cb12fe00a44ae800115d2032c33f85ed11a223ec0448189016500a62ee8479074e11ec574806b08960ca46bc8b5514ca00a40478070809f14940a0403f8002006c065803f006e257201fc0010036032c01f895c809b005c1378000807f00041248141000a00fa01ac0350002005c0a080458a2625fa01bc30f0492014435f8ba1143a03345a28041134600dc4c680dc807f09fc4d14035806a006a01bc30f03460554055876a806b00140008027819628da00fc24700020014187835d003e0ac200dc0011d7a00040a080e7000205042f68bb4802f000438b8ae30002003604880c48007029415186891d65000600d8003004e00340008005002e244449d83070a2611e41d08ce0804f003400186d50175005e36a800d8006006c01a8e27002e2c1400640178c5a0b22006c0050036000c01a8017008a389c000802d049e00fc0b9862d11aa22fc46188c91116401c4628027001a233419f8036807f084c36387d0806f230c56688cd0f92231401784bd041a32ac05a81691525005e0018035009a389c00b80370dae23aa01bc003006a013471380170dae031a00bc001005a1e84001860100361a4c00288d5114a0f143e488bf1186232444581dd1926356413980370312231400b88cd1f0e0a5401f86f52312199c1ee802f046a063461b40178cda005a026c01b000618b408a8003003601e40264035800602ec01a801b0006011436b8652806b006c0018035008a00040028fcb004f0114336804f049e2cc4109900700be009a027c62d0cda168c50b860f01162c12022c62d00f20454026403d9156133c45840358002001401a8307007a133c698403d8002006c0018005006a23cc4ad8c1b00b100d600180bb008a00f402280350506238201ac045006a40dc19e862e806b00040e28003003601e40228035005a)) (q (ReplayFast.packedGroup 5 0x2c86880091f99002e00586d5000a004c0018001001a1b4c2f190131f9618cc15c8123069e093c693400b801e43440078f4300020c2400d800b0006005c582800f004a1b54002801306e21b7c7818a0f0da6050c06f87db113a2204485802b0206019412c825b02d604f423d4017801e3d0c36a80050002004c00b80190586003c01280030612383c7818a0f0286037c08180650da6227412d8169037a06e41c28bda802f00cc007c0130daa0024012800b000a003c582888b2312304400082e90636095c1d98020801f167c0009189234e00b2005c00500261b541088cc90daa004c0058003000a3d0c1088f0308ca283c271804880170004608831b076e085c4b640058016001400980030daa00347e6400b800a004c000800b02fa37ea005c003000a004c00586d51e86003600080270f15002e00280130daa007c0058b050489002e2cf8001056e002c65581810059002e31986e50b3e0074608800106360e240a4821702ba33740d9400780020464558400580164344003800b000622e443284c1121a004c006889f000a220c36a8009055e23446358948801b041c6b54007801643440038fcc8017004c001800d0016005c36a80c500020c64555800f04920e04170802781be283c78140178002002c00ac3191822004a005c003001a17240058b05002a006c00b90630036000c00685c900162c1400a80170a5a1b540098213004e00a480f40178da6005c48540278daa0054009816d04a2031200ac00b001a2c1400986d5182200241748f2c801b004c4388013001a038c00a800d000613e436a82110096122200ac00b0026340c154400d804e004a005c0130016001612580048017000c0068173001600bc6989063002900be0058003001a004c27f8f4316be004c27f80030002076c0e78a0f0daa0122005c003001a002a016c0831821009e2cf8633039a0002006c003001a006c01385c9002a14b436a8013018a084c014c0010612010c1344015802a0002013c0270026340c2ef4027803600340018001004e17240148533002b3d0c36b8017002900a60138025002600340b6802904a22112014c003002600a40b482130d86167412b825b05d201943768a0f0c8e027c1eb823f0d4e3d0c67180ce8053084c2ce85b714f6283c14480df1e85009e3618013001a11b48f08f42801b009c0148169004a003400940299956004a013c6d70daa0024445402380020d1c6b6401f8212000200dc0031a61004e00990d1002601f200bc057004a00041b886df0da622dc431889d068a35ac583813303c604f409640139f721b54004400f80020c641248a5500fe29b2005c6d50012) (q (ReplayFast.packedGroup 3 0xea2001c00518c20024000800306320042001c00500060024005800f1eba0034007800b000a000c7ae824d0046055c45180010612002449d800712220c1c2898c8308f221a41d085a103d216ec0a18a0e800f003c00580051eba093401181570012001c10c400f800a255c000800900162f0c7b1400b800a318400289571ec6000400782c30012002c00c84d88017002c7688008801f00144ab800f0bf6221a007c003000a24ec451886909b622f400489570016244414881691ec621a4451891100da29ec1d0862480170014004895709fe352a004cf37000b004c0028009001600041cb8f428017000400a80098daa) (ReplayFast.packedGroup 0 0x15400186450001000e0018001229a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h59 h60 h61 h64 h81 h110 h122 h125 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3971,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1116 7),Z1886,Z2700⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z4043,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1369,Z2145,Z2844⟩,⟨⟨(R u70 Z676 70),Z4113,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1506,Z2313,Z3247⟩,⟨Z884,Z1620,(R (R Z2460 u64 64) u176 176),Z3495⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3992,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,(R u70 Z1950 70),Z2764⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4061,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1387,Z2202,Z2900⟩,⟨⟨(R u71 Z729 71),Z4131,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,Z2341,Z3304⟩,⟨(R u81 Z939 81),Z1693,(R u121 (R u81 Z2523 81) 121),Z3663⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4008,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1210,(R u71 Z2002 71),Z2792⟩,⟨⟨Z563,Z4078,Z563,Z563⟩,Z1415,Z2227,(R u121 Z3038 121)⟩,⟨⟨Z775,Z4149,Z775,Z775⟩,Z1544,Z2394,Z3328⟩,⟨(R (R Z1025 u5 5) u17 17),Z1748,(R u52 Z2601 52),Z3903⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1307,Z2054,Z2814⟩,⟨⟨Z622,Z4095,Z622,Z622⟩,(R Z1477 u125 125),Z2251,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u81 (R u65 Z834 65) 81),Z1576,Z2421,Z3413⟩,⟨(R u6 Z1073 6),Z1827,(R u52 Z2651 52),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3980,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R (R Z1904 u69 69) u97 97),Z2736⟩,⟨⟨Z480,Z4048,Z480,Z480⟩,Z1373,(R (R Z2166 u110 110) u122 122),Z2849⟩,⟨⟨(R u7 Z694 7),Z4117,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,(R (R Z2323 u110 110) u125 125),(R Z3258 u125 125)⟩,⟨Z898,Z1628,Z2469,Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3996,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R u7 Z1967 7),Z2776⟩,⟨⟨Z527,Z4065,Z527,Z527⟩,Z1392,Z2211,Z2909⟩,⟨⟨Z739,Z4135,Z739,Z739⟩,Z1531,Z2353,(R Z3311 u124 124)⟩,⟨Z952,Z1704,Z2541,Z3746⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4014,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),Z2016,Z2797⟩,⟨⟨Z569,Z4082,Z569,Z569⟩,(R Z1425 u124 124),(R u60 Z2231 60),(R Z3050 u124 124)⟩,⟨⟨Z784,Z4154,Z784,Z784⟩,Z1562,Z2406,Z3373⟩,⟨(R u81 Z1035 81),Z1760,Z2632,Z3911⟩⟩,⟨⟨⟨Z431,Z4031,Z431,Z431⟩,(R Z1319 u122 122),Z2062,Z2824⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4100,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1481,Z2258,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z845,Z1582,Z2427,Z3422⟩,⟨(R u70 Z1086 70),Z1836,(R u60 (R u52 Z2656 52) 60),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),(R u6 Z1920 6),(R Z2748 u125 125)⟩,⟨⟨Z493,Z4052,Z493,Z493⟩,Z1378,Z2170,Z2857⟩,⟨⟨(R u7 Z706 7),Z4122,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1516,(R Z2328 u125 125),Z3262⟩,⟨(R u81 Z925 81),Z1636,(R Z2482 u110 110),Z3550⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4000,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1193,(R u7 Z1978 7),Z2783⟩,⟨⟨(R Z552 u140 140),Z4069,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1402,Z2218,(R u121 Z2937 121)⟩,⟨⟨Z751,Z4140,Z751,Z751⟩,Z1535,Z2384,(R Z3316 u124 124)⟩,⟨Z991,Z1730,Z2577,Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4018,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 (R u81 Z1260 81) 121),Z2034,Z2803⟩,⟨⟨Z577,Z4086,Z577,Z577⟩,(R (R Z1449 u25 25) u157 157),Z2236,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z790,Z4160,Z790,Z790⟩,Z1566,Z2412,Z3380⟩,⟨(R u81 Z1043 81),Z1778,(R Z2642 u116 116),Z3919⟩⟩,⟨⟨⟨Z442,Z4035,Z442,Z442⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u121 Z2102 121),Z2835⟩,⟨⟨(R u6 Z650 6),Z4104,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,Z2267,Z3211⟩,⟨(R Z868 u17 17),Z1587,Z2432,Z3443⟩,⟨(R u70 Z1095 70),(R Z1848 u116 116),(R u52 Z2660 52),Z3955⟩⟩⟩,⟨⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R u71 Z1152 71),(R u70 Z1938 70),Z2753⟩,⟨⟨Z507,Z4056,Z507,Z507⟩,(R u60 Z1382 60),(R (R Z2195 u59 59) u171 171),Z2888⟩,⟨⟨(R u71 Z721 71),Z4126,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1520,Z2333,Z3294⟩,⟨Z931,(R u1 Z1644 1),Z2486,Z3642⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4004,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1200,(R u71 Z1994 71),Z2787⟩,⟨⟨Z556,Z4073,Z556,Z556⟩,Z1407,Z2222,(R u121 Z2944 121)⟩,⟨⟨Z760,Z4145,Z760,Z760⟩,Z1539,Z2389,Z3320⟩,⟨(R Z1001 u116 116),(R (R Z1741 u66 66) u97 97),(R (R Z2591 u116 116) u122 122),Z3854⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4022,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2045,Z2807⟩,⟨⟨(R Z602 u5 5),Z4091,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1462,Z2241,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4167,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1571,Z2416,Z3386⟩,⟨(R u6 Z1060 6),(R (R Z1795 u67 67) u97 97),Z2646,Z3927⟩⟩,⟨⟨⟨Z463,Z4039,Z463,Z463⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R (R (R Z2138 u41 41) u58 58) u170 170),Z2839⟩,⟨⟨(R u70 Z664 70),Z4108,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,(R Z2274 u124 124),Z3243⟩,⟨(R u81 Z876 81),(R (R Z1610 u64 64) u160 160),Z2439,Z3472⟩,⟨(R u70 Z1102 70),Z1852,(R u60 (R u52 Z2664 52) 60),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3975,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1118 7),Z1892,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4044,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1370,Z2147,Z2845⟩,⟨⟨(R Z682 u110 110),Z4114,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1508,Z2315,Z3254⟩,⟨Z886,Z1621,(R (R Z2461 u64 64) u176 176),Z3500⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3993,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,(R Z1952 u110 110),Z2767⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z4062,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R u60 Z1388 60),Z2204,(R Z2906 u116 116)⟩,⟨⟨(R u71 Z730 71),Z4132,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,Z2342,Z3305⟩,⟨Z942,Z1696,(R u121 Z2525 121),Z3689⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4011,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1212,(R u71 Z2003 71),Z2793⟩,⟨⟨Z564,Z4079,Z564,Z564⟩,Z1418,Z2228,(R u121 Z3039 121)⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,Z1547,Z2395,Z3351⟩,⟨(R u81 Z1031 81),Z1751,(R u52 Z2604 52),Z3905⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4027,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1312,Z2059,Z2815⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4096,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R Z1478 u125 125),Z2253,Z3199⟩,⟨(R u81 (R u65 Z835 65) 81),Z1578,Z2422,Z3415⟩,⟨(R u6 Z1074 6),Z1830,(R u60 (R u52 Z2652 52) 60),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3981,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),Z1905,Z2738⟩,⟨⟨Z481,Z4049,Z481,Z481⟩,Z1374,(R Z2167 u122 122),Z2850⟩,⟨⟨(R u7 Z695 7),Z4118,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,(R (R Z2325 u110 110) u125 125),(R Z3259 u125 125)⟩,⟨Z907,Z1629,Z2478,Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3997,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1186,(R u7 Z1971 7),Z2780⟩,⟨⟨Z528,Z4066,Z528,Z528⟩,(R u60 Z1393 60),Z2214,(R Z2910 u116 116)⟩,⟨⟨Z745,Z4136,Z745,Z745⟩,Z1532,Z2354,(R Z3312 u124 124)⟩,⟨(R Z972 u148 148),Z1707,(R u52 Z2557 52),Z3749⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4015,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u81 Z1251 81) 121),Z2019,Z2800⟩,⟨⟨Z574,Z4083,Z574,Z574⟩,(R Z1426 u124 124),(R u60 Z2233 60),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z786,Z4156,Z786,Z786⟩,Z1563,Z2409,Z3375⟩,⟨(R u81 Z1037 81),Z1763,Z2637,Z3913⟩⟩,⟨⟨⟨Z433,Z4032,Z433,Z433⟩,(R Z1320 u122 122),Z2063,Z2829⟩,⟨⟨Z633,Z4101,Z633,Z633⟩,Z1482,Z2260,(R (R Z3208 u110 110) u125 125)⟩,⟨Z856,Z1583,Z2429,Z3424⟩,⟨(R u70 Z1089 70),Z1838,(R u52 Z2657 52),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨Z495,Z4053,Z495,Z495⟩,(R u60 Z1379 60),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2859⟩,⟨⟨(R u71 Z714 71),Z4123,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1517,Z2330,(R Z3263 u125 125)⟩,⟨(R u81 Z926 81),Z1637,(R Z2483 u110 110),Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4001,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u71 Z1988 71),Z2784⟩,⟨⟨(R Z553 u140 140),Z4070,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1403,Z2219,(R u121 Z2938 121)⟩,⟨⟨Z752,Z4141,Z752,Z752⟩,Z1536,Z2385,Z3317⟩,⟨Z998,Z1731,Z2586,Z3823⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4019,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,Z2038,Z2804⟩,⟨⟨Z578,Z4088,Z578,Z578⟩,Z1456,(R u60 Z2237 60),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z791,Z4161,Z791,Z791⟩,Z1567,Z2413,Z3382⟩,⟨Z1045,Z1780,(R Z2643 u116 116),Z3921⟩⟩,⟨⟨⟨Z443,Z4036,Z443,Z443⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R Z2112 u73 73) u97 97),Z2836⟩,⟨⟨(R u6 Z651 6),Z4105,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,(R Z2270 u124 124),(R u61 Z3227 61)⟩,⟨(R u81 Z872 81),Z1590,Z2433,Z3446⟩,⟨(R u70 Z1097 70),(R Z1849 u116 116),(R u60 (R u52 Z2661 52) 60),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3989,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1153 71),(R u70 Z1941 70),Z2754⟩,⟨⟨Z510,Z4057,Z510,Z510⟩,(R u60 Z1384 60),Z2198,Z2894⟩,⟨⟨(R u71 Z723 71),Z4127,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1522,Z2334,Z3298⟩,⟨Z933,(R u1 Z1647 1),(R Z2487 u110 110),Z3645⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4005,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1202,(R u71 Z1997 71),Z2788⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,Z1409,Z2223,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z761,Z4146,Z761,Z761⟩,Z1540,Z2390,Z3321⟩,⟨(R Z1002 u116 116),(R (R Z1742 u66 66) u97 97),(R Z2592 u122 122),Z3866⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4023,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2048,Z2808⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,Z1466,(R u60 Z2242 60),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u81 (R u65 Z828 65) 81),Z1572,Z2418,Z3388⟩,⟨(R u6 Z1065 6),(R (R Z1798 u67 67) u97 97),(R u52 Z2648 52),Z3929⟩⟩,⟨⟨⟨Z466,Z4040,Z466,Z466⟩,Z1359,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2840⟩,⟨⟨(R u70 Z667 70),Z4109,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,(R Z2275 u124 124),Z3244⟩,⟨(R u81 Z878 81),(R (R Z1612 u64 64) u160 160),Z2450,Z3473⟩,⟨(R u70 Z1103 70),(R Z1874 u5 5),(R u60 (R u52 Z2665 52) 60),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3977,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1122 7),(R (R Z1900 u69 69) u97 97),Z2729⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,Z1371,Z2158,Z2846⟩,⟨⟨Z686,Z4115,Z686,Z686⟩,Z1509,Z2317,Z3256⟩,⟨Z889,Z1622,Z2467,Z3501⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3994,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1172,Z1958,Z2768⟩,⟨⟨(R Z525 u67 67),Z4063,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u60 Z1390 60),Z2207,(R Z2907 u116 116)⟩,⟨⟨(R u71 Z732 71),Z4133,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1529,Z2343,Z3306⟩,⟨(R Z949 u67 67),Z1698,(R u121 (R u81 Z2529 81) 121),Z3690⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4012,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1213,(R u71 Z2004 71),Z2794⟩,⟨⟨Z566,Z4080,Z566,Z566⟩,(R Z1423 u124 124),(R u60 Z2229 60),(R u121 Z3040 121)⟩,⟨⟨Z778,Z4152,Z778,Z778⟩,Z1552,Z2399,Z3352⟩,⟨Z1032,Z1754,Z2613,Z3907⟩⟩,⟨⟨⟨Z421,Z4028,Z421,Z421⟩,(R Z1317 u122 122),Z2060,Z2817⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4097,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R Z1479 u125 125),Z2254,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u81 (R u65 Z837 65) 81),Z1579,Z2424,Z3417⟩,⟨(R u6 Z1076 6),Z1832,(R u52 Z2654 52),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u6 Z1912 6),Z2742⟩,⟨⟨Z484,Z4050,Z484,Z484⟩,Z1375,(R (R Z2168 u110 110) u122 122),Z2855⟩,⟨⟨(R u7 Z697 7),Z4119,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,(R (R Z2326 u110 110) u125 125),(R Z3260 u125 125)⟩,⟨Z916,Z1634,Z2480,Z3546⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3998,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1190,(R u7 Z1976 7),Z2781⟩,⟨⟨(R Z550 u140 140),Z4067,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u60 Z1394 60),Z2216,(R Z2911 u116 116)⟩,⟨⟨Z746,Z4138,Z746,Z746⟩,Z1533,Z2382,(R Z3313 u124 124)⟩,⟨Z985,Z1710,(R (R (R Z2566 u49 49) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4016,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u121 Z1255 121),Z2025,Z2801⟩,⟨⟨Z575,Z4084,Z575,Z575⟩,(R Z1427 u124 124),Z2234,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z787,Z4157,Z787,Z787⟩,Z1564,Z2410,Z3376⟩,⟨Z1039,Z1769,Z2639,Z3915⟩⟩,⟨⟨⟨Z437,Z4033,Z437,Z437⟩,(R Z1321 u122 122),(R u121 Z2093 121),Z2833⟩,⟨⟨(R u6 Z644 6),Z4102,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1483,Z2262,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z860,Z1584,Z2430,Z3425⟩,⟨(R u70 Z1091 70),(R Z1846 u116 116),(R u60 (R u52 Z2658 52) 60),Z3951⟩⟩⟩,⟨⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u71 Z1148 71),(R u6 Z1924 6),(R Z2751 u125 125)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1380,(R (R (R Z2193 u41 41) u59 59) u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z717 71),Z4124,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1518,Z2331,Z3292⟩,⟨(R u81 Z928 81),Z1638,(R Z2484 u110 110),Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4002,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1196,(R u71 Z1991 71),Z2785⟩,⟨⟨Z554,Z4071,Z554,Z554⟩,Z1404,Z2220,(R u121 Z2942 121)⟩,⟨⟨Z755,Z4142,Z755,Z755⟩,Z1537,Z2387,Z3318⟩,⟨(R Z999 u116 116),Z1733,(R (R Z2588 u116 116) u122 122),Z3824⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4020,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,Z2042,Z2805⟩,⟨⟨Z579,Z4089,Z579,Z579⟩,Z1457,(R u60 Z2239 60),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4163,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1569,Z2414,Z3384⟩,⟨(R u81 Z1048 81),Z1789,(R Z2644 u116 116),Z3923⟩⟩,⟨⟨⟨Z459,Z4037,Z459,Z459⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2117,Z2837⟩,⟨⟨(R u6 Z653 6),Z4106,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,(R Z2272 u124 124),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u81 Z873 81),Z1595,Z2434,Z3470⟩,⟨(R u70 Z1099 70),(R Z1850 u116 116),(R u60 (R u52 Z2662 52) 60),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3990,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1155 71),(R u70 Z1944 70),Z2755⟩,⟨⟨Z519,Z4058,Z519,Z519⟩,(R u60 Z1385 60),Z2200,Z2895⟩,⟨⟨(R u71 Z726 71),Z4128,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1523,Z2335,Z3299⟩,⟨(R u81 Z935 81),(R u1 Z1653 1),(R u121 Z2516 121),Z3651⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4006,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1204,(R u71 Z1999 71),Z2790⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,Z1412,Z2224,(R u121 Z3036 121)⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1541,Z2392,Z3323⟩,⟨(R Z1003 u116 116),(R (R Z1744 u66 66) u97 97),(R (R Z2593 u116 116) u122 122),Z3868⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4024,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1295 u58 58) u154 154),Z2049,Z2810⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,Z1468,(R u60 Z2243 60),(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u81 (R u65 Z830 65) 81),Z1573,Z2419,Z3390⟩,⟨(R u6 Z1069 6),Z1799,(R u60 (R u52 Z2649 52) 60),Z3931⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z4041,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1365,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2841⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2276,Z3245⟩,⟨(R u81 Z880 81),(R (R Z1613 u64 64) u160 160),(R (R Z2456 u64 64) u176 176),Z3489⟩,⟨Z1110,Z1880,(R u52 Z2666 52),Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3979,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R (R Z1901 u69 69) u97 97),Z2730⟩,⟨⟨Z478,Z4047,Z478,Z478⟩,Z1372,(R (R Z2164 u110 110) u122 122),Z2847⟩,⟨⟨(R u7 Z691 7),Z4116,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,Z2320,Z3257⟩,⟨(R Z897 u66 66),Z1626,Z2468,Z3505⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3995,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1178,(R u7 Z1965 7),Z2771⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z4064,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R u60 Z1391 60),Z2209,(R Z2908 u116 116)⟩,⟨⟨Z735,Z4134,Z735,Z735⟩,Z1530,Z2346,Z3310⟩,⟨Z951,Z1701,(R u121 (R u81 Z2532 81) 121),Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4013,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1246 121),Z2011,Z2796⟩,⟨⟨Z568,Z4081,Z568,Z568⟩,(R Z1424 u124 124),Z2230,(R u121 Z3041 121)⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,Z1561,Z2401,Z3372⟩,⟨Z1034,Z1757,(R (R (R Z2620 u49 49) u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨Z424,Z4030,Z424,Z424⟩,(R Z1318 u122 122),Z2061,Z2823⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4098,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R Z1480 u125 125),Z2256,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u81 Z840 81),Z1581,Z2425,Z3420⟩,⟨(R u6 Z1077 6),Z1834,(R u60 (R u52 Z2655 52) 60),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3983,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R u6 Z1918 6),(R Z2747 u125 125)⟩,⟨⟨Z490,Z4051,Z490,Z490⟩,Z1376,(R (R Z2169 u110 110) u122 122),Z2856⟩,⟨⟨(R u7 Z703 7),Z4121,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R (R Z2327 u110 110) u125 125),(R Z3261 u125 125)⟩,⟨(R Z921 u17 17),Z1635,Z2481,Z3548⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3999,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1191,(R u7 Z1977 7),Z2782⟩,⟨⟨(R Z551 u140 140),Z4068,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u60 Z1395 60),Z2217,(R u121 Z2936 121)⟩,⟨⟨Z749,Z4139,Z749,Z749⟩,Z1534,Z2383,(R Z3315 u124 124)⟩,⟨Z988,Z1716,Z2573,Z3757⟩⟩,⟨⟨⟨Z315,Z4017,Z315,Z315⟩,(R u121 (R u81 Z1257 81) 121),Z2028,Z2802⟩,⟨⟨Z576,Z4085,Z576,Z576⟩,Z1428,(R u60 Z2235 60),(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z789,Z4158,Z789,Z789⟩,Z1565,Z2411,Z3378⟩,⟨(R u81 Z1041 81),Z1777,(R Z2641 u116 116),Z3917⟩⟩,⟨⟨⟨Z440,Z4034,Z440,Z440⟩,Z1322,(R u121 Z2096 121),Z2834⟩,⟨⟨(R u6 Z648 6),Z4103,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,Z2264,(R (R Z3210 u110 110) u122 122)⟩,⟨Z863,Z1585,Z2431,Z3427⟩,⟨(R u70 Z1093 70),Z1847,(R u52 Z2659 52),Z3953⟩⟩⟩,⟨⟨⟨⟨Z164,Z3987,Z164,Z164⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R Z2752 u125 125)⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,Z1381,(R (R (R Z2194 u41 41) u59 59) u171 171),Z2887⟩,⟨⟨(R u71 Z720 71),Z4125,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1519,Z2332,Z3293⟩,⟨Z929,Z1639,(R Z2485 u110 110),Z3632⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4003,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1198,(R u71 Z1993 71),Z2786⟩,⟨⟨Z555,Z4072,Z555,Z555⟩,Z1406,Z2221,(R u121 Z2943 121)⟩,⟨⟨Z758,Z4143,Z758,Z758⟩,Z1538,Z2388,Z3319⟩,⟨(R Z1000 u116 116),Z1736,(R (R Z2589 u116 116) u122 122),Z3825⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4021,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2043,Z2806⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,Z1460,(R u60 Z2240 60),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4164,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,Z1570,Z2415,Z3385⟩,⟨(R Z1054 u69 69),(R (R Z1794 u67 67) u97 97),(R Z2645 u116 116),Z3925⟩⟩,⟨⟨⟨Z460,Z4038,Z460,Z460⟩,(R (R Z1347 u59 59) u155 155),Z2130,Z2838⟩,⟨⟨(R u70 Z661 70),Z4107,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,(R Z2273 u124 124),Z3242⟩,⟨(R u81 Z875 81),(R (R Z1609 u64 64) u160 160),Z2435,Z3471⟩,⟨(R u70 Z1100 70),(R Z1851 u116 116),(R u52 Z2663 52),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3991,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2758⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4059,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1386,Z2201,Z2899⟩,⟨⟨(R u71 Z727 71),Z4130,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,Z2340,Z3300⟩,⟨(R u81 Z937 81),(R (R (R Z1661 u41 41) u49 49) u161 161),(R u121 Z2519 121),Z3661⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4007,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1207,(R u71 Z2000 71),Z2791⟩,⟨⟨Z562,Z4077,Z562,Z562⟩,Z1413,(R u60 Z2226 60),(R u121 Z3037 121)⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1543,Z2393,Z3327⟩,⟨Z1004,Z1746,Z2594,Z3900⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4025,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1301,Z2051,Z2811⟩,⟨⟨Z616,Z4094,Z616,Z616⟩,(R Z1476 u125 125),Z2250,Z3158⟩,⟨(R u81 (R u65 Z832 65) 81),Z1575,Z2420,Z3412⟩,⟨(R u6 Z1071 6),Z1826,(R u52 Z2650 52),Z3935⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z4042,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1368,(R (R Z2143 u58 58) u170 170),Z2843⟩,⟨⟨(R u70 Z673 70),Z4112,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1505,(R u61 Z2279 61),Z3246⟩,⟨Z882,Z1617,(R (R Z2458 u64 64) u176 176),Z3491⟩,⟨(R u7 Z1113 7),Z1881,(R u60 (R u52 Z2667 52) 60),Z3969⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
