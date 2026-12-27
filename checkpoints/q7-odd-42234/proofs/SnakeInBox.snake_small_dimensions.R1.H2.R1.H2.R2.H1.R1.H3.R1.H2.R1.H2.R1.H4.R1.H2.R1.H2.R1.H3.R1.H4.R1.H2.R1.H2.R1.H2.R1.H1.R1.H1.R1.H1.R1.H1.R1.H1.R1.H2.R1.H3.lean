import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3342701) (lf 548899) (lf 548899)) (lf 11363464596172608782356) (lf 14966972615) (lf 140203907735727)) (node (node (lf 4093911069) (lf 128654940913716) (lf 4093911069) (lf 4093911069)) (lf 68723570810925) (lf 15101288605) (lf 210015244632126)) (node (node (lf 1026915284316102818) (lf 131956025983066) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 106115557171361) (lf 1892515) (lf 3260687)) (node (lf 12684992683) (lf 119311039013063) (lf 62129722712165) (lf 3391811))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (lf 3825639465) (lf 132505178595529) (lf 1657386792527724592)) (node (node (lf 14966579355) (lf 2064508) (lf 14966579355) (lf 14966579355)) (lf 139101174472885) (lf 1135026967093543068) (lf 141304359002305)) (node (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 1614019) (lf 130307766132933) (lf 3227941)) (node (lf 7449468971) (lf 58829979623499) (lf 110016382146554406048989228) (lf 3195211))) (node (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (lf 34638710399019) (lf 186922681647172) (lf 679987)) (node (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (lf 1432179870104240174) (lf 140202833862815) (lf 141303419248833)) (node (lf 8560118005452542083208) (lf 11953940565911115702338) (lf 136904835915977) (lf 3309867)) (node (lf 35737416622121) (lf 7315497035) (lf 9298240007368016167116) (lf 3473751))) (node (node (node (lf 155037179543579) (lf 125355600674856) (lf 155037179543579) (lf 155037179543579)) (lf 104466155389082) (lf 136354476007636) (lf 136904768684216)) (node (node (lf 55528357437477) (lf 136352864600136) (lf 55528357437477) (lf 55528357437477)) (lf 35738356260897) (lf 123710025179345) (lf 3449251)) (node (lf 129205167022243) (lf 6912811079) (lf 9150634525732254580904) (lf 3391803)) (node (lf 132504104607917) (lf 5436465223) (lf 69826438324327) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (lf 103916265447573) (lf 1712209) (lf 140203773452495)) (node (node (lf 12684861595) (lf 139650057355316) (lf 12684861595) (lf 12684861595)) (lf 95509714816837451367415836) (lf 16980336845) (lf 1720444884026638398)) (node (node (lf 25841275035683) (lf 125359358771296) (lf 25841275035683) (lf 25841275035683)) (lf 9445602264933595545760) (lf 1876069) (lf 3277077)) (node (lf 15906250925) (lf 128106595131529) (lf 68726792478821) (lf 3293509))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 66524816023593) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 4362346525) (lf 116560715481146) (lf 4362346525) (lf 4362346525)) (lf 139100905971869) (lf 69825498701915) (lf 141304358904033)) (node (node (lf 10920724719606218145800) (lf 138553901154406) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1613893) (lf 61029808136231) (lf 3211559)) (node (lf 11879702699) (lf 12175328513094859710530) (lf 132507057873101) (lf 3178833))) (node (node (node (lf 98966516703378) (lf 3441023) (lf 98966516703378) (lf 98966516703378)) (lf 34638576115755) (lf 14564368581) (lf 25233924152)) (node (node (lf 3422904355) (lf 128655746220096) (lf 3422904355) (lf 3422904355)) (lf 140200686117051) (lf 1144037465621381278) (lf 9482770506746634698944)) (node (lf 32438613270563) (lf 117111747322053) (lf 132506789388489) (lf 3244337)) (node (lf 62125695672361) (lf 14027432139) (lf 9298226494919463764140) (lf 3440987))) (node (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 52232909905995) (lf 208915598770236)) (node (node (lf 10773348923201055662114) (lf 123159530176596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738221944865) (lf 17248821465) (lf 3383707)) (node (lf 1417261) (lf 127007083520195) (lf 61030211084331) (lf 3162431)) (node (lf 1080969475564880044) (lf 6375989323) (lf 69826438324271) (lf 3359079)))) (node (node (node (node (lf 145140367032329) (lf 3482023) (lf 145140367032329) (lf 145140367032329)) (lf 103366442524820) (lf 53331750395977) (lf 9372026984762097385646)) (node (node (lf 1319069) (lf 1736788) (lf 1319069) (lf 1319069)) (lf 139101174472891) (lf 15101239453) (lf 140754603065566)) (node (node (lf 1324083581899038754) (lf 136354475212896) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1597507) (lf 195719848296484) (lf 3162395)) (node (lf 8707709976289488486564) (lf 7969930299079227113608) (lf 68726792478765) (lf 3342663))) (node (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 136902151184565) (lf 696403) (lf 141303419314385)) (node (node (lf 1297089473536073756) (lf 126456320278586) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 9298023808194401632412) (lf 6376087631) (lf 141304224751841)) (node (node (lf 101716705222821) (lf 138554169589866) (lf 101716705222821) (lf 101716705222821)) (lf 55530505150531) (lf 1612349146650951718) (lf 3408169)) (node (lf 11745452199) (lf 120410416439491) (lf 139104127639725) (lf 3391829))) (node (node (node (lf 172041) (lf 98967321215016) (lf 172041) (lf 172041)) (lf 11584834533905444192282) (lf 6376022087) (lf 25233924152)) (node (node (lf 1351843) (lf 139650862661696) (lf 1351843) (lf 1351843)) (lf 140200551866527) (lf 193520556818512) (lf 3187075)) (node (lf 10994520702001000833058) (lf 954875284611965122) (lf 128108474212521) (lf 3277107)) (node (lf 11216124826914795126824) (lf 14027432133) (lf 69826572574827) (lf 3408225))) (node (node (node (lf 837756402579759250) (lf 102266661453876) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 14967070923) (lf 208915598770236)) (node (node (lf 99517413499043) (lf 131955623329876) (lf 99517413499043) (lf 99517413499043)) (lf 11806208974138999439392) (lf 123709622460577) (lf 3195149)) (node (lf 4094042157) (lf 126457663250626) (lf 13355938164705535279146) (lf 3350935)) (node (lf 3959840803) (lf 7449862223) (lf 110621361578709332567638062) (lf 3506535)))) (node (node (node (node (lf 630829) (lf 3424627) (lf 630829) (lf 630829)) (lf 1515577) (lf 12396644407632502292552) (lf 1657386792662171728)) (node (node (lf 10805829787) (lf 1884262) (lf 10805829787) (lf 10805829787)) (lf 139100906021037) (lf 16980287645) (lf 140203706269886)) (node (node (lf 126455112851618) (lf 128658162139236) (lf 126455112851618) (lf 126455112851618)) (lf 5033746499) (lf 15638241445) (lf 3211553)) (node (lf 4228259887) (lf 8560262142083443753096) (lf 68727060930637) (lf 3457353))) (node (node (node (lf 5704491029) (lf 3416479) (lf 5704491029) (lf 5704491029)) (lf 136352328261812) (lf 680003) (lf 8892402629997261095088)) (node (node (lf 105563922088092) (lf 138550948364346) (lf 105563922088092) (lf 105563922088092)) (lf 35738356244527) (lf 123710025195727) (lf 141304224555201)) (node (node (lf 128105521225897) (lf 139654083887216) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 136904835916005) (lf 3162411)) (node (lf 16040452263) (lf 1053955576194228418) (lf 139104396091597) (lf 3539285))) (node (node (node (lf 1261038684136964104) (lf 109962437656616) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 104466222637226) (lf 136904298930389) (lf 136904835801273)) (node (node (lf 29139809902627) (lf 125357748158536) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287591070) (lf 193520556703776) (lf 3260675)) (node (lf 102815948431523) (lf 4899528771) (lf 136904835670185) (lf 3473717)) (node (lf 132503030849705) (lf 15906480325) (lf 62129856897103) (lf 3514795))) (node (node (node (lf 2214830107) (lf 119858847760436) (lf 2214830107) (lf 2214830107)) (lf 35738221977629) (lf 122060489179290) (lf 140754468831420)) (node (node (lf 125905692598437) (lf 123159932829786) (lf 125905692598437) (lf 125905692598437)) (lf 141300197744825) (lf 1876163) (lf 3326221)) (node (lf 7315365933) (lf 1477220814650114056) (lf 16040943819) (lf 3473729)) (node (lf 33538661834789) (lf 16040730831) (lf 140203907735783) (lf 3441003))))) (node (node (node (node (node (lf 17314627618) (lf 3162479) (lf 17314627618) (lf 17314627618)) (lf 11363446580124630417428) (lf 16040714439) (lf 140203773485287)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 14698586317) (lf 210015244501054)) (node (node (lf 1026919682362613922) (lf 136354072559706) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 141300197695665) (lf 1925315) (lf 3293455)) (node (lf 15906218155) (lf 119310502125705) (lf 68727060930667) (lf 3178821))) (node (node (node (lf 13691617436) (lf 3375481) (lf 13691617436) (lf 13691617436)) (lf 66524279119913) (lf 132506252353743) (lf 132507192107185)) (node (node (lf 14966841503) (lf 2080894) (lf 14966841503) (lf 14966841503)) (lf 139101174472877) (lf 1135030265628426396) (lf 141304358969585)) (node (node (lf 31339370061863) (lf 128658296356966) (lf 31339370061863) (lf 31339370061863)) (lf 13624729795) (lf 128108474179749) (lf 3309861)) (node (lf 4228243495) (lf 58829979639883) (lf 110016824881924623630434348) (lf 3244363))) (node (node (node (lf 117108525670547) (lf 3359103) (lf 117108525670547) (lf 117108525670547)) (lf 34638710399003) (lf 186922681647124) (lf 24830951474)) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (lf 1432213954964701230) (lf 140202699612367) (lf 9482770506747171700960)) (node (lf 8560118009301034123400) (lf 117111478853827) (lf 136904835915945) (lf 3457325)) (node (lf 62125695688745) (lf 5436448837) (lf 9298240007368016167084) (lf 3490135))) (node (node (node (lf 102814874558611) (lf 126455112319016) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 136354006204616) (lf 1153058409375531192)) (node (node (lf 55528894308389) (lf 138551887888456) (lf 55528894308389) (lf 55528894308389)) (lf 35738356228129) (lf 141302345490641) (lf 3482023)) (node (lf 837765199746654370) (lf 6912794691) (lf 9150666052579047833768) (lf 3506491)) (node (lf 132504104607913) (lf 6376005711) (lf 61030076833871) (lf 3457381)))) (node (node (node (node (lf 13020446866) (lf 3408241) (lf 13020446866) (lf 13020446866)) (lf 101716973625493) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 1286299) (lf 1523770) (lf 1286299) (lf 1286299)) (lf 106115557187765) (lf 16980336797) (lf 141304358887647)) (node (node (lf 56627600613411) (lf 126458870415456) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595480224) (lf 59930162274341) (lf 3408153)) (node (lf 12684992677) (lf 119311039013001) (lf 59930565189709) (lf 3342661))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 8120705081) (lf 1008921229322191048) (lf 141303419347177)) (node (node (lf 6509830173) (lf 119859250413626) (lf 6509830173) (lf 6509830173)) (lf 7084401006900703232156) (lf 6510338127) (lf 141304358904001)) (node (node (lf 10920724719606218129416) (lf 139653412798566) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 46734143692867) (lf 196819964190790) (lf 3227943)) (node (lf 11879702695) (lf 12175328519692063703115) (lf 132507057873069) (lf 3211601))) (node (node (node (lf 116558702747794) (lf 3473791) (lf 116558702747794) (lf 116558702747794)) (lf 11584834534455804051498) (lf 14564368533) (lf 25233924152)) (node (node (lf 10699336765825203077155) (lf 131954281152576) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 140200686117039) (lf 1144036915530023070) (lf 9482770504547611443392)) (node (lf 58827831877675) (lf 125907840344261) (lf 132506789388457) (lf 3309873)) (node (lf 62126769446957) (lf 13758980293) (lf 9298240007367613317292) (lf 3490139))) (node (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311931) (lf 1558297154224275530) (lf 25502392380)) (node (node (lf 10773348927599370608674) (lf 125358553464916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 11806208975238779568176) (lf 15101272225) (lf 3211529)) (node (lf 3288703019) (lf 127007486189767) (lf 1630363545496281162) (lf 3211583)) (node (lf 1080969475564880040) (lf 7449731147) (lf 69826438291535) (lf 3408231)))) (node (node (node (node (lf 1376393) (lf 3506545) (lf 1376393) (lf 1376393)) (lf 101167217803412) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 12684861589) (lf 1785946) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 16980385997) (lf 140754603065534)) (node (node (lf 1324114368627269666) (lf 138553498501216) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 4765294659) (lf 1603340847750348836) (lf 3195163)) (node (lf 1433647) (lf 8560226109437932765320) (lf 68727060930661) (lf 3375433))) (node (node (node (lf 10335977619) (lf 3219847) (lf 10335977619) (lf 10335977619)) (lf 136901614280873) (lf 6107603027) (lf 141303419314353)) (node (node (lf 106113677910173) (lf 128655343566906) (lf 106113677910173) (lf 106113677910173)) (lf 9298010295745849426076) (lf 8523604059) (lf 141304224751809)) (node (node (lf 128104984289445) (lf 139653681234026) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 1612349146650951718) (lf 3424553)) (node (lf 12819226795) (lf 129207314800843) (lf 139104396091621) (lf 3424597))) (node (node (node (lf 270345) (lf 1376296) (lf 270345) (lf 270345)) (lf 105016045559979) (lf 778323) (lf 141303956185305)) (node (node (lf 11476983971) (lf 116561655005256) (lf 11476983971) (lf 11476983971)) (lf 864796144299262110) (lf 193520556818464) (lf 3195139)) (node (lf 10994736874783114616866) (lf 1026932878649893058) (lf 136905372803273) (lf 3375413)) (node (lf 11216124835161333678124) (lf 1712333) (lf 62129856929871) (lf 3440993))) (node (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 14967070875) (lf 17249050861)) (node (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (lf 141300197744829) (lf 9445746397715736690848) (lf 3244301)) (node (lf 7315267629) (lf 1646665) (lf 1630362445917274154) (lf 3375425)) (node (lf 1378133375302656034) (lf 14027448523) (lf 140203907735787) (lf 3539303)))) (node (node (node (node (lf 147339658756124) (lf 3473779) (lf 147339658756124) (lf 147339658756124)) (lf 35737953542185) (lf 12396716465226540220488) (lf 1657386792662171696)) (node (node (lf 12819112095) (lf 1917034) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 1135030266031145164) (lf 141304359002361)) (node (node (lf 126455515504802) (lf 131956697071716) (lf 126455515504802) (lf 126455515504802)) (lf 11880072519325024026691) (lf 15906676933) (lf 3457315)) (node (lf 7449485359) (lf 1663051) (lf 68727060930605) (lf 3490121))) (node (node (node (lf 5704687637) (lf 3441021) (lf 5704687637) (lf 5704687637)) (lf 136351858458792) (lf 6107586627) (lf 9445818464107209818288)) (node (node (lf 123156108132508) (lf 139650460008506) (lf 123156108132508) (lf 123156108132508)) (lf 69823350956091) (lf 140202833862875) (lf 141303956250849)) (node (node (lf 6789194545579406164104) (lf 138555109113976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 136905372803303) (lf 3195179)) (node (lf 16040583343) (lf 1679437) (lf 139104396091565) (lf 3359063))) (node (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 104466222637210) (lf 136903762026697) (lf 140754200363224)) (node (node (lf 55528088969251) (lf 126457259802696) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196232862) (lf 15101321433) (lf 3326211)) (node (lf 129204227498147) (lf 56629748359235) (lf 9150666052579048063176) (lf 3506485)) (node (lf 132504104607919) (lf 1941709) (lf 62129856897071) (lf 3539297))) (node (node (node (lf 1946378261) (lf 123157382692916) (lf 1946378261) (lf 1946378261)) (lf 68723839311925) (lf 15101288661) (lf 2089087)) (node (node (lf 125906229469349) (lf 125358956118106) (lf 125906229469349) (lf 125906229469349)) (lf 106115691323553) (lf 1876131) (lf 3162383)) (node (lf 90673421238059478307651620) (lf 1477224663142154248) (lf 15772246187) (lf 3506497)) (node (lf 33538661834773) (lf 13893198023) (lf 132507192058063) (lf 3457387))))) (node (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 11363464594523139899412) (lf 16040845519) (lf 140203773485263)) (node (node (lf 10805813403) (lf 136351522422836) (lf 10805813403) (lf 10805813403)) (lf 95507501207548606221221916) (lf 16980336853) (lf 1720444884026638398)) (node (node (lf 1026919682631049378) (lf 138553095848026) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 7121298999747529801888) (lf 1925283) (lf 3326223)) (node (lf 11879686309) (lf 119311039013061) (lf 62129722712141) (lf 3195205))) (node (node (node (lf 647215) (lf 3408249) (lf 647215) (lf 647215)) (lf 8120639541) (lf 132505178579145) (lf 141303419363561)) (node (node (lf 999903581619609754) (lf 105565599039546) (lf 999903581619609754) (lf 999903581619609754)) (lf 139101174472861) (lf 1826911) (lf 141304358969569)) (node (node (lf 10920724719606218145828) (lf 131956831289446) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1630403) (lf 1062977070777794724) (lf 3326245)) (node (lf 7449468967) (lf 58829979607107) (lf 132507057873125) (lf 3293515))) (node (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (lf 33539064487979) (lf 1531270608053633044) (lf 2039929)) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 140202699612319) (lf 9482770506747171700928)) (node (lf 8560118009301034107016) (lf 125907571876035) (lf 128108608430249) (lf 3178801)) (node (lf 62126769446959) (lf 7315529805) (lf 8855504637150434525356) (lf 3359067))) (node (node (node (lf 120407060603027) (lf 128654135607336) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 136354476007624) (lf 2072701)) (node (node (lf 55528894341157) (lf 139651399532616) (lf 55528894341157) (lf 55528894341157)) (lf 35738356162593) (lf 123710025113761) (lf 3514795)) (node (lf 1053937981860438178) (lf 6912860231) (lf 9150666052578913616040) (lf 3522875)) (node (lf 864788446912544936) (lf 7449747535) (lf 61030076833839) (lf 3506533)))) (node (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 103915996881045) (lf 62127843434569) (lf 8855513644349823500462)) (node (node (lf 10805813397) (lf 1572928) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 15101239501) (lf 141304358756543)) (node (node (lf 56628003282983) (lf 128657893703776) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933327044768) (lf 195720318328900) (lf 3424537)) (node (lf 15906218149) (lf 128107668906121) (lf 59930565189677) (lf 3162439))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 8120639529) (lf 1080978823360118984) (lf 132507057856721)) (node (node (lf 53330676293661) (lf 123157785346106) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 8523620447) (lf 141304358772929)) (node (node (lf 101716168335497) (lf 131957099724906) (lf 101716168335497) (lf 101716168335497)) (lf 55530236715075) (lf 196819964190758) (lf 3309863)) (node (lf 12819243183) (lf 120410416455883) (lf 139104127639781) (lf 3342673))) (node (node (node (lf 116560313417877) (lf 3506559) (lf 116560313417877) (lf 116560313417877)) (lf 11584834534455804051482) (lf 14295802005) (lf 25233924152)) (node (node (lf 11208532131) (lf 136352327729216) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 1843297) (lf 9482761497348356702400)) (node (lf 58827831894059) (lf 125908377215173) (lf 136904835899593) (lf 3195187)) (node (lf 62126769446953) (lf 1679563) (lf 1957999) (lf 3318163))) (node (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 33539064504365) (lf 1558297154224275482) (lf 208915598770236)) (node (node (lf 95119098552483) (lf 126458065109076) (lf 95119098552483) (lf 95119098552483)) (lf 11806208975238779568160) (lf 15101206689) (lf 3227913)) (node (lf 3020251173) (lf 113263121064130) (lf 1630363545496281130) (lf 3277119)) (node (lf 3959857203) (lf 6375989319) (lf 69826438291503) (lf 3424615)))) (node (node (node (node (lf 1638537) (lf 3359091) (lf 1638537) (lf 1638537)) (lf 103366241058964) (lf 62128917192781) (lf 1974385)) (node (node (lf 1286293) (lf 1835104) (lf 1286293) (lf 1286293)) (lf 103916399665309) (lf 16980385949) (lf 140754602934462)) (node (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 1603340847750348836) (lf 3244315)) (node (lf 3288719403) (lf 8560262138234951729288) (lf 62129722662989) (lf 3408201))) (node (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (lf 136902151184553) (lf 5704933443) (lf 9445818464107210014928)) (node (node (lf 123708011454623) (lf 131953878499386) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 69825364451407) (lf 141304224686305)) (node (node (lf 128105521160357) (lf 136355548954736) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 1071984270166769830) (lf 3457321)) (node (lf 16040452267) (lf 129207314768067) (lf 132507057823949) (lf 3473749))) (node (node (node (lf 466977) (lf 102265856147496) (lf 466977) (lf 466977)) (lf 105016045559963) (lf 188022797254726) (lf 141303956185273)) (node (node (lf 1368227) (lf 119860189937736) (lf 1368227) (lf 1368227)) (lf 1144019871287689390) (lf 1585320401457250336) (lf 3219847)) (node (lf 102816082665643) (lf 1026937276964839618) (lf 136905372803241) (lf 3391797)) (node (lf 132503030849709) (lf 15906513101) (lf 62129856929839) (lf 3473761))) (node (node (node (lf 981886983818403986) (lf 109963242962996) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 14698504347) (lf 17249050813)) (node (node (lf 125906229436579) (lf 138552693194836) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389105) (lf 1892581) (lf 3260685)) (node (lf 4094009381) (lf 44535120453701) (lf 1630363545428901930) (lf 3408193)) (node (lf 1482805) (lf 14027448519) (lf 132507192090831) (lf 3359083)))) (node (node (node (node (lf 1417373) (lf 3506547) (lf 1417373) (lf 1417373)) (lf 4362543157) (lf 12396716473473078771788) (lf 13577312605488510795824)) (node (node (lf 14966595743) (lf 1966192) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 1008926177527169180) (lf 141304359002353)) (node (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 15906676901) (lf 3178789)) (node (lf 3154468903) (lf 50032947060803) (lf 68726792429645) (lf 3539273))) (node (node (node (lf 46732801187861) (lf 3473789) (lf 46732801187861) (lf 46732801187861)) (lf 136352328261800) (lf 1744981) (lf 9445818464106941382832)) (node (node (lf 123158188531868) (lf 109964048269376) (lf 123158188531868) (lf 123158188531868)) (lf 69823350956079) (lf 123710025195679) (lf 141303956250817)) (node (node (lf 8560118009301034123428) (lf 139654620758136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11953868503918762827842) (lf 132506789404873) (lf 3244331)) (node (lf 8781505959783715651750) (lf 5436448843) (lf 139104127590605) (lf 3408215))) (node (node (node (lf 50031738724379) (lf 119858042454056) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 136904298930377) (lf 140754200363192)) (node (node (lf 55528894275619) (lf 128656283091016) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 15101321425) (lf 3350935)) (node (lf 129205167038635) (lf 5302198343) (lf 9150666052579048063144) (lf 3522869)) (node (lf 106114751766697) (lf 1695823) (lf 69826572574799) (lf 3375461))) (node (node (node (lf 4093878299) (lf 125356405981236) (lf 4093878299) (lf 4093878299)) (lf 68723839311917) (lf 15101288653) (lf 69826438225983)) (node (node (lf 125906229502117) (lf 126458467762266) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744817) (lf 1925351) (lf 3211535)) (node (lf 11879686315) (lf 1477224663142137864) (lf 1071986469458493610) (lf 3522881)) (node (lf 29140480991253) (lf 14966972619) (lf 132507192058031) (lf 3178861))))) (node (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 10537361557) (lf 138550545711156) (lf 10537361557) (lf 10537361557)) (lf 95509714830349899919622172) (lf 14698586269) (lf 1720444884026638398)) (node (node (lf 1368103) (lf 139652607492186) (lf 1368103) (lf 1368103)) (lf 9445602264933595545776) (lf 1053968771944300706) (lf 3227925)) (node (lf 12685025453) (lf 128107132035269) (lf 62129722712109) (lf 3227973))) (node (node (node (lf 18120032302) (lf 3424633) (lf 18120032302) (lf 18120032302)) (lf 4362543145) (lf 132506252353741) (lf 132507192074449)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6510338139) (lf 141304358969537)) (node (node (lf 10920724715757726105608) (lf 136354877866086) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1663171) (lf 1892455) (lf 3162407)) (node (lf 7449600047) (lf 12175256455500821782594) (lf 139104396091627) (lf 3342667))) (node (node (node (lf 117110136348821) (lf 3408255) (lf 117110136348821) (lf 117110136348821)) (lf 33539064487963) (lf 186922681532436) (lf 3080313)) (node (node (lf 3422871587) (lf 126456722931776) (lf 3422871587) (lf 3422871587)) (lf 106115691405471) (lf 1008928926708908190) (lf 9482770506747171569856)) (node (lf 1400875) (lf 125908377182403) (lf 136905372803301) (lf 3211569)) (node (lf 35737416605737) (lf 7315497029) (lf 9298240007368015970476) (lf 3391835))) (node (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 1794139) (lf 25502392428)) (node (node (lf 10773132750418941878306) (lf 119860995244116) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738222010401) (lf 15101272273) (lf 3547567)) (node (lf 1053944579064422562) (lf 12027736546106405347394) (lf 1925227) (lf 3277117)) (node (lf 1080961229026328744) (lf 5302214727) (lf 69826438324303) (lf 3539301)))) (node (node (node (node (lf 4899282953) (lf 3457393) (lf 4899282953) (lf 4899282953)) (lf 103366442524836) (lf 62128917192783) (lf 9372026984762365821102)) (node (node (lf 12684894365) (lf 1638472) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 16980386005) (lf 140203773386943)) (node (node (lf 56628003266595) (lf 131956428636256) (lf 56628003266595) (lf 56628003266595)) (lf 9445602263833815416992) (lf 195720318328868) (lf 3490073)) (node (lf 15906349229) (lf 8560262142083443769540) (lf 68726792478797) (lf 3227975))) (node (node (node (lf 13825851550) (lf 3539321) (lf 13825851550) (lf 13825851550)) (lf 106115288703145) (lf 1080987069898670284) (lf 132507057856689)) (node (node (lf 6510092321) (lf 125356808634426) (lf 6510092321) (lf 6510092321)) (lf 9298023808194401697948) (lf 69825498701903) (lf 141304224751857)) (node (node (lf 128105521160359) (lf 136355146301546) (lf 128105521160359) (lf 128105521160359)) (lf 46734412128323) (lf 196819494158374) (lf 3375401)) (node (lf 16040468655) (lf 129207314784459) (lf 139104127639757) (lf 3375445))) (node (node (node (lf 270357) (lf 3539327) (lf 270357) (lf 270357)) (lf 11584825526706189451290) (lf 118761551593620) (lf 25233924152)) (node (node (lf 11476967587) (lf 138551351017536) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 53332689952801) (lf 3162371)) (node (lf 58827831861283) (lf 125908377247941) (lf 136904835899561) (lf 3227955)) (node (lf 11215908654132681343016) (lf 15906480331) (lf 62129856929895) (lf 3375457))) (node (node (node (lf 120409073868947) (lf 1474612) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 1558295504352788506) (lf 208915598770236)) (node (node (lf 99517145063587) (lf 128657088397396) (lf 99517145063587) (lf 99517145063587)) (lf 11806208975238511067168) (lf 17248821409) (lf 3178765)) (node (lf 3288703013) (lf 126457260597442) (lf 13355938164705535279146) (lf 3309887)) (node (lf 3557187619) (lf 7449731143) (lf 110620845065368920025317422) (lf 3457383)))) (node (node (node (node (lf 368669) (lf 3391859) (lf 368669) (lf 368669)) (lf 846777897163456660) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 1548445) (lf 1867876) (lf 1548445) (lf 1548445)) (lf 139100906021045) (lf 16980287693) (lf 1153061708313116862)) (node (node (lf 95668787273890) (lf 126459138850916) (lf 95668787273890) (lf 95668787273890)) (lf 5570601027) (lf 15638241477) (lf 3277083)) (node (lf 3288719399) (lf 8560262142083443769480) (lf 62129722662957) (lf 3424585))) (node (node (node (lf 3557007381) (lf 3391869) (lf 3557007381) (lf 3557007381)) (lf 105565532881064) (lf 745555) (lf 9445818464107210014896)) (node (node (lf 123708011454621) (lf 136351925076026) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 8523604047) (lf 141304224686273)) (node (node (lf 101716705222793) (lf 138554572243056) (lf 101716705222793) (lf 101716705222793)) (lf 55530505183301) (lf 132506789404901) (lf 3522857)) (node (lf 12819226791) (lf 981897982156300482) (lf 132507057823917) (lf 3490133))) (node (node (node (lf 2214764553) (lf 105564391079976) (lf 2214764553) (lf 2214764553)) (lf 105015911211163) (lf 123709622493385) (lf 141303956054201)) (node (node (lf 1351717) (lf 123158724870216) (lf 1351717) (lf 1351717)) (lf 1144019871287689374) (lf 1585320401457250336) (lf 3227907)) (node (lf 129204361732267) (lf 1630279) (lf 132506789159081) (lf 3424565)) (node (lf 106114751783081) (lf 1679557) (lf 69826572574823) (lf 3490145))) (node (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 122610245001371) (lf 16980484285)) (node (node (lf 99517413531813) (lf 139652204838996) (lf 99517413531813) (lf 99517413531813)) (lf 106115691389089) (lf 1925349) (lf 3293453)) (node (lf 7315234853) (lf 1477224663142154308) (lf 131407546245291) (lf 3440961)) (node (lf 31339638579237) (lf 14966989007) (lf 132507192090799) (lf 3391851)))) (node (node (node (node (lf 1679517) (lf 3539315) (lf 1679517) (lf 1679517)) (lf 66524816023605) (lf 123709085573321) (lf 1657386792661942320)) (node (node (lf 12819095707) (lf 2031736) (lf 12819095707) (lf 12819095707)) (lf 106115557138589) (lf 1135030266031145116) (lf 141304359002337)) (node (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 15369543845) (lf 3195173)) (node (lf 4228243499) (lf 58829040083011) (lf 68726792429613) (lf 3162443))) (node (node (node (lf 1243039680132513813) (lf 3506557) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1531963) (lf 46734814781461) (lf 9445818463007429755056)) (node (node (lf 1335331) (lf 116561118134336) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 140202833862863) (lf 141303956119745)) (node (node (lf 8560081976655523119240) (lf 139654889193596) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953940561512800755778) (lf 132506789404841) (lf 3260715)) (node (lf 1450033) (lf 5167996997) (lf 139104127590573) (lf 3424599))) (node (node (node (lf 155035032059931) (lf 123156577386536) (lf 155035032059931) (lf 155035032059931)) (lf 103366643761306) (lf 123159866671304) (lf 140754200232120)) (node (node (lf 29140078370853) (lf 131954818023496) (lf 29140078370853) (lf 29140078370853)) (lf 35738356260921) (lf 17248821471) (lf 3416479)) (node (lf 129205167055019) (lf 56630151028807) (lf 8855486620552901755048) (lf 3359035)) (node (lf 132503030833321) (lf 5436465227) (lf 69826572574767) (lf 3391845))) (node (node (node (lf 2214830101) (lf 126455917625396) (lf 2214830101) (lf 2214830101)) (lf 68723839311901) (lf 16980386011) (lf 210015244632158)) (node (node (lf 810742502202319010) (lf 128657491050586) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115557171377) (lf 1892547) (lf 3244303)) (node (lf 11611234469) (lf 128106595147973) (lf 1941613) (lf 3547567)) (node (lf 11363464596172608782372) (lf 16040714443) (lf 140203907735759) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174458d495392a61f825a3c4170c312d1620b8620968717842964b41845a194259fc3370a192cf6196835906f12cee21c8978967316243344b37886a25c259ac58b06761432599c53b0d5e1972598c263041d2cbe2c0850c8dab02bc17846d38daa0ccc3694b2d815a260e4c1802692db006c4b6872696570d8420b8619101225864228960965315d42b683c1074d2c9e2c4895a95ff2bfc3264b25806e080251ec03b14792c8e1b0852e8e5304443948b218daa1b4a58fc1070a592c7610f81ed04ca07fa58dc4ad0cfd2c6601d82068ddf1bbc00d495592aa209a58bc6e10f662c562188b138076110a588c3390a192c3e112864a8d9f1b4406e86ce961b00ec585ca150a192c2615b826306152c1e1b08454960b16243334b03905a28642214b0184f619aa57fc96310452bf62c18afb8cce2be641b86df15ef20943234af5867214343f1844095e7009c2f787030f9a201a578c14b029e11b4235805d074a0e844b8468585761a123cfc8310f3d0abe18f83cb06a90ab6157801d05592bbe35b8aed092e2872576c67915d7126452f4a83884e2a0a50ec2a514392ba62498a390cf2125450e4ae7879a0eda572c6910d2a0b344e14ae387b6008c24a85c895c30f5c1aa4adf8bfa18f256ecad515b716fc3fa4ad995aa2b5e2dd87f495ab19e415187f4930f088400780588feb122c4c344698dd21fd440a856b08d2190a569c5ff084218f2568c2a104212b3e0488a5e959b087c3264acb9342191a564c63f158f06bc31a4ac590922b0e52c86468f3320443cc4ac1894e134a55fca0b10492af637487bb08a92aee3338ab993fe20d255bc5f3136d2ad641d866695671ba44218a76956312b453b8aaf93ce11523dfc8290f7d2ab64c98454955721143dd4aa9839a04aa553c9d30fb92a9601382c115471c04402876c95430d842954a6787c6299a54fc44d0429288e1178a228e0b0a2c10746dd804e1b743824a9d84e2093254dc41709ad2a66545867e952f10dc253846c952b01bc23c4a938f6220e43e84a918bd619fa547c06f04c12a362da80228e6f1b9c39b473390521cca545c9ff0fb92a2650a89d0950f0a841074a858b7218fa541c5b50c7d2a062d9867894bf16e452f4a7f92a61d5a53ec9530f6529ee2eb852a94f3175c2964a77895a1a0a53ac6090d2129ce33f8a7193fe1f3a537c1b7005d29b637087d28dcb1edc33586e5107d262e4c5884294d714ec32d4a698eaa1dd2533c3e50cfd2996118865e8eab20e43aa4a638f2a298641c87de94bf16ec011470f8fb21c3a52ec5530cb514ce2f0853294b7192452cc6e1104d1c46418871094af209c414877694ab15645044a5381460b62528c68307e21a02527c02700c21bf4389c8330e2529362c9850e9497290c3a94a498c9628043414a4788aa0fbc33f4a458bba19fa521c6e910861a0a520c29704b528fe2ff84230c7528f621884448e6b09ac33546e38dc61cd251dc6430ea6211440a4a398b7e008a51bc543146b08d432e4a338cd628c64128a2f907220da516c6df106e19aa515c6bf0cb526be4d78842945308c432e4a278592257a512c4a90d0527be4f781269447078c1874a218dbe287e412864a8ebb1b9c3ae4a1d8546008a50dc64d104a20e43aa820294331b943db4a178d66197a50ac4450fc71f8c40887b494271114508c2030f6e283e3ec875a941b1e54505c8390f6128261198660940f265c3ac4a058bae1944501c6811403208c4ffc845108527f629589fb93a6208a4fcc9a10c9927de4138829101927d61af852a93e727cc421472b90421caa3afc6e90ebd27be39a86e313dd27ce37488230c9927c629c865a93df20ac326479b8dca1e6a4f6c5ad0cf127ae22d865a93d30d9422a83f10a55279e3df88291091279611886bd0cb9278e37f878f90421e3a4f0c4370962277e1b2845493bb19344cfc99f0ea9276e35d865a93b31a84150867893af0d942f1852a8e7f201439f49d583da09c40ff49d3908a1fa24e8c3390a21273e10a89cd853e0a7401149cb8866190a4e4c19502a1271e18a83bf074e0cfc4e2c79f10621e0a4e1c403137127062c0856c937f16242b549bd906a26ee42287f4937306ec01749b78d461a421e7c3cf0306008a4dac9a70d3126ce27c89ac9363173c48549af908a1cba4d6c4fb001526ae036802e9353055412e49a785a22696167802e934717fc34e869093431f7c4cfc8391049267640887ee92b32564001499b806a110a05ec0bd01492666199850c932f1b8c3f14995867211024c9c98b0f7525be06e896e8aef15dc3458678932313144c7c4c3005d1b4e3698002931b1b7c3d8844293171ba43d74989807608024b7c00301ca25ba4c3c48900450a6e14d829900452616302802e93071bf44c0c01b12ff1b54378497d837200ba4bdc5cf0a5925e636886cf8d9e000a4bbc50312eb14140054973807a25c6001896f80361b3c4b6c8310ddd25ae013841912cb259437d49698d361a4a4b3c7bb0dd2208c323496590621ea24b1c6e906c225863f4852a8b5f16c42d7802292bf0a2c12d495d8b26256e13d866892b3009c36988330df9255e37e802692ab199c4a9c6e11075254640a88451045253e446894d8456192a4a4c9491285252e10f888c9293251407d8947911a08a442949458432083c4a1c88d043e21ba4a0c0870045) (q (ReplayFast.packedGroup 6 0x1c963b88724804f1f3401347a58f9a1e9237ac8050de91b6e40286da8db3201436c46f990421be236bc8210dad1c8641087208e0f208438346ed90421bb2380c8330e011f1641987fe8f4320cc3d0473b90661cea38fc8330e3d1da641887688e7320c439c472790621c9a3a1c8290e851f0e41c8816863720e418d478190721f1a3b0c8390ec11c6e422871a8eff21143e247658efe1d923a8c7d90f951d3e3ec87c282f720440bd40cb9022032a321c81f0c851d3640e86428e872064321471b902a190a381c81b0c850c6e3c0831a83e71d440f947018e9a07ca37cc74f03e505ee3a1817a81971c6c06540278e06009a37ac701004d006e37c801a8de71bcc00d46db8dea006a001c6db00051b6636c80028daf1b5c0014b4d8b262d32581c22516052b6635b8ad89947173c5504a358a9e28d2633c17f18cd31663598c6a8e0b08c438249c9845e31620b5c16b1391305e1e58c169943153c3304c9f81de03dc0b24c9d815e08741764c9b812e128c01082b499330a44567830e992f2e443404c958b4e19e2649c40507ee18f2648c63707f218fa647c3b3080d1fee40887fa8fef323c325475790521d5a37ec8390fed1bc664185e7004e1bf441986f10cce16442c7801a991f20dc4124c8d8142096a567cacf0cf1322e2d485ab004532260ae8258990f060c0b24c85814e1362641c2830cd5320601b828304011bde00d87cd0ded31fe2598c7d886e115263dc5830cd131e6278863e98ef18dc1ea863c9727105c5c98b1a98eb02741864c45988a1862639cb5d18e32ae45d44c6f816e0c2a551caa3004d1e263e6878892ff073c00d897f0e8d31b600d833d0de61e1e41087868f0b20cc3c24c6b852219e2634c58111dd319e067810498cb034c12c4c6389ee13ec0b2825898c32e4430d4837907220dc3344c5f82fe096262ec5e10cfd259620d8965004d316e0b0825898b303ec3824c57837e3156083813a98a7026404280ba98a302d403680a4989f27ec3234c4d88120e42404c54f0cb91fa640487e8989710dc4734c498d8210a431e4c478c3631163348a8d945e202a2e1c5b7151917062e080210b851bee0e780270df61d123c6c8310f19310e3408c41857622322e2c01f003a171216bc4a710f10b5616b802905a930fe41d87d30cd630f604084d298771fbc3404c39836a059261bc499092e008a61ac493092a008a619c4a916dd30c625584d7185f0f8422a4c2d882e173c2c186189857084c1078093009530a6459826b1191309e1ea842a97a30a845e84c258aaa2d6240bc8170c85308e53183789843180460fc2cf0d2526562198994983b151c2924c1b83da222a4e5c339139614344cb881a9833038c60c8b7e8df720c437d4c19940e07fa60bc31f077130562958aa70a192dc63218b7108a9304e34c869105921b32401c831100530460f681fe981f0ce41bb8a0d088130362cb850e98172c5c4244843809e134a3d9c849108620a442287b30f9e30262698c07809e2d42602c69b0d21300e1388c01907619ba5ffc6a30cb52ff641b88390fa22daa5fdc1070a5d2fe60e6862097ef105c1b0852b0fd221143c98bf5801e0dea5f9c73517e300ec5f7c83f14322d425f6c59306722fae3338a7d08812fa641487b2969b2d3433347e190521f82386c8290e191fbe3f7884a97cf1a9c32f4be58d7a29925f1c57b08f12f86068850697bf164c53d8b970ccd1e5e414879697bb15ec1304bdb8b262c425e1c83917852f6605784d897af1a742fc869097ab26743e04bd3940219fa5e8c29705a51de64078778979f02bc1764bcd815e0bba5e5cb750cfd2f262c98afa978f098c5194bc58b9a1a0236fc6df0e69209e414882712992f0e41b8666978310dc583480f9022203a5dfc41706ed2ef63238abf08812eee2548bb9958a19fa507c843108a1f3c5b547b78f6e283c1004bb785761a025dac5810a1d2ece2eb8361155e19fa37fc6ff004d27f61b089fd0c8d2ec632c830c975f0d845d6c4550f821fbe40887ef0a552eae2d98b5294e329c42694a6d94da19423ebc7d90fad2ea62c1866696ab001c0378b54974f26f42b64ba58b2614325d1c0d70a1d2e6e5cd84d29743098c3354b9f84e219aa36fc8370dbe20944a64b9d8afe2bea5cdcaab0f9d2e66324859312a92e5e4e98834972b21043ae81fe972718645c8c843101321144044b8f957219aa5c6cab90cfd296e52d883a9717134c3358b89945e1f425c3c5cf0a552e1602d846c970715fc33c4b81808a0852170c2e109a52dfe071850e96fb15fc28649e393c6009a5bdcb7714da191a5bcc03b04052dde20b84d096eb21243f6c8290fd92c0e01d87bb96061932374c361082e11543dd86e90f9e13425b9c005000e141a5b8c7bd1072205a3d8c7b10dbe1f44269499388620d8419c8455132611025b7c22b16db02bc32584d314db29b44134aad955a2d425b5c0af09a52da65a88a2194421ec25b3c1cd0c352d962e6863896c710c42204b61882e2d7e25384d096bb174433f4a998b02174454c850e96b717343484b5984661972368c6d10df6009a5abcacb0a1d254632189510c992a6e0578a9a8fbf192c41286df0fbe143a5aac3b908f12d4e34e867896a310c4221477d96220ce450a46e78dce1df25a7c5e10a552d3641d86e18dc21f842874b4b8862110c53e866e9693) (ReplayFast.packedGroup 6 0x36926d4c5d7118d36960f68683057623146d285ad0b66369e4648b5d1195369633c8263007608043ad8a190fae2c4c22384d309a235ac05583c30ddd368e2458add15b216bc6d0c91b0ba224626cfc8c90ba2232a6cec4ad1b31366e19c84469b3333cc33f4d9795ba225a6cac61b0c32070c65f4715895a1c526c9c03b193a29a410047158e2a364c686cd0d10ad364e56c88670ba2364a38ac67f108e1d84424875703da1c541368d95007608126cac26d03da03940b6886104962b7415d88568e2b19fc4248be90e2a364601e8b50953310c43a147158e2a364410e885715ba2b6443088671532364e67f88649b231c5433f884b101e21240f68d91043a215a38ac67f10921d5c66987151822098c132867910ae122c2d78a5f15ba21944338a9910c1334e0f6826f0e7f00f410047159096203c423876110921f840f684671b22215c15d826519a6093412580250186018438a87170e421cfc36d80e9166a054a6c8cadd15b2218443380dd1b061bbc6b5874299a7213c37388470ec207b415d8265049a092c1758061032a334a04ec09d0615363e100807b049936362b683c10ae9362e389873b02a63626030824e9b0f1cec4ab4d85801e0df26c1c595082a186268fc5e91a3d360607189dd182135fe07185149af3336c4508d791afb121447b4d79890a216c2568d789af706845274d799af223ac56e88bf1a1b0aec1328d0d0d0535e60718a4b117e2b644788a9911de33fe244848b19fd35de2d786789aeb17a43404d738446354e0f68d529ae3080c21f8510966f036406f8b369adf10cc0f6822100762c4c3d787b90efe1d742368243040135b61108a11807628445894d6b886a25e26b4c8c50a72231a6b3cb7710b1292615d82291491359633c84990b5d358e2d1801b10010dd61ba84d081972094065882a9ac310ec3e140cb933a07b43e1843b1a0214b42f286ff0dae053c06c80ca9abf1b443c14bd397a619226aec41109a1356e053830a9ab316cc31a4d5790d234c449a4d55839a0baa6a9c26d1aa3037c0ff4d4f825604a406081128f1b1e343c14d4d839a1f626a5c43b12b134f60e6861e9a5f24b420b88dc99d314e42a38d2f082e249266dcce919b634f26a4c84914b22d0255ecabd1045351e3eb84d09a8b10c46934d3d9a7a22240f688f71a8710c46734d418e361eba69fc5d714e62dda69ec86f112607b427b8cc5086e34e4691889a9a77025c24e4d3989ea2262683c45f0cb5336e6748cdb1a0e228269bc6e7109d341e68388a29a6b102c4c14d3395561f3c5bb4d0790de341c44a4d31839a086c1754d2f8a72153446d4d07998a224c68388529a4717843e18d17908e19fa683cd11086e07b45b887c30e361d3442387530ea21a0c33f8d0701ae13d46918d171a5e175c4968d03119534be4638d031245345e2d98d17183a0d841a684f711b9348e5ae85e1124a345e27a8aef118d336e68b8905110e24ec66d886a9a2f348c444887b110a21e46978873199e345a697cd0311022bbc44185d1177534b64248a59161d34ae2c389809a4707b4691886910ba34a621b8d278f862bda691c1ed1a461f0c692c4371125348e4128d1b113d33a667488969a430aec684c265193933a611f8d0919d1347e28789570b16260268ec2bf1305346e11186489a3320444cf8acc9a2f192415d8ab3104534266628d091125345629d865c9a13342444a417b81c2099c0e3814b02f5344e36b873d02a53426437843703da3424436886b0f86211c34182bb10ae340c4328aef16ba219a688c2bb04ca343e53b8d0d909e1b9c64e4d099a1207b421b87c3108e342e34188a29a1307b421b871b0e9a1f3c3a9875101c607b421b846d09a6090c02782049a0f11b41218221182134162a0865a9a07126424b8cff8b5e287433c4ce999d233fc4384d01821a042c4ac4cff983622a4455843319cd33f6218895099b710dc66d4cfb83da254267cc33f19ef000c3c54ce9912221bc2188ce899eb338c4234cf383da33c62188cea99df01e402f417b8b1a05ea676c58d0f9533ae3e1884699d307b4673c74d14322c52672ca0b16291e461f3836700061e42671c1ed0f85338619d844099bf0ea466ec6d70f45336e0f6822312a1336647484a711cd335e21b8cd58c8e07b43e1882494970aec525881099a71c4c4ab4cd192ae1e841d44ccf999e08a410f8850999f215c1118872999b212452c8ccb8c923326429822310dd20461328810998b3314663c4ad096623e2662c915094e241a661c1570af93306488893509a613440558cbf882a103c4c14cbd808e0a7c1084cbb845a214a65cc89b0b12225a65bc22d001e04aa65ac09d017532ce05784d4996310041b84caf911632b6620868299333264655c9330b122482654c89d16ba226a653c933127224ac652c5cf0ad53266286892097eb16242864831906224b42c4891a95d3105c5fa49b186860e42422c9b1121920e6068820e9067089c42948318b06164c48c4829912e206c4374821812a113a40cc0051031207e5cf86670b2621f240ec2710b26206c53f86688f9b033c3e6481b81c6275240cc045102f084c108818b0201205622d85410cc120460f6821b01c607fa402c45b0fff153433047d9815e089c17847cd82fe03fa3e5c0e10a1d1f1e35b8c988ee31ae4574401b8ee2006a001c7710005))) (q (ReplayFast.packedGroup 6 0x31046fa47638872115206fc4ad1a1a037c02a87630d7a37946ed8683057e07b41108df31bd21d5c6a98cbf1bfb2e7c5c484d09bcb07b41108df3120237f45cf82bf107620d441f87570efe27fc3eb89d51aa603646ff4d4795561e4a3b1cd0d1bb6119c06f80550d7a343433f8683113a2d742ee8e010442275406c8d5304e207b415f8df31af632fc6c58d470ec5377610e8ddc9a1b12b46f2805501be21ac3598d0c9bcb037c02a8de51c0e2282707c43108a9381e35986af1c0d38362e88d8b12ad381e0f682211c1a383c424884d109e1d5c3eb86e7164a348445f84ad007608843ab8be90406381c5894e0f988229da706c8f111960aec6ee4de5956637944504e0b84422c946a989809a6309946984e0985761a0a6f2c05501be1acc6f2884f0dce34844464e0387ea10ba6f2c2210d5e1acc62086830d02294425488c1120234846b785df0eee1bd43ab8717164a0182559c4851141037e06f8de510d20884488886903da2acc4818dfd173e0afc41d8835107e1d5c3bf89ff0fae380c4ea4de5844a37ac06f4ab39bca2aca703cb37082a1342696cd1b1275037e06f8d2d113d037e06f88948827104c2c2861881bf037c44f4e05801e0de206fc0df1141363e050803281bf037c4294cd7964210e43e140df895a037c2428683057601546c78cd711821adc4804dcf904a07b46d7c4370f85363e1118b0f104a1d54592882d0fae363c34182bf1b9d36760438031009135be0f68265193a09343b0877481bf037c42f891111d2330601d8d1b104a282c5a8432f83da367206fc05519820cbc06f885d10d2216c0a4c4331605037e34182bb057e08840a486831ade037a197c4a910ba239c19789029adb1cec0a9432f895e0cbc15f8dae9983119c0f68055095a1a0c15f82bb198221ac434885b10ae0894587803b0d6e209441688670eaa1f5c669820109a209b465f4cc18d060aec15f822101be052647a88f3117e2c3c6c786b7104a20b447887550fae2c946e740df84421a0c15d82bf0cfe07b4702893b119a1adc49a85dd1af61c4c660826d01be354c6b687531b761d7c0a4824f002e0182660c221007633043e98be90eae370406c82029c0b2c3c197882d0fae368a592c1ed04de2c926eec1ed1b7d36be01d822103da2c3c41287551b5e080a197c03b044207b45878d8f104a282c3aa820301b20cba4cfc2230c96267c6694d8f844637726bdc2bf12ad2f3e2cf87ca80ab015443748438d060afc335866709a2368c13983c513050e7e1e4842a873b09ac5e7405580aa228a089c39d08d501e65b588d080ab0e7c03c81131086217c42e84a9173e20fc3eb805509a5210e1108113873e07b403c82710226217c42e84a9173e20ec41f87570fae210c1004113912a01e40898dfd1b1e35ec6fa4113822638063ae8841173d044e15f81ed04e230446a980d902262e7c41a883f0efe27fc3eb8e009c07354c06c8e019be637fe2548da309a2255c4c08b21077a10ec2354dfd895237d21cfc39f114537ee1bd836109ea24aa6fcc40b06ba0dea6fbc4ab12ad0e7e1cf889493bb2774100439f80f20e7c5594df59bb61a0a6c7c1ed04e2363a559cab3173d363e641883b106a1d5c3af8d8e9be7320c53f8c809af712bc0f68271173e20d43af89ff049a092c6bd86809be3088c6f5439f873e214a6f7c83f0fae134a6f6c05106f537ae6ea864a873f01e41108de4822737a413881ed0eae08046408c1101b2354c3998b9f107a20d441f87fb0ebe27fc3eb839f0cfe0aec15f81ed04e2368c26984d1004e255c02b8cbf0e5a1d2c0898d8a873f0afc0f68271095e19f437f89570dae26046c5839f0b1e15aa6f4c83b173d37965cf883b0eae20fc3eb883513fe1d7c3998de49bcf0d342924de583da32041388c1101b207b41008d5308ce0aec15f81ed04e2368c01389570e5a1d2c6c584ad09a619fc5ae8057022717840e981130251378e6088d5301b225c26f0cd530db6377e38b80609bbb27746b94ddb9ba6211a559cab3106937664ce8702948f12dc5234aaf896e2abc5484dd797e22e7a6eac8251ba728bc5cf4dd1973e20ec3ab81ed04e226226d1c4af1b4501e603c886e9b9f32fc2684dcd8dde0ccc4bc4dcb910217444414dc9807201626e3c40909a1371656d86788da7255c6dd86d308810cbe3688957065e36ec3dd432f80721bbc1978b2099b71e844ab471587de115203cccdb0e2a244c03c848511d101e648a885f03da119c6e288c304ca086c03c8988949f178448640798436099415d81ed0ea61d543af89ff0eea093412586810d060bb40d083f100f2293a6e2c1ed15ba24240718ad50afe143c3ee84310e35370e48785d112191c5638a88a09b832c4c6ddc435164135e63ac899713a11c566bc8cdb0e2a21b41108dba9b7f09946c94dbb90da07b4218803b1b7623441328db69b7b1b440e386ee9b772b744908db981c628ec1014db78f6e2d426dac64b104a1d545bc4db3833606940924daf8c96208c4ff8683095e1a04412875519a61d8406c81ed1b5e10d43e14daf8db21b5c38b86ff00c236ba6d8cadd123936be0d082509b5b1b4437f86ef0dae0cbe21a832f0881368e53384d09b3b09346bd824a8e2b1c5411087151b3a368c38a81ed1b5710c46b64da5867214526d1c0e31b4a368c56a4da599e6037c06c80e3095a) (q (ReplayFast.packedGroup 6 0x360466b88f5117e23ac2d982a50d6a30d40f0830b09da18ec2e68bd299af0154247822303da192441288230eaa2aac4ff81ff0cfe036423d8cd7120934360f0863a99af10dc22a8cd707de35ea3e4cd1b0f92090c686843708d9343615d8d0d11ea22fc56c88e69a1b123c23d8904957b044c429415382a6092a0d0ca5112ad05b601d89dc82a7030c0b681528227068402a8d0d0226224423d89898966224a229c4530e35044e6fa889d04420afc13881ed173e20ec41a87570ebe1dfc4ff89d50402354c33f8b5d01b217744ab873b02a6093c03d89811b162c846a5811280c31c440304773906a1dfc23546c588622af2234c765108106860d08852882708744c441a18d8a07b402a841308d21dcc49b88cf0576099410d81a08ee7389423f81ed096e12cc46082bb04ca086c6aa87770eea1dcc3ab876113fe30441008d53049a36c434080d900f63832234c469114138ee1bf831d06a511a6234889c9b2f1f7412089bb138111a635f81ed1b2e225c70c8e23113617442c08bb508d21f7270cc47f1125365e35f84b30a12365c449441388262274446821b1c3138e63f68aa088271b1402a889d08262282509c3391425104e2098e39195221243f08e391136225c5dac0e3176938e635f8e22882738ec65488491096104c3f68e3b1c72226c2e88e0b911e34b6550889888271afc29c865d0432196c22c880f1c7638e416e84cd1136174444784130eae1c34448803b164a382c69689869c771afc7134e398d7e11746828e2f112e038c7118e3110921f842878581113538c633f8b5d0bae248a362c6c510a5388e24a8e38834306846aa4e2184821a0270fc9970e05386e40786189b630afc51cc5df0d0116f62de8a389b570ce45974d5781c62742696c7190161292619a83768d8b01543628e23149224dc4678d2d0576295c6aa4a499aae388c52489351c322332524ce2314923864324882313fe386c33f46c58d8a07b47108e1f127612cc48184851b6223cc0718daa9c3f01541118649104a282c70f8e3100a938e66bb8e37854630d2718c4b3198238c271ac64919ca2092719c5d10d0138c6247847f11cd38be24a87709c5b04ac093819703a53896259847f120138867108e25114138ae20c8e2980361eb26bfc33b0b2a35fa713c9ed054b0a943b84e2580aa3894713867f10922fa42478b1511e5389e2e885d7125e13f44934e2584421924412882313fe19fc5ae85d7091e07b471484310f85388649a8e21126d346e52c8d1a9c4338844128d1a9c4307b43e18431086e23c424289009c330aec6aa8d370d05292652488ca8d8b015470c8e211aae1b12711c223043623326abce2303da08847128e270c9223346ab82650341389e41189ff0d0217442eb84b31c4d35561328d549c4f11fc7134e2991de13f44764e2791fe13f447e4e2584420aec4668649104a282c15d84b311822c5424288be9c4724d411188cb04ca07b432488250eaa29fc24788f09c431ae469688251416387e2598905162a11ec47a4e199c321a0c424884f14b21b9c69686b91a36355e46682651aad386615d8e191092296469686b9119a387666786489c330aec33f8e191196386e5ae85d7119213f44634e198d72228270bc53b0cc1385670886ef1c2716643334e1184ea19aa703c7d3187e35743774e0184e637fe2cd86689bf7134c603cbe9180d37ce5f48de38fae30226f0cb890ccd373e0cd81a5025135be13986689a8f16443344c8180a604a25e6c22717991f662cb861a8877042c29643cb857629da06fc31f07960d4a02ac86f00aa037c436843b044221b43ec8921133f380440d47d99c0221b413881ed1a8e267c4368df1127a09c40f68201006a1f6447289151b9e234425384ab190202bc6b78411173e2e2426c4d6f9c1637844ab82b91add373e6f8893d04e207b410080350fb2239448a86bd1272105c0078b9f10761e5c6fd499f90da267c46889151adb02bc6f78b9e933f37c449e86bd127237c449e827103da080401a87d911ca245420b8dfc8fb3116c1a6844e8877037c02a893f133e245443686b311a21abc49c81cd04ca1f6443686b311a209940f68915087635b46a3ca7f11ed241e1b08376887721b435988d10d5e24e40e682650fb210ec47b886d0d66234413281ed14fd10ee43686b311a21abc49c81cd04ca10ec3ecc7550eea1f6221dc86d0d6623443578939039a086c1328485120e10ec0568ddb05e21b9c3ed443b8436354c0e682650876329c3e7877309a20bac20784150572260a653c1ed0e3510ee10d8265039a10ec6f1841509a21f6c37387d8966f351c1bb499f81be21b40f6893d0446373c47b8d1b104a1d544cf892101c62de24cfc0df127e21b449e8dcf1a3620943aa88f703da01544cf86b711a2099453f499f81be373c436893d1a36209437e8755141623dc4cf81ed10da37cc2b3803b0446080c65387bb088e0f1c59b4df389ee24ca6f4c415078e1862653c203088e110c59b83bf09ea329a6f2c43308810d661ac87629bb702b42694dcf81be21b449e82230c92373c49f8485120d35b62428cc49a1b09c40f68e0114fd037e06f889483431ddc3ba87730eae1d844ff8d531822092c528868101b206844ab85d11ad9037e06f885294ff08844c447ef94fe080206fcd0d01be12b46ed435f8bd60d7c3f78a909bb7) (ReplayFast.packedGroup 6 0x3df619c8df09ef71f5c5bb4f7986420d4a1ecc431175d070e19083d8825310dc6758ee08213070c08481288db327fc52241f38db207ca7bbc3971c960e627bac0270e5a04427b9c26b11153dc60f186369edf0a5c12c4f6d8b0215aa7b5c00700953da61078f6785260a540114f65895a19fc22a83ef06cd28e60cc8a389413150c5044f6393a62aac4b084550bd610e47374f618466004a7afc45f1ebb004c1c94f5b84623d6658a886e9eaf073432789f70c353d5627b84fd112e2aec44c4f5387b6025c0114f518f0211ac136868307d601ec0d386f50dfe1c5c36b805f03e21f0a7a7c4a90c8e208c4168bbb177a27fc3eb833b06721a0c6d184d1034e25927a6c495186a297c7a5c2990cf12cfe2ce8b3e9e93345444c476984e20a0416087690ddd102e6ae84d109a6102c04089829e8f0b3434a4f458d423d0e3058f4185961a4a79fc6a7146d295e52b864a9e7b1a04528819b12ad3cee5178b008b43006c40085a09e7319244d08b2e9e6f00f46ed8a9316a13cd620a8f169e67173c4404f318396260a3b1c3130ec5370601d80af1e1e01646e086eb00213cbe7348b5087b30f641a94e1b9c3620aa796c5cf175d3cae259867e9e531acc6814f27958a1a0a792c17f02c53c8e046830a9e43024405d4f1f811601ca78ec3e312ad2f360e68bcc9e37084410a823302013c662ac845e9e2f12b4268496f86760ccc4b74f1581c23c4c6d98f149e27143c3e58f129e2b34044ab812502e626026d9c10d1b6614b2711c6b91c4503860708f1381b625c2788c431088a038c7878333040e3a1c28786d702f21bca787c0dd03de080a786c5531df53c2e22e8d04957f2afc2224f098862355e01d8d569e0f15543314f0594b6199a781c55513b53c0634e86929dff12cc5ae4efd8d6e19e26abc339142a355a77dc45d0cb509de13b80e5040d3be61b08c85886e129c22a4aa388123212161caa305853bde1b083391c093bd672884549de70a0c01b82069de317843404eef865a1442776c2b719393bae13b8ee9838a32fa773cbf116013b96754864116253b8e22c86a50cbd3b8625986829dbf1a7434a4edd8d66197276dc60509861a6276cc6990c4a1a5276bc03b1d1d3b560e6827b188d3b4e51787749da310e44ac4ecf86c63402764c1a31d913b3606380c103fd3b2e4b681109d93065c1754ec787c21072762c32b12e13b0e14b82149d831aec5354d5184ee354275fc27703fe3af60b782ea9d77098c12d4eb98d360ad275bc3ed0a553ad60dd82d89d67057c16782608e7f09e439f4eb18c9a295c1764eaf896e0d7422a4ead8a861982755c3330dad3aa613d803b04021d5c753c83b16013a962aa82369d4700ec6db4ea18cbe196c2a782369af300ec6bc4e9f81c62d3274ec6bd0aa6198a74dc7ef0cd13a662f386d09d2f16743334dff850237fa74ac46d056e016c12d4287850e1d9e36d87669d270c541d342858db61d9c1424e91851609620b6c22502d93a3e21984429d1b1a7c3484e8b87862d8a744ce8705da01fc5a84e8781062d42742c4bb0d293a0e072827703fd3a0620d80ab09b139fe61f89829cfb088c07187de8143028c050825c9cf71afc5324e799ad61c740734d7981c635e410146e988621ba2701c3951c060e6273bc0af0f622c5273ac27b09b22e243384e7385921a9c34a4e719bc22dda737cd010a5d39b604f84789cd715643304e6981ca0374733c03d1b9b0cec6e64e658e3620d2731c2bb1bb9398605384d29cbf027c1694e5d895a32ba72dc59f1cb309f43384e5781ca143a72ac01f003a17225eacbd50a5d394e2a983989ca30d8c1b289589c9f0a9c15480228f6f10c401d87b70889393621483969c970c741b84e498b9a18da723c25b03020982722c61913ee19220cec19d018a0542721c25b04be06cc6434e4181c61b8271fcb671c7b29844054e1f9c3e2ed2713c27f01520bc2712c5930ccd1a163428b9116cd38361df833c9beb387c2864d8b83de1d0a6aac2810b3e19a25efc1ef0f852aee5ef859315762f0c4054abb8bae2aec33f83ed06c21a046aa85930c321b443d48d8b1be314346dcc997107a199a6c5c3ed078612b420c4abb8b262aea6c0c98119ad35562eb85930346066453c8d538fd2186a6a5c4ff1a3714040054cd787da255a660c27b043a1d5c3f0820703fe00dc0f7850f0a2216742cf832d12e1032e065889e942712d454840cb9be2032a3e4c2231b011dc60ed802e854b20d45cf40cb957a015406588a103da0a94131877114fe10c451d477191222bbc62042a5857607b4660877108ba1f2445e8221007610c415288c501c6284a3e4c2b70d761f223b8cc410d7629ac0f6889915b2388c449889b08661dc2660c48f11212a0625a867e920712dc54847c989d60c2c0f08c3481970aec55e81ed00aa032c660893b119a38dc01d822115b2240c21982a51b7224723b8c4b31a450a9635a8a8084db10cc23640cb85762af4065893b11e62bbc46640cb85762af402a8223054a1f2447a88bf092a297c0658d810ee223aa065c8f50446098c137826d019623ac0718649104a298423f8cd711cd032e35a82bb117e088c15b8e2715ba23bc47384b5186a078418584ed0c7e14dc32480cb11d91f2624787c899af12d468e850f078e14423e4c47b09662412152c22305760adc55e80550f92)))) (q (q (ReplayFast.packedGroup 6 0xa7e14f80ba94af295c5e64ec786f23b1c1be41e9828605040c281e8a1c323644718b3911b927be116800f13dd437e0c281e6a1bb0fd41b64a7394e6135286dc43116e12ebe1ed86b3175e0c2c04880231d33060c12c4baf87b60624011808b04b5292611a830706120774048802285cf17a474c42e39d162922170c5e1175d0b7e25682e30cd60b7c3268823105a27fc3eb82e114ed0b7e25682df05ce29c453b42e3895a20ec41a883f14b227fc3eb864d14ee0b8c26946338c6618ac0c84eb1845602bc7584a6985d629a40ff50d98532322286bc22b1119435611588c8a18b2bb486290d0a1a7116c2a98bfea1a319e4867c4971c9d281e5da8a07103543361188ee2a197150476e50c98bc22f2c5a150c781de083a862c5b91c9d28ee51d8810a18720944118a2f13fe36c470a85dd1501385670086d11c2943062ff802ea17f004c1c850bd814612fc80f50bb8c161a4a85cc25f013e01ca85bc28f051a008a85ac299186d42ce11e820e9e9b1ad47a650b186c22dc27d2c1791f493af60ba8ebca15f01cc011809f0532056412c50ad8d261a540da8405005d421612b9084a15717d42fb802ea15305e41424f1f84be096404f8f1ea14f14f42fd90a586d614d2851c5a70af932b641a89ff05ba32b445150a1890e120c011509f8316041284ec4ff0015426e7278679031a085284cc4c5005d3546590898103de354284bc5891ef910b627983d3085942564f98ee0a127025c1584f9389a2376c7c950918a823d72847ca8d0c314236323889e991b028c646448d891a1244011508b8d0e2dd429647d983961f62843d0870af942262f9857d0d26421e28290858366058a841c893210312242458e4f1aed41fe04a8210a0fb1acc67f507b933a212c2eb8b1a9e0f08d435e8f06a0f3120401150778c161a627a7cbbb0866175c7a750758b062202839c33906ed41c6033825ea0df1784440472781ce0444393871ca0db2094517827f0ce141ae230838e88df017c23750698bfe1a42833c5570c7d4196166901ea0c7025401950618afe102431a4fd5895a264c2188849108e21345f487bf145e1f5c5b18b5108aa199c3358f170676020c1b2859f1f25378631e8637081215fc6f084d0826f3f5409b8012a0bf02d4017505d9576220a82dc63702fa079282ccbb715723ec282bc83b17d22d8a82ac06b0065414e19c8c14a0a31004264504f971a2c120cacb05107a1fec4e0880f10761f842c48df10a1e186430d83330186103c0ca8958a09b039c4bc871ca097062c12c50498bc23052823cfb1208b2ae4704504393fe41063bf86830cfe11ac0d383eb15e540fe0268032863b154c214845d1d3a08d40098e53072e0c74570503d86723dfa81dc43115e940e61e683b8a06f10c443b5035886239943335033915e038c42a48299052214a818c21b10a540be23c808b00e140b600e84a2a05722d42c988ae977f0ce45df4f3391063ccc43f49738f2e0dda21ac43501ba25ca814c3c908f2022c1e984a287930fcc1e4842ea04f0abc23c808b07ae128a3d8c0af0f622c4a812c6050d21408e3038692966f10c41b08339082e2cdc58350218376183280fc2cb005d40760d68142a0371a943484e0d9c1a22323b4c27b0ed1032e0fa80ca822704740894d79844235e272ec2dd1cb92af633d8abc96db08a45b6449f8b1a395a24dc49b003e127a3b4c2830ed1032e08e80ca822719ec0894ea98b26311a55ec1f51579383610e8ea89aa3086c6a8479186321e4228dc3151c19070e28d81c29e4b033c79250199466194280bc3630a5540561b08e04a0271f144ab50118cd605e4205405380a6135a807ca0b16c540364ce8aa09f13105c2e78f88a01720345fc500988622c0a803c4af148937ce41d8df3107d40162a389e4a00700d45a8500184e23a6a7ffc4af15213ff613886689ff703ec7fcc22f041d3fde29c86608ecf033c08042898ece0a227fac0d7088e00d410b4ff384f639046004ff194c214320e8c2ed05e206640e84fef8be61aac7f6c2c90d253fae2ec86fb8df6188267bccf706793fa623083909fcf00241aa4fe5867237c27f1c0c10a1d3f862c0861a9fbf16045ab4fdd8ede0b027edc5ed0d02068c2964fd9865214325e3cbc70c8d1e263c4874a97f71fb45fd4fd794ca01226fdc4ad1bf5089e0078227015e073420b84d70fa61f543998797101e04ac6c2850b16893f567298e4b072d05ce0b9817905e13f4e1e284d89dcb08747724fd18b122ce42878fcf84c6035c1074fcd845219227e5c5970ddd325e2e88c9716cd3f260d289569f8f10dc2598b069f8b17347e1c2b70d013f062188bbc9f7f09fc3354335866a1102798c1c51e613ef62cd81cb0c353eee29c865c9f730d847b187928e2b0fc438a4a47955627fc5234fb781ea0852554c00f044e2aa27dac05f062a11ba7d9ca7d1d1d3ec613586689f5f012c10a4fad87c60fc430c4fab839a0bc27d4c3391f453e9e19283709f4b05cc1754fa38c8e26842884fa1989e328a7cfc06f04bd3e762c4850e9f3709c41004f99945e320a7cbc27b04013e5603f8f939c52106a7c8c7ab083537c62c98df097d7160c5f54f899f1218627c7c45b00993e3619083549f17046c09f4f89901a1fb46514f87985a202c7c2ca2f17513e0e20b83390c3238f42864f8196ea1a027bfc3611829) (q (ReplayFast.packedGroup 6 0xb3401751ed8116469c23c51eb800e0ed48d951e98d662b728f3c86d14fe22228f2c647104627fc34188e5122a2dec49c51d78c8e20944158a2f133a475c8c8d1e12322199a8f1c43111e9477647791dd11ed47865cf91df91062ea44404d4196c607b46a051dd9de223b28edc095012e08528dec02b2379476635382d2a28f451c44151d79262238c4948ca3126d47460dd8690a36f0bdc17c84f2a2d31a8456e4a2194422d8a52bc22b14ad0b5643782711151037e16a80df08e2468405182db0146263a06fc2d501be46dc226834322d2474404f91d58a0a46028e8c50523a1474e02a88af116e36147d151d1a3a20b6a8b4c2d501be46dc1a1844d070e0f5c71d91d3059a0b2c4c29168a3a714148e9809f2301474e16991d1a342473e0058475006546fe34881bb05a6027c2bc84789d6346fc45c8913119e24ec44382651d6146fe8df88ad114a22dc43891c784f63ac28dfd1b50cd628bc87f51b584e209ac43951818066002a8b4cc8f005d40ce667883311990c7e45787351189037e1eb80de85ab46fc23d831f05aa028c81950eb837643aa88ac8490fda44e216ac31f05aa471416d40df81be46d41a942d5805a305c8da82d494cb1af468642d5a37e11ec016918107ae112418f90a1090a0ca41a991150aa615642a082d522d229948a5516985aa06b40d982f305f206448a580f11032002a88ac1b303760b5415b91cd0a7a3434545889705e645a4319431fa37e121423d831f01461a3434784c3230200bc0d6863b065222848ad8667222a20ea8e1cacb0a190c7e8e18007063e46ca8e1d1bf238a4284242848707ae0ca41a983872386471c8e7854105a61a9c34883ff08f22dcc03851cf85a647248e6d1c123972bdc8d7d15b235d472635585ff1a19471e01791c58056027c60b8478a38746fc242848708f600b401481bb0596305c23c80710d222dcc2a0853d0d99470648e893b1be224d28dfc3d71f1946f601682daa37723ac7e0891ca3731f944cb8a191056191c5b188f2a36f0abc57091b5800e46ce8d68478a363199c41d88350fc227fc64c850d225e1a028d7ca61145e199c8a451ad8116027c03851ab9ece08528d4c343001518462a985410c21469e1d9802ea34b247449e916d927645b449351a39092342a8d0c1bb1986421a5bacb751de1467e0e685cf0b06354a410c8b7125e24ec49a8821110946764e68b80a02b237443290151245466e451886f157a222a126c1ed049946668cc893e85c310c41705199926624f457e8938a32f09c40f6816c9b97372c44451959162175c45a5193927a24bc47089271de20d845ba8b4ea32322cc2c188b4a31f24cc2c18938a31b22f44638ca31195462e02a88baa313232477888c6a2e300b41695033a2e20b6a6c2d03310e1298e5318d8493432a2c8b589a0a0df41bc43f4e399c7221228c3c5890fed4616022800aa30724c42f08928a3030e1c1e8842aa2ff12e40174103820606428bec06f0015252e4a5889ea2f724cc49c8c99125623943ee89d3194545e649088f711ca24fc7f28938a2ef24844998b2f1271453e018914ea2eb20c43345173805245c601684c8a2df254c7d8516d957624d28b5cac522ad326664c893ea2d3035c7d142b1803e00841585167918a09ec43e51658caa20e276ac8a51daa21528a2c88d1116226c429826b2289458e471893112523e8449b5161839a23128adc83122b6247a8afc669115e09c443e515d85a200ba8adc9310b0224da8acc94f113d455e3418681223e175c890515580aa222a8a9c86d127e248449588bb1266234449c81cd0b9e09ac75451518d8218ea545ca8b1279452e8a58055117622bc4588abb1169453e0438070a29b21fc43d8889110641ec8a3514b80aa22e2591c92b164623928a4c91f126e2cbc49847e98fd230b28a3c87f1102328c43a5145839a173c2c18c46957f2afc3235143916a232c4418ddd121d45062188890a27f10c4478513d80aa44ee21888a8a273246448b88d9226f0d845a751358a222fd444080e310c944ce17c82f50c7544c62c48e7c951724bc48e892712763bc45458bf4934324f449f864713423262897c9190bc2245a896c93d177a23da895c647124d44a60f286c70c75402649388ed201221fa863c233218d4476471911d126d449e119820ea09320c449c8925125a246c88c9048a247447c8919125927e12b448951239146448455d9106a24312b4485511f927212b44874d379a6e2f3288ec93f1262244c494907b1945446e881884aa23324941b088dea22f2a2c5a451158fc2444e2868896a223191c5008b48a21f12b4488510d90ce246c49a8e7d1105442e2e88b92a21324c47ef891ea20f12b448451058dce1f9a881c80f2203223c44e889b113230b444a50ff904a423287ec38507a20d4287dc57f0ccd41c67b39070a1f30d8421883770f361d324fdc52d13f6192287bc10d0bca14b287ac33914c2282c59a843593a2111c21a8440a1e70a9c2dd867894b7087c52d895c80bb01744b850f18d3a4312234cbb50b0238fa126c2711ffa11a412650ef8e22017a780c6011e0120861388c7a8093113c41080489d1b12fc74650a58c124292876ccb5061543ae0d6863a9373101405189b8a1d325e4195803e9b9302a46e450e78c7a18d40c481e4a1cb09ac2c190e3839a311a134c269197d) (ReplayFast.packedGroup 6 0x3a163528e84a56b2e8485952b3898a130c958c60b005d41168228734a55f17b420552ad8bae2eda57fc8d71216217c57f887aa55724a455088e2a183180486052a98cd64a9e8da925d10e10dfe28b837ea5174a2c952c66b0cce30a42c192a3916a1cd4465528ba51620ea950c8b3114e22c4806c82b0bc2403294fc647104627fc94ecc43111536a67048da90cfd4a6e5a7929986c2223a90cc90b115a48644614aff84462bfa94bc8a7057622f294acb6311dd4a4e34192170bc249e2948c5830c354a3e01a8214a51b2124945ca59129d4a264ad8870a50f22d455e8882a50b22cc55e8880a0eb41d4441528391463104445527b916e49ec8c95281927a191c415899d164549fe33f889924fb178444d512da4e244b293dc2bb119949e645882bb118d49de41189ff24eb38ec6545273a21e24f2938c43111ed49be647867ea4db13941855233a4662edc58d88aca4d7222410f88d09b5336a4465526996362252933c9ff24ca323c45152658cfe228a931c015047204ea930c85b1a9a22fa506c41706c22d8c5068376a4bf0d84298525d84f6229292dc89f249f223c44e88991f42226a926c5f30d2d241e4478895082e241a903c695240e1a4a91dc88f160e2262483c88f120e2262910c8ed160e234a791c0931e45481e3038990a39f181c0174c17982e4884261869686ff483c1bf5161a2c22182813c823129d189611e881686ff481c1bf438791d648ec47a437f8c4a0ca4926924f204e12941bf91a50c8e20941c38a61174a323e44c85d711390e1e412882314c227fc33f8ba486ff18948e7924d249e156c813837f070e323c57084c521424956238802f24a3181c66150278c4a49349279251234a156c8138349089a428492d91a524aa24dc4948913127e175c2568bb8a4a318948e7924d249e156c1c3837f01be49428e0c8a1238249563238825145e495292dc0f7042a273c131894f24b3209451792578cd6228292ad253103e2f244575253916a2e7c4415251991e1a6430385050af211e4017806b0015493e2a291b0a49b473c31284fd0ab9457e8ad8647104a298451791490a1a457a925c0f7041d49263f0921ea48f2264922c8a12487225c920cabb113948fe55d88caa47b075c183523b91e22aec476522187fe305a8e9c1810429473e31283292399469e4128a2f23c22282312d20f0c4938ee25688948c4b48841948e3b234e0f5c570844d240e47948e9923b07ae273457090a103c2481c91080df239e1894790830aa39f0f5c57090a1089a14148e78cc30afa3c944e751a79c7648841eb8ae1089a42849038353070e469c91dd23923a9469e36390ab0c7605f40ea91a6a47301ac4ba5237999e2f4a91ac4ad17a548ce46892319636230a71dd22107ae38ec1a98387191e17cc57090a1245e13142388cc3005d48be06f8ed8a45b24a458388e2a457306c4375229921a485c53b5221a41e4882913c82514c2487a912ccbb0c91252e4a5886ea4430ca49104c99924224cc49f8c992447254c582521fa43e225a910c89f0c8e209453088971142487e65c850ca43b22bc15d88c4a43722e415d88cea43317845db521791660aec464521581c6221a907c48515c148360ed863aa417314c185520788f62b828d8c3d706a52f8618f866b160a30a2361c8b91226233c684888681bf0c8406f46118c22175c2e889228c2324942f0892c880f12e420340df8a2e2f841eb86c3238e037c15b8e3b06aa0d4c23d848521420e1c2a0815d23621414308847504be098c45088a3171e455a308c57d037618442028a95952a002a8d8c2cf05a2482a5f0c51707ae1b0c8e380df06520d541a9847b090a42842ac854122b646c45f088a10736199c41d883d0fc21fec28689191236329448b51b1a2b60adc8d7884722ae46c449f4be1859e0b240f58be10a0e05644d381910986095423c51c78a8e154c1a9516b836606b40c84a8b8b06232a4d0d1b9134223ac4788b2f11dd26868dc91bb1f8224bc59789348d870c8428b920308f6481c24283d71516479436190a1089a037c15b832906a615148b582c7051a07744d0815d032204d48b6cf21061d2e964908939174a24fa8b5c48508f60adc90791c722d645b448e51c7922a24f4468893f238e22228f2c54b0aae0d4a545d203090a11ec903844d01be0f5c15b8a8b241a148c1a691ab0ac613f48cc91e5125e238449a8911127617442c18b92a3cb332c8f28823223e27fc34085d1242712b4486520da4062a2c24283290aba13f48e6520585b2471605191c49517145c9018485240e428422680df07ae0adc19483530a7a484c14681e1241a2284545815d0a0a040a545d2051515484e1eb8353070e481c9018485089a11ec06f86c721d60b6403680a323aa4712907d0a11ece48368d5817f01e24822903c5172406037c16482d1059e4284242844d07ae0ca471d8353070e483c0c592072419484607b9210a40f155c9039211847a0842907c2d1059e46ac903920da39a482e0178c8f898618146475209a2fa097a903c5571142481c0ae85f3234f469c2be5207913e4816323882514c244d444b52038a2e2b82900c23b061d47fe44d8583113947f63fa82991b8947ee5d488caa3f3056400551f7945e47d65d4889a81bf145c06f51f3916e2e7c44251f18e6a22fa519ca330c8d3ac615b8eb0a3df))) (q (ReplayFast.packedGroup 6 0x249c470892f122249ce2f08e399c722c6a378d00d0c8e20944118a2f13fe49cc491887f224219fc2f486f0a4e7191c4118aab13fe20ac4ce92c711ba219448684ad06c2240c1ac8e6ea01317b436842e1800a01bc022933d090603f48d5423b88f607ce2a4854b047607cc170927311450b8617088f7127a22249388b0285c34024170864710462aac963890d095a4bca963c647104627fc9635273913e2264323882313fe49cc15b8ef1113549ce4af922f80de26ca896cb4f113540b6037825a95ff008481641f3847615242a5823f15fe07d4917892b11ee24f4436928111ca23448968229021633f419581f2a45f08ec2a4922f124e0b8647988e1125e49cc170522f8a96152411d8647104a28bc57f900d0cd6098c91789b2a5eb476c7d7522f800a01bc23c920f079a48ba57fd00d15fe24f444492ed91a2464e8d7864695ff464c8048aff125e49cc2f092ec95ff402470e882313fe2bfc33e85e125e94cf623c83cd1ece483e12d825f036605928eecd0d0045464e8c98af9199e3874412882b104620bc52c8a0b133a27fc55586e7241e4774495886d2502239449f888924e223447df89e9021a256c19a86d11f4a1bba999ca4713054c9e2c88982a41f4624340906f241e3bc47538928a41f3a9c4984e0b83160ad2231c06f12bd08ee23e8481004615242a58e0b047603f47b4920f08c601bc5aa8e47084646da11dc6c104760adc16282c72326228c6648649104627fc34085cd1a1a4bde211802e9c171524806854b0a9211f424080231c1648be7b380fd1ed2085410c803509f213ec91782b7232619244128823141627fc5a891dca45f45f412d4e0ba66620ec901866b114648bc97b8e0a86ff249c5a7892e86ab00bc036847881bf0dfc06f933d21424c9c291835508f201bc1908d1aa67f456c57d533d87ae4cf2291c3d70a464cf628b8f8ca677233413d8884a67312b447453379882228a993c4751c8d4b6e276830a951719ac33391df240609ec5455287809646aa917c7eb133a28bc4158e1d110a2c04466520391022c04464423b8d82078485b823b060d47967e088eca35f3cec412511d925e3f0447744078846101a291c523223a480a891ca2f255144761aa83d70a2e148c06f8ed9090a42841948f790686391c891915b0a0e056412c826311424474338512380de25d264cc0f70425148e291837f86420dfa291c51708f6148c24280df0652479464c91af108e448c96c51e58a064cd2291d327090a037c194851723ca148c1aa922ea3f3191c4128a2f17c22282291c48501be0ca4291851723cb156c1a1837f266a4732291c32123f2121428b847b21420f5c06f832906fe148c8f293351932391c037800b02b2096413192d7250e3874883882514c24b6a99ad0a10a0a45f472351f9864242841eb80df06fe42dc12d825900de47e2999c7ed14b23874493893d11c244dc497533183c242dc0c8532fa16e0972996c85b11de23ac45f846910ed480e1909202a38f471c8c5532b8d662b52994c30b0caa0c12993c54707ae154c7bc5325958a4b624d4c29913514c8e57c92a8a643227c3238825145e2f844898b6f119d4c7e720883a86ab0c841aa4cad995a1cd21aac0df06fe0f5c98e851706a94c762398e4721414c4e9898886a6372d9c43552b7a56e227298cc04b102d4bfe8ad92ff126d4c5e118820ea62b101430752d389724b4a989c8e311ea21ac6bc891ea6232984880c80b220146368c688c8a5ff24c447188f5123e4bfc489530fa2b6199a986c28b046209640d48306a617237443288811e1223ba984c1db06154c1e972802e9faf3c8c7eb5305a57e2ce2981cba9114104be0eb8305025e06f2949d2930cfd4c062c092ff8ba23e0a97ec87701c6216a979d2f311b94bee7b38258a5f327cc65452f7a0de1784494827b118d4bd646e896725e723bc49192f188622c1a977c3f7080a18ea976d2370cfe238471c8926a5d7246c490913920f62422974c92312662374486892d0c224b9e83d8aa0a5cb1a8c61052e38bca260a970d27d0cfd2f7623b8bdca5bf18a40c852dd83ca18ea809d0130b454a1e70e882514c24a1c96dd135242a144296cc6110cfd483630086ab24194b5e497893b17ea247296ac55124b54b4e25e802e98c32d742e88c60a5a32ed442952cf8c222e325d3c583174e31ea90ad21510d54b3648f886b1cfa221a965c6fd0ad94b2613d8c7aa58f178457fcb1b15fd3eae49688c91f56219280ac16104c1148e1bf80df0a460f5c22690a118bf3d9c62f91aa9f73237449188651f724052962c34f2355148e1bf80df07ae2b847b3852304b608548ed806f0095403649d893f125224c4471900d0c8d2fd65fa895316714a1e48e8861118a44bc94352c39fb6260a95ecb9718f54ae62e8889ca50f08a45e9520f85163eba1bfc517241e0dfa8e3c055250a4a1c457885510e222942e8846886ff0dfc95c83d7238d4ae628b92b8a4932aec457511da49220ea88dd11d1146184488d9232a4074af42429202933f222c961891b10ce267c44152c3903e20a641d875710514af61bf80df0a2e4af495c52c1922e218c463881110fd4afe4a9850ca57b1a8c76c8693098a130c95dc601005d4ae64508329113a37c444b4ce9921621fc6748dfca207440c41e52b7a28a2262506c8a7115a22c44548a0d1169) (q (ReplayFast.packedGroup 6 0x298428883331cfa0f1c415899d0dc636cc62785eb04461b443fe85a3002e3c52627c0e3044619244128a610a220ccc111864910562674295852d17a60fb468040cb83e644c4065886310fe245c73e858d090a23b456c887f10c6088c32488250eaa245c07192c11162231c32488250eaa298462785e71a3e00f413c8206989f2f4c7a69120819707cc8988ecf05ba2bbc0658c4f10a2178493bcb4f21ee48de21d8e5081974d6423380cb189e216c2f0822517a63f765a783ed16861924412882314c21d544ff849f166a3bc40d18d81004e334c7ee40cb8bc2088c3248bd313f62094415882314c21bf44ce89ff169e032c7784ecfa26207cc2428e1d105626745a1882313fe3bc40d185e1246e2d3c41286fd0eaa298466784671d9e49dc428887310ee335c21d82bb1b761c0638087c2a4ef068c1f6849f0196216c3688027166a1bbc396803d1e1e0442065c49f03460fb40658e7d01c64a82898d27705ba44c4494893110d6460c9a88886a26349dc16e81f30ac20dcc95e843d2262246444088651cfa088c2cf859d0c9220944118a61145e2aac89a93611906006c3b1878b06794d86256847b12194d76324882b133a2f4c2958cd706261e1419e5131a2624d6457bd27b15ed4d662f0886110fa4d46111864917a620ac411899d13fe2d3c87b8ef107da032c55252bda57a2464440886511de088c73e86490b3e16744128a61226a0ccc67e81ef1f3225c2898c86310fe44c448b4ecf90c223ac32384311056208c523899d16863b3c5a752f981c63e7295ecccb104a49ec44b52a199ae14442c5873b0f420c4c0ce83a70ae949ee5178b04a4ef07cc9274b2790fe231c5938916a49f3874808c8251b1b28bc44b889b15b72c1445041f3914613dc0f94a878f7e4bc24e7ce510a551ae6496890d1a5e1862181ca590fda451c566918c83e7227c80881f31b1a2b6c18180fb139e08bc543430395b640440f98d8d060616f41548dc5139e1ae465d92770c91273e308929e860712243fa847f1c9e03f46e286cb09f213ec4e7820f0016086418180310322059c01683b908f2129497c4adba02207cc56d8551249d2b6e3088ccb1116208c4ff935883e7363456d81f2a02313dc808927aa43312b490c529b8fda4a4e550888ea4f736342d981f315b2152493d50119b1a16cc0f9847f15b2152494d8647104627fc94991212452178441189ff176e4044949529ba542191a6c6cd8d1145489695e8ca2a1c709ac8714d8d913e4d4494d935d0aa213dc450888b1b1a48929afcfad07da20343f68b4e9b1b1844412882b104628bc37e880f13fe4b649a6889b113a47fc63d8fad1b194d7694d84f724b54d5e8ff88a09f43229c45888b51f4222ca8d3c88b234e191a94dc4f725351eb636e87ad26ad4d6e13881ed04954d663408853019621ba9abc37906f60f0c20e529b914615242a5929a9b1b09cc13a82411b1a347289bc865226e21629aac32b1cdd4a6e44f92251056267444c929b113514862908522a6a71fac550535183e6227c2bf934fa692191a9a6c6110d014d2e1ed85c6877b0ef43245349904a28bc9a3c66711414c9e27d84f9001601bc666825aa4b34504583512b8a96496416488a1113e333c895886ea4b33b6492c86ab1842264292cc9b300de391c12d809705694666610802ea25719244128a2f21932c04446502d898641a27e1c25b08e63b62666c263113e496432341f389ee228c44f8ccd0c2207cc3fa82990c8e208c4ff8fc3205a26ca66ec2c7058a00ba666c8a3113e14640f98f4d199a0a5c10782190ca2208c27d84f9001601bc52082b7148533360f98f4d15b2152c27d84f9001601bc3fa8e47056e38744118a4393fe290c8908ef124250dfe07e87f483e713dc0f9837f23310ef649989391f0a20921bfc1f308ce18446669327094a4b64424884710961fb437e880f2256249c49a893b125e0dfc86485830ad615b430c83df077a0c641d380c519b94c9e30893270a3213ec9a382191ed2008499e89b2a68f1844324882313fe1a0415b9345a0f226ca9a1c06f241e4d061068032a67b01bc99e5327926a24ec49789b320f20adc6388680a61313e4005528181f24282895c4a526493336666855103e6496a666c1f30c2233344d9806f20f2098412d84a5028e098c96c884914b2332c49a893b174e24ba83cc06f1c8e096c23c90a11b7a025c1e684a2999b184444f82b7199a1a02825d1e3245907ce27b81f2a02312b44614dbd88fa41e211dd04b01fd07ce11d854911ca152c436893d126624ac0f984a525020d843238823155625841ac85e31a0108ee0f984a50a92152c11d93408edb0b14984423b894a08ec993892911b6191c4128823105a28bc4ff87d708f64044485423b894a08fc11d84b9097a4c9c43188db11da44ac0178431104a20ac411882d0326291c50586e313fe1c3c19a86830dea1db437f872b045a003c1608d4f1b9236f29a0c92711c224bc2f08bcb15414c9e323882b104626744ff8aab0cfe2a442f088dd10ca0d641b08e6e85030a046a3423b8c8e2094411882d14b228bc4ff87d70cfe1a0c11d81a70bce178449488db121630fc3338d5d264d4b1e140866aa0231a0c33f81a70de342843358169081508ee341867f034e24c446e890d2022199a0f9c8a3047607cc2a4854b0de20b844d946f18de2) (ReplayFast.packedGroup 6 0x5a48928a51145e0dcc9b5866b0c52255c36889810f5202049b44629915a09d44c141a1a16e06842e686290d01068685b81a0838320ac4ce9377104a298441687d7145e07cc2b0801708f60dcc30a81c1119e230c5e7936b095e255c36889810f52106c335808109b107060f985610196005c23d86150382320433e9232990308a47d2843d0ace0dcc114882b133a4ddc412938112263a046405381945e4dac39a937911594d767b38629856e4dca0e0c229105626749bb882514c228bc0f985610196005c23d843d06e6070415b867d26e63d9c8928bcf26d64d749bc851101c621ea0e0c0cb002e1a042e6847b0342098c3359124834342840ae86290af9005e44c81a103e6032c2b080170382225a7e6c055115d07061b9861508fe070442d8647104a208c4168a6113fe1f5c7e6537f8a1a4d664b7850e9f9b217c33f8a910bda2db20e0c47f03813e561e38d629d771fd422184d309a205a47ca41c183822242314c47504bd07061b981c10c8e208c4ff867f0bda191c412882d14c21f5c31441c19f9a208c4ff81c08c532a4430a862916db134436887a908360cec1e2850c83831a0c5b681c0802f07cc44b81a1002e21ac42d8ebb19764d6275dc22b0c922f4c41285eb0bda28bc72d89ce802f0684065801711ea08b475d537d952234743414ebb8c922f4c41288230bd62984517936b13fe2f3c34182b726ca22a42828503001619ac0378ebaa6cb384468e4017845a005c0d093598c922f4c41185eb0bda27fc5559358928309d468e4017928206840f980cb0ac20dcc30a8fcd104a20ac411882d145e26744ff87d726ee005c47a88e91cb64dac54889570da21ea49b2512987c225922d4c5eb1305005e16e86c71f9a08a430a8bd3002e173401085a9075e1094894863b26f706a42be4941845a032c0f98561085211f40d08649104a20ac4118a61133a27fc9bb894117a62a449bd85cd11ea22fc9b58bcf0d82477403b8982a3bb322c8ee49418c2a2244324801785ba2094530882313fe159c3418941179e005a9bdc649105626749bb8823155627fc5489359a6b21a0a9b9c25b04b2019c9b8494185ba20ac4ce9377104a208c4ff856715221a0c4e780179282005c44349cf945e4dac90941a1939e068299cc4ad10bd3a0641687d7104a29840578fd309b20f0c2864c81905626749bb84af12ae1f143c2882514c220bc37385a31302143428780ad067a0c4c295852f0cfa047c17749cf88fe38ea314cad91185070615b82bb115a43643fa41a1a6c207cc06585610342218c4948b41224218a44638229038118a641189ff104a28bc36093730b9a18a42fa85f70d0200bc15b80b517420c2a0e0c825145e396c476882f0dce208c4ff882b0dc6282c25b89cf24ee070415e82ef0d02069464049cf91da0cec8f241a1a6c207cc065856106e618544e7886b0342217c2578647104a20ac411882d145e4dac4ce89ff0fae199c7ed859f12ae1b444c087a91d01068642d8647104627fc0d0885726e636f42e6816926ce1a020d0c82313fe20ac4ce8fdb104a4dac5178fbf1cb606824e7c647139e4ce49b053698836136299cd12526d24ce29bcc4af242506864c093670341273e5a081f30ac24d8406589cf11414dde08693758bda14b24a0c2b724363d9c12c8c5b04b60574080894104293e9641786e7104a29847d249cfa6d2273a950d36725414dce21486c11b7a16ac686537182ba008a9b7c5030015273e412936b104627fc415899d1fb629845e789cf104627fc34085cd14a210a44ab898100ee322c9b688bf0d8234346de536d904a28bc7df49cf9056267421dc67d0876273a9b5ca2f1d2d4da641189ff104a29845e7936714a24474415899d1fb628bc5059276a6cf2094530911d104627fc415899d1fb628bc505867d0a560fb493b536183e6225a95ec47f220d3f465178a0b11d649dc8dd8701878e199a065c1f301961c0448c88651fa24d8495e8485104627fc49889230cfe17b4548882514b229845178bcf08f6243461f8b7d9d2e260a291c32916fa148a9b2c981083602b426a536190ca248c48c8647104627fc9b08ad9119238244598f27052e0adc7b78a4126c7019c0378faf0ecf05fc3b353618c8e208c4ff88ef126220944118aab045a2a44341867f0bda28bc5308bcf223a484c9acccfd086211543b7c0271ca21dbc0f882c0a6a3199c61f8843215219aa909cfbf13053f46380892303e624647e8847f24253e967d287ca9fa34af4412882313fe3f4295ecb4110c93f46498886526c22984477911d105626747ed8bcf145e282c7e892a194a249de4ab913113013f464778a61179e28bc5058fd122633a1c335511d867616742864fd191de19f42958d8106764472380c7011131347e05684d88ffb0fa47494701819617843fe87011a3e2f4c827886b15b208ac42b4d1f9a3e2b6442b822b1d9f178432489fb104a20ac411899d13fe2d3c77883ed057a009c396811108a2031c3e14d1f95ee21aa380c22d0e01313e5308a2f1fa11c062f081f50c9227ec5e988251056208c4ce89ff169e3bc4085810d0bc2335c6278bb708a21c02627c3ed0dfa0434013876f058211443e182491a020c642ba47fd83e6218411685e10c9220ac4ce9276819707cc30a91310cca032c48c89231102219424288ef002f038c1118649104a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c43981e3216e1b048a882590616108c0af905e8d8f320c06e86ef1ad61c6c0fe8444877721d4517936b1aaa320c4c142df8ace05b40f980170aae185416f83bb1252247c47188f50d8e22e41af8fa90c8e05dc411882d13fe1f5c34182b7243635ec80987c5122635742d143bb85be05b40f980170aae4cc41dd88db1162191c4128823105a28bc4ff87d71bbe19fc34182b7034e49e4809890b081619aa998c1f50aae23644578647104a208c4168a59145e27fc3eb86831c120adc90e9013121235749a8501388fa47921ddc2df03ea05b4809835f0776191c412882b104620b452c8a2f26d626744ff87d71fb61a0c99888a926bb377c9b253318d064dac5178a611622167c4e7935123e34d9445643bba0260b7c0b6801708fa0eec0118077158a0d7c33f86830bda0adc8f291f11152382445f51f18c8e2094530936b1622167c68e91f087772b140b4835f0cfe1a0c2f682b7077647c43238825145e4dac9b251f1914a191c4e788248777077c1dd501385be07d40b680170aae229c809847d158a382434188bd056e47960f1822f0d822734183501391a6191c46b8825104620b452c9045190228bc4ff87d726a10eee117829d0d820c1a16fc1f3002e155c16f88e311ea191c41687d7104627fc48f86c712523ea40bb856702da18541af867f26ba17b44898d5d20250b7e00b816d03e6155c16f91f111b623b419c91e485bf07d43238825104620b452c8a2f13fe1f5c34182b701960eec23e890905be4d428f8c16d002e47c49988890a6bb191c41189ff0d0611f49ae533186be07d47d4864701ae20944158823105a29645308a2f26d626744ff87d716223f6c341859f056e273c065935108fa230c7fcc28b1ff147c600b816d0aae191c4698615104a20ac411882d14c226744ff87d71fb62a4434182b7019611f45b6cb6d11ad254e24f89531aa9465e93d935282db05b444f5009953220ea21ac33914c2282c21a4acb8b564e024fec4af1c224d9437790090d01056e0ae8f9f02b505b60f980170aae05b45658917225e27f446c4acb82da005c2ab811d08ce2b2c494893111c6460c3238ff5904a20ac41186fd133a27fc5a18b4f1de2068c1f68cd706b61bfc3d0872b165203140884acb82da2b2c3234e798526492a6efc59f1add2b2e412927b11351b1e56586c682db07cc0b6857f1bbe2bec48f4ddf82da16ac2bf80170aae42843238825145e199c9984a95a32e21f20b6c16d23e207cc6de910682db47c400b8557214205b499842518c8239e406080c30a5a19f42f6825104961bd403e8dde82db191c0b691f1104a20ac4118a2f133a27fc7fa8dbd0cd6199c0bc8a949feb005c2ab816d23e236f40fa8825145e19ac333826327221cd42568ff4a72702548ed813504213fd65058a6111ae23a44618339045e3fd44e853918b3a209450588a7115222b445883390342111c04190a8a7171b0451151f182da07cc00b91f1123e441c4578647104a28bc9c58b9f10f94e2e0ef8ba1063e1b049c48a22a3e347c423d912502da47c423d8169002e4e2c32388251056208c517899d13fe2a5633586670b3a4e3c2578a95173e09d4961887ea71f22b45cf887a952b21c454a88b0a71703dc3238825145e2e845c081df0a064e2a8f8d1f115fd4e2e5d0815b801603b6076815b032147c60b680170aae47c49c68af927154e3647188f5110e0ce43238825141628f29c5c647104a48ac3e1913b173e40da9c4c0b509da42ac8a851f195f2005c2ab816d2662140c8f8533191c623d4950c3391f8147c607b81df02d212945d0819102b6055c005933108f20ecc01792a1270a47c4323538591621cd446352a18d8202d451151f1a54247c445452a19056267441189ff1fb6209450586670b3a4a829c1c8a70e6a22f2998c031042905b60f980170aae05b42bf85ab2142191c4128a61145e43ec931c91f0d8f238c58888f482db07cc0b680170c8e1b1c43e9107104a28bc48f847d1b7a140c0ae8b010cd6498c46246c7a706441a0b6c0170aae05b423d86c6a4c7098c9c293308d8f141425290a12702077c0ae80210a06002c03790791f3e11e4146818b07661b1c21590eb0236498a54acc83258505b60b684a50a064e240b0938b09460ebc54a538b812a019c8c05389894a140c9c484a3075e141454a538980ce025c12f421780463d9c04a8216a70f41fc0115071a0e2008a0b6c0170aae4e0c6de81df02ba140c9c488e311ea221c19c9387177a098c320816ca7132f1c9c3c191270b3e7c076800aa70711f49c1813302723da29c0c29303be4e029c1cf671b7a4e060ae80f703214da66ed8970a673376c7d2c4d113020f844ab4e81924e24bc73fc5e1209d36e615e92129a9317ac1b2852a802f005c44f4c818b3a36e488e4081979e254c72d4017a6c2005c2428899002e020423d8c8110d6217c32388251056208c52c8c3f26d626744ff8fdb1522260c0b490a09903005c040847b0c8e20ac4ce9377114222544128a61179e4dac41189ff1522296473f46299aaa260a21dcb6f1159032e7b393728103005c241847b2242032c00b8081038316ac8504081802e11ec0409338834320944158823145e4dac4ce89ff1cb63f6c9bc40819a922d040f985610196005c23d8615105626749bb81c1034210ec415899d26ee209441687d72142) (q (ReplayFast.packedGroup 6 0x484e01a909aa35f420430884890fea393c33c8183129e208c4ff934d253a0adc7b751a58c222494465892d04563b3e7678bd29fa33b3c62e46c7845623420d0c8a3002e07cc8d281a10d8e246c48b85d7220e2ee2363c01703e6469432381f3002e46940d086c7104a28bc71288a08d8f24dc492890f223e191c412882b10462964517936b133a27fc61f86c71a924b0a52dcabb121d06869b08899034222823b7c6810f86068c0638f74834311ec0d0801703e6469452d864705ba20944158823133a27fc5558fdb0d062a4455d913f08aa1dbc3e14a5b802e07cc8d28647002e47c40f991a5104a20ac4118a0b145e4dac4ce89ff1fb6296c41189ff104a28bc34086c726cd296e2f586c724ed068600b81f3234a296c0d0891b122e23142eb910704562f4a0d0c1a1124a2f2449441a18c8e3f4455d88cb121e191c0d08b6e9fa3208c4ff912524dd296e23d8a5a9f7b46bc3244a5b802e07cc8d28fd11f7a249448b892910fe296c4634fbd802e07cc8d28fbd1fa2005c0f991a523e2191c415899d1a92209441189ff0862484c49b88cf110e175c53d8bdf0d0219fc1b18b21057a335a909ca2f15764dac7ed86c72426232a7e8c01703e646947e88925122e24a4463921b84562e627e8c01703e646947de8fd1002e07cc8d291f10c8e20944158823141628bc4ce89ff24362aec9b58fdb116a232c6ef8bb70bd649da90dc937119e4ab445c4fd1802e07cc8d2921b1f7b246c48f88c50bae23ac2188647104a20ac411880f13fe291c7de8681057a3f4290dc1f3002e46942ae8647104a282c8f8847d1b7a2d447b380f7251d47c64788abb11e944b66af833c873f18ec1cf857ca22b037459d510f81a20402839c33301c1005e00b88a2813b028c04e505f99ba096a806c1b304b535ee0aa82589ae320948a087c2950f322c2fb8cc28f8b42dc162830a886b29843aa8d710f850df6002804a86b708bc07b813a802f005c44f4251a22a31720bbc8db18ba23720b6cac5176d005e0f980170aae05b40bb811d08ce12243fa847f090a05a4323882b133a0d6c89c882313fe199408e861508ce22641288c5d0d062a4446e890d11de22cc1be8d7a84a32f2c806882b133a209419c8fa9177a2a1c3b0890d11661f1425781f504a10d6e323882313fe20ac4ce88250dfa08fc21a8917225e236448c89090d0214b42958c5d095e068c1ad8cd70e761e847fac19d165110d641687d7104627fc4128a0b20e63fd462e88dd121a23bc6ae83391f5210d422380d720be2202839ca0b14c2236c49188ed166a0ce47d48435088e035c43f905f806a46aa7facbcb1fea403654388ee9feb209450583391f52111c06b80351d861f14543c5e11fe91f165058339088e00ec440417782ee227a314c7f508e60a640ae825e82ef2a1c0b680170aae07cc24281770c52245a0bbc4850aae2264323882d0fae208c4ff817708fe1fd40b485670cca185433f8683152217b456c9297201a38246bd88c3117e0df63e2837ca01b22b44528d5d1bb6260a543c16d150e11fc8874a8783e605b400b8a8725793a06132821f05d52a1e2428a869cff22b40f6887a979712b446b4a8788fe155c44784ad254223a21bec64710562094530882d0fae1e6450583391622111c2d184111fa6015c1be41778b4e140c3fa829903be056a0b6c1f302da05dc543891d1d0224ea543c17702da07cc00b8557201a2a1c8978bcb22712a1e5438af712452a1e37883610c8e20ac4ce912c8de339fc46e46c78b3e2d5c0ba866888c742840b484631092211c42687ed145e1f5c55092af0cd5118e1af868308c61f446ae84d301563472231ca61145e2cfc9ae4177913e07cc44b8ac5150e118c0bb816d0d8e191c412882d0fae28bc33f8683034e1bc433f8683034e2a4482f88a08de324a4378890aa0bf42840b48a2f26d61bc48f84dd590de2db66ea888a952b21c47048872950f2b140bb816d0a061a0c15b9334939f1b4470346c788f605da231c0170aae223a16fd0b726e505de2b3816d03e6005c2ab846705be249c48e88e1127623cc1af8177110a0eec3de88f325e223821ddc33914c228bc4e8911d1aaa320c06e86ef0de61e7c6b583ab0dae0d6c18d4177927623cc2ab88e102ee0eec47988b70aae23841af8a61145e44746ef846326ca1a0a0bbc93b0aae23840bb83bb8f7a4bc20bbc55711c20d7c19c8a61145e274488e850d02ee0eec231ca8710910eee33f86830bda0adc909897708c6233216fc56702da07cc00b85570c2a0b7c4e783bb0d8e247c4758a95115d1b1e2b389cf271a2db436388a910ee404e6ea86468d8f0d7c19c8fa90c8e20944118a61141628bc9b589ff16221a0c2cf86c726ca21c25b6c8a710ea191c4128823145e4dac4ff8ddf19064df24e7c8db122e23b4494887f0c8e2094415882314c228bc3cc89ff1aaa320c33f8683034e2cfc37788030bde0fbc1f290728777155c1dd862991b223ac323882315564bc21ddc557271a155c30a83bb0c8e20944158823105a29645308a2f26d626744ff87d71fb62a445b689cf11d221dc61f8628939f27fc548936b145e282c53083391f522c440bb89cf0d8e4d4443d4b6d96da234a1ddc55708fa191c412882b104626744ff8fdb152219fc34183bb0b9a224415b8a6126d628bc50583391f522c440bb857f139e) (ReplayFast.packedGroup 6 0x77c215863a80ef005c2f986310c52056c2ab81c100ee38c426184c5005e076431d839f0856055c3754e318be63ac434b4077802e17cc03b86318c52056c2ab81c1002e1a743238825104628bc5558d7d0c623b6425292a912524bc447a4631802e1aa4314869d0d1a18c25eec9d510dd18c62f98aff0a0a47ac0059087075e11d483180228c53005c7f780170be62f7434e86310c521a5a318c69d0c612f760e080170be638c45ee4631859e18c2718c6a91c62326c12c815f13223b62718c6a90d1a14142818c9b00162f8e0378be31f3d056e00b815b0be61aac10b8e308b5f3fbc00b415b82b61fd40e085af1f87387479ec825145e4aa445045af82b61fd40e0815b002e17cc6de8c9b0b5e2f7681689a70d2516be00b85f317ba0ebc282857d0b5e3f0a5eec0170046019c5ee868d26e52f7600b8ed9134e0ecc23c415b802e17cc0f9815b0d3a40b43488693098a11c48d0802e82b7005c0ad8afe83e7005c2f9815d0afa0ecc4d38bdd1db107060f981c103e63cf47f48ff1803a42827f4c0170906008c2f985051fd20604281857d001611d47f5c04500653fa607b8fdd8a0a3f4610a8fc1808a4dba79ec1f3002e17cc2b0848308f6428400e8f3d0d56085c4e681e11a1a02ec210901f06153cf600b81f3090617cc79e8fc10d2240b47e84fc1802e14147e08edb1db23f4626292549f83005c34691eb001608f440c4f3d9ece4d444bb4e318d2640b480f463185a233920f9c01703e6322c2bf8631012a025c10882192692192249ec6eb0045085e16684c50d2d07ce0f980170c6217cc10b8aff0d5638c479e80970122288c49e4f3d95fe1bac2514e3185921a5c239895e8c631a74840421783e6005c71888f5117e085c2b08647104a28bc39a8631115138c60f98017042e15843238825145e18c47e08d7d06720c7c48f4d7da706238a318c631012e4e4a318caff0be6128c28283af0afa057c31882d10b5e3396816802e8c633b6c84c8ed8842f07cc57f8557042e24f457f8017094618c4375c3af2111085e2ab8aff002e443c3758631003e08f410b46318c62155c0098aff01be005c2f984a30a0a140c1d7857d0b5e3b646588fe8961f230c39a88ac927b141408091da8dd7476c57f85f30946109461092dc8b5f1a34842847883e7056c00b41a18902322a0adc6a90be601de25d8690802f005c37581f3125606842ae811d19ca0b7403b8d7d127224cc2e789210b0224f4323882510563f7c530880f133a111c8bb861b12f60ccc0b781cf018225e43a2407799ca0b743759277122a07cc490892b002e24e449e81a10aba0474718888902b615fc2d78077044a2c3c5ab882b01ca203c2238cbf1fd63912223c99d101e176c29681970c35056e0d084850dd638c4672801703e6248449e81a10aba191c4128a0b0eaa222411288f700763c3c24487f51606111c50e816902b635ac19d88bb164a1bba767d35126dd38c667281f3251e0682672c6eb24ee24540f989211256005c49c893d0342156c1b9855d023a23443658ce5126616042e78e31111249ac5668f390fbe3914412882b01ba10542078a0b101e267430d8b87038a0c4c369912c9c6324e449985cf1242160449e81f5090a23dc323882510563f7c530880f133a45dc30d897b0666072c060904c99cb2344840926b21022224566882d0e1e20943aa8a0b122a24841b9811d1b8235f2561cac30ff11bae0f986eb112d1e9674987a50e951bae375889e8edf122c2d746eb83e6005c2ae855b06e606848d7876f0afe047423384850fea11fc2d886eb023a3b3c6728e3111213b3e308888310f6220443b8647104a20ac4118a610dfa3fc4407899d13fe2cd47b6861b14f64b648038e9314721e8466b4ce58c22469447882dd1fa11dbe00b8ce503e646bc0d0855d090a12243fa847f264a184408e8ecf1e7a191c412882b104626744ff8a7b0ede29e2767c611023a0a6c95e8ecf05ba22447e88e31961e20ac411899d13fe38c453d4fd1925a0894587882b17a626747ee4ecf9d9e191c4158823133a27fc53d82251c6222fc7e888ee9c632c0c2288e30a57b220c44086471fbe19e441280d70d961bf40ee92bc99cb46bc0d081f3002e156c1b9855d023a3394375c87f044a1924412882d14161d543878225090a1fd423f88ed02d2242c01d8b031e1e111c6dd8d6b06761bac3778011015601623b7c76f17713cf644188f1116a2c3c112803b03da209421a89dd141609bc4b7844699cb46bc0d081f3002e157408e848509121fd432388251056208c4ce89ff19ca28740ee93350bae29e453d876f0cfd056e281815a99cb11fc323882b133a20bc373882313fe209424286cb26623cf42eb8a7914f633943b78a9499cb339447488bf1a4222a23b7c3ed08a21dba0adc1dd02b54d86005935182ba3e7a99ac88311e20894587803b160620943208a0b0eaa10d422380d712de0644592815d11694cc6244829b0cf1345e3fa867303ba0c1a069c1b101a6046a671cce31a2d4c968909324a57b06440a389c0a55f1bf44e04ecf8c2224944658883125a087c76752ad8316061c09d4f3d9196220c47888b5043e191c15d81ed104a208c41784350f8627fc37380dd1b763cf474051af913e06848d781f3251f005c2ae9279845e0a8492587f4a35f068400b92770d9646ba93bc47f0341))) (q (ReplayFast.packedGroup 6 0xac28c8479229e19ac1318215232146661b88461217d03b607688a0a257146410740ed81da01dc57c84f721f747fc33350c189ee46bc0c8506d837647ba076c0ed11411e1e517930e81db005c03b80ed0d2a1a440dd906d005e0b343c3506d8c0a4cfa076c8a1002e03b435680770f0f1e1c323504b95f23ec23c3c825112e28bc0b1455b863e058e333866b2056164c13588ca81db228403b855b01da058c323882b133a209451785cd209641b451783730f0e19aa836d02b0ccd1e1e13a82730cce15e448d91bb0b321bcc3c3833f062614aa2bcc5931139058e03b81630af1412e4928e25122d26964578bc911690a1604182848af315e400b40ed88f601dc076855b134a24dc49489310b9e244c498891f126e456c21e837308ce4734323882510561bf4407856b0c32360c1ef851b138a3a4a4d2c07701da4cfa2bcc9a50d3103b623d88a1002e01dc2ae81630d9a2694076430583ba0c12076c6990c0e00bc3238825145e43ec4128a2f0cd6098c85081dd01da15e423c806b26dd407e929881f1115269683286cc82c701dc0b182e1a2b64d3a0b1c077002e0b840b183db0b9626943568afe934b005c3028389805645c434c416380ee0b841d980170c0a00b4015857d0a0a3c940b1818108f22bfc8a786ad042a191c4128a61141628bc36f9253103e40ac18f838910e11b7e47a838d962a221a1c4c8a9114a41b49bf42e18766005c302802d0056156c2ae847908f6121c850914f00e21b3400281dd0d320be4179811b04220b840c6813b071a0e2422742e181be15f42278c67071a04ea03bc077113d029e30082cb0d2d01de03b8017014e1b7c17084c5098626948cc8016934b005c36f868d264d0b8603b80a705c2005c27c84fb264e3b644d242e1802e01dc05384f7205a0b8400b86a909f213ec895912300153b66168907900150b8600b82e10dbf1a748fe46298b6e4282170c01709ee13e427d912b05c2002a053c0770a92005c05384c3098a12ec31485b30d3a2d4c3fa8489030e4302314c017014e12ec03b8549098a130c25286291db2191c4118aab2096191c4128a2f0dbe407c01781db0cd6199c131857f06164834215801f01753b6645084bb098a130c76c8ff12142120c2e181e1218310ac860863a9db3191c4128a2f264618cc3358e6d89f213ec13187079702002a314c017014e01dc2a484a50d56228431486df8c8e20944118a2f155635f492c93848c5301dc00b854b0d56191c4128a2f0c5218cc95a40a780ee152400b80a70b6611fc34e815b22d22d4c75887f50912061c215863b09f2180476c802f077239b2053c017014e3b62319c0fd2141029e05388a08c571b7c44540a7814e01dc2a4854b0c5613dc31982dd03ea32ec38350e9879a11e2383c647104a28bc333866b02f2282c44d858f112228847438b5119fa1bcc377828503e21c1c874888e9ae34db44c1462b8c8e48ac6b840a78c5611ec24390a11142005c03b85c309ee152c3238825105a28bc3eb866b04c6029c07e916b09f61a440b392de814f19ac13185c3271e4aa40f082cd059600bc8e4840909b2029c900462b914218ac00b80770d5618ce2a484f70c8e20945178d7d0c8e20ac4ce8825145e282c9c2866b0cce05e4614858f154217942f188911d0e260a315c8a100ee4284315863323ba03f45e3916aa3bb005c35593228c67005c03b84f70d562be485092a90cd603f41318633235f13ec0b351a5859e3c0256dc7f50b763d2a0adc69d147d01de44f889702b62b643238825114228bc582807682b701dc56d815b0ac243d687987f48ac31584323407780ee226a49ed33908a9056e0ad893d0aae43d47e18016927b005c0ad893d1f871fd42dd829916a524f649e8647104a01dc7e1493d890a24f28d0d08511b145de3238fc3104915862b08896a2472bfc99e510f902e084c07890a0a1eb01dc9275011815e07427e1d0111f8624c44408f3b1191404648f88c51e7621f27e1ca2f14c22c1447a88e324c6221c2c690f495b7005c34e893d80ee1bae80886468ac320945178ada82b724f423f85610aae056c49e84850c8e20943aa87f521e6333c915888b19fa23ac43b885b102222fa2b0c01702b624f42b08fc30986131495d86eaa11333f44485085922e4bc4475506391a621d4826c431194d3fa645888a722762c1a375c7f50b761baa7e1c01702b6158449e84850fea16ec879894b24563ac437585cd0c8e20ac4ce8cfd1da323b455088d29d6300ac01685ff05a61a5a49ec93d114138c63aa81ed043e09943e18ecd1da124f603b85af8c8e20945178be083e70ce45de415b80ee005c34e91f880ef005c2f980770c5618bc645815b002e07cc2618091012e419418541f3842e1a5c16591ec82b7005c03b862b02b6322c0338eb30be6264434841c1a36a19a20adc0771916169c2bf81c1090e07cc323882514c2448c931407782b616bc0ad8077002e1aac49e85f3042e11ec24390a123ba38c42109255042e407c34b415b82b63ac279ec1d9005d3ac603b81c1090a252c318cf3d0c9118a6891882483e7155c7e1415b80ee07cc8504077802e17cc0ad85570c5201dc35581e30c7624f43188e31947e130c215493d803e008449e4a3f8be61a42318c5f30d5612ec51f90650d2d01de0ad8557002e17cc318807708fe40b4375c7f50912) (q (ReplayFast.packedGroup 6 0xce4824517b91ee239419c917aa4c70944638831f002e157c8cb924122a5465e22e8e7a98e3225c18f801704a2465c2ac8c711d0a1a9434885cd0c0a41b444e8b9724b3223c2c9903c972f164c45488bf1da22e5c7d85057913a164c55d88f711ca415c4685197863e094400b855f08ba31c474286a51cf61a442e6860705a6026c2798409113a164c847d08f0ccd31c61288c568dd31ba445d4c57a482228a607c913086224dc471879d86c2105c607431f9142094418f879d116a22cc45488af115a173c0ca479d863e094400b8c710ab21e7446c891b12323e1c484479d802e31c42ac823304a21e74451831f22b6465c92a8c56a32f1a9c34885cd232e49567be888ea32f23bc8cb88d2a49340ec46f4c71912e094400b879d11460c7c8ad8c7117c220ec41e883f0fc21f5c4468891113a30462238c10a2df217c461884521c537b65a588f098e31a9c34885cd1122225444e819511350c7e3ce8251002e31c42ac831f1152229c457833914190c7e451916f11b2246c475890906c210c420b89fd063e20ec5f487971bda110a8b7c23313fa315c754888d0b263ec441d87e117b6223a82bd16f17b53aa646f833920ae058a62bc8e911e2234c45f84170b260d847d8883b107a1f843cb87ed101e29341bd852f168a035c0068c5698e3222c44b82510f3a005c45189fd112222742c9888d04d63ec4076883b107e1f843eb8c11a23a1f84286833308621d0c0f88853112a3c4c5908df71bb527f635386950d22261616582cd13091e7612892428dd3492445a446391d6242488386e8854b246c48c890918e22d22128c899002e094455b88a31142005c2a38897002e154c447888b054a11ec44a84ad08c50a9600b82a50b53151c44b42a59116005c2aa825113fa154c152888f11220eee4298c411dee1e543c9879d111a298450589d30dce20cc0408b3f1d1216a2152c0170aa611f42b3855508ce0a9442a88a92276229c1b08aaf08a621c41dd8ea888a708c44e68a88854b005c2a9847d24aa114c83182a510e9114e2aa836108a60ce42188c111a822142608c3391dee403c3ca445390b621dc97e81ed04e20884608875308a63d8a92ac231139a223c8a0889115130ce4108820f006a035c5444fb9918a441c82249fd802e154c7dc89fd218148ce15d8ab186c22ac2860c8a9114e466445649fd8aa6223c44a89fd218220ec3df9232a183225486087bd246543062aa8e111bbe298459f90c093fb22543f587f1133a298451787d710962cfc7088ddf13f948ce2569258a183214c2d4d37706c216a429549fd93fa210a7dcc0170a8e154c46c88af1212441c84287bd0f7e28bc3e98849187e210a667c0af00b11bc691485e12465094644c88a1199e228c00b85530a8e155466790c104a21bc492a88b3121a12b41af84ad06c221947dc8f63066e1f7441a8bcf26ba384453b86ef10921fb49bb86d0a4ab005c2a990c10a8e333c12892550de32f2c3785255802e154c2a38ccf218209442f0919684a3248448c910704a1480695f8b04a33312b44c9516d9416110289ac3392269430666780170a8e154c23d8899114649f456a5089a0de22227d0c8dd0bc22392754c7951ded3a0689789209cd323bc2f088f6999f005c2a385530d461a5481686910b9a180401782cd013e11e41cd8ccf137b22c448b89231252231c2c489bf137a3ec2667c8a117074a6c41d8be095ab22444508897111e32e481e49dda3ba085a392c1f11ca1158e734844282731c940734017802e227a076c1c50bb63aa203fcb6710e5005e03b8563002e03b4935847f00fe04e48ee848522d21fd42448ad501fa0a9c4ee4ad5999e48ac84449dd89f208543d2914f08f11e961ff83b88ac703b403b926b08fe4b5403f4303815e243209cc01700ee03b4935847f00fe04e4242848922d2158c29080170d3245c42178303235a11e41efc4f907710c0e003919882731fd42df91690aa203e434886990cea0adc8b590c1037e04e48958647060620ac7d08777133a451c740918c849748ac3e1407f80ee157493580ed002e01fc4ee86a1090a0b7408e87f513420a8c93c81690c8e209450585cd08ce4a3c5c186471056203c41286fd14162984411824b15aa2202125c24b0ad615b430d8619077e0f7c0a687a5039d2b5648c88ef1e5e143a4eec07724c6157221fcec91c61092e89f8ca7110501fe03f80770aba03b43fa82a701ee121492a8219041d01fe935807701da005c24287f513ba19dc33981890d2e191c4d082b7104a48ac505928f00fe085c844821922d901fe323882f0dce209450589a11296092c21f8e8100fe071444e407f84ca01fa4eec0ed002e48043508ad4887f232c46288bf24ee2322125ccfd10ed01fe324882f0dce0bb4415899d104a1d843aa8823163a277403f92b5194e2274125843f029e23b47288b86a56b24644b788eea51f22bc45a88a9116621c493bcf2f1fbd0ec60158007076201c423c4fe190fa3ccc7f088828113062c0448022a4d701dc93584f70ab949ae0768017249e498e07684850fea480415380f721ae49568448641042a224401a87baa4a72244589886ea49f1a8467f520181da1214915894b211147b65179190a3bb00ac014860ca39b063c10a5171805645c28e4c6ad1e8d400e5059002a377191c41291af945e43ea28cca2f07fe) (ReplayFast.packedGroup 6 0x49c48314bcb979634c26eccc7111ad2f2e81e88a717963662698c8e920f63b42689c0551161315630a88af10fa2af44904a0d941a22ec444886d24e224cc0f68e1e941b18545068055250a215445691171769310688f911921b5219e2318071002e2a742a988b51236220c433913f03da1c6c3ee875316fe20442bf932b11952a76038847f08c63f348c580552181118e038801708fe310454e855911320944231927918a92a7654e88989883005c620807098ab241c97544639882420483e86b1120e23642318920920f228c2eb8907114e4b9c45649078bae310c42487ed1da2223c3cb8339120d3106128889c963f12b459b4a9d802e01c4128889d14fe11fc2914a7fa65608c415087f5103f06341074685917622bc42a88ad1166229425681cd0b023182291c88b112a223442985231146175c25686848a47225c2cb8595114622442eb8c41176e12b4218908b175a213408583630fae4da2128c6af21e908062a78abc80e3226445080712456005c291852114fe11ec128854d103e153c58f87e9113a2a7444d82010b06173c76a4a9d802e1a9c34a8691056e40841ff847900b6222c3b2c271153a1d94420866a8fd3220c43d8875228e1fa44404b1f89ee148a100c017163e09c462a820110b24894432420184e207b400b8d13056e1a54329844f006a4aa441d87570fda080410d918c9a2747b43ba87eb1a62463262ac27103da219c46f88cb04363154329844f006a1fbc9544c558d2217348f69352963f220c7998b1e980709c44454be79d46224258fc87110a22204872887294ff228400b852300e248ac2a7886f111609c44488b9f10761d5c53f8852941b0154438481f802e148c2a792488ebf376455045239142225c1288071002e1d7c2ac8a0d08f6452c22d889d0b2648ac445881f10de07048da883b0fc2148c5bf844f10ae00d48188e9a903f48ac00b8be7043221bc1388c1910a51d7e45088971d52005c5068c0304a2157c038888b2456164c23d881f038220ec41e87ed0e86111c21c929310761f8452688350ebe17342e786910d32195415b8c5526b603740728d12903f11ec35382350d2a1a4400a82cd0b9a3c84850881f03ba20ec18787ed163e4ab262ac83b0fc2293406b883d101e1fb43cb859310f621d420b8b4506c20dec0df852f001a3152754c2511139300e5068251180624dc471893f06c229ec83d847b1225300e1288c57112d28360388251141a228444b80172456227444885930ab210c438d87dd10de2f6e5bf8852941b454c00b8251141a247c47a88e3181e1a945ad8c70941b225c8a9801700e209446018ea90b262f6c45488a70672283480d8f7e97b72f6c4484ea99d5223c280dc5cd2035300e8a9801700e2094435386910b9a49dc2c98c03251e22a2601c25100e2454c00b86a70d22173493b8593106f48ac41b843120761d0c6018874906f21dc7688271106e1faa947d03d114d49de45a913f11be220c831caa103da37625edc593038220ec41a87e117b6418a8a9c017249215648a9526b8672237a8a9c07104a2454c915889d112e2aec2c988f711ca49c419c8df4a49301c4128919aa35b23c4924891aa2db24dc2eb893ea0af415c37451659236175c4905153926e247c47a88e3127e175c638511b87b6172a614cea311ed0c7e4508abb112d01c66148071002e094427b831f0caa354e118917a863f0c7c850807109f6354c710c045261130a600b831f00e211ec2a6825109ee30a4118911a9853005c18f807104a211ec24190a11aa6112c32f8c290d91354e07e821280e30c7c6a980170ab208cc64c8ff12142005441c800b1072492c19392ad08f2046c0148070907320e406a92ac9933011464c90a09aa70c7c21e801704a2119c2af837308b6354c71085c101be3fc423d844f0026120c022910122a6098c8b6800b22ca45ee34a869122e240828b6c3b1085e3e9c1c85153a2b62284336883b107a1fb440787fb112a226c44e88971be22e1c65285cf1b060c541f3851b138a0e9a880c23117cd38862828e2101be0d241a185cb031e06343834d53863e005c128910122a608c46a95153a48a454a6a9c31f002e09442af845b2202170406f844f008a120c009847b1fe2456c32f86c9139a20e400583b1085e0e441ab832308f2314c8d69329037e22748958d530a5544ae30885cf12654406128855f2202037c1a483430b96063c0c68b8112e9440612880170abe388622d844f0a3301144bb431f9142388400b831f04a245b428c8e850d4a1a44810917108fa08c4614c9cd2255146600b854f0a9a094428c86a71851146600b854d04a21a4434a90210a3244028b7c8ef24c6234a614d17b1852173c2c1916f114e216487188bca2df160c7c3916f1159498e7c388e898532324614890d0cd634bc41f87d7060613628bdc8f1227e219c46f9119254a20ec5f487bf0fda2d8c4f493549c4322848b68017063e153412888a3111e222c308889d23fe226c65187eb133a28bc37e884b18f638842b6516d89ee0c7a85fc33911c941260c2818704290c7e18f88a098e310c419c8aa122da1faa18fc31f04a231c42e080df217e412444b50bf802e3a14352869123ba40844e1847d07f242fc119865f22e22734240802303ba13ac18750bf8abe117485f504998e2094400b92630ab245ec55d91f111be)))) (q (q (ReplayFast.packedGroup 6 0x3b635e81630d290226450888b111a01c4044899f141a03b427b88a30c2247fc82c40ed941a005c35d80ed09ee222c5ecc88d002a36dc4518bd9113136de07d823309f605140a081d902352f664198bd91136178494d4bd9857609ac3bb883b10920bac7d88681037e15fc7244a0d9d0a1a9434881bb141a0f7c1694a0d8d4a2832044c08911411bc613281ed007608746db46e9882e2f62044c8990dd2022403884f71bb222b445d84ad0de2279c7f44dd980e21ba427b8dd89cc7117c5ff46e98dd2022403884f71cbb227444a889b1f0e223a4cfc99f112102264458089112a223439a883513fe39744514dd99bb21cd44464dd9906a27fc37888a29a2323a445f88f71a2221da044c6e900e2005c44880890ffe40a441b8f61133d20de1cb83991c96100c1c44089912220dc32b899f011211e457f83cd0946424c83f4c579db6473a4cfd2a910762fa47ac48378dd2283403846e98d461a5403889b70bfe180455b813705a50f7e3518695136e17fc55b8137813e11e41e683de80e301c445040ed8d76117409b866280e3225c038899f0d7e03b400b8837116222a481586e90d22315c2e6928e906f2264038899f01da376435f8017113a2aec2c988a30d22173451488369bb301c44cf86bf01da005c22e8663046208d48cd8c578d7e11743318e8523920b2c62ad1b7083e00ba4cfc897113231540768071133e1a9482b499f98aa267c076889d1576228c34885cd24b1315644c807108ba03b45cb86a518ad2e5e00b865a933f03b40388017115223b447588f123e222fc2c988f704d61a9434886690b9a20ec41e8b970fc21fb4407845d0a1a14ac30c832907770d5c204838e81db01c400b86bb01da22441dd831d046208d444b922b133e2b5662a887e8777222c44c889700e203b456a88910d76005c5ff83bb026f1aec21484f3012236f405c802b005204dc63cc63f0c7a16ac3094ad580e203b444880170d76117456a83bb9146267c91582330776223a56acab7136e173456a4c5591b63c244314205807609c40f684310e361ebc41a8753147a3ff428582049823078c0a18145019a427c082830f031a31e2508c1e302860514066811b037206dc31e84f10619267e21887c30fd631544474163a05a4192076c071002e1aec32e4071914203b46ec8071043208c411a899e80e301c407686a7142103b64508899112e37640768e630466222c448888d02c6227441d883d107e164c3f087d71821398e44b8dd91122058c41d8be90fc203b47318641088600d410980d7149a2272731cdd9112240240b14d8597d23b92076c89501da22c447688c717e621fa076cdd91cc64aa441d87ed0f7e2fa43f08d850c8203b445a88af10e229340fe844281db19048da81ed03e2220c43e887316c603b44f4833312b1398e45488eb117e21dc47891b512ba07b4076883b107e1f843ab87430fae293421c821d164a02bc07280dd164232fc6fb84d69bb301c435189b70d2a40b483688a100e21a8c34a80170cba086415b8ab7112a2f8442086e711161ece1ce888c80e301c43d98a5b922624244858a5b12291ece3d988989b3324fc8928d988f67228403888a31b2649048b291070f662c6a6c9d1f111d50ac62188cf51c1102265fb821104260ac40444c5588621c0c4cb8339154243e428685cd20c12fde0188087009501c603886bd17ee315444a499b8c82266c1084c558c2a01c435e8c551115361680492a898e3264c47146438c861d748f340718c2a01c4445889517ee31564518c5511423ee44468fd51cb9315647a88f7117e12b48224bf7916224a44959121208a231a534c8a3111e466444b407194220864118823500e11e76231879d0945118e1ed84629423005c32e479d812e0244187446387a618fa038d22b00e2015489d88711b0a2842038c0551151005e0388485002e1e742a3846300e21a6c8b48a0d89ee45ea3f9c85517ee229a3cec07108fe2834038801708c6301434d8695056e173453485590aaa3154915917b091635dc731889918e2098c54e82190f3a22bc47588c51bba24223cec7f31bb2364c3ce47f3915223a445f8ed10fe61b9c684479d8f3a22f2638c8df11e231c448d4e6390fe220c43b887d10ea21ec3cec4310f39315600b8a6908c61564038869b046a2a72620c87710fa40ec43a4a69941a01c400b84630d361a5415b8c4118aa48ac8bd889d091635dc131886f111622344198a6910b6377442f4a69839a225c0718a689a2721f42c0888080ff01fc4284cffa28623c262acc410abe118c03880170d361a54602932b15ca122c67f82cd20420fe43fa86770312315432c801307220ec45704c5581760c3a620ca0d00e2005c231869b0aa62b645e5c237153b117c32f47a5800e1e9423c4a0d80e2005c231869b04a2420453f917a920f12243fa8e4f031a19e2231c07108fe01c400b84630a9a47a42a384f71146226430892e92536212490c8ca890cf37142448e4e88c701c423f84628a470c3c8de809b14dd118e2318071002e148c2ac8555113248ac43388971796241a433cc4111e1148e2318071002e2a742a9886718aa344c506907d0a45219e4338924953b118c038855f153a2b64458892b122e218c43f91211496231a698c8c5115e21f449088eb1cc624225e5c61526561acc67f857f229a44ac5e588bb11ca) (q (ReplayFast.packedGroup 6 0x22ec017831b115207d410288a706c248ac86d4205a276081445a85d70cfe212460d8742863722ec454846708fe064c32188a706c24bc486d8aaf0f7a1efc0f78a0b10920cd462e86dd12ae1e9c59083ab06560c6a321c1f50c8622d463ac5d70cfe0ac615888488c87229445c81f5159215fc4ad883b056348ac3a141778de211fc04486f102ee2282102c55318e905de25e84b909761294158889102ee33d410285590c8533d635f84a5040a08d4331845d0c8707b42188b7106c2446478488e4840b09c40f681f5157a49c43214177856222440f6820508621d343a792f102ee151c2a988d882ef31d4218874d0f862dc43a7884706c2468447284f702ed31d622e84291e0e004c7bb4c11846a304478342b198ea10c40f681f5056209c43a6871b0f861d3c41a8753108e4bc40e0802f0afe36645648cf508262342564c6bb0aa610a45644d99917a38244724ce388262312649c1d91ea131d645f88f7208a23d2613c6bd046a078c64984c9014631d23cec63d184e18da378c89901121bc444588910f3a40ac25284311b3241f444e8dc119c6228a6cccdd722da36623cec4c5098640ac3ce9029116a00bc35382cb0d26181c8308ba7974e122c05d5061916622e42c19057962a40ee53e8666a05340ac26184c520521e72818c2cb204540a626284c32052122c65a802f174f4cac35382cb0d2606bc6df830a8f3b1a9c454802f03da0b2c34985cd035e181c3ce91e92656122c475857f01760c341858219046a098c60c885a8f3b23bc0f688f111ea09c45d3916f0b06498c335814f107620f43f087430ff62cec65287830a361434475854d0f3a03b2815c88b15b22244814cdd71141406e26184c5201300bc800c2cb1f9b1a8c300869299eb33d46d44fb99236264c46f4f91912e2cdc4474f598b9e23ba378c6f111150ac646782b1127d1bc644886f111193d5e13281ed08252b96357854715ca196a7a9c3d5085d3d462aa8636950b10945424f098bae338a772cce11cae260476ac03d0885395e2cb8e569da310cc7a84c978b02325a03ac00500e93b261148f568cef19dc62c4dfb8a0647526e0c6151bf51ad635a90f318690fc610e8dc0865f0fc41974c118d8230425d7c06f00651fa629387e880eb42bc03a46d9896e1b62557c365155d19de33b8bae9d53008484d411383ea044a749c69d1d613996162930c98bf008462f4e4983da4002543c01d150d0d6e26091c883bb07741ad4dfb8a4e44aa053c6ab014d1ff61df87fc9bb310041b64dc5877e3a4a6dfc18f1ea5345e4c086ef12ae345c4bc4db783da39945cf443f959a20bc373882b133a209410f826511da23bc5c3897b06ca10fa6a9c4cf1de9345e2ed810f0a5933fe2ed8ec90a59323e2ec8956986307bc7284b1f857a17b43434827895a31721dcc8271091022644f807180e211fc044438ba52e235c45e8ddd10e902260448c8f116102261c58071077241f467f8089186213dc58f8c8f871601c41dc907d19fe022468b8c30963f22a445688a7163e22ba618cc8f1249022603883b909ee0dcc67f808920fa0e2c618888b1a2f2264601c5d7180530c648788b5124a23c489f88cb223e246c0578e09109221345f487bf0e861f5c670845503e2135c618836316423e4267fc0891145323e48788b5227e232c91988de87730ee4038838b01121ac435988a311161844601cc43109a1f5c44a84ad0d0b134c057888c8a470aec67f43b980e211fc044838b00e2148c8f488670771148e03887f509120e2c0448523120e393c8938a7f1132300c3424c2990662232342c6851169300e448889d225610c44518c4310922fa490984428a4702241c58071002e300c8cd87f5265606240c68489143a08d468b85230279300e044838b07712b762c08f82877348ac4458d11266e10c43e1871b108e1ebc8ab8443007622221c5c071002e0ee435785a70cf21fd4128847f15ba061c31b85f70c7e062c56c865d0cb608dc1c5813f17cf141408d43b980e211fc1dc4ae58d5e37142d984f90fea062c0c38c1d21fa18fa56ec48909161fd452f8679030e1ede31f8c9108550ee603882512456022456c801711164cdc12886af00aa2b64688848b0fea297c0ef86790c6e3244131818b0b9a184c0dc813d043221bc6148cf10d01022603880170d36197404483b92102354a1dcc071002e1a6c32e82190d2a0adc3db907d08fe222c91583b88f6f01c434d80890d2a30148bd902115ba0ffc5b991b2811301c456c869b180a1a540dd82d3013e02221dcc88d112221bc6df8894811340b40ad847909120c9c1dc4071802e022403887b70d7e28a24c2c0fd1b791ede4c287b71122283644c889d0bae49a4424884d0fae37ec44a4985802e0224038823101da228a3dbc0170112279403840ed8d4e1972038c08900e2228400b86bf0cba0864445922b10de09c45f34071914201c407687b709ee26124cfcc8f163526169158985133e22c24c2c899130a23a447b887711e223bc7348b1b04e22ae463d4985930a18449348847145e47824c2d18f20691ede076808900e2005c35386950d22196c32e8a3515ca0b2c22f8985002648ac306886f07f20e4c1948c030f3b08643db889081db01c427b8899011248ac076879d133f22b489d88bb116612b4691479d802e022407680550d7a078c0b1c2350f39) (ReplayFast.packedGroup 6 0x2d121c3cedb070d0ed630d877905e10e1e1da802e84371a6c8fe412590de225c092888c833b02ac2694195909220343e9819509ad04960928898832b1a1c172861e824b22543698891070e065432282050f2e049425685d71e6e2cdc2b183f104362b6a092c23f08ce21b410d8adb0eee1f4c406819d024a12ac29485db12ae133c2ca85970c2e347c4c044cf839a086c2188b7f17f21f743f284cf0e362864178856f83f62d42294c1cd0436187c26782f105de098c15b8c5b1d9e1fd2092c21b039a038c2188f370ade176c2ec81251afe395c4c141258fba1f9c555873708aa14a4092456f9e6e086c0e68adb101a038c218856f1b06187c5d68597081e0d8c4c086ef16461cc43f58db312ad2c8e5ef897895b71f845f487571afe2b6a3cbc8910da60e1c60787971b6e10c44728b371c7e12ac3ca879314c2282c4e98ee516463f2455047978f2e223c71fc361177d303e44886d3070e303c4518db7895a175c6db419d9b8206742568db79e6e158a0cec80d1b821fe449985810339303e1b9811d07e12b6e01d8f108da71b4c44e456f9c7e2dfa1c3c89710de065432282050d364cc42bf86d3111a0e1c44a43f197d21c343ab83f0870f22442b787770fa6227444c869b162a1ed44cb84471cae02bc1c384d88adf10c45f48ed50fc24dfa1c3c0af09a632fc25282791dda1a520cac6d30c8a08141c3887f10ee21ec43e888711062aec4448cf5110622047998194870f1b4c3228205047e15bc1c388319252491449f456f8da61914102823f08ce20c4489892911ea233c48f8937181e33d4498915b15b6173c3fc880d033b186c30c81cb038a103c2e7843112ae32fc39d87a1007a3cdc76a8b0b0ffa1ebc2b789d3033a25ea6a9c02f05a20ed256dc7570e1a2fa43f08373123e24dc4898931176a0fc2418c6d30c8a081423388911aa62314484891b086233d4418891912b62fac41d891b12324b2441e880f0ff62b6a6ccc02f1b2725dc0378eb295b71efc48b8adb0e86009425581ef1de9354e36988910c8a08146a9859320ad361601484c506aa3b626a9c8cb1b0a20ec582892d19eb2e9466dc9a7076a00bc656c15f151e25da1dac029098a01b483c901500160d561da8354974b130c76d83b30c0a11e457f911b04ae15f25c6d01500151f66295867106ca357a338caa10a56360c1b1833c8ac710c45d683650fa620344248f35163e1b443ec86ee870f296c2b183870ce2245c462910722ca2e3458046718ce2448473b88c68ce32aec656456391ee49c44688921127209ec2c9867110761f845f48ba50ac6293256dc91b123220c461689c719491b4e32282050da61abc56d4cad886233d45578fd514ee2c6c0d38aa48da721bc4508891195a336c21886d3118a242488387b08da710c46a9890b118e2c0441d88351b1627fc5238a77057a1b4a6a9c895111a33d62568431160220ec41a883f0f7e362c4ff87d7163e13446a984d299b7234477388f6995b19141028c75a5ca1a8c816909918e91b4e580883b17d21b4a63ac6a325ca2e9e8ae869487b311742a68662863f01c425d83d9113229fc18f4a0d9b2623da1ecc899112201c425c8a0d14fe12f425283d888a7273418743d98862228444b802f111e076c97883390f7a114c1ec8a61003e109c2e6921f1743322c8a849b99372222a506c553174d26e64dc8a0d17421ac44334bd9945e1cd25d0cbd900e212945d08da9108e28bc613c88d18071cd44504bd980e212ec25c86bb0a8e2e9c27b8bd911412e9e35d845d0852198c7b08f76974301c425d88a28fff11743ff4a0d913211fc03884bb141a0c7a564d23f11890c7e44e831f114528364488071097612e425e84a5266e228c3418849111a00bc45087bf208e4bc42bf8ac9111d26e603884bb094a21cc444847f208a221a4cdc0fb09f6190e0a281410356046a158c5810b9e265c3fd844719b60c6a14fc69d21e9081644f82b1040a0a7a1f0d023005d0a7e44c83e1053e190c4488a0d1145190e8028891053e27942a98a6911290a7e03884c3098a1a9c118802f05961a4c0d7830d053e0c1a1f0c071094a21c443b843107c2220c3218c751111190e038887107c2220c43b8431098613143539065005e1a4c303888124562e9c443871b106a2ea21f0d01b00aa155461343ab87c23e4a158c8991116081444882b10756227460188a287570ac403883ab094a1a6c32188948de308cc2ac865c8c8721bc84088670c86223444e889b112e214c2c085cf08622eb45b38363101a204c3f087d7166a143c6ed80e08c8708cc32e85591f223ee21d5c071094a0eaa2d4ca0b145e1f0c5d0899a8757228444a888d17fa1cd2158c071094a0eac2d4825111122a5421882b08b5312944508cad11190eae1d5825110dd0eae03884c50986190c1d585a91cc50eae03886a30aa6197410c88a10986131435183ab1f9a00ba1d5c2b713720b4c0d683ab0afe18da321c6a30c86228437885f30d260b4c0d681b3073e15fc92a46f19136425c44746438d46154c32e82190c8617cc34982b705a606b431b857f11420eae33388410dce0eaa321c8a10a122f84420802f0dce3f3415b83ab8f66225218dcf6d166a0e9a102c089113d05de11a85590cc50226378808902ee11fc494417791da10c46db88b08113022437884bb097212f425281772276))) (q (ReplayFast.packedGroup 6 0x2e946c98562927b086c064907d0df220c6451924311311be6418821b8192086c1188645040a0a2c108870501fa03d427b8d7e8bb32d443d78be913fe20ec333918f075f12b496c42b193162d4210dc0c90c8a081410d86bd05620e3680085d88563032410d84f71122225444c86bd0a8e226c45185e1163621245f48f5b0cb9086e4488899112a03248f484f704361a9c322820505921a5425286930b9a2284284889b086221bc44e91ff1f0e2fac81a908f175a07bc20a836319f1086e44880c923d213dc44a821b111224fc8c7905684371844256867f1092211c5f48a2f071a19ac8ef8b5103f633c2106cedb005d049607d9126819322441588645040a31d4064821b024a0ac4128820d113222842188895112e0ebc333883b106a1f845f489ff16c633845a883330df221b401c8f128df3209c44d43af8b12226a064c21b024a0ac4128820d075e032447688e911d623dc73488ef11ea1b96256904e875f1a8c61240c9913204941588251041a08cc10d86150c8a081411f8467075e0324450866710761f845f48b51006a2e8c10943a7874e1ff44ef40c9875e03244868589122503261d7843103ea032465585890b3a167c25688c90b523f543de87d1163e24f2064c431119e24fc892893123062abc33f8d230b1a162c4248847109a1efc37e87d708aa376c1b186f30dde1be43cf80c916510ebe21889091242247c7408ae916350ac6448889d041a086c3228205024a0ebc372915b08ce226444b8895114210c444d85cf17522fac847883d0666103c158430391920c0c7d54b379bda24da483cb4b123d1b9614b869b0cf217143fa890703063e7c7d743af841a086c09283af22b6296c3728b37125623444908939127e24cc4368dc1151b2c145468b66966f456c30884ad0cfe211c4258a2f101e199c467931b126d0ebe1d78645040a049414b800509161fd40788fae875f083410d83af22b6296c4508667106a27fc59b46e5941a296c3728b37933e228a372c2330862211c2d488a0875f083410d8645040a049414b8b730a0e0c941d786e500da019c7d7876702023dbc010818d056e19e459b82d9112a00b42178be3102e00d45a887af13fe228c433c4ad10cd2f8e44a8b371ec2195c32a8899072e29a259bc8bf11d623c447b88ef192e216a54ec909121e243464b885e875f08343228205075e0492433c6110d0d1b96907825f004200743b39286875f0a5c1199127042203dc6bf420d8c8a08144338505041a364c3518b37156d08360928645040a4dbc1bf917310ce1914102812504360944106936f075e42ac1bf84a500de0b640178e4704b60fdc6df81e504c618ec31c88910aa619546388817006a1b945a843af86fe323454e8d8e86ff01bc5f183d508f1083609288670c8a0814565936f00de08348b9815f08f20ebc838420d8c8a0814092886704a24dbc0378233041a0b6412d826311224d04109803506fd31c64948c71123d08363228205024a219c128936f04662b2c1064aad88622ab2106c20d175e449c54ec03504c622441bfcb5117d220ec92b420d975e08347cf8c8d06fd219e10d8645040a04944338cf50d364202433c21b0c8a081409285030a0a37dc364800b141a01bc54e8e631db2219c5f1825b22e6323416c486780de219a76cc2131ed200d41d78b5108f21ebc25292669cc71d9c080818b1f3d2a7611986f1153937de14b93610fe9283650688ec87ab0ebc7b3437f80de41e423c8253075e4e1a10dc645040a049410d837f07aa4b94351902d09f213ec0178cb1898a3b621eac37f0c8a0814092821b09ee13ec78483d50a9a3bb44d98df70426083c01a826326ae398a1eac4fb0c8a0814092821b13663c446fb84fb09f21914102820f1ed21984149845f267a0d2c658852507aa3d7a788c06f224e08cc4048293267a130c262868d005e09840d481b102793c2627d812509ee26cc07e86452686081277acf091251007e00f8ef49cc722547318b4b1e1324dc4718f8912613bd600e85c69ddb23b4478916f11e93ace7c488bc9cc72d2c494437f8c8a0814092821b09ee0dfc27d89b31bef2bfc6dbc06f241e219e104803286ff049427b837f0a8e191410284fb1b6e008427c866108be219c1a5842501f63d7c658933d001536de7b38f69042203f46bfcbf7241d2ba62d4884690cf3da42da834b18390dfe27b8645040a049410d88a3112a12b46548847145e43ec450421b90ce0a5c10d84f70ce6122424587f506fe3ebc7b4806f1f3e195452081550f2f48142924125824a2262369ccf10ec62ba2092c645040a049436987971afe31d427b88cb0b9e23226bfc8d10bc2354627b88c89a3f26046fb4b37a05a42623cbc8910f2e3b9c43747978c8a081409286d30f2e2282572c32b1aa11e5e572821b0f2e24e427b86108f2f086c27b8dc08da7049432282050f2e20ec42486d311862cdc4678b1b11a213dc4648c7523f5303e01784c50d290e1e6c98386966f230c10d8b1b11a11b4e3698894962f391c0b246d38c8a08140928b3704361e5c41d8b170da6221c30a84f723bd2c5e0928b370f2e20ec3228b1704092cde43788910ef239da58bc21b160222823cbc79710dd2ba60f78cf895b71f5c78b4797962e22423bcc4ad11451cc61b08ae88da731d444145d9a05a158e0178529898a0b4434a44cf9e62) (q (ReplayFast.packedGroup 6 0xac309850508fa140c7b3800b26a236f2065c0c919f20d44033804d25a6032c15a8427084600bc7b3806d04be12046de876702ba2d547d742b59e9a1aec15a840705b241e463c863b08fa12046de84eb831a4a1a203c6bb0056101c04d84f308fa12046de865916aa4a1c0789318880f01b467842b58a0a11f40d08f670c76140c9b081e4809b032496982b5080e0b64015861306aa12040268505175e002a203c2b5019233e47a6835111420b6403684eb080e36f40c3817d04bd13ae1a88cf901923d344b9440781921aec31d857f111e22447be8896856b032467c8f4d06a2019c96982b5158e228401785f5111e224444b8339226a0f3e3f28a1916c50ad60648cf91e9a0d4403388a309d631e406492f701921aec31d857f0342223c4488e55056a0dbc12e8475005e101c1ab889911361784829889686df321c1e78009005e0dbc20344eb80ce33e406492d30d7601b411b80a509d6197a065c06719f2032435d8ed901960b64015806d0b92184c1aa8505001611f46de8f6726a1172687384271ece097c82d81831b79032e0648cf90d763b6403383511e9a41e463c80cb158e00bc64885f51caa36f40258c5e819731dc31b8f670196172472a818d1f5d3b660338cf91db20322767c8bf118e22f481e88c49a4723d4494891f207a238a63cc1e502fa061c12c4ac780562e34309406799f2032435d8555002a2b1c25c84bd005e076403382330cc6050c27081b90c79019e67c80c91e9a1aec2aa8ac7097212f401781d9002a0d4463c81d90aaa3d3435d865b09c2019c31e4c799d6a25cc31e4ac799f22b1c0ec8029005a032435d8555002a196c63c8d2312fa04fc753c18d1b79348e273863c98f3076463c80c8992732ac6914c798aaa1aec615c4e70c7d019e014802d036a25f41308259027e019c7054ac7819233e435d85551e9a2b1c119866318f20b6483c8c2b01ee36f263cc02b1b7a139c0ef8c78958f032467c86bb0aaa3d3456382d9005e12046de81df1922060c15a8258958f33e42aa80c90d7600ac56386131e06139c61dc6350c7a06246de4ac7819233e40d08ac692e710244508891111a2264447889710de3a9c1b0833912e52b1e0648cf9158e032467c85551876077c6de4c3b81920adc35d86370b9a228c44c8c3b111d2b1e03686bb0aaa0294275865a86a3032467c86bb0a8e0d4425c84bd192600bc7768ac71d6a06b40d98a830c6e16dc8384ac79d9e019c5fb85c318be008c2138ac715053b3e12d82611ece06a45414e81835a18f2649ccf901920d4425e84b919250d4667c854701923d3435d83511d0200b416c90791e1211f42408dbd1afe3b3a784c5470d7612046de85c303be3242740c0c919f20d4427b8e811dda11f42408dbd16aa35fa776c5471db31aec767c2370cb93a060648c938a8e1aec00a802f03b22a0c24081d90a8e170c0118c9301f225f409f43518a8e032435d802b0052196c27b86130902139c2e1863486430c841a84e69846a48f2046c08d061d33e6064847f19ea032423f84f719f139963f0889b113a36ac4474df795aa245a10dc6b1043537b623f8cf49aff03f49434cf99142226444e889b19f22ea2691c92b11ca40f44904ac99592231a67cc83b0fda328c4474c3b86c230ea67ad24711452e361aa806d20f22e321aac02900560d52678ce471b79327e1648694991b24e42c9892098e321fc444888720ba21f2603d2cf0ccd2fae019809381262dd25f1c7eb169d2e9611a86bd0aaa19725d1d38512512e3e1048b75a01a097a5a5c63f0c6a06bc0f243d587aa15f258fc8f52626221c48f886b11c619046ab43f187e22122553caa716850f463338b012406162443e4397872e0e541e8842e9637105c44a4a7f8e3a03a24cdc54f0466266a1c5c38b114d29f6484890f11ae36ac4864a699186243c489890d259221ea52dd03908f1283699688f093bf243449688dd044e219249ecb75169d219e68988828fdf225c44d85811139024e049804c8edf2e3c937438d835e050a15ac18f0569086e3b7933082c71fbc33541338ece0962064c38d019208c432282050516084409986bd1cca1c1410d816310ce2fdc12f4867993e1d9a0b1c28b0e0a14140b18ecf02010e3606481330d7a1914102838d1132224444a81330436032456c88a1112e1de40b186bd14d2154c43788a30cba08642188aaf1eb6214c01d87af0f6a2fa455689d3132e1b8c61f8c8106c63c5237cc849075f2fa4929416395b21af40f1855502c504ce0648645040a0ebc382828b04621be435382c901da3994183813321bd1be61d780c904621914102828b042200d410d8a7f0df2283448b89251252164c81d8b508df3086c06483af14fe283452d82310c8a08141458211006a1c1406b81f505ba08fc37c8b510f5e1ed45f489ff132e20ec4338a4d0cce167488f883b0cd6199c61f90a890cf24848b28b1a8df303241d78a7f11410ebe10d80c90c8a081449e83af0d4e0b2434a89dd0d26130c30681af0bb2224437c88971142226c7ad8a7d16091be635382c9060e0c3414780ba8bb30b2433b43af843624f4433915b14b6283437c90350bb2199c41d88350fc227fc1d78889124207f42874867912a22440648645040a24f44518677056e219c4ef8c071091277e2568a7110cd24f610d80c90c8a081483e893d0d4e) (ReplayFast.packedGroup 6 0x12e400f84df0a82352c037802f16ea0dbc00f84f509fa1294131847f22b6191226fc36f09be414400f84fd0a0213fc1b784eb005a002c03789b985b2138a275c9b914de13ac29a49b9937200bc29a800b03622a3a4dcd315036a2a3c00544df89be0dba4c2c02909c525ce2fe81db15be31dc27287c492c7164c73847ff8ece097a3cbc417211d191645086450cd1138e58b826089c31384271865a8c8b20ec41a87e113fe32a447b8939126624846d588e489bf136c26f865a8c5b05947cf436f86de007c27a850109fe18b435f8a37001601bc73184810e0a40fa316c01f09fa18b42768d4a8c5b0dbc23f801f0a0213fc015802d00160b6483c431d863a23c2307cb1511ed0c867ce83208beb368449045798af2225a277c593112d0dbe00f84ef005a13fc28084fd001601bc23c83cd06de128e57f84a302ca025c7cf436f89de007c28084ff001601bc23c83cd09fa00b4015836f05363e7c6438c5905b10d468ad917925fe199c41a89ff0d020d4434145c782b2097a277c01f09fa101c276c06f21d22d52275c1bb0c1d101e6a5801e87e31acc51b43d991ae237c5a488dc87ab45d4450436f803e13fc280800b00de41e472387f486a312b416f43219b4a237218fc8f711ca22244368d5712410c762e888ee85bf370c48a41a187e22d22099c6610706050a038c7ef112222544478f83112d007e00f80c9097601c474282d10d4a39cc099845d134e107c2798481017104ce064801f097601c463a80c9003e12ec038847f02661a9434885cd1d0a39cc0d089a70c0a456c7678d2308fa12046de91ad16e64a1c06b80f705be1f84287889685bf203441d8b67175221920d0c4bb0d2217344d3860507fe456c2e08ecf1a4636f4620827b12b620ec42087570dce08744488479056e095c12a82eb037e064406b8b188267032400f84bb00e23a143528691134e0ffc083d22f08f102267d088da809b0fec1c7401f81921914026801f011226e443786bf04620f6418f401f8192013400f8133020e0c72099c0c9003e11fc026813319ea0b1416386bf08ba0f648bf82c5058e3152099c01f0cee33d4064801f009a041e22e86bf0a9a196a052c09b09e5007e064804d08ba007c2a989da80cf3ad474082d8803f03246f68067014a041c02680c908fe04cc00f81a11ece171c6bf821b83063e7a0d0c47d019104ce2a684fb13661ffc0378db7052603f45ba8796820f032410d84f7020e11f47b385cb003a4d4427541078a0a140c005806f06fe12e425e802f1d6a06cc1ea8b74814b02940338107080e0a5c67a410780ce013427b80c90ffe26cc002806f1c8e36da052c0670192013422e8a5480cf019c05240cb839a214a033c0c908fe019c15b88a109ee228c9a68847145e2a2a033c067014b37b4064406780ce26cc0378bea80cf0134064847f00ce00bc25c934480cf153422e84bd00da0294277865a809b03243228cf9009a02244dc886f200a0c7a026c0c919f201340658705051608c41088107002a2fdc12f87670aaa019a083c9850e09032e0268cf901923d3408382c7058a032c2e488a1005e224409985f5034218b2099c8a312e604ca065c0c90d76151c01780cb06a23242083ccf901923d3402682df0642172458f8891020e17342fb8133911e225c56a913512c61f72083ccf9009a0b7c19080c90b923d344488b1f03b61aec656836f0afe228c5088a6509da04cc08381470379299689785e115a913b644784ed112e2b54553913492e744bc93e8ad489db248c81e891886df076c8a8842709da1f12190c1db01921aec2a38321150606d44b942df99f203247a6804d05be17341b785c911424b4c563802f0bea11f485b8a1104b2051c4488c93026704cc3fc8cb90ad904ce099888e94234c2c48c436f81921aec2a384f70c26032c5418c91216e31bc2e142df99f203247a6804d06420b7c9698c51005e18b472a836f08fa25ce85b82588c5b108c5328dbc85bf11f416f4119884604622e4c555002a3042190c0c90d76151c00a80670232109c85b835106421f3412c43518b6e36f2190c3211839046631e80cb83c236f2033c6bb046a2844783404d8192013408c8067036a06ec12c847d1ecd019e0648cf90d760d440338119009a064c7a680cb056e06b40d985c912e63194213862d1ece41c40b4916b01ae22844518897111e22444e887dd0fca265c4ff8a19107a462452884311f7e0cd44c14c6599f203247a6804d02320d4403386bb019606cc4b990eb1caa06cc6df8f9f1d4e3eba4b9c50508fa140c7b392088b9331dc31b8f6720e23e7c00e84ea819703242038f67084e032a203c25b26c6096208cc04d00ce33e40648f4d06a21aec08c84a5080e0adc0d988a111461a0c42488470fc228bc2e4897321d517262bf866904c6459c7cf8977111e44d4448440782321294026806719f203247a68351195a2284451888f112249fc0998848856b01bc4bb4119809a019c67c80c91e9a0d4435d82b5114225cc45182b721d615fc0d0888f112204cc08c888c856b019c67c80c91e9a0d4483c89771142228c4478891026620ec1e8888c82671f843f691352271032e35d8dbd02aa075431d81bd1b7e032a08cc8491076256c84486808197319408c404d80ce0d4467c80c91e9a4b4c02680cb056a0b6483c847d09023d9c0999286856b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x481c00980df04aa058c8b883df08b6196c00b84c50d1e0b4c0d990a1090611c4217857d1f4e0e446df818d153d0f7e06f84f704aa037c0b1855f0cb60e7c348860705a6027c2258dfa873f058c262868f05a606cc8508471089615f412bc18d2399095606f902d21a617cc55b84c5097609542aa8f3d0f39095606f8ab7098a40b498380df156e12ec86985f30d260adc816848502c627ac0d981ad073e15fc44688a1154e3ec4445410783824a2206fc16301be00ac01684c3205a1a543488485138617341fc83ff08f2428423d83df020e095412b915b13622b1c6ce852108b60ed457f8ef512252bfe3b2910312b52b1e1198e78936312142e081eb0322035c068850700262b1c22d89b0958f2bfc563892895ff456c4de88a0876b232c1da88c8958f24945a68916937b223c55089bd0fd6242493d890c937b2cac4968f8911390f7e06f84c302c640b48bd40df81be0f7c30690990d210f7e06f856302c6037c4f589bd181e0b4c34783de937b058c06f89eb0b9a121486988a1005e131434a809f08f20e6c5c189bc93d726dc34984c505a5037e0b1847b01be434c61086011f9a06b44f5879c954f20cc42086e711160e7444a49eb890a151c4508193090610ac875857f17c220ec3f087ed112e202444c888f0a1a0cb41b0889b0a5e178c7f18958901320ec94d889889474b0445840df8052037c348869314de0adc16781ad101212140b189b30b82128c22d865b0cbe14842ac82370412082c8b590a0894726cc8ad8163094a27ac44b84a3113a211444d85cf076a218c11388da901312140b18b73080e228444588091517128c534c89d113629962e78898901300542a78809133604fc10c8765236a035c4ea87590eaa1d5c4ce87751076463464e8a688a43196c242844f0a422612382c27b03fd037e01485cd037625f40d781b50e0a121434a816301be241c01485cd037625f40d781b50e0a12140b1869501be4c744f5c9b3002a456c2008233027603dc8504401911622840b191030381037e7d38013136617044f5845b072e037c200839093d74c742514705951e1c12483c45b0fe7156432d470596e6101c00a87050a9e1fa6940813e8ecb1fa443f470596e6101c0b184850945148632d8521089d128e44588a1113a226c2c183b504d620cc1d643b5918e3acc46143ad9136160c1d688631216231c0e680af07690eb644d889525362034616888e82c71a9c0b183ad0763130c53a43ad8d4e058c7a181d7875a00ba0b1c48508f60ec43538163098639cc34a8691002e0adc2e6860507fe28a4076865b08f208d422d805b114248ac0eb88b10eca21fa0ebd22b0fd222743b287f31159058e0eb848508f60ec41d686a7005e0b2c81886950d2642b45b984a50b9a06bc5478163080f15344f541639142222c0b18a290cb62274225803318a60c2c20382631246242c46d8583082e3112203c89d0fd209c444791ff163631120b1c88b1142241c01a8f23008a02ec915830d061608641318ce902c61fa20ebc3ad0d4e075c2618e7314c9075e4bb848508f60ec41d686a7005e0b2c0eb8693002617340d78fa7080e002c27d84a308b60e5c7eb89068947157c38244078d4e0eb41d88977005e0b2c34985cd08f6075c24284f9080e128c382ca290e09299634883ff205d241e4838521130b170406f4907889e3c845d841d7846a1a9c1658e6903ae1a54186808f19691c16450889d112e456c382885f10c621947c488588e0b1c143f4931116fd1c1646d8923121621fc316c417176a38f430c44a389f2157a203c34308b6440402443b1875a1a9c8169008875b1a9c2628f4686df1ac432d421388f2022c1d840bd80ce084c26282d100da14a47398e850d36096c64d82950179084e03382130d464b9467242138426019c00f86a7059239cc85d898e8427019c00f836f075a129426184070a8614e42a08501094601bc0178e6316ea0b3c6c990bb04c61a6c32a8c9b22b6084c01a8b370e0a456c48389730c5a277c4644973919e21ac471822712251c1647488bf10b6234c11388ea8643456c382916724460c82382cc7b10761f8444b83219b560c8442c80e310e9191671e8bf8880f019c1d684c306de007c28084a3000e01bc0178b750c160b3c6c990bb04c62a3c723869b035206c464d853509ea0db40998db70c8a23bc47a88eb080e313c3ba4645a2b601bc0198035120e226c450862d97de2ce2099c233026513ae16790ba8947427400f43ad803e0dbc6a5801f00ce1384002806f005e11e430483b3075a301425144e1859e41da26fd16105d5101e474926111e110061e9842e86df019c742801f09761a941a8ca75134d019e00f836f0a0213f4033806d01462612049cdbf0c71019e00f80930a7614041b7806706a21af45d2865b099245cc22f8117214d0d4603384eb003d019e00f80930a760dbc35d806712e64b4a033c01f06de024c29d84e10d7612e40338407005e2a3c0d48ade8127007c20085410126137c27a84fd0a0213fc1b79173001601bc27182b706a24cac1488c871f3d100604984df003e13f428084ff06de13248b9800b08021014037853509c6045c11a8a371dba0bcc57f862c8127137c00f84f50a020dbc25c86bf146e352c0378e63005e00cc382809289bf007c26f84eb9a9601bc27e850106de45cc4dc44df86de) (q (ReplayFast.packedGroup 6 0x1bdc05682ec8c8708dc2bcc0451a95112601b84e10086195c1cb44018086100423990a1006e058c224854307bf0f7c32d4449846e0a4c5ba89908803131426180370cae4acc1dacc1f005d01368d5829302fe097a021c037008601342248ff6809b010c01b83e10892197c330869b1309010e01b84f5008600dc1f08ee302c60ed420a804d0a863ab432e84010d36456c44e81eb0a4317344508be1107a20fc40787d70a42230c5a388bc8a4322540d9c6e9111d013601b83e10086058c0d98485089e456c01a888d114200dc419804d03d221ba0f5c699013e13fc52d41b3808600dc1f083b5080200a40b184850896443c2e081eb0a0206ca200c163006e100420ac60907111006017860b20ee1a440db865307ff14d427f836c87c31a8c68a40dfa2b622741ff8be101be20fc4618f7b1179037e5f08895107a20fc40787d701be07345a2888e876b00dc26184c5076a12940218ee3132212140c98163214205a4446889d07c20ffe4b9891e87c32f8444a883f0fae04de26984d1015a32fa021c03709ea04dc01b84c3098a0ed4280804310324272021c4c5098600dc0b183e100de00bc0198b750c160b3c02186931c8e3ae21f0cd4b006d0f7e346931c876b150c32e868b005e04541d6c53509fe3762156c5f9136d04de09b80370a020ab21cbc3b10ac50ab684e825580de112c01941379dc600dc70b8ead0cc204dc0f4c8191a9504de2428163006e149c0249079056e227409b88cf122621ac498891f110e2f348828bb4826f04dc6b488731d3e215a0d9c2ad2142040e0b3810281bf359c42f40d59c960e5a026ce4912b622bc98f8854806f037c34d88a1006e037c35186a501aa06cc22d854d069a100426189b300de11e41e4804c836700dc06a84fb01be1a6c0d98d9303d106ce0d9889881ab058c44680d5006e037c351869b04aa0e366c9850503d307a41bf802e84ab2dcc22d825500920ca44378897113609ec5fa4255a2b60e7c44e825511310e1e3f08a4c84ab225c429889b0b9e2a3206ac03701be1a8c34d86a502c603541da8505070e1a3412a89a686ff130c12ac3b308f2140c8be41e98056361206ac03701be1a8c35280d5037e227444a888f10de225c05784170b2639d20dfcac7214106ce06f86a30d4a397206ac0df0d461a9444e80d5026f2254447886f112e214c20b85931c82402a06ac03701be1a6c06a8d930a0a140c658802f09860dfc00540d581be1a8c34d86a51132456c44e889b0b9e26f201bc0df0d36228401b801701be1a8c0b180d508b6198410c81bf026e06cc462839f119622942c988730382105472441b381aa06cc0dfc45b006e005c06f86a30d4a058c1a684010906113c015917109ee26cc8a787a50d3106ce06f86a3006e005c06a845b0cc208642bc8137073e0f8209bc45b006e005c06f86a30d361a940b18013036620dc241842f020f45c476d40d582c6223406f86a5112a005401b801701be1a8c0b180d5020e04dc34c81bf09ee47720dfc03702c6037c00b801501aa041c09b869903d21a8c3528c57002a005c3b2827b043a095401683ff205e42840028b0101f2046c420813f0dce06fc36a4255802e25f430681af0fd104de8b8825509ee04da12ad17105a629bc0d687e8820f037c35286a302c6041a0f4c0df0d4a1a8c00a81631336041e27b889d113220cc44d85cf111609ac1d640d581be1a94351889d002a00dc00b81630af209541ef86990b9a1c14083802923ba140c8d880d511622cac45340d5a45609ac0e0883b0eae21bc10e8e9b13aa00d406b844f0cae07a406a8642820f058c06f86a3006e00543828699002e0e3410c85210d32058c083897d002a070c06b813f035e00ba382c699002e08cc1c6802923ba2f9c0f4438d8d32005c1c685219db60ffc5b9902e871b00bc4be838c87bf15e415b83df020e2104373886f04f632721efc01704660f7c01481e9214220e408d43dfa2e20b4c537901c806f037c35286a302c61a6c252803709ee0f7c4464415907600d43f08fd9089d0f7e4508579111622540578def1f61095644e88970b26222c7d88895107a223c407841717f2214a01bc4c301be1a8c34d86a502c600dc1ef854f0802095445043b5919623242c183b48803116c1a684831f4e10bc1c7425581be1a9435181630d36130c12a91ff080100de0b180df0d4a1a6c35184c304aa48ac262915b03660474200845b0ab2198410c8521118e232c45288c91186233c4628873005e46d42e78e9b032631146238953006e10544bf4521a2b622841f0c88b1f6220ec29087e1006a113c194911284ab09541ef839f002a266a1efc0131516116c2a68f77090610ba12ad15b03660e7c450825507690e7e22d8a5484ab222c8818fb083674adc45040df83660f7c06f41b381be058c0d991bf0d29070e915883b0eae1c1443741b381be130c26283e104aa241c06f868f02c6131416981b30a0a0e7c0e189eb88e6112c28191808387121432f8471043215f42bf81c3089e00d44e1c8a1131f263c4528e4910e5263e0838521a45620ec3ab8f9710dd0e7e12a80df04662d6432f8017098613141cf83e084ab037c12a83df9b2614a41068d930a520f7c4c7869087bf18144d3425584aa116425d8b9684ab058c1ef825501be148422d89b1846e197a290c2370cba13dc2af43df81be) (ReplayFast.packedGroup 6 0x19ac07e8e6c8ca710245b24643890a0bf40248163002e120c8508643082a1aac0f088a1173a1eda20ad3231252238c49888cf110e22e45668361104a20ac4ce8aa10a5e179420a4643890a01248eb82fd806e01240b182fd24b618ce16483698d561a5217ec483214200dc1b4844d05fa0d1e7b3921123550bf61b48037090a120c850816300920bf403b83d10c520d1c27d8563801601bc27687a508f20fcc31c817d030e3e7a1b4c037090a120c850848700920bf403b8369059e0b442b186430c5218cc2924643929e05a4412882b145e2674450856511362c14462866b160a199c13f88d9005e163c55083dd25c515964918b05122d158e024803700ee0f44314852509f2382c0bf8f9f13590f464a1864d07a220921b4c049006e01dc0b1907906d23d9c12c815502fe05f40ac80151f1642ca1b4c94306d219321e8c8a107a2232493d88c487a3250c3268825145e0f421b4c6990b9a26cc415899d104a28bc95583690ac619ac58291668ac72a8446e43ff91b6242c5bd892482c712ec26184830856428417e8485006e0124262807707fe00bc470893b124e18041da81d502c60d84466879d0c7222dc135868d0afe060c33681bd17f620ea1ffc2fd009200dc03b84bb098613141ff8521876a00ba1ffc2fd009200dc03b84bb0986120c21590a102d2121c24284a51322064c30081d502c618e42e183ff0c8d058e25d84c30c020b3c0b144158bc638c21dac6010d56076c3ce43ad919a249c48e825d06c224bc49d88852676256c96b883b065a1f843f68e411f3a14bc060872886d32c9c49142fd806e012492d42f38c8e20944178a2f0dce4aa4361410380d6296a024c4fd09ea11ec24280490b9a17e401b915b0759012624290a1076a0da4024869102061aac0b381eb89fe1a641698415036e0db429a4167805607aa081c6990d2200dc2e085210d9a0bcc17c82fd09fe059c68d80051032040a0b3c5c10a02492c0b3819101ae158c49a891d169a24ea2b1c53715f24642234c92f123a21a4466846911090ed627a83b4875b158c32383ac876b0da40248037076a12142fc86910d5610068fc889e876b00dc242847b22b610042e683b50c8e158e412882b145e203c333893712262d1c4714401806e0da4242847b0a4201248ad90a102d2159408e86910d321b3416682f305f20bf416e802f07ba158c1cd84010c8e23844978911126a24ec1da85d50cce1b4441e8745101e073c5a24401a2b620944158401145e203c33389371226238c49884170baa1bea2b1c4850b82456c850902f000a32640b3819101ae43fc51788210cce14de88489368a43182c83b84118d220b2c3664401904a20ac37e880f0ad61ae21b4c4f506d2121401b84bb098a130c2528049005e42840b4819307be0ffc32388e11222247449d88cd17c220ec41f87e10fae2cfc26984d1015a34d21ffc825105a28bc3eb8d7d17c2244c46784d309a202b42088d3487bf1aac7a1436b8c1604541ff4369806e129425d848509ea456c1b488e1122224d4738893a86d3191c4128a2f0cce086e49b891316f6238a097c5811c36191a06fc693025e1b32024c4fd00910136022804c8093037c10d8049006e2f5c29b8d8d21fd086e26184c5005e04b6167931c81bf11ec01b812d09c213fc2428c130c1226ac52d4049809213d406f404986d2138402485f90d320b4427f802f2142140410d4043925e247449d886904ba2c14021883a8437002c037847907e60fec29a811703be18e40c7821a809311ec242803706d21384609860906d60b2402489ab12bd01261b4803718261824276846500910ed68ad83ad91c2244449a879712750dae01b8c130c121384366856286d3130c26284bb025a17e41da802f0d1a058a176c42b0c710976497891d0b1224ea0b1d0a1090611cc0aa81d50856024c12e412d825a0b24850848308e64cbc0aa8990825b121401b84c3098a12ec36692b10769010e3f08a590a1e332c0718884806f00dc27e812d006e058c1b5841506d6010c01b845b09ea150432d869b21a6456c09686a5102a08640b182ed06520d0c52d836900d600bc83b82b7113a22845f0889510821b9c3d98df1115d070e3ab81c317ba22921b4c45b0a8214041b4436b808600dc22d84f50a82196c34d90d322b604b4352881502c6130c17683431a36150440a84f522b60bb4226847300650bb610c845b089e120c01a842f07323d844e1412d8086116c01b85410cb61a9486988150a020bb41d684e107be0dac85284ff022e002c096806f072a113401943df89da0da68d48483001610bc1b4838e875b00dc021845b0a820f7a021c04305db13f401b4043806e13d402140df89fe46c2021c04309063de2021c03702c60bb402186a30a7617e41d640438802113c176803702c6010c20a8579009236740038a5a8087100424282ed08f6010c01b8163094a130c26280df0a8608cc32d80490d16001c017836d0893045429a440185da11ec021803702c6195c32c848522b6227429083ad8d221a4c26282d3036e0eb2176c03705da1a8c81685f90a520ed2176c47b080211248508169089e058c242915b0086086401b8643046601246ce907908f20adc1cd88a1113a2234447889b112e225420b908f0baa08fc582927b1be22d3441e8775066e1fec2b98147018605447cf874104c6))) (q (ReplayFast.packedGroup 6 0x55c85081e115a600bc8e2829c82af014c3558049069242dc1648c1708f242840f0920a81bf012406f80f3806e012402980ab090a055c07981c30d56085c2ff90a103c200bc16680ab053b227c4508647104a20b451787d70cce19ac9c7857f04c618fc551830a842f014c3558049042e42840f08ad3005d070e0ab8065006e012402980ab090e42840e185c309f6149427c81850016040c2ff84210c71040e081802e8427244444288b7127623348f98ed31a1103ce032805301e618cc0e140f3806e014c02480ab0c521494850848301e613e42b141c3806e12141e8889e82af00dc029848500ca012405580a7090e42840ab84010b86149406b80f92066228495481c31075055e02980650c0204b6167869880cb014c26184c5005e180403286ab1e81019601b8049098613140178065025a0d342528485264102ae29e807680cb01940298049015615240ab80452142095c05d4157806e012405580530a92130c262802f0c0212942428487214204b42e181d50a4a18e431b80f90812084c3558e1d104a20b451787d725521ae2055c053098613140178601006e121c85081d502ae0f7c35582cb00ee02aa109c911110a22dc6fe893a82af130c262802f025a12942428037264101960328990817703f42924065936601947f884c5017600dc2528053090a42840ea812d26421aac165829d0615037e1a68329006e121444f88a1244e253a032c9911366014c3008037090e42840ea8d4b00ee019435582cb015718dc6df90ec80cb00dc24284a5025a47e44888885116e24ec6b688cc80a711ec055804900a60d341a480df00ca0d0c0228485071a0fec0ab9055005e181410990a082af02ac032815687f70fec2e5406581be012402983490156130c2628343008a00bc303803308ee01940118cc307f7063c0c68b80868702ac0248053068625d206fc485006e014c1948049069a02ac1c691c080a702ac024803701be4284241848509fa014c1fd8007008a2ebc27b8257082219b430282128cdb10bc1b8866c882303dc6668b8087f725dc055438f8a5624a2029c0ab09ee00dc2428053113e191c4128a2f203e2282029c0ab01be014c0558157890a00dc303815588221a6206fc0ab0986131427b80df005e02ac23890a124a236fc0c6850317020fea06fc037090a130c241842f08e211cc8508155098a02ac0248f211322181c0ab92510afe36fc27e85030a0a3e9c005866d00661ca401a838f01be0b2c450894b131d1ca628289ea87f725d40554317844a21ba12ad22b128621bc4458f9b1141055626284c31b3202ae23d8037113e0124055834d090a0c5a055c3fb04aa02ac0aa84f5002e13ec85080fd0a4a13e46df87068e0b03e409e43fb806e1c1444f432387f60c8c52d4705890a09548d344ed859e35ea17ec609005d095605582fd00920d3412a84ed136601bc23c83c907f60e3c1c885510025095617e8255136513b605582fd09da26ca17ec15505f90b86168806d1c8d055624282e081570bf4055847302aa3fac4d94155890a469c85080ab098a130c01782cf02aa14de54789b2815702ac17e43178652472a10dc9430c9d02ae26284c3005e0c5c2398feb090a064c8ad90a102d212946a58647104a20ac4168a61145e203c4ce87d70cce086c4988537126e244c8a485cf12f6134c3618b6f0c3602ac08f897e862f121426184c5094a0124017812d06e610f491583168df733243268825145e199c96646d5a22a329a367c0d716ae225a361c3c309a10c5e323882d0fae2094517915f062e0f0c8c886b989a2244a18bc64722be209451787c3062e0cf43c191910a6e247c36788868cdb15747ae43d5945e0f52179c54502790bb644a8ccf1119012601b8049113d058e6c9805386fe12146a9404988f6058c02480370cda17cc03b82f300a600ac24390a10906322c282842b0c72061c0c28fd080a70bcc33686b902c617cc02984872142322c17682138a0a00b41d98213001615f40228f2523a50bce0b1866d0be6014c34c81630cda1ae4361805302b60adc16682f28d871b0c33686b90c8e209451782ed205a1aac95442ed8cda012401b8077005e058c2f980530d3206b4243848319160bb2361c66d02c6014c0ad88a08d73058c02985f306fe26d2336c163156613dc290463180d611e2290c89d1792225a1bfc50506fd0ed64a186308437199c4944053843612ec2618049006e014c4c88521126a01dc1da4521806e014c47084bb1222058c4c8821b0d1624ec25290a108e219b47384053843600dc25d8049098a130c02980770a411a2e3508d0280a713142618053005d19b62bf925080a7129425d866d02c6121402986070c8e209451790a108e2199c0ab857f0af9014e323882d0fae20ac3cc891311c624dc1b0841700a60dea336c4bb009212941ff421b82c6130c25d821b0be6012401b8077090e42842418471191610ac321c57d02fa18e210dc037113e12ec25284850c86223c10d8647104a28bc5878b7b2545190e26284c31b32058e23d816305fb00dc44f41638c86120c33689cd090a0bf40248163002e428434580a70d5607843db857f031a467435c85cd0bfe00bc166830704321934412882b145e267433392aa8d731aac31e879d042e0fcc817468ba2c62bec8ad80fd233a26ca336c64305fa2acc57c90a117c2) (q (ReplayFast.packedGroup 6 0x50448688c91232376c88e8e5b1f4905065178a0b24f623144848fbf16c619ac361827d1305041647788f515ee23aa049c0931365018610d8037094a040c30a8043234a0184029837303262094411882d14162aac3eb8e0f112a2d8c26886c32251036659a81c280c323a447788bf11da21dc47a827b043e2b343fb8825104620bc52c85910b1e1d5455586e7187e1bdc377874b00c21c6c22a81ef01570d8c4bc40618c822cec0ff80d92021014e2338037094a010c08180ab053e014c10280610862191c4128823145e2aac6be8b071745018647488ef117e23b445488d311ea09ac1b08647104a208c52c8a2f0ec22aac4b08c3f0cd248842b485910c82093c0308e0680a7040c055829f0086064c25281df00a62444466892711c224ec97887bd0f7e28bc3e9866b04fa102a029c1df015608fc01b8103053e07d40218615094a253c2188825104620b452c8a0b145e2aac3eb92f300a6383c9168b63187e19ac33384d10d860dd42c883ab215102ae02180370156081420a8103008601dc30084c30d3a1e740d68f008157040c055829d136502ae08191a50086064c05583ad11c102ae01b8103234a45da021c4f502061294021829f020a02ac280909d01264c8208ac6c50c99024e30082cf00de2a3c12d81a91ece109404941058206010c14f8037098605040828115123a16bc48f4115837a47e408a41bd91e623bc45f88a911d6216c47a822904d6461a08ac8e11276097419c9201125d041644b803702060b3c7808891020a238412e833923721432082c4310c8e20945178d4b00de00cc12d803504c62afc19c90e08087040c01b80430156140484e829d042614040ec8115020a08e417941058c02319c08281bd031a1a3431b429d806e0b3c0378f0119362dd2021c0370206130c0a08043006e084e109922b206633f444f421391e622fc45488eb10ee346442d4043859e3c045088b1f112e162437d8042828314fc1b541038206084c0a0889c842700dc0c2c4f5003d050644d8103006e007c26180bd03be084c252829d0282223444b889510a602bc0c290bb0d3622846f78be0830b160415b8bcd0eee1dec3f087d705c105060818037003e150430580bd14aa08cc5ac8115030a0e0c0a0869b01ae456c44b850f132e20f4445888d1f62228214ec139111a225c2c0888f112a214c6d584170c89084e445888d2456225443782131c1a1a6c4504213a1760adc6ee41398a860daa081c89f053a077c252864710462aac70781390206064c44c834311160b3c10943438862191c1a38824842713144d9806f151e290436690ac8273226c14e80370c8e208c55584a5020607d409c8825141610c40c9834306e620b43eb882b133a28bc5308213121e249448d8b0513d22cd475d8936868f1c943e14213912e0a7401b864710462aac08181f5027220942188a6108ce2cd42c08b2f0666084c37e888b0f8607c400188990f4e0e9c6524213859e49ec10941398c8e20ac4ce880f104a298447488ef117e23c447688eb0b023f7c59785cf12f619c45b3861b1fc61e2c0e581388687191c41687d710462aac415899d101e20945308049231a46841ff92f300ca383c6ed8b35223216042e7897b16ce186c7f181cb1d950a7614e889e85c32cd4287850d1bb641ca14ec89b113a22340ef84a509ea085a12ac35d099d085e32388231556383c1ab882d0fae182c44a8ddb1536223c0c288970c8e20945308fdf165e2cd419980e110a5040e44f889d042e040c01b82550c8e208c4378431194e222a12ac8bf10ee10fc454421790de226c4468647104a28bc16792c90427037c45041df806e224209bc64710462aac415899d104a282c5308193026e23c489f892d1106246c4928d9119c227a40e1c49f130504de323882d0fae208c415880f026e220443d8f3310e621fc43e8fe11b0625846ed83651e6104de3238823155620945058a61026e23bc48c89231b2210c47078e5706ca33844c141378c8e20ac4ce880f026e225c7ef8647104a29845978a0b1e5d04de47488bf11d623b410f8f390b9e1f62081c89f020600dc27a8647104604dc89f8883194e22d209bc4a50c8e209409b8431049504de323882d0fae2094530819311d223bc45f887711d6127c09b41858a8a1122081c2cf0c16040a0b1c90d121221ec5da885e82af237c588891a82071a4c36680df8fea11cc4d4406591e2234c65188ec80a7242c47492f111ad012653e88e8806f11ec02980650be6012401b80ab090e428464580df0d5603ca06fc0650a0a140c08180df001648e47f5410380ca00dc2428163076a227a06fc065006e012402980ab01be17cc8508487191600bc21083b30c85037e06f803700a601942f984851b26029c8508503150e141423a800b0d320adc7f58213129e00cc41280350eaa0952079c1e10c6d037e4c8806500a642842388a868177001c081406580ca014c05d86ab014e00dc02480ab214207845698f47005d02ee06f90a10906012405d844d01e600dc242834d080103ce01b83468177428424380df006e012402980ab01e6170c05d40f3806e1214200804901be120c850803700a602ac2428f6705c213b401785ff1ece13b4017842101e646ac12b81850c7103ce22583990026077c31c857f2692456206fc065006e012402980ab090a03cc06f80a70d56) (ReplayFast.packedGroup 6 0x282c2188e8902aa26042ea871512ad01c601b922b1286224403885cd10de226c326882302c6193441786e71056203c412875514c21cfc09c8ebf0281058e82688a48283208c0a0882b101e225c0aac581025e3ba430d4141a09a22b209cc895112e226c2c0812f093e186c0cc8cbe80e3023c021869902ce0b4a037c4f500e20b4404782fd00862f5c037889c826716142c3828880df227c02188971136191c41286fd0d2216046a5806f0cea11e412f839b028e15ca082c339157d01fe5fb821080e313d403880430d3218242e68bd7006e023c17e806d08f2290452d83230fea0c440b480d9113a15144d08a0d08d210c44a186470f7620944158a61101e058c6f4807f007a2c8c377407f9a2601fa038c0430d3217345eb84f5006e268403888f124d6246a047c037011e007c27e802d006e023c00f860b008641dc0db8029017a13fc27a8c05136e456c0d682cb056e296c02d914f020a150429a85011116223444a854111422f84126884110de1b9c1ce81330432205a082c029229e00b4305907709ea1a4460289b70596140409c81eb0caa205c44e8891163e0c8450840d9855e0f24835408f913e023c0218105037a050427b80370086023c06c8105112222640c981550b9a070c44e8647104a20ac5058a2f101e3e144869295116638440818de91c02347a0e1c931126e04dc45c4141808604140478141037b029c0304141811e1484450412d97922272082c043059e04143008698823f191c4128a0b1d0e1bbc0bc817516ad041604781df020a047c6c9889a823f191c4128a2f141610c411f80df126e1f0c3358b510cce3a1c0fd858f215104160478043059e0b74366869481b3023c021907709c20b2c27a84fd0801023e0478043025a227404781df023e010c096810501b2493c44640d9913610c401b82050c8e2094415899d0326226406c8b86823f010c047812d020a223416786a10d290306323882b101e20945058a611fbe160459a80c10c36047c0b781cf12fe1d1c6c8871f01cd04b630080770281041608284f7113a00dc04781df025a08140c988991116226c09bc647105626741a18b86820b22740c98037011e077c0968043040a04dc3038895113210c43238825141620bc37382dd037a12ac445889719c21a6415b90d7020906f60c98037011e077c1028043112a10c4323882315562094505882d0fae20ac4078a61002e11546ed835706ca225c91d8ce112ae3cc44c085970a1a1884194840920d504160828956826f227444d81df086200dc047812d040a191c415899d10462aac233889913d2209453081930b9e25ec01386dd0e5a1e9c0de88af0b023f8c7648110825b227c09b82cf008604b40da8536826f077c1678d9305ba023c01b8193042606d47b781370c8e20ac4ce882514c2282c21888231556070c4f4889d0862191c4128a0b14c2255c44b8ee510dd070e4918917166a070a109c2cf03b3010c34c41c39246242c48b887f0956127c6c8898282831a740a081ad15ae18da0dec5cf0c8e209441586fd133a2e1c80b8b29029e39420a0c6010d3a1a5a047cf45111a010c83b84e103be2f5c44a808f113e12ac27a8431056e3d140c9889d1116225c4ab8647104a20bc50586e719c2435c082ce8901273cc44c0826705d5023e0ef804317ae13d444f889d09fa085c44d40439322010c047803709fa007a047c1df094a2254081908c80c32234445894d104a28bc601405396de2252021c0370086014c00f86a71e85014e44f806100860b2c252805315b2180435581db00ee31dc31b863d0afe1024047821901261932047c307061a42dc4e6818f011e0aca049c8a1112a20944168a2f0fae19a426b82631ab5014e030804303261294029809302820414487414181be2434082c647020720944168a0b1bc5037e3238825145e4c0a049c04300c212940c980530c8e208c5558e0f0862209402180610126064c06cc88b0f8607c4728889881270b2c06f405385ba00dc47488ef11e223b4049916900a5024e2e788eb0c8e16047ef882510562984407899d165e186c4bd867102de047c3c481ce80c3227c32380431e8a0f7c4128a2f09ea456c9a3405395fa23d2021c4c3006e040c3008043003e3f34351853b036e06b453585350f3a0e0456f4043808600dc0298205094a119c03080930c8e209441687d7141628bc6048b0f1225024e47488ef117e23b445488f5129a09ac412882314b228bc3b08aab187e3ec42c8858f0dde024c3e1845503e202aa049c7110c822cec0a78d8880c3010c01b8053040a040c14f89430c9a226c01b84a502061804021807700a6081434e829f00c210c44128823105a1f5c0828141037a024c06c41bd914a329c43940d99556383c1b2843114c2064c4378ddb194e0364457414190f6329c4564105904621fc65388b080c3185447488ef117e22a443b8acd105a1f5c03088eb0127371c6ac4061843e099456688250eaa2c7441786e714c2208c408849f0daa1d14808405380a60dcc021810300ee00dc30a8193094a4694030892f1222233449388f3127610c4082888501262474582883b107e2fa43df87d719c2383c268836512c904164938b0110761efc54c8c311c1d018601b8103234a014c0218077094a01840498647020a064c4128823105a29845178aab0fae383c450856506ca)))) (q (q (ReplayFast.packedGroup 6 0x11641b741dd81fa008a0ecc0e3070d075e35e8a5c83931ac40e1c679053230d20decdbf21a1056e5b38b91188505062638003099104ce1ed849c825b0774011411f8d56288a00bc92124e223dc00b8b0a82330fe420284f2820f07940d481ad04b1036615086b30cf102fe358808f8cf201de2498e4e80e3222c7fe886e80df121424788ab095222b2036c1510ae50186946927e806f000c451401791ee42fc490400380c2005c00184bb0d4a00dc00f83b1017e075a030c037002e007c27a8003006e005c05e84bb003e13f474286a5017e397c04786910b9a0ab423c839b00c24a92021cfb121c620ec432886110b21f846d54017913e005c00184bb00da409400b806d0086000c25d8a3f1139010e00b806d000601bc0388043206204b2037c07119b501b600b806d06fe000c356810680db000c3548017113a000c356869f19b6010e450888d1116191c4128a2f1f62164c27b8896802f227c44d8077000612ec03680430762005c03780d90bfe046206cc06d00860ec404780771132077c218888b113a47fc2e78647104a28bc37e80d90f8501be03b8003097601b4021808f0cca3ac40374043823e000c021888d025b0d6c017411f811e18ac03bc89b0086023c0368afd072e14a4017889d000601dc21185ff187503662b6824518f501b6047889b00061aa457e889c8087227c00184bb00da023c06c80bf002e047c02180a71139010e332806f0c021a5c0d686370afe010a08fc89b15fa023a06cc06d000612ec1678694817f182c348408f914201c623f800280db227c001869f0d5a1aa4036806fa5162282036c0030d3e12ec167907913661baa021c88d2096222a001c0370006007c27e804280d7150c5ac40438006010c01b806d0056007c27f8a5b00d6352a030c83d0ff60182036c06d000600dc00f808f008629d4017406d80da000c01b80bd011e4762036c003006e007c047804305fa1a62030c89b112e3db444e4003913e000c27b800300da01bc0308043020e181476d869105f21aac4508647104a28bc0ef8431017e04b45cf85a910f9018600184f700de01b4047806123de01bc021800300da0184038852100de228205fc9a5117101c6355924c80df000c0378605008601b4927838880df000c27b8003249e000c021815b00de180c047806d03be191c4118aab1056267400b85cd111a225444c889d111600bc44b8071154214b4447852b06ae02fc15c844721ae20bc3738597086220945058ce11056267480b8823155601c47448d16817f010c00184310a06225432388251416225c670889d105e1b9c4ab86ff0da21cac08f80bf045204ca05fc0370222036405f8631001504ce0e68ec905e2165c056898080df01b4001804303b247ac0ef806f06e213dc0368043002e000c927808f1cbe11e40ad80370c8e20ac3cc88951132227444b8e3f01b2223a037c4fd000501b6001804300da0ecc15a847880db01b4168808f005d01b6036804300062e34047820c80db000c0378605011e4574021808f0d2a00bc1aa806d202a002c3fa867526a101be02181410006023c348802f07661fd4339815d0af9000e44f806f037a000c099846703be228444d81c30c8d0336066811a838710c416e88251046282c51786fd112a2aac5b18b510cce19ac2c785910106260400d87a711321f0c0388c1b1b8a255c854814d0bca15d20dec04302660b240de8369113906f60018133038606f484641c38592010c49880df06d224da0ded1f7104904ce44f800300c2000c02186eb114222348c9813310dd058e412894e826700dc4d984fb2245030644d8af7112d01be001889b09ea1582001c13300062b6444e4003806e023c0378043026645a4350861513ba058c1028647005e0f7441282dd08ce000c44d86471056267430a85cf12f622443f78897088e0302001c8ed000622c20b1c6a1193d000e37e8a61124610c448b87c3165e07c419980030dae1e9c18d85d50dfd04de0bf81648267227c09981df026e227414f8943245633f209bc1331f862272099c133113501c61b28070826701bc01b8467026622442188647104a20ac41186fd133a2aac44c85cf202e27a444587c303e21b5c3d18b29029a04da0aac1cb0b0e186a099c15500de058c4468297129200dc3288825105626744118aab112210c441786e7101e282c0fa823f0cca19ec44c85cf13d2070c74481bd19fe04cc0b341bd8ca22094505882f0dce3a24415880f0379058e0aa806f111a185414b8163128a1fbc36741638c8e2094415899d101e298430a81f51132173c4bd87ef112e1f7c2238b670c363f8c0e5872682ab2234037894300861934415899d03be08fc047867b02aa0f740b181c30c9a2094505882f0dce3a24415880f07ba267444c901702ce16142c38d16838722644bd81a3058506f64ab81670b0a34aa0b3c61b0c323a2c798416380de29920aac6150c1a00bc0a0c2d10d3101be047804300de1a8434a8a7523dd04e667087e31669030e2c381c90c3501be27a804317ae2274037889e80e312ac707406f806e01bc448889b111a435c03881f508ce04e42e688970c9a20ac40788250dfa16047ef8f39025e225430d8b67081e05bc0e286ff0dba1c843d380e71b8a030c2b8413980861a6444b82b7112a193441786e71fbe3af44128a61166a208c555882b101e) (q (ReplayFast.packedGroup 6 0xadc16491a308660eba262c50f11d5130e7d98666866b10cc7478441066a00e476242bf8bda0afc34044bb8ee6199a1c8cae109ba0e42255c8d70952239224ac2c704b111de3598a2888eb174449a420d845e32f44e6820c828742dc163830a819b155400a80cd028511ce2fe85fb005d085e33d8cc503ea085c6574471815e37bc580446982fa079a225c415081511265908dbb0626111220ac67f034e1a0a1ffc4370ebd0d6e1ad86a520620fee01784bf20490f261e48a288387070c1efc4950b790d1e79588a2864f08c435f8662855f3bfc15741fb864e388c35882b104c607ec60d83470eb6286401d8d9b111d0d1e209888c864f1ac422e8e230fe607d44d84325957a228a158c4951aed084e0fa826503fe084c7ab92fc8427338c47541598afa18ec1938423076d04967ac88f081ab45c434984050d2901361188a1680970a5c1ff86b10d661a6c357804b000a001c1098527024a0ac40ac804504223c6c7b086550cae0084227804d06a601a406a802d05b1056609282b1056e0ffc192869b07f600d40ac4125864a012c00283ff0d620d1c09284f707bd04961928347049e0ffc358869b0426149c6628297024a004c02580630062084432a8657093a0f4c1eb839909ee228c93f841190921efc91d43df852e0f7c90743fb864a012c00283ff0d620a5c78d83df8042007424e434780960a5c5c080fd186d084e69c83ff0d621a6c19283df05620adc10988a2864b0ffc34d84148563012c0028297148200c462f8f1a8427331444a8893141e3b820acc8a31122224c1588ee080970ffc357869b0d661ac414b8673082a3c7c0258c3709322b1c24b815d02fe0564009820f068e002c32a865707f6149401583df064a13fc2178391112e331444c89df112a084c49c88e50b023e22109d2990425012e97a80cf02fe002c02584f90801012e005804b09f23c6a1ffc41107fe10fe0018415890a019a208c2970cf20f6c1ee8005080235dc0118e4300623aa2200c01d012a3c6a1ffc2970cf20f6c1ee8f1f030630dc01192f5012a033c78d43fb80e62dd416c825a87ef0a5c85c8f6e87bf1acc44643dd852e19e44f685bd0b7e022c8ed80f5241d0f4644d8dab112d0f2634d823101b20a8488083c91c5e11742af43c987920c2434a809119690f2616682cb1e420c3c0c481e6876b12a470443b1854e19e21d6c8d90b0223721d5cc6911d50a1e2c786668407080c0ff808302f20a1a1d3c6c308810e7600787ac873707bc36b8d0126ea1bfa047c69f011d07ee0fd81c2872f10dc259846b08aa0c641d4438d815207421c5c1e30aae31221c4c9671f8d0e1e0f68a3a870710dc2598bb28703116c0eb437f88ba154c72643758d6e32521b6c23303d10336066814486d7239443a88bd087a13341c5806711aa10cc25487b086d33b4433f43658672105c5318daa86ab175c5dc4349854216cc77e434787ae08548ed844d09390d0e2798323812202e2190c3a30bc615aa0bbc6bf08ba05da18dc22f1cf10c461f483a8861b12b425382fd91460b96001889285a7226445185d7095219fa0f5c1eb0e610ab63708c008417005c44a820b05a6129415688a285a714ec4f2888d041607a411980170a76279405784d30fa228bc39a88a311161a8c2fc92e505a61a4a105c4f5041612b444b820b0a76279444680af09a61f445178b05055f13f444d41e9802e0f840f487791129091605e8cc483d3005c44a853b13ca223427a83e1166607a48a082ae83d3005c44a83e10ef22ccc450853b13ca07a434284f50fa228bc44b8b050cd6226c1318503048907a627a81e885a726dc87382d107ee050215ac339111d06de0db80bd09ea094400b853b13ca093c662820b111a0abe05784d30f9e27fc3e88a2f0fa62fa444b8891114622845238ce11cb636e453b42518d5e0a5c33c8a5f23b6022c3ff41b7802e14ec4f281b704a20a7e44a888b111a331412ec0af114629c41e541b78a7627940db820b802e22520dbd283114629dc4238a2f184e222a0d8c4ad14ee279c707401789fe005a0d5d2710006093a019c88d1ee6228200bc5010a7613d435d8b5913ca196c22e8033002e1974105810120920634615403386da4374016825c802f14ec35d865b08b211745ac84f513ca13f428086b505ca02f417e81ab0b9a17f40d884e3056e002c0198035112206dc74787af13fe0b0c1698016836f0ad415741b197ee08546df829e835714d408b81ab036e06c463b92fa85fb14ec2fc92e505e7045c29a42e58d6a14ec35d84fd0cb6116422e84f513ca0b941318215006a0bcc446826b11410bce45788a7115222e4459913b0b121df2172c4f50a761aec32d845d08b213f444888971136223c45082e106724c12170ccb911410b4e655893e858712cc34442b591f624142c488fe8567238c19c891e855f093c47d88e70efa235214fc21523560a4c14ec42716950a264c4867e84bb17ec873424f8862312a126c0af117d091611990c70473461410842299c92497474d4217909e1b9c10b421b8536096a10bc89510de2234690888a8427184444b82170cfe1a0410988c30952230210bc84910961fb4407852b124a242c46d8923082e160430c4213913a226c449888f0fde2254254841718c20b94539420da496008a102c5951f9507ee2d88c3483d71e4c5558ef883bf) (ReplayFast.packedGroup 6 0x22cc45488ad10e2174456e81a084d3118c23f8003011a12140338523250634442188ceb04d114de2428463117e350c4394523919624e429188b4885b118c23f842c88c7122423f87f5011a121400f800300ce47a499586b3143a062451b84ab04622274915913d08c6015494288af10aa387c43844ab861e0c1c04d8f208947226c44b8891113a2254980888e84d338cc91441b1911a06c4134436591ee24cc49c891511ca24841b2886c88c724cc44489391242387c4364303919220cc181442d811a12140018067238d0ffe046889c86a30d4434a43b5986e16fc7a541c38d62070a0ecc95d03b220ea1c3cac9119d0c8e1918118817302e41b5c09b08590c7e6e4898d0e1502e6216856501710bfe32d8ea50cbd0b8e441857110f9084e10988ee84a32a4c374421789523172109c8ff1dae2202098c0d5028102ee1b08bd5160d023605d86af218a023444840bb811a02ec17f88908177023444885890b5e02ec2aa8853111621bc1c38aef1119048621e8402811b1624046843d0b5e02ec2a9855507fd023605d81210d5e08c4150808d0cf104862d780bb0a7604c435781210426094406a82170d6a118c44b84730672173422087af13a634b2128c43d0176154c2aa81310d5e3d341288bca842f16bc05d853b0aaa04c410b922b094a26dc2e6871b0ea61d7c25142138176154c44741218a6e02ec2a98121117a2354472821311ae12ac057836b09a6012c3e788a713fe0ed2109c0bb0aaa154c09081310b5e3d3435a85768243048429b8892824304842c4804b0a6e02ec2a9853b1146223435a8cc50426264c4854213887a26543d789ff15560ed47f44121887a16bc29b80bb0aa61554098821302420c7a109c8fb10ba355c43c4121817614ec21e85af0a6e154c2aa813102423d34662821310fa21844628917210a24241b087bd0f822ac45578f3714161d543cc82bd16c60b8c57289568427264c56a4121817614ec2d785530aaa04c42598df7087a2c1c3de8755024221f445788c503da08741094121960e1f044ce87990f7a29841b08339216214bc1bc89d1024203422d7c5371a491626098889682b306040c38158842f14dc10b457791b221d44538859070e22f229bc0bb0a761316242801e842f02ec2aa82370d5e197c05d85530aaa04c410b824f0807225c1ffc86f10a622446ab888e842f02ec2a9855502621abc22c82ff042e035423184730b9a224c91582371e920ffc44742ff8d5e0bd685a8aec842f222c44b888d10de214c52588a2836700ac0148612835b17a44ac40d190aa07b442840bb817616ec2d381310d5e2b8c61b82ff0c460344349869108e6197417a81ad02820794083c1b301a9034617f80bb0b7630dc3fa81310b4e2b8c08381b303c6034410b4107826202ec2dd87f5186e0bfc52f808b1b7e15fc35780d1020e093c437840319ce23aa201c703132e339c97e84c4820f48ac083825b05ea197217fc0bb0b7630dc3fa81310b4e2b8c068840303662e9417f821790de085c45142ff8176169c2dd8c3702622b8c20181b301a248ac33d81ab05fd11ce34980a30d21118e01781410c0226da210c2cd0615100e05d85a70262034435785bb186e2b8c68381310d5e19742dd8c3714be02443fa85b9049e004c11b83850f8a050c01784210c7a100c7c68392880321bc44b8853111e35e444843d78df21a22068c0bb026236fc52f91db01a210021c2d22b05ff1d3450c9252819312cc47e40bb8d5e19e404b865b05fe008c72781870c7e18dc64884e70f6e116c7c78537019213f423985fd1a96363c05d42ff8d5e197404b802108c6124c24b83d305fe2d2c0d98c25055504c635785470b660e1432e8679012e061c17f802307ae0f4c60e813116950e162d985470d5e18fc32d867909ce118c04b87b700460e140c58c1c8ae71a9c7f64087852e3b0c12f8031010e0fda2b8c8751b5621da1f4c3e90ad3361c0a84565812210b215cc22510a1031e3e180c70a5d09a645682bb1539099e15c826704d10d2e1a58014826704cc33c424585520912276c6b3054213b46bb4563856236fc05f42d785ae12b4001888887bf1ac405f83df055216f22b0c561094e24022b0c003223d14fe2a78b588a7b08c4865408d8542297c317808d042114de69d86788a6b13ec07f407780ee1a7c1efc3df0cf10106020800a89c712fc271452d8d361a5434991dd080b10140a045298d4a196a0f3c309061e06b40f344ed812a08c410844e3898200ba270c45913b513765c48b60807f00fc02c44cf84ee3c3c10382791b990cc65908331130113261388c1883831a0455c81c084133d9c10483d7089d05ae199833b0fda10cc53c85d714f61d0c33f80c7108e1e0437e846b07ce1b5c39e87a30752160463089c115e205aa263c077056106ce05e849b03661a6c263804b049e21bc4488cc5112a1ec4446409f84be096404f82d885df175c79541b3912a22440d984c7017a126c025888d1cee21ba050c577014109162e28678836702f466c84a5098e02f424d804b048a1a4434a81bb056e0b4401789a3112a093c16b81b30ab2197410c8b13111a1ee450580af0dce1f4444e8c9d09b20bbc13c8eea8367494c50587d1113a22540d9888c898f02f444980bd09361acc62c83db052229241648cc5112202f424d804b0d6631641ed82911492))) (q (ReplayFast.packedGroup 6 0xc44987c3041648ac159c0771141014644b845908ba01441598a0b111e224419c8b628567023433d81ab0f7a48ec2528ab71136223c44890971141014644c845d08b219ec0d5889d1122223c19c836105661e543f5837706f22a8402886170ef90ace19c900e855b0fec06d837f055a087416882cf005e1a9427186910bfe173433d84590356117444b82b3009607242bf8c411122223c264c33916190ace47a892911c6456c1598f7e86ff0ab40e188a0855b087416882cf005e1a9427186910bfe0fec15691af0fd50ab610e82d1059e00bc35284e30d2217fc156889c80cb019447742ad81b60fec156889b1946226215ac2b5112d0d46110886e866b0ad444842ad88ba223a10ec6a509b61a52093c6a5024d082e5058a2f0f8607c419a82731a8d07a6450889110a637445ac886e83a322444378ed71125066635292e50ae1049e85d857081b71a941a884eb09c5033622e85590a5101b665c8897113601b4066867108b222647838013024e228c2f080db111e10a41bf8e5306ae0ca460a412788b23c1c42990cd0dd6074477140db819a116478380130ce222640cc87f10e9e11ec7e38892819b1af444a80cd0a7628dc68a86551452214c10c888f10de06c400780e325f21f743f287e713fe1f5c39b875d024e04ac40d819711161ae445182ad14ee35743b440cd9132225406d88530aaa3c1c11a80cd08b603b42e6888f1c72228a06dc899112a036c4478bc30f7a07a437d88a283d3000c77c889283a3222c915886f0432132206dd0d308b63a74451823110de1bec53092f880db225c44d8cb9111a07a4036823701b62254057820b1132074444790d311462f0c37d41d1912a2f0c37d88a3000618ac44940db90a6004c338888d01b6154c447800f11321334446861503a2228c001889317861fac31941d186c224f415e86f881b719c444c845917fe228c2f0808120b206643f5899d14c21bf44258f9d0ad615b462e8ef101b6067c1f441998bc22d3c550835706fe223a036c1e90432223444d88970c2a32e408e8555046621bc03684e1112901b613d80af12a6256c41d883d10821f843ab86e10ff61b9c28680dd193a074417887450e8e066439c89790aca0c54592806c83d3225c65c87010aaa07a410e88950cc2116c385421d8d76116433141e98cca19c40f4821c8e0322344298ff30e0207a443747018e0222347f9886f1132223c44d83610e16225477188a3189e2f8a385c88f1132223444d80af0c56224c93980368e03154c22d86608df7211c41341a58a5e069429545778bda15da37cc361169e1fc44ce879b1096240c1ce46eb8d7a4b942718c9e8dd3129c412882d145e1f5c33581790f0210dc61e87c308da1bbc12390ee8dab1b040f186d48dcb164462e8d81169d1b5621490668d9f10dc4a846cd8d52308427186908c27193c5008f2a885718dc648861287a70f4c21543098d8227341848307016e1b160f080228d731aac2fc8fec884302d421046af89a2134c1e28b2c8bd72a442f58eb68d47191c5188c828d33298451787c3149a1a360fc86688d132d4473384408d0b1ac4785467188b23b02336c4591455195e56d883e8cab116c68246458d7e3c2a321c4b7148910d62548a7108690bbe58a898b05dd18ce87b86288a6b151c4ed442f869a3d4c2178525004214d2318ce250c5f2e24374462b894e2e6c77c41bd837a3592314c3610f2a1ef44f087ac8c0b1fb4737416b895210cc177884917d205ac2204561894e124e6f98e24886b12a42b042b181ba10d45ef41598006169c2f98c35092605641584603882e2d1c3108fad03361b422fec43300be11b22fdc0390f7517563268825145e1c0451042879f7e0a1c3778db90b970b9c34045b9a6d64b0a2d7c9830b13177c2bbc2bd0d0110d632084348ae3138c34a45658a1e143406e8330865f334c197431f80720c7a296cabb1fa906de046852c80e70db40db4063a0fa0682005c063001501a6034800a806300c40054007800e01ca002c00500e51046208926e8ac319fc6d491948a6f27fc795452384621a9c0f343fb8d4a13a416882cf07f513a635286950d26181c27144a396ce199c43544639b623852216caf90cd10fde2188a46808b025461b8485008a05fc1fb43f98c82110a1eac4cd0ac10d961ed867885e742d46b242299216293c48a40cd8aaa08d478386bd03c6116c066802d0f39087645082e1112a21bc44681b1015e37bc4ad41c190de087444641b1861a2252033c47b03622e94179800300ce068443788a1112248ac446821d007632e411441b185e6000c03381a10362228c8ad88a1038248ac1ea83650076367c10e8228838322fc47b88a9063a0aec0e043d590e6372c444905910e106c61ea86bf05e6000c03381a1036222821eaca37003d0d9694181c111150b564ad827b043a2e520d8d22b0362456c81a82d485e7007c504854316b213a400188a3003e0db40d088a1113a226c44a88970ba21b920d8c8a31c7632a41ea884683431fd413481a1054e06c407b912683631214134847f011a007c0d8854106c906c61348489090a023400f800300ce11fc2318f8d0a024a0c4488365114606c41ab9091085e0fe401682f286cb000c251836484d312140c241a1890a000c0338037245610b408e846308fe000c046848500ce34c4291853704d2) (q (ReplayFast.packedGroup 6 0x370401588450b9e21940f581e8824f06bc44e81e9033218448ad855f023a073c16e821d0b9e37040938918843b0b740f4892b122e049e01588451c4a049c5a641cfa2b607a40cc8611039e24ac463802b108a18bc33341cf8b9e370401581cf108907a646d85cf11b9073e48c8631119106be44e889b0a8229920cdcd5f0a35066649489370b9e24c20c8d16d125105ee4e283a882df17447b641358da20b9c5404127882e20f441f880f0fae1864310816f0336073c5bb86030e8904661a6854d08b60e641ca83f5085d036e2ee84b517a5033661b82a7186e03f410a80cb89f6388205fc4e3174d02e629284fb09f2170c2db828f0016483a028c9011dae220a015c0b90d4a014432f80cb09c602fc1678573036a00ac1808258805702e406584e3017e15cc0d782cf00a200ac35289f11cf614d4294854d113a38bc1ad88a10616098c146889b0b0619bc41d8be90fda451c2468b151121032e1ad86a500a200ac32f89f10a6a1a4434a902105ee046205fc051005602e473d86a50a5215344f884e305961a4c2e688992456000c692875f111d02e601584f70d4a014401589f11132223401580510a52153c429802b00a214a42a6888f113600ac028853501720acc35280511d4200aa05cc89d233e328a052c5db191d00ae02886a501b602fc0158e7b014a005c305860909c602e434a40a580561a94028865f046614a473d80bf01b6173444b855f011a18042ff85f30c4e138c01784f30136066444588a1197201b4767826b0cde20ec3f083350a1900ae05f80db00a21a9405285f90c16182409384e3005e00ac1b540a581b60144352852901961a540dd80cd0bfe189c052802e819b1a94028865f0a5202fc06d855f046a02e40158322819702fc06d84e30c021a94028865f0a52157c09a82350c0e06d40d7868f0b9a225c065915b0b822284066848d0322098c404866e819b22448d68ecf18822fc44ae40cb81b6181c0da8601017e225c332848f186a0cac065888b05320962065c891047e48ac44e8703132e223c6d5889a817f0ab4437821d0d4a014432f8219019a07a406d817b09c6181c3058601097e225c7b080cb1142123c05f8245186a0b847b58256843b1a94028865f01b605ec27181b50c161a3c25f84c100060a4c10e8f6104b2098414a800705c30dc41c84293855a036c0bd84e3036a1a3c437825905261232166c75316f10ab60fa821d8d4a014432f80cd046e07a635280511cf6225c32f821903d219942ec848f0656222c915871b11221d4c4378cd3043a15fc71b8678843b1c0c4cb93591be907a606d817b09c6182c0288e7b0c0e06d434784c1000607a491582ac83d30964130828f000e0014283417b81b60144352817b13fa197c7868d050d2a46dc20f902082f7036c10e81bb00a21a9432f80cd02f607a411b417b80a21a9410e817b134e0b4420f834282f71a94028865f043203346828f0d02f6225a10ec6a50d2905ee06588a081b70b8406d86a500a2197c11982190a5239ec166888b112e223c429888d001e0874450837911220dec44d806d0abe0f8444e852709c607341058193107620f442087e10e6605ec3738b3f1a9e389c4b6437b912e1a9402880db043a228400182e1111e197c1198853001e349429482cd1116133427e855f11321a4430a8361094a2dc422a8bad03e21ef43e08a610f322cfc59e837b16420f943d5841c86f3223c19c8b63212e1ed444d879909fa3bdc44c421d8d4a036c1708897011a123c2b1821d11210cae001824f091e10dc48242e18d4a0b3402880db1cf614a432f82331e1a150444b821901960b842718193094a3d84445800311322274429888d114234940e680bf0ac615fc44d85cf175a0d5c39287431bea20341948c4d0c390b8660288a08197222c06582b711322274274914481972234065889d0417164c7d840cb84d62104373889d01960baa06dc0db11320de435280510cbe14a419580db112e000c1e782350abe023410584e9111e224c45082e100da272c44843cf86f21a94028852906560b3400183cf0aaa0f842528d252162223a1f0c69722e202e21e7c6a500a226c21bcc6a500a2197c066837912d211cc746802f059608da1bcc0cd00a21a9432f837906b608da1bcc6a506560b34156c0cd00a214a42a986a50cbe08644458897000621bc156915b086e1c6c3ee8bda855b0ab442e432b8d4a48ac166c6930d220b3c27140db8d4a014432f82191e163b0444b82cd023a036c44584fd000621bc449889b113a281c21b88a1091e100a166c0510a52150c42942ad920a240450388fe84170b2c166802f09c61a9483441e980961a940288e7b01aa02fc04684e30d2202e461a86850b621832028c20b112e116402884fd03d2082c448801708ba0876447889d06720f3c1e841e980a208741f082190a76023410582ad111619ec22c81ab08ba1a94448888f10de07a46ab8896843b082c02884fd08b2117433d81ab1122223c3f7886f0992225a105c4f500a30ab4445867b08b206ac22e86a500a2082c3ca87bd0fd648ec252821d247612940018891111e224c44c836109620fec429800f06f20cac6808b5b0a610fee08e853f0a9e28d40e081e8843b0ab410e86a5011a1a4471780d509ee4082105c051055a222c33d845903561174448888f04160dfe27b889a8417) (ReplayFast.packedGroup 6 0x45c0c48c36844f225444b888d113a214c0d88227111d11d68b58d7a88d3050401791d10d2910761a7841c88ab116429a442f81f615446f343e78a92379a1b3ca951111053e5368b76829b05340a7895886830efc1a041238246175c9af867f1092211c3f686fd0a560f9c652412395860d9c37f872b0bae15b4333883b107a1fb452c880f1686192430d80c5024604421b3c5d7085e212c7198a39033e0d9c948442f8bae203c4ce861b032e2d0a20fc5d71056208c40789ff1472186a201c0a3080510762da852481df03bc7fc44079972199a201c475125d0da62c8858f0ddd0d9e965880a824f049c02842e1892e30dc50e85bf0cf10ab6437922b1c3d0a9e4498d2509660d8442980e306ce003c15682a701763d8c7798337065a1f743978f1305c204aa130caaf09661a0c62e84150dba1e9c2018aad1c1e09843de833306d1100e259836319020ea425d846b0b3e1d4441f8db887f70a2c24a43e199723c121ddc47b003d09a600182a10d4209a21d8cfe702010d2e15081e706960ec20d4c1a908d10a7e21985930976199c41a89ff16ba0a7a1a5c30f0312079a020c52509f613e42e180410429051611783bb045e152c07d81e3028a27342da834b0a490f7e13183ba87af379c07c8c3685af0b5c43d41d18cfe21245f481d085130a2405e929c879f20944118a2f13fe19a45848680817f1aa43668c210bfe02fa1ddc0fb041d047e35582a1159e047a1d7c54b15050e4e01d898687230a8498b438f927e460c1c7437b9176404c44441f783ee19321bcc693217a1a421b8c54b1ee10dae11a8ca086cf07d41a8885286b722445058ed6867f008400e84a084d709ac80c422d845a21b219ac64713ee1882193c3670f1a0cf2180c1f10e3504be20785d3025d0bde36d86f30e2e3ed436b42ef976e26bc55442a58b1e1b92109c4fd039e0a94827889a8187227410988a3018613f40e7420b9c4a225a061c0510186228c450820b05122234423884b145e203c44b85930945082e45188a1185202f44459283253a211c4278a2f0dce2234105826b09bd09369bb85ed057a3e02061d19700a2030c2a0801f0526093214fc5930cce20d44ff867f082a17744ab87a11be20efc19983a885270a8435984ed04d30914099424d81861504109c05119e9030e028847719ea13f402884770362228c8ad81cf24ca211c425884d101e1f5c3c3886b126e24c4489819d01863652028c8a30a9a093414f84f700a2061427a8213198a228413492d8842711741934051853e0a4c12684f7053e228c17782f70c8a331402888f118e623ba028c1cf198a19fc424884717d228bc1098ba900a10bbe451886f113a224444982ef11310a4e00f80bd111601541498f0a85ef241449b89311dfe21245f486de85d712cc822429f849a228c61484f7039e0a7c05e888b2506310c423884f145e1b9c44e888d114209ac63d82eb039a219214fc24d1142228c4c484f7114632a4134d1af108d0936451854d04d20a7c27b81cf05ee0c04126432b96c60ca426883bb1c1d0c8e42687d710921efc5f48b631e6a1b4a126ccc5049e004c12688f911d221ec6058f2a849b19fc4c5867f109221343df87d709a6134422a840906ae0e4c194844104990c0618082f7053e09a4451867709ee0adc0e7824f198a0f5a180c2691116015417bc54d0d623bea14fc26908fe02f48aa426984d2012c2a6847707be0a7a170c1970b3a167c37986f70e96074c13d8ecd0dad0ace2c980e30fca143a156c3610eb21d544ce81a50c510a9e611851084131414104870685271afc02a421d805a00a426541e984663282093c407100a1b2411882350026046208bc6b304620a8425540a3839e028c01588a2820f0ebc41d40ed8f0a0cfa051c0a3020e07a453481cf024e1734451888d0ae61a9c076888b0caa21bc6eb8890820f22740518895113606c45fe8ba8814717340938a6903d2228410e8c05052625a434d845b0146050401690a50a02045c79f810684c3383c80787bc83d322740f4821d0b9a29a413088a1113a087444791f5000620fc3eb889316c22252130c003180a25a434d84a5056e028c0a0802d01aa14040258d25112a224c43782610fb60a564468a9b111d0986373888d111e02bc64e841704c6135c33c87d1190e1e045c2825e83d329a40f48f3f043b073c45141e994d213d44478853039e049c0f488a301da21ba0f4c89d039e17340fa821d1242242448c80030ae6098447d888b03d2247a10ec1f5039e225410e88a304c3098444e421d81c622745a688a083d308740f442938d36196a076c23101d9073e44e85d11135049e44d92b914d21504447889d024e228c2e689690d3611cc60285430a7200ac0a081cf112a098644d889710a6173460284a510de2ed47bd87e4835f30dc6df81ae839f00b434d802b009609145e880d5196a19e42918231035f06242554127839e00dc95c81270a72073c00185f5035e24b4498893304c2243423d831d1fca2372130c1cf024e14e449881af22b634bc00189330cae199a0e7c89b114206bc44781cf113a098444941e9921207a443d4261843a00ac44a41e98442281a0e7d2b91145066622c8e7a824f184444e81990006049a0cccdc11255049e09381af113a07a40cc8611039e24ac49188fd0056211410ec4dd1751073e2a785cf11fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6075815b018601cc2e48071112610cc0904071818603ac21e807302b6172435f801f017a3454445821909fa20a465c8070824f1aec17f40eb824e224c21980c300e600ac45184f5096648ec3de87bf145e1e0442480ea80bf12cc4ff877f148e12fc236871300bd049e21e818481871994039845d005605dc0938535087a030c0ad417780e6070c332843d00e600ac22e80c310de199421e807300561174061821302ee4a9c445824703da00ec5f988c50b26070474d424797e6232a0bbc665087a01cc015845d0186084c35f8177048e0c94445421380e610f411f80bd0386084c16e8232848f00ac7858c70846701cc01588931146227444b84b30b26199c41a843300f9084e039802b1146199421e81c308ba030c05e88930426220c77388ca8427225c259829e8187295406141c38d763c32039c073000610f40e1420186ae424203ec9ff0efe1a0c33f841508d60fac5524073887a01cc03e8185112501f61008849108e22544518a2f0cce12a4219878108d60f04335817908da01f437787110e86091c02f4201912a228c2548073040213dc93f420189ea01ca0fdc07b00bd03ae333866b02f211b403e846b078219fc20a83eb130501ce0758895114601cc44984a903f6223c44b889903be3df43d78be9187e0d7c2ce859f13fe260425f41fb80e6224c07581d710762fa40efc88f132a225a0ebc4fd080d01ce21e801f03ae01cc44b80eb03f5075e0eb843d112e03ac0ef81fb911e3f9444e41df817a48ac5d2840083af03ac44a88a3087a075c0ef8893017a4a0c53b41df83ae228c2548897111e26545058be90fa220ec333866b02f2112a0ebc847145e077c0eb889283bf10f4335801f017a4a9c039855a83af228c4238a2f080e159c335866702f221343eb8781086612a4235846d078201f40eb88d916ee16820ebc8a3095221343eb884917d226545b588bc83a312ec26a40eb81d610f400f81c38cca126a083d0c910dd03ae27a88a30362084c27a80eb087a01cc02a888b017a093c27e8107080d042627e8cb881d7070c08481df112a228c21e81d7017a224c25480eb03a2084a0efc0eb0cca077c67a81d1912a228c21e81d7017a224c25481c303ea15640f186bd1bc217340e841df8212070a0ebc88b1bae070e075843d112a070c00f81b103ae01cc43741d7913a124c44b41c381d6225444981c3174a22742b0889683871564332886f16b21b2444a88a3112603ac21e8073111a226421988970a5a0982075c895114610f40758ba50212070c0c28893095221bc057823307be2e2a0e1cba5111903ae33280eb0d921bc40adc86f02133b9c44640eb86e62254451843d046a06c427a801f049e03ac27b8c0725b22ba483a40eb8a12228c44e84f706464b62032c8a103ae01940e181df03f6123c447886f00561ac42b181a11126023405188a305ba03ac127828910921f843df889107a212cc7dd923a81d700ac35885630342224c04680a31146222c15d82dd043208cc44d889110a610cc0e68c97001e0c7c5db815b1096161c2c2880f0dee260430f872305de1b8c20680eb0212255a0fdc3ff1141077e0e18065114207ec01588a3111609940f6808d03be13dc0518bb710921d5c209889083bf00ac451808d0402077a0fdc065038622842478897111607ec01581a11126228c094c1ed025107ee0fd889083930e0c44941c39142075c0e140659142075c03281c3887e224c0e4857f0386123c025886f112e223c1b7889080cb22840eb888d00ca38bc44b414d9136223c796889880cb018c711808d0a1201940cc8231049e0e445688891111e1fbc06b80350969019624780631116053443b81ed049e388c477808d11e21ac470f87c310b61fac51b8064829b018c4498509011a388c05182e311be21d446e83ad03da10cc38187fb02990b8e03188930866023471180a30672350421985091102219c171877d0fba00e40a5414d8ad615b41d183a50299052e4dd871b0ad615b40f883a50742052c4b8436f886613220ebc8a10d62117432f821906de15642a6808d07ea013471180a303ae0adc33b888b2456227444d87ef10de225c4298b7f1b2e30620ebc08d113a0fd4711889b08ba0dbc2ac83f510a611741b7854d112e0234342845d098a00ac0268e230146224c451886f176a075c3ee43f580561ac422e865f06de15642a688a3011a08dc02585631116028c44e889b112e16041fa44cb80d2096a260c33b16c512fe20a89568977299c4b242c388b639aa0ebc9ff0585049e2a684bb03ae0dac09344bb8d7e3bea25ac339142a36921eac3d5121d128e2c18ab48943191c41687d71056470c22386c32259125646b8aa11215021e6818485186e057486c808705f20114568447f83462a92234c1ef19ee144203ac497186e121414d80750b8d083e11180e3143504a615d81288337066c652413384fa05cc3fb4117814a34f206cc02b01b2045c09942098a06098c28780d70412083a1dfd11725f10d2e2ee895682670234359823105420d2c0488132872b153422d839484771f3411d434189f213ec2e1800b1b7e096a154c5810c59050601680290281025604a82a9042105ee18a83bf02f60d021fac85302b622321cac34d072a0e641fa8fa687af160446241b7805606dc34d808d08d2408423941898aa212642de83d6822f) (q (ReplayFast.packedGroup 6 0x224c69284f5112e18540d885271136028c6548849108e1efc6c586fd18fe1e447b640a989fa0682035c011112a00cc01b88a107e222340d880a910de01ac025869b04ba222a054c891006600dc45083f1111a00440d88e771129016601984f5006613f400881b1112a105c019803711420fc444680af09ae1f54407861501461fbc5a340378c2a004444a8033006e225c2c98059111e064c79f88a317263d5405140598016224433280110586241c11a81850d91010e437847111190046019854300ca002c448866d08b22824437802b11462234338889d006e225c4ae883513fe1624321895700ca00cc00588910ce2227422c8a0910de150c336888d006e225c4ae883513fe00ac451864300ca00cc2a1800b112219b44468459141221bc338889d006e225c4ae883b0eae1e843c2802b114620d44ff85891d5a086402183730efe20f43fd87bf0fc2164c08e86ff0dda004402c82d51de6144c0f783310a3611ec00c816f072e224a02cc0650066150c00588910cda223422c8a0910de19c444e8037112e257441d870d0fc2164c756821901ca037459084390e8607f402c80a90ac9010e032889d112e257441d883513fe1f842c9802b1146223c660858901ba1b644ab8b21065a143201bc4f500670704019889500ca00ac22c8f030cca33d41b581e9008621ba019c037111a02bc019814d114213340e081b109a61f4c3e887bf145e48ec1cf8106806f00cc26681c1046a2e94161889d0362223c699923a806713340e08899006608d45d282c3113a223c0d88d251a7e00da019c4cd03622234057814d114207046928b8b006609ec0df886e829b133404681b1029a3494001806311462234507926e829b13340d881cf0382023444e82350d66340c161814c839f070426681b1011a227444680af09a61f4c3e787bf13fe48ec483869b05a6070e24288928383224400f800b112601942198895038222340e1886f03621ec20e1c891003e224c0058065038222340e18895015e22840468b5900961a6c21a88a28387002c450808d113a019444a854f0ab2223c12881de838322440058065114208d450b8f191db9066e451889100162284046889d00ca225444c801f198e34fa0c9c88f0c6222320c2c88d00562254057800b1122225c869889d1c4a20fc3eb81b109a505fe190819a82ef00ac44a800b1122434c44e8e2510821b9c41e880f10761f842c9845b111a19940ec8b671a9a21bc05182090065056e3e9883b109230fc26886670cd6210c1e290a882634bbc749412d85a20b3c01785ff0b4e268c1fe857d04a619e2093c5f908e604c45eb41218846109c36091e5139a288c04d80b714de04b2075c549069a115c214848d073203e400940c9874211aa061c415154a1a0a038c4151549010e4468071008611640fa812680e300ac0388830817b27fc039c1cf1e5501c6021847b0056228c021845504f6224c259876e80d3284c36840679dde0e6a021c00b1121010625989d30efe3d8c9bb8d4908d60d8c668400b81d6225c03980c3008201c4449843d017a222c27e80eb00ce00ac451800b039e32e403480c90fc2143419c88df008622f2064c83b1f6222f47f288ca80e301cc01588a30016010427e81cf01d6084a034c00b0186399421e8071018608c4005883b22ea098c44791411511010621e801f1126030c00580730056228c21984b30821005e9418ee0801701c403986bb0192151c32e843d09f6401429a8c25002e00ac27b84f902420104034800b171e4602005cbf70016170c11981dd235501a601782d9137231e400585c31921010601481b321ce109c87e8f67013e01a4020817f241d0486039802b00e2005c0649005087a007c449824711450326061807300e21aec0bb843d002e007c4498c250cca056c2bf81210cb603240c98409043a18ec19f81e4824301cc0618071002e1aec612843d003e224c0ad857f086605dc0908503030a070401685f7046618dc1db937a82ef10f40388073002e007c44986bb184a030c0bb85051972056a0bbc07117ca10f40398017003e224c118802b086616a442386bb184a228c40b8035098615fc0bb81c310760404598866a838700840f0830903860adc5e29150830b01cc0158071002e10f400f889308661aec61280c3114604840ad857f038208cc0c2824791160bac446423380420a720c2cc25087a228c7b3809f0ece05748d581e5006a18dc74785cd0f5e27fc14440c980e201cc00b802b087a007c44986bb184a030c451815b02ee06144248415051217b4064421d80e201cc00b802b087a007c45185cd051205dc4244213880e14dc41a41c389e2109c2294193818601cc03886bb087a005c00f802b043a064c0148893184a056c0c281c108120d0a0c2c073005601c400b80c3087a007c44988a302ee20ec424866b051205e444b859d030a0ce45b187b50f3222341bb8fbf07de260a0e0c073005601c400b80c3087a007c44988a30cb205dc41d88490cd6098c44b84331512061621988db04c222f20bbc8930866030c5f482b50881056e2198667098620ec3f08be90882225c199833b067200e47898858824332e44478af5112d01c6039815b0d7e03ac015866500e2048451b8cf4824301c4039815b05ba03ac21e802b1146048455e888b017a08ca090c431018621d44418bed10f9) (ReplayFast.packedGroup 6 0x22020dec441088600e46e64137875a237a067c0cf026d05fe22386fd02fd06de10f8e82822f038c73e820f03fe020c1024111839a33fc17880ad197e045a062c111018a000459441a5883613420d0cfd30ccd066e065851f258903b60768956833302bc52b8d4d04ce13620c9c69d05e9061612c815d186d04b62f9869d025a1a4a04ec6b705220b2476f8693080a02743118c6a81430a4435082c9193e1a4c050840482f70a4435082c90cf23a6461b41778d420b82028c41500a104061458215042208bc080416b8b1e3c120a6c59104e61fda097c2a106e901d624c80748233377c2dc4107977a00f428584ce81bf3aac22240d9842a084407d823c81ab07bc7ba40bb83c60eba054c4290a9218d2053d0f70bd62a9477840a38d82108c213802f139a029c16581db24d902360f1822f060d02062ce898080fb17ac2dc406d90462aac415880f0e2a3eb46178e4480d719344118a470baa260a032d19310dd018e8508cc480a320b43eb8da3154901360d888951136013401bc89d0006349444d800b113e037c005889f00a21a8401b4051913a002c44f800311262aac6428373113610f438d8051112e1fbc0978647104a20b453087d7165e0c4c36184a1064d01461da80cd245501360018d2500a22284026871a80a32254005889f0006224c3bf81b11a4a11ac1d0804b0c8d0136878869d05ea48aa025c825145e010e3748666806f2dbc446403380161192015c52f034a3dd200fc895002306c45b7400b8022214c01988990016014444b80371146000c0158893112a010c450804b08b606c4692888f1df202ec007801f0f7a1f04085806d14c21e043cc8567167e11ac59e8df919bd012e02188a100a200dc451802b000600cc44c889700160044429804b220221bc0718b4d113a434c036888f1fde06c4692922b2161012e01b88a30006224c0158895008622840288033113200444298897111a05dc057862b111d010e01b88a30d36002c021845b0cbe023444e800300a2225c019801110a63494025868b009a1764156889a80971a6c11b804b037a03540db4043811a227401b88a300562254001889300662264008885303d6223a01bc0510016018c4508065011a2274021845b006d010e01988990022214c03188a1011a227403288950cf601ac44982d310921fb49bb884f0dce21343eb8cc7001630dc0b4807d111a010c6a68cb3009632fc13c886e80fb00cc03188a1011a227403288950cf601ac44982d310921f840288897001600444298f29009a226c5da886e80d7018c45084850015018e0358063006622640288665248a1aec786888f0016133444b8abb00220664437847b054d01ae03180330776224c259801110a600cc44c8051112e223412680630cca491435d8f0d111e133455d835f06c23d8c3c9839c80c7014400580331132199492288970022214c44a8063111e0e044468081049a02bc0d884d317161f4c3e8827f0fda28bc6a48b7c80c7225402880331132225c0088853001e0d841868e391ec60d7c2f687dd0f262f3c59e8605139d014600580331132004402888a300c6223c035889509ee49cc44d406b802200cc005805100c6223c451889908aa11ec0e4889c80c7004c1ca4051801600cc008801300a20e5444740518056225400188930a12002c21e803311320044429800f1a4a06c41b08ef90f7a1f043c0879908d637e4702817b001e0d8477c87c10f3237e44ce80bb034a042c1d28958803f00444298033113200ac44a8003112607ac44e400b80660044448800b11420234035801f00a2066c447401f80660044448800b1142018c44686b3011a007c449843307921764437922b19cd018e448800b00ca2284046889d0066007c44984330362018a035c89100160194450808d113a00cc00f8893086606c40358063111901ae0198899112e224400588a1011a22740328895003e224c0b588a308660a4c2ec838480c7224c44a801110a61ec45b5886f0fa21f6c02587810dce222c2368bcd04863532021c88d1146004442992831a6e32ba01bc615112a004444782270d66340c44d87ef221500ce0198891001601944508043006e21bc29e845f009900de0198891001601940d88895008622840318893006e22740088853162a1ed450589970fa22ddc5af888f081201f401d80e30a222ab419482008067010c01b889d0022004c42980330c8a205432a889504621acc353886f02322284451889709fa0efc44d403380860b7401b889d0022214c447806b10de0d4405184f5112e164c40e80a9112a00ac451847b1126349425980330ccd02a601b8043111e01ac051801110a621bc44e84f5112e133415987d703622dda051c86f113a0044429888f114201943598d03112a226c05182a900fb13d444b406b808600dc44e80110332225403588a108ee1acc68180630a72226c3f780d92216228a035c4f5006e22740218199036222544b18896808700dc021889d00560194451806b11260abc4238a2f09ea082a035c065001611ec448405988f6224a021c4f5111a00dc27e889d0022214c44a80a30fde2d9c40987d703622daa01bc08d1142002c44884f509fa01b2019c07d106900460198011112a06c401b889d011a0db45d28043114100de01984fd006e228402c888f00d6241c34d88a3006600441cf886f0152))) (q (ReplayFast.packedGroup 6 0x4a2066c0cd038104fe06e8fa2819b225c00b82270012250c326882503d604fc066837304f20b9421b8781052a0b9213cc01705ca064c21e889b0fde05fc44c4227891e00244a18017019a04fc44a819309fa193401b882283d7005c0c9889c833309e4102413f83820334004848f1286005c44a8193113a04a60a7888e815b02b456040cd891e06c200bc8a30012005c0c081e90252222c13282bb091e343c0f540178012123c4a18129002e0dcc3268825104627fc55581c3027e3b8479580cd034e19f43c08c85086e2f7c0cc8e51044d04a609488a2852b0bcc61b867508da057417041298382070c24781291129087e0d3867d155627fc3c0843718fe291c37f878f03323d9410dcbdf1ca1066618c846a8253123c00489430c9a208c4ff8ee11e56069c33e8aab104a1e0400b837310de10dc63f8bdf148e009c40381290ace0bcc0f286151ca217ba094d2e1113610dc15a82268067123c44a40179146070c0198009002e04a40f44017838600cc00489430c9a208c4ff8016819b0334461411b886e0d6408d40338066228c0e081c3186e0a64004894313e6061677082b7030900ce45181c10386123c004821b128627cc7708f2b0cfa069c3268823155620943c0823f0066113c21b8715065211b44ab871303f6066210dc1c30012250c4f98ee1056e125c6ce821a8333250c326882d104627fc7708f2b0cfa069c3eb88250eaa21bc44b888d112a226c13b85e70d5e470a094c1810252222a09fc4b306cd046e5ef895881e30b3c4e040cd922a0aec456409f92720aec45a40978ca2208c55580db11ca01e61ae84b118f901d67708938803f007c4464009a19e033461b80f10a320022039c8c7124a242c458819910c500364fc851480130034247800903820134813400d801a070c0e081cd043e0d42022c4371dc212cc74a400d8382253c2478823105a27fc3eb81c3001a225494184a71dc201e2006c48f104627fc0e1807315d630dc01a800900ea011404f8475230a082c2ab84ff023604fc0068096848729dc4514097905a1c3c121407380e6228a004c0090a0a033424780330a06025a004c00903820734878848f0ca220b43eb81c3113a2254253829481ef0b4400340f1842a03c407b421f819a125c61b8075043d002624780cd092e30dc0e181c1039a0d5c22683530012087c19140f781ee085210fd1ab01ef03dc10f4357839a070424781c306ae00cc2bc844e86af19344158823133a2aac1ab835f894e10dc91d4357845212521a8c64d104627fc941834b9dc2228a1a1c8d91df2245a19fc8ad05be2eda198ce091b4d0c9e19388c91dfe232a193c4b31dc2382490b8eff11690c9632880bd817a208a191c8a3112a4a0c4f98a24861f232c7ef88c483ef1f8452c874303ee143a17dc4a917a5093605b82fb174104f612682d5139a07842d59389061d04ee09d813d0aae005211cc5050a0608e2190c5030a0a0a2218fc6b7237a0b6c1e990ea861b140c144825e8613177c1a542ff8cfe194c268417182e219a217ac64713ee2d1a178cdd3111505fe32391c3104a05fc4154227886e3cac20a8f650e2a278a111c1f50446089a177c18905de10bc065825726950bbe0e082eb11420bb68ff8f0485d721bc11281c083933f1c0e442e388661e04159826d11160b8602d825e85b30c044bc4135882a04d216ac24d049e008a05dc6c1017506d60ed81b50c750756003803082fb093412786c50d82324431f8cdd25b5027e0be81d5013d050e2a586c103c602d4541814283731b042a581e306e2005421581b9027d043e33c825d053503165a18d49021e0312169c1471d210b3e0cf85688337152c07d819b0a490b2e13082ca825b27fc523812c82b712a40ad42cb84ba008a161c25f16ea033a15cc67904ba2872159c78105660ad61d2846a85671e043e1826d03e20172157c8cb07ae2322156c3ab11e10aae0e7811511e90aa62f189f481d703ac24685b707cd052e0a58822854f2094025858f17850a8e30d83c50c3d0a7e6a288be853b19042374103895a040a0d7c48f035d048e2c1812284671a84119429388ce1272002c4670009001e2338006851345f4449427b8906224a133c48711250986245889284bb12244494253897a224a128c4b91125093e2408892849b11f444942478766224a05cc4f70171090e0e682ec847b09cc4a041af8ce606ba0c7c18f103d08de96681ce819310cc064409d9e9a027211ac6ad084108ce1508364846343540ee42278572080206cc4791125002e00580d8843f002c312421d80164432109c00b1341082e00590b28413002c11e4201801621a20f5c00b122107a600588cc83cb002c36541df801611820eec00b125d07660058934839f002c49d41c9801623820c3c00b11e50606005888482c7002c493415980162472098c00b0ab904b620a86d0812f46148d8844e8007002c0018159113d000e2f9812d0d3a169c5a980030546058c50e40038d3a07242d3812d0be6000c04b82ab030e0604098850315ce428a0e4c5a70d3a04b42f990f30cf2393c0b1c693079a421a0acc15909ee000c44988970c8e209451788a10cce16743744159912a07244468159114207040e48163017e2f6444541598d5205620e6c00b21ae227a0e4c5f30d520de20e0c00b113d06fe32788250dfa15b443289191cfa) (q (ReplayFast.packedGroup 6 0x17141ed8016806700340f28033021e09842de4033801a0794130825d053619e400bc105001a00242bf8033004606340048016824f12b42c6812d0ddd045e4518d9f246101366e582d717a500ce451823f10de0bac446864d104a20ac4118a611416203c3cc89ff112e00cc0268147020f2d2444d4033886201241ec803319c2364412a8bbe820b0034451800911de23a488888f081e307b41328153163903a607184330c9a254441281ef14c2282c24f85110126373204fc49f0ddd024e2198ed4811300e4714400d801a0702039c5cd01520222006c8a300e60bac0068e190c9a208c4ff84b3195d00367a6800c80e71ad4006c1cd038201cc27b800c80e7228c1928e18801b228c0e08073253e225c4468073077200342b380091c3212cc7708e09013e22a42ee809281cf0a8c093407380e60702072c47f0d01032632788250eaa298436881171eea3f8c0cc8ecc817b114410d409386121e8432388251046282c3c08aab01e101ce0068e19186a436415b8160801b02f403984cd00120034451809303d2061c2018181111633cc5db4093812623142fa816d115d024e1b9809301922324157894301d1032606488ef110222cc90b8647128609947938825104612cc3aa876113fe0cbc5db40c9812616040834093a27e220c66a88b4801b00344514019866a2fe40e580e6801b070405e800d0032002415682af0c8e2094411882f141627fc1fb86e70b121b440498919243a38ca049c581040a485c1188e888033003400482ad055e02f404f892d123622d421886471e4e349c41184b703e227fc5db80c90425003605e8073099a002407281f5020e232447789191166485c3238431104a20ac411882f1416203c4ff83f706021b9c6d8895704621c7c744809300320cec74581050019041e083921d158a38ca083c5d106e603a41158129053e22943238249255e2092074c5d10c9e2f4c79c8e45104a208c1f183c308321bf44ff87a902de0c9c3cf87fc81cb02f400488cb125a23c448d913f116a027c3238f271a4e209441184b703e229844ff850d176e032619981ac817b01cc26680090192013405e89331272160449040bd819200242668073009a07044338943055a0abc1b980bd01ca0704326882313fe20ac40788250eaa282c48c85f50b0e16141fb85891306255c3688e870e7e00f438f87a9040e07bc20c8d3d01d103960e0864d104a1d5441184310b2e165408389ff07ee16ba05ec1c10c9a20945058431125a246c2c68bdf0d1101b62598134809b08fc0e088a3028e01b445f88c9118a21cc2188d27061e07bc07281f70ff22034424804c80db051c1b9889702ce02f42188647104a20ac505880f0c3618640e28e8b128601b205ec0bd11dd059e18e8dcb1286037e323882514c2395c50584310bbe177415883090dfe037c01e8564828f232c478891b043a220c08e89430c9a33f4412882f14161d543738a3d00760ccc2678277056a07e44b787490719005e14b801680db01b44b540c9852e002470c8c3502d2059c0ee88a303b2061c20181591dfe12cc42387810dfa03244e0814705c5059e0048167126623dc49c89211fbe191c06b882520063b0a0b3c00902c20adc5208bf718bd05862598f26802f005c76141299b3e04a2088c7a9022101ce03981c082af2aac218835906022c820aac6d1040a059a0a7c009112104de129802e81e313041cb407380e613dc07841299406191a093ce2b0c3d044610284191e621882078c00901e22242082cbf901cd03c644b92a1111d03360b084ca817b0eac47588771286193c3ef88251056208c07280dd0dfa203c4ff804c806723c4019891a815b02f43234073838201be4518647017a3862019c647104627fc415880f104a1bf453080331a4e04dc7d481fd020900ce28780e501ba00cc02688dd162223ba026cb5d1c6617447d680f08067055c478401786fa2fdc72140098382223400b84f7002e0024247894300de0b94437804d0066049c06680ad05de13d4284864d104a20ac416882f0eaa203c4ce87d70dce222c0f68265163a0c0c6b080730b9e25ec0aa8ecd0221033606688b4824f2eac2d98c3703160f9a019c00900de123c4a1804d0c9a208c5558033024e0d7c172412785ca02b64a18e7f0d9d00ce019800900de250c094806f009a123c093889c809b005c27b806f015a0024247804c815b01bc05681930012250c44782e5094e053c44e40ad802e13dc2478009002e250c03784f51216235c0c9890f0c9e20ac4ce8845154101be037848f002e09e446388c311a2191c41189ff0386085c6a8406f802e123c004823b015a06248c5805500de10ea11dc017048616cc0048943038602b41f384fb0c9a208c4ff818904760adc1a540ad838609e40048943002e0a6427b864d10462aac4ff84a7015a0aec10b8ef911c90aee5e088dc815b193441687d7104627fc253892b1246236c79585e71aba02b420a898302d230da15ac1ef0dad0a660e182790012123c4a189151216235c14ac64f10462aac7e3427989ea005a121c009091e250c00b88a303ca13dc1da827905760a541dc8242852b27cc19f4279915a22cc45a85d105f6070a00bc017038104465908979022229fa066c1ed0d9d005e0048017019a089e17281eba45634a2093c69d024d01364a1864d009a208a094c2e5094e) (ReplayFast.packedGroup 6 0x225c0de889080270044006800913b208cc17280370526004c01e8268802700440248009001a1a8411982e5006e0a4c04881df00260a8400e81e7043227642bf85ad09fa193409888251046298455591db01ae0ec4701850f0686242201ec51d23b500de004800d00221a2c01e8219009a0b9432688231556225421b84a7006e48ea026c00913b230dc0c682a10af20852024c009001a004411989d9045e01240c7802280930024008822f012900f600481af13b100460068011001205dc175886f05ca007e326835b1049006691586ce80232274008803d001a006403782eb10de007c1724019801a2254175864f104a29840248a0b10de0b9400c88ed055a01dc09282f48093002433d81ab0142092a01ec01105d6003443782e509fa19344128897007a2242008c00d001205ec113400d914622740068cbb0c9a208c4ff808f020e004201dc03b08661eea006c00d00f6023c175864d104627fc045404585f21c12008c011112900f6022889a801b227444b8011007a003465d864f104a208c4168a6113fe2aac3eb888b112a36c480386d10dfe255c3c78049112206c48a0819d06aa055c7b28205133101260088895007a32ec327882313fe003444590071b621b4441687d7104a29840d881c31556067421b8205060225643b1850c801b2274024800d007a32ec00488971136193c4128ac50dfa38cc2e882b705a62702024c89d007a332c4128a61001a225c44d92d110dd00360068049009a12cc03f404d807a012432388251416225c448886f10a600ec1fc820e8093003425981c2801b0124006807f009a227203fc0090522420c130825d0046057486c825f05f201fa026c011009200f4323882d0fae20943aa8a61112a32ec44b889110de214c01d80e3033a3c3c2888c0d1b99003600880490c8e208c4ff8567047e141434182b7001a00244af90d917ee0402006c00d112101260e1889d0012021c01e8ccb104627fc11f8cbb05ba036c061403d807a00440d8403d8022013402488910c8e2094411882d141627fc55587d7112a49bc0ef854506550036175864d104627fc41288950952003401e867f0e260c22024c011009a191c4128a61011e012441189ff095a32a2047c0110c8e208c4ff889d24d2175c27e912124dd022e0089274809b070c02680ad00120a841178238809b07ac004804d063630da026c08b011e070c00882eb0c9a208c4ff882506e63cac770804d043e0b7a047c1c305d6193441189ff00120a440c2408b81160bac3268823155627fc412889d03860bac7958ee1012e069c33e886f0236223a045c00900220a8411781c3186e191c411882d13fe1f5c7958ee1056e19f41828e61112901ee00482a11ff501be711800880230024711806e80130704008800910de250c326882514160b9476b814e808b282c049804480ef23c447588ef055a05fa030c1fd157d007e326882514c2282c44880198126225c3f7937e802f1a7c35a8245002d00460e0888d0012006403b80110012006403b88948033006400f405f904a208c505878115560c042608441088611b42358c7d05660ce403d87910b1a052c2f28e5080bb0a5c0878a5f23b6022c161401980121a7c2638897111a0024172814f0d6a1a7c12280171116023c2bf84cd0032073421981f30c9a1eec412882b1046282c3c0889d101e0c0422084c104da0ccc03d805d12f2072c088833507ca186a00cc00905ca053c35a869f048a005c445808f0afe13340fa81cd086607cc32688251056208c505880f08821304199889d1f5a226c1808fdf05b21c743d484190031005e04782e5052e30d40c182571ede097c168800503a900362548433104a208c4168a0b0f0227fc82187d7074e1104235841514260c546684009802e13dc02f8017001a00240e088a31122225444b8f4f09fa226202fc1c11146005c2b3805f00c2027c941888d1286193441189ff104a1d843aa929d14a222642f6895711161cec078886e813f005c282826104ba008c14d815d0619018627e801680bf005c02f8647104627fc657800d1c75017e190829704be098412e9370802f005c0e0403d8866282c01e404f9186209c46340179146003400b81b100c1005e27a8017038101165308045093e282c1588d6b0f86373422281fd1f45005e00b88a2807b1e0422181fb04d900ce41687d7104a282c4ca81a4802f191c01988c5119200344618009117e00f400b8615104a208c41689ff0fae1a0c33f85e713fe10545558a0b0862383c3e18ce112ae2a940f88157089212ec02784d68067225c01e8033029e005c30a8009129a226c41687d71bb62094505882313fe298420a914119c2049c58880af03a1011659a809e807b00340d840178382005c27b888d158a00f4019814f113a191c412882b105a2964505880f0fae225c00688a3008a12bc2078194808b06c43438ddb057a055201ec647113a053c44b882d0fae228c2ef85dd006600f42cb85950c2e2cb426c403d904a1e0400688a30066005c0f283cb111600f44a180df10dd00f68418297008900ce0068894802f070400b800d00662b1408b40338772228c19f922916920f5419888b4802f08fc00681e5114604140198433002e0f7401e4017820a00cc219800d114608fc0f28017021e00f64a1864d009a1eec411803d00bd043e14b8678802f)))) (q (q (ReplayFast.packedGroup 6 0x28bc03382d7187e01f200bc00d002601bc00b843d10fe24ac48591210c9a20944118a59145e27fc61f8e971aaa105499986410c9a20943aa8a59187e28bc6aa8e970dde2cec06e81ff104627fc20a882d0fae102c00e4013943e0034009802b10de0b9421b889d0b261a62015c0130006003465c886f05ca287c5308a2f0a1e1a346d74013801201bc015801318e22e6404a8938806f00cc3278825145e355441189ff1056267403e40138056005c009803d114600dc02c40698c9e208c4ff882b133a20945308a2f00ce023c03e40378c9e208c4ff882b133a17ac7ed882526d62984517806700d200dc439403d80de2262009c8a3002600ac01e886e80cf167c33481750a1d015e324882313fe20ac4ce882500a209d480c4051945e377c03e4013802e0164015806f1256019c02b85670c2a193c411801300a2236a033c3e1005700240378929127e221c02b811d002e193c4158823133a27fc7ed85eb00ce021c467802b126e29e406a80c88057002446785670c9e20943aa8a61110e1854041864f104627fc415899d0bd63f6c015408383de037478781b703fe143c28880831f2900ae327882b133a00aa043c0091252193c41189ff127e20ac4ce8fdb104a021c49b819114f602f45e940878c9e208c4ff8aab00b200242598f2b086e17341c5922c80cf0024494893f0c9e208c4ff882b133a20948c18931071e2f4c66b87a10bd61bfc39586fd1e560314728405790de021c02b806f002e024c033409796022342033c64f104a24ac4368823155620ac4ce86e30ace10f402c8a6101c629346d98a2f1d2e355421b8c830f861bbc033880313c217c2049c057012621ba04ac03d17322492049c06f0c9e209441189ff1056267444c8a2f1aaa3e6403e40918d8242ac31a863708461dc2034c649104627fc03486ef011f09fc80c408b81e6008a044c3610739021e02b80871972193c73e882524f62192043ccb900de222443f888110a241bc32489fb17a606fc4128823021a042c5308a2f0dfa27fc3e58669137e1a0412083e880cf2a8480b846880af00240378929127e48544358887002e193c11b88251056208c4178a610eaa1b8c4ce89ff15561b9c2888fdb0bd6022402b8937022606442958a0514f20c4c1cd80c91549015e0048567125221ac90a8511078e17ac7ed88870c2a019c46786dd1002168c0e3817304ee015c09540678012221c43592150a220f1c2b38615010e0b741018009125217ac43585110116019c471408b887a0dcc234831318fe0162043c0871ae6358a044c009125224fc7ed9183246e0e3a043c26f0f9101fe131901880f70f8400640778b323c12037c00d02123c12036c82313fe3cac770867d112a018641687d7104627fc4128a2f0cce15fc17f405f93fe10dc2599040802302dc008405d93fe01b4028caab13fe10dc7708f2b1d5e069c57940178382005c4484025804a28e4073401790de089444b886f002e0032024cb4f16863bc40d18e50807b191c415899d104627fc2f58825145e355435185b8805739440154037945e355464185b8803b10e400e40338506406200ec01b0dde1e2c4bc833d027d005e32388250562191c4128a2f1aaa2984351911d0dde35ac6938dcd00c23e8a009c6c10daa078c1c5857f1916173485580b3079d00461478012801b2284004c009002238bc0e0800d00221ad4008848f003a00240088e23006e005c1008181030e056411080111e9a222c01b82010862038c0f68ca70599005e00b8011006e3324019885b086625447a680d0806700dc66480111e9a00cc48c88ef110222cc07181ed1b6900ce0088f4d006621f40a488ea806700dc66486150022133401983730ca220944118a61141633b401e887710e210cc18081bc807b19444128a6119da1d5407180e90a22143c454858b03da2c946b08c6c806700dc6648651104a20ac5308a0b0f3233b4019887710ea10cc59a8339001e3b1c0448444806719444128a6119da20ac371875500120b7407180e9006614444698b25066e0122019c651104a2984676882b0dc61d5400482dd0cca03a4071851111a6143c4f78cb7066e0cb40cb81d304060ad43a44011838200440048aef001900460e0800900220a8401b800d002e04bc01e80330cf62eac0d58cbb1136225c448888b0362017c3284033806600440048349001900ce0048011001a04bc00b86150066228a01ec009025e1adc02e4033912a226c44b8891095210cc3238bbb0272179c17387a9006500460e08011007a005a026c4af0bce2f4a01ec01105d6002421b804d1146225401e823f05d6002416e805080931bdc007874b1c5900f601b800905ba0154438822300a100de00e80370d6a00f201bc01d007a002408f8036807b0074024843700120bac0e0803d009b02749158950807b00f4451404985fa00f600e803d1e9a007401e86b5009100f60e0867b003a002416e803705d600f4026823f112a0146259864d212a27cc028404d803a19ec01b804985d6070400c803c806f00240f186b7054208bc511808d01221f1c04d8a5f006e0c7a01ec017003900de00481e30d6e155c5428a1d0955005e00486b7002d007600681c0802f0ae42dd82ca80273374185400d8012003433d86a1002201240098e2f098e005c2478c35111605a40d58cbb0c9a209450587c303e2) (q (ReplayFast.packedGroup 6 0x49a444c85e106fd019613986ef0b4208f42e54063a1862272030c03d02b500962eb802480af003444b88a31132015c44540138026239202ec0090d8232e4117813c80a300f433582851d1d012e9bc84d2807b07d4004c1c100122234032800c80771934411889513fe267a01bc28d1911002600481c0806727fc03a84370966291c038402b862217f2004c2eb001213d40374009801a21bc1128008804b166c0b8861a801321bc44c80090c9220944158a2f133a37fc012807719061bcc0198437005500ce0048649104a28bc64180771bfe2604052402ba02e0ad43e1402585ca228c0048649012e00ac502823f099a0b74019882313fe20945178dff10562674407802513021664481841f154900962eb876b0582068c92f80248057003444a802b10de0b9418b80090c9a20944168a2f0f02374c3eb8c831bfe00dc333402b9146225418b800900562262004c009113900de2cc86ef0e222a5c6778ac08057175c91a400985d6002200fce1100a1002600481c08033214c009c36100b90026009800905ca02fc00c4013801a1854009850900120b94001886f003e2254326816b0095007e48684a7086e19344128a59145e1e045e18c3f258e11ac1e085a08013004c27a8008802f170c0454009838200ac00f80090106005c44480a110fd005e0318fbd118e0a5445e4009803e00ac00b80130a120dcc07584370012222403d887f10e621dc25985d5212a288408a82bd00d9002600492ed007900260758437006e018403e8067096642545578009057a0d8c37f82b519f900de0758fbd007622fa011c857168220ac411899d13fe027a00fc02b002e004c00f8889125600dc32688251056208c50586e30f32267455589e10c1e24ac4728361099a1854011886d00bb0e74007810d1b9e14c201bc43701d62c0c47b401f810200ac00b8013003e01ec43f829500e621d200fc02b003e00ac04880370102005c009802300260b7411f86150c9a20944158823145e26744ff8aab190613dc04a88db00ba248a04ad137014e12cc15d402389ee124405d85c3004603e40dc4091801a005c0098081005601ce0398017058e004c0a180b50a921b043268825145e19ac33382630afe0c2c05481e10366316c26580ff068a1492039c54901220dcc360864d104a208c51789ff0cce15fc0398f2a8103025444580810302374c3de8163114600ac00b81c9111602040c0827103da004c0758ea3030d025604a837b007902560158017012a01ec43f8871015621dc21985d50c9a42545578825047a28b2055c87f002603ac050c29510e9025600b802b002602540508deb0292019a050c0eb1bd600da04ac095007622a204ac01301d60122041c037007901b6557836301d900de0308295006d01264588389114d00ae00984f5038202b4050886f005608fc056806d016201240308fbd118d012604a806701061934415882319fa26744ff8048812b02547de88c90862175432685e1155e2094415882319fa28bc4ce89ff03de320c14080e50dde02ac299404983de012204fc8bd11920aa404f40b189ee004a04acfbd117d01b601580ad002e1334009850905ba13dc04a806d00c2248c43188ed086217543268825104620b45058a2f0dfa27fc1fb870f19060a044c086ef00d61c6417380b10d02067c059839311b502ce1b98a3d138e15d2036c013002e00ac27b8095015a08fc16e8e3510b623bc0368648812b02ec2a590b7049e170c0be402b914607040568017016601ec04a8cfb005502ce50f8a0b145e0bc443b887f10e240dc3269131104627fc15f806b02d20b52044c903011102b602c801681231694048405d80ba0da43334017802613d400b40979baa193200bc1c1002e025c050c8f7007a22243258825141628bc335856f03561f0a04bc895002e1934043c1031121010e19080d9048e417a00bc1c1002e010c01e888900c73ef44684043802e004c3268825104628bc031887b00863cec461406393fe13dc0278063010e464c43f4087904e480a00bc017114501561338022802f004c27b801700aa0b74326882313fe20ac4ce8045113101b64158823133a27fc05340459136029c4294017802601143268825145e005c0368097007901b6006864d104627fc00b801309ee464c027406380c2021c62e8082809f013c46440178026005c022c88910f648d427b906e802f004c00b803d00c2021c326882313fe317427b8082802f19344118063002602840f1854b09ee228c00b8a43056e0d0427c827b216e078c2a584fb0f6e01b4144825f16ea096c069804502c9018e45180130142193441189ff0a960d3427b84fb03c6005c27c80b9051203e428e80630d0619fc15b85cd04b618e421290b6802f193400b82290c2502865b6864c813f3bc423f8b42813b3b844818fdb1549004e00981c080130024155409b80120e1a04ac00923c5024e0048cf4810f00248924083801224c2040c009039d01f600488ce80f700244434067801223d2030c0091251010e0048912807b002449f40378012238a015c009117100762cf80808027004c44b401789520182009c0091142004c00e801700562e64487402b85ca193c4128a2f0056010a00ec017000601ea00bc00d002e007401b88a280571674782401d8026222400b864f104a208c4ff882b133a2964006887b14c2) (ReplayFast.packedGroup 6 0x20ac4ce88250dfa08fc2bb9137005e31745a18b4f0bc217ac0858cd717861cec3d0859106c60544594402f904627fc41587990112237200dc64f105e1b9c41189ff14b2013c00d892312164484026801702d602bc61f81331305006e327882313fe20b400a882f0dce1f5c415899d104a1bf4517823f0aee006c486822912062d0c80b8bc3004e1b742c887410f4e3fd2010c02100da020200dc577015e04cc00d4023802a08fc01188c68013019c2a58009083a170c023808c8057208c4ff882b133a15dc1528954804b228c32782dd0002005403d801d1132208c4ff882b133a005411f8044803f193c4128a2f1416005411f84330cd63c146f285fb078e021a00ec4f70001006625b8bd2802f0af46ba4001801a030427e8001002e32ec00c4017802e000c00e4017802e00760008cbb07c1005e00b80928037068402540178ace000400d801f086e00743238017104a208c47588ed10b64dac020401d800223dc4368921125608b45108b690ca20cec1998039104a20ac41180e114c21b8c4ce8aab0a1e36cc4f0801d12ad007e01280150036000403780490086007c65d803a804b000402e401b8036000410489472032098c058401b8002005465d804900de140c00d90ab005e3c142bf8505007e02cc03e80ab0ece00dc2be83f32265006e03780a1058e0332000c0330002009400d81cd07c1006e00082e50ace015400bc433002a08fc323801714662ef4412827f04fa28bc3c08667078e006c36d87a70e2e11bc18a802a80ab00cc0008025000622fc478921b11d5009600a806f00ca026c5fb80708003030404980550066159c30a8069004a191c412882b133a1e045178a0b1046005411f8095086e19ac02f8fbf04fa110433383c705ee006c36d8001018e1f0c3d387170bfa0fb40304069917e23dc475806911d901861d4829c80ab0304019889105ba191c41189ff00aa005e3238825145e005c3334055802a01bc190804300ea12940304049858a057c05340178866005411f864714662ef44128179078e005a019cafb09de32e40198003113900ce00a823f00920154492891b191a191c411803300d308ac03440558092025c02a822b012b191c4158823133a27fc04a4097809232e42b3864f1056208c4ce89ff00aa017c04a88a300d2225a02fc05f1255025600a823f11a2027446340559972005404a80a9015a02aa024ccb90092249448d8c8d012e015403488ca812f09ec04b4049802a0254024400983360022059cfdd001102c611c8008815b3f0400440ab82020022005c00b0011028e0518008815303bc00440a79d220022052cfb7001102861fd8008813f032c004409b944e002201fd185001100f601e803e812f0834004409595960022048cc5f001102368d580088117082c0044087807a42a2041cf67001102067b4800880fb205c004407b93920022023c047001101d64af800880e70854004407184220022037c28b001101b607e800880d703d4004406781f60022032c22f0011018e4ff88ed124610c452382870b22396202ec94707c2009600a8321178e097c5ba825b14a615ec06c4017941628bc0284015802e07340128009002a13dc0a291bb0019005600a800d113a225c2c98017001a086402e4015802a005c10c8003001a225c65c805d801210b47e78b56802b00540e6801680ab1b1c115809a802b0054012ccbb002d005600a802509ea14840064025823a0b7400a800d1146226432388251056208c517880f13fe49bc4458e11057e22742eb80251c2626044bf8f1d0c3d005600a84f5001a2be40eb404984f6015200ac017039a003400b80151975007e1288136802b00240318145002a228c44c8897003e2e7436a401f8092191c412882b104628bc4ce89ff003d0056004814503c6018c36080170432228c02e80150852155c0328646802b0024031814500ba005c45181e30d82086400a8647024220944158a61145e267433482632716023405a91bd05b629bc0dd813b049a035c287913880cb20944118a2f13fe19a4131863d1f8a0c1a031c017197600240a2888b0c8e228c412882b104626744ff8895145e384444c88971ffe046200bc0170019018615b8d0a802f005c27e8f0509ea32e201dc64d1146021c44a4017801a00ec27b801705d900ee00b8019913a2e6444b4017801a005c445826b1119005e44c80090076051400b80030c2a018426680631136193441586e30f32267444782a90031018e004801700c200ec0a2800305ca03ac21b864d104a20ac4118a0b145e2674555888b11361f0c0f889e91122214c5a890f700721b446d683691add018600b8003112a193400b82e5054e226a01dc01700060f8200bc00d002e09ac4454017911a0034451888b002e00ec031864e80b30084246403b9116005c01d80590c9e20944118a2f13fe22441fb84631139015e44e88990246226a01dc03b002f222c02b85090c2a019c0308017086e193c4128823141628bc4ff834711223844333866b088209cc1e385a10bce019200bc0570c9e208c4ff83470b9a1244360806b069e145c00b406b8012170c36080cb089e12342738d0c80c30b743268a5900c22252033c057111619244128823145e27fc0338059112238441fb84f70862175444d806d029a17a4035406d8d0234740a6889a80cf192441189ff00ae))) (q (ReplayFast.packedGroup 4 0x2242002c001002a01ec00782c9014e000c0d4809b00de0b9400886ad046a0c2c0428005000e00fc048848c8023000400a807b001e32ec04d805b05ca193c4128781152e2252001c015001e0b24053809b00de000400186ab00322fdc0528073012230e40678697005a076c3b6814109ca00442e1920c8033003c3558003002a0b24053809b05ca000400c80850132314c2e18005000e028c0da8165007e024200cc06f06161db40f08c62801f00340078001039a005e00a807b1975004e00f88f0801f000427a800f003a015c00e83bd001f0094007801d1146193c412843d104628bc44680631136193c41189ff002e20945178fbf105626742f586d106d23c12007c891002a0004004801d004a18543278823155627fc0098019003613340758023011e00ac431892311b6005c03c800f004d00ae41189ff105626742bb9137005600ba00dc04f1e5630cc1144013802a0004004801d004a1854327882b133a1e64371892b10da24cc46889d70036245407580128037193c415899d13ae43dc41786e7015e05ac0998d70803300540008009003a009430a864f104627fc00d84cd01d6008c01988631246236c00b800f004e179c00c40278c9e20b4387882b0dc6009c37a86d10e5a1c246a7936d007a0da417487f680670054327882313fe) (q (ReplayFast.packedGroup 2 0x740018007129e2964172888d113a014c25384a31219001e00a80010012001c0e6807e800f0054000800f04120084172800b0116011c0358007058603dc018400785ca096412d8165006200a4003400580b2020a001c001000a005c3278825145e282c00782e505ba000c0098077002a08fc57d859b00a2) (ReplayFast.packedGroup 1 0x38200340028003001e0b94000894f104a282c5e3800b006a3a3c44840058006000400a8007013e00140054007801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h43 h44 h52 h58 h59 h61 h64 h91 h110 h113 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u46 := (R u110 Z2329 110)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3817,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1292 u58 58),(R u71 Z2002 71),Z2841⟩,⟨⟨(R u6 Z647 6),Z4058,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1499,(R u110 Z2359 110),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z894 u66 66),Z4136,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1625,(R u121 (R u113 Z2529 113) 121),Z3386⟩,⟨(R u70 Z1091 70),Z1830,Z2754,Z3623⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3854,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u12 Z1389 12),Z2043,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),(R (R Z4075 u27 27) u91 91),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1520,(R u110 Z2380 110),Z3294⟩,⟨⟨Z954,Z4152,Z954,Z954⟩,(R u113 (R u65 Z1676 65) 113),Z2579,Z3491⟩,⟨(R u7 Z1126 7),Z1860,Z2776,Z3663⟩⟩,⟨⟨⟨Z453,Z3879,Z453,Z453⟩,Z1430,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z795 1),Z4093,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1555 u15 15) u27 27),Z2418,Z3310⟩,⟨Z1001,(R Z1718 u2 2),Z2681,Z3524⟩,⟨Z1168,(R u6 Z1915 6),Z2800,Z3721⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z4041,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2272 u76 76) u107 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z858,Z4110,Z858,Z858⟩,Z1590,Z2466,Z3333⟩,⟨Z1048,(R u43 Z1754 43),Z2697,Z3591⟩,⟨Z1204,(R u7 Z1965 7),Z2817,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1307,Z2011,Z2849⟩,⟨⟨(R u70 Z667 70),Z4062,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1506,(R u110 Z2363 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z899,Z4140,Z899,Z899⟩,Z1636,Z2541,Z3417⟩,⟨(R u70 Z1099 70),Z1841,Z2758,Z3639⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1393,Z2054,Z2892⟩,⟨⟨(R u12 Z751 12),Z4079,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1526,Z2385,Z3298⟩,⟨⟨(R Z976 u52 52),Z4156,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1693,Z2613,Z3500⟩,⟨(R u71 Z1139 71),(R Z1875 u5 5),Z2782,Z3689⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3883,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1439,(R u110 Z2154 110),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z809 1),Z4097,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1564,(R Z2433 u107 107),Z3314⟩,⟨Z1009,Z1730,Z2685,Z3547⟩,⟨Z1176,(R u70 Z1935 70),Z2804,Z3737⟩⟩,⟨⟨⟨Z618,Z4045,Z618,Z618⟩,Z1484,Z2287,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z868 u2 2),Z4115,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1601,(R u110 Z2473 110),Z3341⟩,⟨Z1057,Z1775,Z2704,Z3606⟩,⟨(R Z1213 u72 72),(R u7 Z1973 7),Z2821,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3830,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R (R Z1318 u89 89) u122 122),Z2022,Z2857⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R (R Z4066 u27 27) u91 91),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1511,(R u110 Z2368 110),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4144,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1640,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3441⟩,⟨Z1105,Z1847,Z2762,Z3651⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1414,(R u57 (R u43 Z2067 43) 57),Z2902⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z4084,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1531,(R u43 Z2393 43),Z3302⟩,⟨⟨Z988,Z4160,Z988,Z988⟩,Z1699,(R (R Z2619 u52 52) u59 59),Z3509⟩,⟨(R u71 Z1148 71),Z1889,Z2788,Z3708⟩⟩,⟨⟨⟨(R u12 (R u11 Z529 11) 12),Z4032,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1454 u61 61),(R u43 Z2181 43),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4101,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1576,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3318⟩,⟨(R Z1025 u5 5),(R Z1741 u66 66),Z2689,Z3559⟩,⟨(R Z1186 u8 8),(R u70 Z1944 70),Z2808,Z3759⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4049,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,(R u110 Z2304 110),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z876,Z4119,Z876,Z876⟩,(R Z1613 u64 64),Z2479,Z3373⟩,⟨(R u6 Z1071 6),(R (R Z1798 u67 67) u107 107),(R Z2724 u61 61),Z3613⟩,⟨(R u57 Z1234 57),(R u7 Z1978 7),Z2830,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3837,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1375,(R Z2033 u8 8),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z714 71),(R (R Z4071 u27 27) u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1516,(R u110 Z2374 110),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4148,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R u1 Z1653 1),(R u113 Z2571 113),Z3470⟩,⟨(R u7 Z1118 7),Z1851,Z2767,Z3656⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3875,(R u12 Z434 12),(R u12 Z434 12)⟩,(R (R Z1424 u76 76) u91 91),(R u57 (R u43 Z2078 43) 57),Z2908⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4088,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1536,Z2410,Z3306⟩,⟨⟨Z995,Z4164,Z995,Z995⟩,Z1707,Z2675,Z3517⟩,⟨(R u71 Z1155 71),(R Z1901 u69 69),Z2793,Z3715⟩⟩,⟨⟨⟨(R (R u12 Z553 12) u44 44),Z4036,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R (R Z1476 u89 89) u125 125),Z2261,Z3098⟩,⟨⟨Z847,Z4106,Z847,Z847⟩,(R Z1585 u91 91),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3323⟩,⟨Z1035,(R u43 Z1748 43),Z2693,Z3568⟩,⟨Z1196,(R u70 Z1950 70),Z2812,Z3763⟩⟩,⟨⟨⟨(R u6 Z635 6),Z4054,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1493,(R (R Z2328 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z884,Z4132,Z884,Z884⟩,Z1620,(R u121 (R u113 Z2522 113) 121),Z3380⟩,⟨(R u6 Z1077 6),(R (R Z1823 u44 44) u52 52),(R u113 Z2738 113),Z3617⟩,⟨Z1274,(R u71 Z1994 71),Z2837,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3818,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,(R Z1293 u58 58),(R u71 Z2003 71),Z2843⟩,⟨⟨(R u6 Z650 6),Z4059,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,(R u110 Z2360 110),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z895 u66 66),Z4137,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1631,(R u121 (R u113 Z2531 113) 121),Z3388⟩,⟨(R u70 Z1093 70),Z1834,Z2755,Z3632⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3858,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1390,Z2045,Z2889⟩,⟨⟨(R u71 Z732 71),(R (R Z4076 u27 27) u91 91),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1522,(R u110 Z2381 110),Z3295⟩,⟨⟨Z956,Z4153,Z956,Z956⟩,(R u65 Z1679 65),Z2583,Z3495⟩,⟨(R u7 Z1127 7),Z1866,Z2777,Z3665⟩⟩,⟨⟨⟨Z454,Z3880,Z454,Z454⟩,Z1431,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z798 1),Z4094,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1560 u15 15) u27 27),Z2422,Z3311⟩,⟨Z1002,Z1721,Z2682,Z3531⟩,⟨Z1170,(R u6 Z1918 6),Z2801,Z3722⟩⟩,⟨⟨⟨Z612,Z4042,Z612,Z612⟩,Z1481,(R (R Z2273 u76 76) u107 107),(R Z3104 u122 122)⟩,⟨⟨Z860,Z4111,Z860,Z860⟩,Z1593,Z2469,Z3335⟩,⟨(R Z1051 u69 69),(R u43 Z1760 43),Z2698,Z3595⟩,⟨Z1207,(R u7 Z1967 7),Z2818,Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3827,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1309,Z2016,Z2850⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R (R Z4063 u27 27) u91 91),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1508,(R u110 Z2365 110),Z3245⟩,⟨⟨Z902,Z4141,Z902,Z902⟩,Z1637,Z2560,Z3433⟩,⟨(R u70 Z1100 70),Z1843,Z2759,Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u12 Z1394 12),(R Z2059 u72 72),Z2896⟩,⟨⟨(R u12 Z752 12),Z4081,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1528,(R u43 Z2387 43),Z3299⟩,⟨⟨(R Z977 u52 52),Z4157,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1695,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3501⟩,⟨(R u71 Z1142 71),(R Z1876 u5 5),Z2783,Z3690⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3884,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R Z1450 u61 61),(R u110 Z2156 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z814 u49 49),Z4098,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1569,(R Z2434 u107 107),Z3315⟩,⟨Z1013,Z1731,Z2686,Z3550⟩,⟨Z1178,(R u70 Z1938 70),Z2805,Z3739⟩⟩,⟨⟨⟨Z619,Z4046,Z619,Z619⟩,Z1485,(R (R Z2297 u46 46) u61 61),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z870 u2 2),Z4116,(R Z870 u2 2),(R Z870 u2 2)⟩,(R Z1609 u64 64),(R u110 Z2474 110),Z3352⟩,⟨(R u6 Z1060 6),Z1778,(R (R Z2721 u49 49) u61 61),Z3608⟩,⟨(R Z1214 u72 72),(R u7 Z1974 7),Z2823,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3831,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1319 u89 89) u122 122),Z2023,Z2858⟩,⟨⟨(R u70 Z676 70),(R (R Z4068 u27 27) u91 91),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,(R u110 Z2369 110),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4145,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u1 Z1644 1),(R (R Z2566 u49 49) u58 58),Z3443⟩,⟨Z1110,Z1848,Z2764,Z3652⟩⟩,⟨⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3868,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1416,(R u57 Z2070 57),Z2903⟩,⟨⟨Z768,Z4085,Z768,Z768⟩,Z1532,(R u43 Z2394 43),Z3303⟩,⟨⟨Z990,Z4161,Z990,Z990⟩,Z1701,(R (R Z2620 u49 49) u59 59),Z3510⟩,⟨(R u71 Z1150 71),Z1892,Z2790,Z3710⟩⟩,⟨⟨⟨(R u12 (R u11 Z532 11) 12),(R (R Z4033 u27 27) u91 91),(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1456,(R u43 (R u11 Z2183 11) 43),Z3095⟩,⟨⟨(R u65 Z830 65),Z4102,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1581 u91 91),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3319⟩,⟨(R Z1027 u5 5),(R Z1742 u66 66),Z2690,Z3563⟩,⟨(R Z1187 u8 8),(R u110 (R u70 Z1946 70) 110),Z2809,Z3760⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4050,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1490,(R u110 Z2306 110),(R u110 Z3198 110)⟩,⟨⟨Z878,Z4120,Z878,Z878⟩,Z1617,Z2486,Z3375⟩,⟨(R u6 Z1073 6),Z1799,(R (R Z2725 u49 49) u61 61),Z3614⟩,⟨(R (R Z1237 u9 9) u27 27),(R u71 Z1988 71),Z2834,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3839,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1386,(R Z2034 u8 8),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),(R (R Z4072 u27 27) u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,(R u110 Z2376 110),Z3291⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4149,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1661 u49 49),(R u113 Z2573 113),Z3483⟩,⟨(R u7 Z1120 7),Z1852,Z2768,Z3658⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3876,(R u12 Z437 12),(R u12 Z437 12)⟩,(R (R Z1425 u76 76) u91 91),(R u57 Z2081 57),Z2909⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4089,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1538,Z2411,Z3307⟩,⟨⟨Z998,Z4165,Z998,Z998⟩,Z1710,Z2678,Z3519⟩,⟨(R u71 Z1156 71),Z1905,Z2794,Z3716⟩⟩,⟨⟨⟨Z580,Z4037,Z580,Z580⟩,(R (R Z1477 u89 89) u125 125),Z2263,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z849,Z4107,Z849,Z849⟩,(R Z1586 u91 91),(R u110 Z2462 110),Z3327⟩,⟨Z1037,Z1749,Z2694,Z3569⟩,⟨Z1198,(R u110 (R u70 Z1951 70) 110),Z2813,Z3764⟩⟩,⟨⟨⟨(R u6 Z638 6),Z4055,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1494,(R u110 Z2356 110),Z3211⟩,⟨⟨Z886,Z4133,Z886,Z886⟩,Z1621,(R u121 (R u113 Z2523 113) 121),Z3382⟩,⟨Z1079,(R (R Z1824 u44 44) u52 52),(R u113 Z2745 113),Z3618⟩,⟨Z1275,(R u71 Z1997 71),Z2838,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1294 u58 58),(R u71 Z2004 71),Z2846⟩,⟨⟨(R u70 Z661 70),Z4060,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1502,(R u110 Z2361 110),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z896 u66 66),Z4138,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1634,(R u121 (R u113 Z2532 113) 121),Z3390⟩,⟨(R u70 Z1095 70),Z1836,Z2756,Z3633⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3859,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u12 Z1391 12),Z2049,Z2890⟩,⟨⟨(R Z735 u75 75),Z4077,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1523,Z2382,Z3296⟩,⟨⟨(R Z973 u52 52),Z4154,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u113 (R u65 Z1682 65) 113),(R Z2593 u122 122),Z3496⟩,⟨(R u7 Z1129 7),Z1869,Z2780,Z3668⟩⟩,⟨⟨⟨Z457,Z3881,Z457,Z457⟩,Z1433,(R (R Z2141 u44 44) u58 58),Z3052⟩,⟨⟨(R u1 Z804 1),Z4095,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,Z2424,Z3312⟩,⟨Z1003,Z1722,Z2683,Z3545⟩,⟨Z1172,(R u6 Z1921 6),Z2802,Z3733⟩⟩,⟨⟨⟨Z613,Z4043,Z613,Z613⟩,Z1482,(R (R Z2274 u76 76) u107 107),Z3158⟩,⟨⟨Z863,Z4112,Z863,Z863⟩,Z1595,Z2470,Z3337⟩,⟨(R Z1053 u69 69),(R u43 Z1763 43),Z2699,Z3596⟩,⟨(R Z1210 u72 72),(R u7 Z1968 7),Z2819,Z3782⟩⟩⟩,⟨⟨⟨⟨Z141,Z3828,Z141,Z141⟩,Z1312,Z2017,Z2855⟩,⟨⟨(R u70 Z670 70),(R (R Z4064 u27 27) u91 91),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,(R u110 Z2366 110),Z3247⟩,⟨⟨Z905,Z4142,Z905,Z905⟩,Z1638,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3434⟩,⟨(R u70 Z1102 70),Z1845,Z2760,Z3642⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u12 Z1395 12),(R Z2060 u72 72),Z2897⟩,⟨⟨Z755,Z4082,Z755,Z755⟩,Z1529,(R u43 Z2388 43),Z3300⟩,⟨⟨Z985,Z4158,Z985,Z985⟩,Z1696,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3505⟩,⟨(R u71 Z1144 71),Z1880,Z2784,Z3696⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3885,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1451 u61 61),(R u110 Z2161 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z821 65),Z4099,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1570,Z2435,Z3316⟩,⟨Z1019,Z1733,Z2687,Z3555⟩,⟨Z1181,(R u110 (R u70 Z1940 70) 110),Z2806,Z3756⟩⟩,⟨⟨⟨Z622,Z4047,Z622,Z622⟩,Z1486,(R (R Z2299 u46 46) u61 61),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z872,Z4117,Z872,Z872⟩,(R Z1610 u64 64),(R u110 Z2476 110),Z3353⟩,⟨(R u6 Z1063 6),(R (R Z1794 u67 67) u107 107),(R (R Z2722 u49 49) u61 61),Z3610⟩,⟨(R u57 Z1223 57),(R u7 Z1976 7),Z2824,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3833,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1320 u89 89) u122 122),Z2025,Z2859⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R (R Z4069 u27 27) u91 91),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1513,(R u110 Z2371 110),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z931,Z4146,Z931,Z931⟩,(R u1 Z1647 1),(R (R Z2567 u52 52) u58 58),Z3445⟩,⟨(R u7 Z1113 7),Z1849,Z2765,Z3653⟩⟩,⟨⟨⟨Z421,Z3873,Z421,Z421⟩,Z1419,(R u57 Z2072 57),Z2906⟩,⟨⟨Z775,Z4086,Z775,Z775⟩,Z1533,Z2396,Z3304⟩,⟨⟨Z992,Z4162,Z992,Z992⟩,Z1704,(R Z2645 u123 123),Z3512⟩,⟨(R u71 Z1152 71),Z1895,Z2791,Z3712⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z4034,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1457,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3096⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4104,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1582 u91 91),(R (R Z2459 u46 46) u64 64),Z3320⟩,⟨Z1032,(R Z1744 u66 66),Z2691,Z3564⟩,⟨Z1193,(R u70 Z1947 70),Z2810,Z3761⟩⟩,⟨⟨⟨(R Z631 u69 69),Z4051,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1491,(R u110 Z2311 110),(R u110 Z3200 110)⟩,⟨⟨Z880,Z4121,Z880,Z880⟩,Z1618,(R u121 (R u113 Z2516 113) 121),Z3376⟩,⟨(R u6 Z1074 6),Z1800,(R (R Z2726 u49 49) u61 61),Z3615⟩,⟨Z1269,(R u71 Z1991 71),Z2835,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3840,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u12 Z1387 12),(R Z2035 u8 8),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z721 71),(R (R Z4073 u27 27) u91 91),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,(R u110 Z2377 110),Z3292⟩,⟨⟨Z951,Z4150,Z951,Z951⟩,(R u65 Z1670 65),(R u113 Z2574 113),Z3488⟩,⟨(R u7 Z1122 7),Z1857,Z2770,Z3660⟩⟩,⟨⟨⟨Z440,Z3877,Z440,Z440⟩,(R (R Z1426 u76 76) u91 91),Z2117,Z2910⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4090,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1543,Z2412,Z3308⟩,⟨⟨Z999,Z4166,Z999,Z999⟩,(R Z1715 u2 2),Z2679,Z3521⟩,⟨Z1158,(R u6 Z1909 6),Z2796,Z3718⟩⟩,⟨⟨⟨Z590,Z4039,Z590,Z590⟩,(R Z1478 u125 125),Z2266,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z854,Z4108,Z854,Z854⟩,Z1587,(R u110 Z2463 110),Z3328⟩,⟨Z1039,(R u43 Z1751 43),Z2695,Z3570⟩,⟨Z1200,Z1958,Z2814,Z3775⟩⟩,⟨⟨⟨(R u6 Z641 6),Z4056,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1496,(R u110 Z2357 110),Z3231⟩,⟨⟨Z889,Z4134,Z889,Z889⟩,Z1622,(R u121 (R u113 Z2525 113) 121),Z3384⟩,⟨(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),(R Z2750 u125 125),Z3619⟩,⟨Z1277,(R u71 Z1999 71),Z2839,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1295 u58 58),Z2005,Z2847⟩,⟨⟨(R u70 Z664 70),Z4061,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1505,(R u110 Z2362 110),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z898,Z4139,Z898,Z898⟩,Z1635,(R u113 Z2537 113),Z3415⟩,⟨(R u70 Z1097 70),Z1837,Z2757,Z3635⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3860,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,(R u12 Z1392 12),Z2051,Z2891⟩,⟨⟨Z739,Z4078,Z739,Z739⟩,Z1525,(R u43 Z2383 43),Z3297⟩,⟨⟨(R Z975 u52 52),Z4155,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u113 (R u65 Z1685 65) 113),Z2594,Z3498⟩,⟨(R u7 Z1130 7),(R Z1874 u5 5),Z2781,Z3670⟩⟩,⟨⟨⟨Z466,Z3882,Z466,Z466⟩,Z1434,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4096,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1563,(R Z2430 u107 107),Z3313⟩,⟨Z1004,Z1727,Z2684,Z3546⟩,⟨Z1174,(R u6 Z1924 6),Z2803,Z3735⟩⟩,⟨⟨⟨Z616,Z4044,Z616,Z616⟩,Z1483,Z2276,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z866 u2 2),Z4114,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1599,(R u110 Z2472 110),Z3339⟩,⟨(R Z1056 u69 69),(R Z1769 u3 3),Z2700,Z3602⟩,⟨(R Z1212 u72 72),(R u7 Z1971 7),Z2820,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z3829,(R u12 Z161 12),(R u12 Z161 12)⟩,(R (R Z1317 u89 89) u122 122),Z2019,Z2856⟩,⟨⟨(R u70 Z673 70),(R (R Z4065 u27 27) u91 91),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,(R u110 Z2367 110),Z3257⟩,⟨⟨Z911,Z4143,Z911,Z911⟩,Z1639,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3437⟩,⟨(R u70 Z1103 70),Z1846,Z2761,Z3645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3864,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1412,(R Z2061 u72 72),Z2898⟩,⟨⟨(R u12 Z758 12),Z4083,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1530,Z2390,Z3301⟩,⟨⟨Z986,Z4159,Z986,Z986⟩,Z1698,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3508⟩,⟨(R u71 Z1146 71),Z1886,Z2787,Z3707⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3886,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1453 u61 61),(R (R Z2167 u105 105) u122 122),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4100,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2444,Z3317⟩,⟨Z1022,Z1736,Z2688,Z3557⟩,⟨(R Z1184 u8 8),(R u70 Z1941 70),Z2807,Z3758⟩⟩,⟨⟨⟨Z625,(R (R Z4048 u27 27) u91 91),Z625,Z625⟩,Z1487,(R (R Z2301 u46 46) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z873,Z4118,Z873,Z873⟩,(R Z1612 u64 64),(R u110 Z2477 110),Z3372⟩,⟨(R u6 Z1069 6),(R (R Z1796 u67 67) u107 107),(R Z2723 u49 49),Z3611⟩,⟨(R u57 Z1225 57),(R u7 Z1977 7),Z2829,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3835,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1321 u122 122),Z2028,Z2862⟩,⟨⟨(R u110 (R u70 Z679 70) 110),(R (R Z4070 u27 27) u91 91),(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1514,(R u110 Z2372 110),(R Z3261 u125 125)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4147,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u1 Z1649 1),(R u113 Z2570 113),Z3446⟩,⟨(R u7 Z1116 7),Z1850,Z2766,Z3654⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3874,(R u12 Z433 12),(R u12 Z433 12)⟩,(R (R Z1422 u76 76) u91 91),(R u57 (R u43 Z2076 43) 57),Z2907⟩,⟨⟨Z781,Z4087,Z781,Z781⟩,Z1534,(R u43 Z2399 43),Z3305⟩,⟨⟨Z994,Z4163,Z994,Z994⟩,Z1705,Z2674,Z3515⟩,⟨(R u71 Z1153 71),(R Z1900 u69 69),Z2792,Z3713⟩⟩,⟨⟨⟨(R u12 Z538 12),Z4035,(R u12 Z538 12),(R u12 Z538 12)⟩,Z1468,Z2260,Z3097⟩,⟨⟨Z845,Z4105,Z845,Z845⟩,(R Z1583 u91 91),(R (R Z2460 u44 44) u64 64),Z3321⟩,⟨Z1034,Z1746,Z2692,Z3566⟩,⟨Z1194,(R u110 (R u70 Z1949 70) 110),Z2811,Z3762⟩⟩,⟨⟨⟨Z633,Z4052,Z633,Z633⟩,Z1492,Z2317,(R u110 Z3204 110)⟩,⟨⟨Z882,Z4122,Z882,Z882⟩,Z1619,(R u121 (R u113 Z2519 113) 121),Z3378⟩,⟨(R u6 Z1076 6),(R (R Z1820 u44 44) u52 52),Z2730,Z3616⟩,⟨Z1271,(R u71 Z1993 71),Z2836,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3841,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1388,Z2042,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),(R (R Z4074 u27 27) u91 91),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1519,(R u110 Z2378 110),Z3293⟩,⟨⟨Z952,Z4151,Z952,Z952⟩,(R u65 Z1673 65),(R u113 Z2577 113),Z3489⟩,⟨(R u7 Z1124 7),Z1858,Z2771,Z3661⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z3878,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1428,Z2126,Z2911⟩,⟨⟨Z792,Z4091,Z792,Z792⟩,Z1549,Z2416,Z3309⟩,⟨⟨Z1000,Z4167,Z1000,Z1000⟩,(R Z1716 u2 2),Z2680,Z3522⟩,⟨Z1163,(R u6 Z1912 6),Z2797,Z3719⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z4040,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2271 u76 76) u107 107),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z856,Z4109,Z856,Z856⟩,Z1588,(R u110 Z2464 110),Z3331⟩,⟨Z1045,Z1752,Z2696,Z3589⟩,⟨Z1202,(R u7 Z1962 7),Z2815,Z3776⟩⟩,⟨⟨⟨(R u6 Z644 6),Z4057,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1497,(R u110 Z2358 110),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z892 u66 66),Z4135,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1624,(R u121 (R u113 Z2528 113) 121),Z3385⟩,⟨(R u70 Z1089 70),Z1828,Z2753,Z3620⟩,⟨(R Z1291 u58 58),(R u71 Z2000 71),Z2840,Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
