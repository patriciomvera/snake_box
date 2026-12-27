import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2458822 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 35738356244527) (lf 7449960551) (lf 138553498501216)) (node (lf 120407194837147) (lf 129206509461699) (lf 3547567) (lf 120407194837147)) (node (lf 58827831877675) (lf 8120967257) (lf 3424599) (lf 58827831877675)) (node (lf 1515687) (lf 12913288357932669026382) (lf 15301640209) (lf 1515687))) (node (node (lf 1368199) (lf 11806208975238511067168) (lf 1007715) (lf 16912466044)) (node (lf 12684861595) (lf 14832738507) (lf 3162395) (lf 12684861595)) (node (lf 7315234859) (lf 104576584825608357357961242) (lf 3457387) (lf 7315234859)) (node (lf 1531963) (lf 1876069) (lf 138549740404776) (lf 1531963))) (node (node (lf 1695879) (lf 46734412128323) (lf 2072701) (lf 1695879)) (node (lf 53330676293661) (lf 8781650092566125297862) (lf 3391797) (lf 53330676293661)) (node (lf 4228243499) (lf 68725718605901) (lf 3506553) (lf 4228243499)) (node (lf 33539064504365) (lf 991333) (lf 128655343566906) (lf 33539064504365))) (node (node (lf 46732801187861) (lf 113812943986883) (lf 14093884496544365527102) (lf 46732801187861)) (node (lf 125905424130211) (lf 12544200349672429731860) (lf 3342661) (lf 125905424130211)) (node (lf 864788446778294416) (lf 139103053766813) (lf 3539327) (lf 864788446778294416)) (node (lf 139100906021045) (lf 7315742821) (lf 138551887888456) (lf 139100906021045)))) (node (node (node (lf 1597587) (lf 1432179870104240174) (lf 8523735087) (lf 15301804132)) (node (lf 102815008776339) (lf 1053955576194228418) (lf 3195149) (lf 102815008776339)) (node (lf 10994736874783114616866) (lf 991321) (lf 3490139) (lf 10994736874783114616866)) (node (lf 66524816023605) (lf 1843297) (lf 1187960) (lf 66524816023605))) (node (node (lf 368657) (lf 7121298999747529801888) (lf 1666398938913718322) (lf 368657)) (node (lf 14832378013) (lf 15906480325) (lf 3522845) (lf 14832378013)) (node (lf 11879686315) (lf 122060556427466) (lf 3482023) (lf 11879686315)) (node (lf 94905178124558541550665754) (lf 130307497435301) (lf 123157382692916) (lf 94905178124558541550665754))) (node (node (lf 927837191354318982) (lf 125908377182403) (lf 1711436585126035516) (lf 927837191354318982)) (node (lf 2885984291) (lf 101553310987325458780586000) (lf 3359035) (lf 2885984291)) (node (lf 11745452199) (lf 53332555767837) (lf 3391869) (lf 11745452199)) (node (lf 68723570860061) (lf 598057) (lf 116561118134336) (lf 68723570860061))) (node (node (lf 810733704834072708) (lf 50032947060803) (lf 3162371) (lf 810733704834072708)) (node (lf 125906229502117) (lf 120960776315076) (lf 3457359) (lf 125906229502117)) (node (lf 1482805) (lf 139103053717709) (lf 15033475168) (lf 1482805)) (node (lf 106115557138589) (lf 8389501029) (lf 128657088397396) (lf 106115557138589)))) (node (node (node (lf 172037) (lf 12953575599) (lf 16040935630) (lf 983142)) (node (lf 837756402579759250) (lf 7315497035) (lf 3326221) (lf 837756402579759250)) (node (lf 129205167038635) (lf 6510288969) (lf 3342687) (lf 129205167038635)) (node (lf 4362543145) (lf 141302345490653) (lf 109962437656616) (lf 4362543145))) (node (node (lf 1679517) (lf 9445602263833815416992) (lf 8389615707) (lf 1679517)) (node (lf 8117414157133615939732) (lf 6376005711) (lf 3227941) (lf 8117414157133615939732)) (node (lf 12685025453) (lf 122060489179290) (lf 3473779) (lf 12685025453)) (node (lf 104466222637210) (lf 129757741613220) (lf 138550545711156) (lf 104466222637210))) (node (node (lf 663569) (lf 125908377247941) (lf 140754468831420) (lf 663569)) (node (lf 11476967587) (lf 6107603027) (lf 3277119) (lf 11476967587)) (node (lf 8781505959783715651750) (lf 123709890978005) (lf 3506557) (lf 8781505959783715651750)) (node (lf 68723839311901) (lf 109412288176133265261609002) (lf 128655746220096) (lf 68723839311901))) (node (node (lf 5972959253) (lf 58829979607107) (lf 3227907) (lf 5972959253)) (node (lf 11745435815) (lf 990910679573102740) (lf 3342673) (lf 11745435815)) (node (lf 11363464594523139899412) (lf 6510338139) (lf 15704563818) (lf 11363464594523139899412)) (node (lf 139100905971885) (lf 130307900350669) (lf 123159932829786) (lf 139100905971885)))) (node (node (node (lf 1220741) (lf 1581121) (lf 893009) (lf 138554169589866)) (node (lf 6241361941) (lf 7315497029) (lf 3260687) (lf 6241361941)) (node (lf 837765199746654370) (lf 1794139) (lf 3514795) (lf 837765199746654370)) (node (lf 12953526453) (lf 6913040483) (lf 125355600674856) (lf 12953526453))) (node (node (lf 647185) (lf 6644359235) (lf 8523833403) (lf 647185)) (node (lf 14966579355) (lf 100949364644900102929465414) (lf 3244331) (lf 14966579355)) (node (lf 15906349229) (lf 53332555816989) (lf 3408249) (lf 15906349229)) (node (lf 1548349) (lf 843877) (lf 119859250413626) (lf 1548349))) (node (node (lf 10335977619) (lf 6912811079) (lf 1720444884832075870) (lf 10335977619)) (node (lf 29139809902627) (lf 6107586627) (lf 3440961) (lf 29139809902627)) (node (lf 91880723694654925561987088) (lf 121510733455565) (lf 3408255) (lf 91880723694654925561987088)) (node (lf 106115557187741) (lf 130857723322538) (lf 123158724870216) (lf 106115557187741))) (node (node (lf 155035032059931) (lf 120410282221763) (lf 3350935) (lf 155035032059931)) (node (lf 6789194545579406164104) (lf 5973385289) (lf 3490133) (lf 6789194545579406164104)) (node (lf 103366442524820) (lf 69825498701903) (lf 1106022) (lf 103366442524820)) (node (lf 9298023808194401697948) (lf 139104127590605) (lf 14630764634) (lf 9298023808194401697948))))) (node (node (node (node (lf 1204359) (lf 69823350956091) (lf 8523735147) (lf 15033417824)) (node (lf 102814874558611) (lf 129207314800843) (lf 3383707) (lf 102814874558611)) (node (lf 58827831894059) (lf 794713) (lf 3359067) (lf 58827831894059)) (node (lf 12752191654) (lf 123710025195727) (lf 835601) (lf 12752191654))) (node (node (lf 9740205152083120300036) (lf 11806208974138999439392) (lf 1007667) (lf 9740205152083120300036)) (node (lf 14832345243) (lf 15906480331) (lf 3195163) (lf 14832345243)) (node (lf 3288703013) (lf 104576584816600607743361050) (lf 3285391) (lf 3288703013)) (node (lf 34638710399019) (lf 59930162520101) (lf 11275321384) (lf 34638710399019))) (node (node (lf 1433759) (lf 55531042086981) (lf 1711436586065690716) (lf 1433759)) (node (lf 6510092321) (lf 5436465225) (lf 3424565) (lf 6510092321)) (node (lf 7449468971) (lf 68725718605853) (lf 3187075) (lf 7449468971)) (node (lf 33539064504349) (lf 827465) (lf 12483231802) (lf 33539064504349))) (node (node (lf 99516339626131) (lf 1646665) (lf 141304224555201) (lf 99516339626131)) (node (lf 125906229436579) (lf 12544182333624451366932) (lf 3162439) (lf 125906229436579)) (node (lf 3959857203) (lf 139103322218709) (lf 11275378728) (lf 3959857203)) (node (lf 139100906021037) (lf 8389501035) (lf 123159530176596) (lf 139100906021037)))) (node (node (node (lf 1597603) (lf 12953575611) (lf 69826438324327) (lf 138553766936676)) (node (lf 120407194820755) (lf 1053962173398212802) (lf 3244301) (lf 120407194820755)) (node (lf 102816082665643) (lf 66526963769429) (lf 3277149) (lf 102816082665643)) (node (lf 3825639465) (lf 12986944728738600517712) (lf 98967321215016) (lf 3825639465))) (node (node (lf 630801) (lf 9445602264933595545776) (lf 206716306915384) (lf 630801)) (node (lf 12684861589) (lf 15906611405) (lf 3277089) (lf 12684861589)) (node (lf 11611234469) (lf 122060556427418) (lf 3359091) (lf 11611234469)) (node (lf 94905178124558541550600218) (lf 15839568068) (lf 12080431156) (lf 94905178124558541550600218))) (node (node (lf 139273) (lf 117111747322053) (lf 141304224653533) (lf 139273)) (node (lf 6644080675) (lf 123709085573321) (lf 3391803) (lf 6644080675)) (node (lf 12819226795) (lf 68725718556749) (lf 3416479) (lf 12819226795)) (node (lf 35738221977645) (lf 1925227) (lf 123158187999296) (lf 35738221977645))) (node (node (lf 954848892909928580) (lf 58829979623499) (lf 3187075) (lf 954848892909928580)) (node (lf 6641602578041397330052) (lf 120960776315028) (lf 3490127) (lf 6641602578041397330052)) (node (lf 11363464596172608782372) (lf 139103053717661) (lf 15301640197) (lf 11363464596172608782372)) (node (lf 139101174472885) (lf 8389501005) (lf 14228062292) (lf 139101174472885)))) (node (node (node (lf 303109) (lf 12953575583) (lf 16040935598) (lf 16912449638)) (node (lf 1286173) (lf 5436448837) (lf 3162383) (lf 1286173)) (node (lf 129204361715875) (lf 8120967257) (lf 3375457) (lf 129204361715875)) (node (lf 66524816023593) (lf 141302345490649) (lf 116559507521576) (lf 66524816023593))) (node (node (lf 1679533) (lf 4765294659) (lf 8389615675) (lf 1679533)) (node (lf 10805829787) (lf 7449747535) (lf 3309861) (lf 10805829787)) (node (lf 15906250925) (lf 1810525) (lf 3539315) (lf 15906250925)) (node (lf 855787295844155546) (lf 129757741613220) (lf 12080627764) (lf 855787295844155546))) (node (node (lf 1319057) (lf 7822338331541218279556) (lf 140754468700348) (lf 1319057)) (node (lf 11476983971) (lf 5704933443) (lf 3350935) (lf 11476983971)) (node (lf 4362477615) (lf 123709890977997) (lf 3539325) (lf 4362477615)) (node (lf 68723570810925) (lf 109412288176132714901618730) (lf 12885884992) (lf 68723570810925))) (node (node (lf 10330573028833030733832) (lf 12175256455500821782594) (lf 3260675) (lf 10330573028833030733832)) (node (lf 11745419427) (lf 1540282755513466950) (lf 3375445) (lf 11745419427)) (node (lf 11363464596172608667668) (lf 69825498701915) (lf 983045) (lf 11363464596172608667668)) (node (lf 139100905971869) (lf 130307900350637) (lf 14630568026) (lf 139100905971869)))) (node (node (node (lf 1351813) (lf 11806208975238779568176) (lf 892977) (lf 15704506474)) (node (lf 85837127663781805736280084) (lf 7315628109) (lf 3326223) (lf 85837127663781805736280084)) (node (lf 1053937981860438178) (lf 52233044189211) (lf 3359083) (lf 1053937981860438178)) (node (lf 12416622761) (lf 7181492323) (lf 11275124776) (lf 12416622761))) (node (node (lf 148439304618000) (lf 13624713411) (lf 8255266907) (lf 148439304618000)) (node (lf 14966841503) (lf 14966972619) (lf 3309867) (lf 14966841503)) (node (lf 3288719403) (lf 51133398294605) (lf 3424633) (lf 3288719403)) (node (lf 35738222026805) (lf 991335) (lf 123157785346106) (lf 35738222026805))) (node (node (lf 1220629) (lf 6912794691) (lf 1720444884832075838) (lf 1220629)) (node (lf 29140078370853) (lf 1744981) (lf 3522881) (lf 29140078370853)) (node (lf 106114751783081) (lf 139103053766869) (lf 3441023) (lf 106114751783081)) (node (lf 139101174472891) (lf 129758144315562) (lf 125357748158536) (lf 139101174472891))) (node (node (lf 155037179543579) (lf 129206375243971) (lf 3416479) (lf 155037179543579)) (node (lf 828759099802157192) (lf 8120901717) (lf 3539285) (lf 828759099802157192)) (node (lf 101167217803412) (lf 8523604059) (lf 1106040) (lf 101167217803412)) (node (lf 9298010295745849426076) (lf 139104127590573) (lf 15033221216) (lf 9298010295745849426076))))) (node (node (node (node (lf 1335431) (lf 69823350956079) (lf 8523735143) (lf 15301656676)) (node (lf 120407060603027) (lf 129207314768067) (lf 3227913) (lf 120407060603027)) (node (lf 58827831861283) (lf 8120901705) (lf 3391835) (lf 58827831861283)) (node (lf 1515577) (lf 123710025195679) (lf 1187942) (lf 1515577))) (node (node (lf 900799099506311300) (lf 141300197728441) (lf 811059) (lf 900799099506311300)) (node (lf 10805813397) (lf 15906513101) (lf 3244315) (lf 10805813397)) (node (lf 7315267629) (lf 104576584825607806998102042) (lf 3408241) (lf 7315267629)) (node (lf 33539064487979) (lf 7315693605) (lf 102266661453876) (lf 33539064487979))) (node (node (lf 1695903) (lf 97926681079912863791333380) (lf 1711436586065690684) (lf 1695903)) (node (lf 10625756967207516209168) (lf 6510223437) (lf 3506485) (lf 10625756967207516209168)) (node (lf 7449600047) (lf 53332555767885) (lf 3219847) (lf 7449600047)) (node (lf 68723570860085) (lf 991305) (lf 138550948364346) (lf 68723570860085))) (node (node (lf 117108525670547) (lf 44535120453701) (lf 17249042656) (lf 117108525670547)) (node (lf 125905692598437) (lf 119311307415701) (lf 3342663) (lf 125905692598437)) (node (lf 3557187619) (lf 139103322218701) (lf 12482723845) (lf 3557187619)) (node (lf 139100906021021) (lf 7315742797) (lf 125358553464916) (lf 139100906021021)))) (node (node (node (lf 873787397950718084) (lf 106115691405487) (lf 61030076833871) (lf 15301853284)) (node (lf 120409073901723) (lf 1679437) (lf 3260685) (lf 120409073901723)) (node (lf 102815948431523) (lf 6510288981) (lf 3211615) (lf 102815948431523)) (node (lf 66524279119913) (lf 12986944728738600517664) (lf 102265856147496) (lf 66524279119913))) (node (node (lf 9887797121271134814212) (lf 9445602264933595545760) (lf 8523849851) (lf 9887797121271134814212)) (node (lf 14832345237) (lf 8707854109071898132676) (lf 3178789) (lf 14832345237)) (node (lf 12684992683) (lf 999920078253801626) (lf 3391859) (lf 12684992683)) (node (lf 94905178115550791936065562) (lf 15839568036) (lf 128654940913716) (lf 94905178115550791936065562))) (node (node (lf 270353) (lf 125907840344261) (lf 141304224653501) (lf 270353)) (node (lf 3422904355) (lf 123709085556937) (lf 3440955) (lf 3422904355)) (node (lf 16040452267) (lf 68725718556701) (lf 3441021) (lf 16040452267)) (node (lf 35738221977629) (lf 59930565173291) (lf 125357211287616) (lf 35738221977629))) (node (node (lf 270357) (lf 50033081278531) (lf 3195139) (lf 270357)) (node (lf 96218610196643) (lf 118761551593620) (lf 3178833) (lf 96218610196643)) (node (lf 11363464596172608782356) (lf 8265136760400524181660) (lf 835589) (lf 11363464596172608782356)) (node (lf 139101174472877) (lf 8389500973) (lf 138552693194836) (lf 139101174472877)))) (node (node (node (lf 565253) (lf 12819325103) (lf 16040706222) (lf 1032294)) (node (lf 6241361947) (lf 6241787981) (lf 3211535) (lf 6241361947)) (node (lf 129205167055019) (lf 123709622493385) (lf 3408225) (lf 129205167055019)) (node (lf 8120705081) (lf 123710025179297) (lf 119858042454056) (lf 8120705081))) (node (node (lf 918828892453732484) (lf 5033730115) (lf 8523833451) (lf 918828892453732484)) (node (lf 12819112095) (lf 7449731143) (lf 3162411) (lf 12819112095)) (node (lf 12684992677) (lf 53332555817045) (lf 3252619) (lf 12684992677)) (node (lf 103366643761306) (lf 6913024071) (lf 105565599039546) (lf 103366643761306))) (node (node (lf 1450129) (lf 1630279) (lf 139104060407996) (lf 1450129)) (node (lf 93469629776035) (lf 745555) (lf 3375425) (lf 93469629776035)) (node (lf 4362477613) (lf 139103322218715) (lf 3359103) (lf 4362477613)) (node (lf 68723570810909) (lf 130307900137643) (lf 138551351017536) (lf 68723570810909))) (node (node (lf 1269787) (lf 120410416455883) (lf 3293443) (lf 1269787)) (node (lf 783718705347707014) (lf 1777753) (lf 3391829) (lf 783718705347707014)) (node (lf 103915996881045) (lf 6510338127) (lf 1089656) (lf 103915996881045)) (node (lf 7084401006900703232156) (lf 139104127639757) (lf 128657491050586) (lf 7084401006900703232156)))) (node (node (node (lf 1613957) (lf 11806208975238779568160) (lf 7315529777) (lf 16912449656)) (node (lf 10805813403) (lf 14027432139) (lf 3490073) (lf 10805813403)) (node (lf 3288703019) (lf 51133398278171) (lf 3391851) (lf 3288703019)) (node (lf 12953526441) (lf 6913024067) (lf 128654135607336) (lf 12953526441))) (node (node (lf 1302663) (lf 111063963566275) (lf 8255266875) (lf 1302663)) (node (lf 4362346525) (lf 16040714443) (lf 3211569) (lf 4362346525)) (node (lf 4228259887) (lf 68725718605909) (lf 3449251) (lf 4228259887)) (node (lf 35738222026797) (lf 843849) (lf 125356808634426) (lf 35738222026797))) (node (node (lf 3557007381) (lf 6912860231) (lf 1720444884831944766) (lf 3557007381)) (node (lf 55528894308389) (lf 51132995624981) (lf 3547567) (lf 55528894308389)) (node (lf 106114751766697) (lf 121510733455517) (lf 3473791) (lf 106114751766697)) (node (lf 103916399665325) (lf 130857655943338) (lf 13422608456) (lf 103916399665325))) (node (node (lf 155037179789339) (lf 129207314784459) (lf 3449251) (lf 155037179789339)) (node (lf 1400875) (lf 729173) (lf 3359063) (lf 1400875)) (node (lf 103366241058964) (lf 69825364451407) (lf 11275477032) (lf 103366241058964)) (node (lf 9298023808193998979228) (lf 1135037413930401964) (lf 128657893703776) (lf 9298023808193998979228))))) (node (node (node (node (lf 1597575) (lf 69823216705583) (lf 8523735119) (lf 128658162139236)) (node (lf 120409073885339) (lf 981897982156300482) (lf 3178765) (lf 120409073885339)) (node (lf 10994520702001000833058) (lf 729161) (lf 3440987) (lf 10994520702001000833058)) (node (lf 4362543157) (lf 123160269275294) (lf 983057) (lf 4362543157))) (node (node (lf 237585) (lf 141300197728433) (lf 679987) (lf 237585)) (node (lf 12684894365) (lf 14832738501) (lf 3277083) (lf 12684894365)) (node (lf 7315234853) (lf 121510733373595) (lf 3457393) (lf 7315234853)) (node (lf 94905178124558541550665770) (lf 6778560549) (lf 105565196386356) (lf 94905178124558541550665770))) (node (node (lf 1695919) (lf 125907571876035) (lf 1711436586065559612) (lf 1695919)) (node (lf 1008894837821505680) (lf 6510223433) (lf 3522869) (lf 1008894837821505680)) (node (lf 11879702699) (lf 68725987057749) (lf 3375485) (lf 11879702699)) (node (lf 68723570860077) (lf 991273) (lf 12483280954) (lf 68723570860077))) (node (node (lf 117110136348821) (lf 1663051) (lf 17248813248) (lf 117110136348821)) (node (lf 125906229469349) (lf 121510330671253) (lf 3162443) (lf 125906229469349)) (node (lf 3959840803) (lf 139103322218653) (lf 14227767301) (lf 3959840803)) (node (lf 106115557138605) (lf 7315742765) (lf 14227914836) (lf 106115557138605)))) (node (node (node (lf 73733) (lf 106115691405471) (lf 69826438291535) (lf 15704342630)) (node (lf 120409073868947) (lf 5167996997) (lf 3293453) (lf 120409073868947)) (node (lf 129204227498147) (lf 8120901717) (lf 3318163) (lf 129204227498147)) (node (lf 8120639541) (lf 12986944728738332016672) (lf 105564391079976) (lf 8120639541))) (node (node (lf 1417373) (lf 9445602264933327044768) (lf 8389615723) (lf 1417373)) (node (lf 14832607389) (lf 5436465223) (lf 3195173) (lf 14832607389)) (node (lf 15906218155) (lf 120960977551514) (lf 3424627) (lf 15906218155)) (node (lf 104466222637226) (lf 15369535652) (lf 12080578612) (lf 104466222637226))) (node (node (lf 401425) (lf 125908377215173) (lf 140754468831452) (lf 401425)) (node (lf 6644129827) (lf 696403) (lf 3522875) (lf 6644129827)) (node (lf 16040583343) (lf 105180088500219139439820828) (lf 3473789) (lf 16040583343)) (node (lf 68723839311925) (lf 109412288176133265261609034) (lf 12885737536) (lf 68723839311925))) (node (node (lf 466965) (lf 58829979639883) (lf 3219847) (lf 466965)) (node (lf 11342766243) (lf 120960574849172) (lf 3211601) (lf 11342766243)) (node (lf 11363446580124630417428) (lf 1826911) (lf 1089638) (lf 11363446580124630417428)) (node (lf 139101174472861) (lf 139104127639781) (lf 14228111444) (lf 139101174472861)))) (node (node (node (lf 1122437) (lf 12819325087) (lf 909393) (lf 15704457322)) (node (lf 6241394717) (lf 6241755205) (lf 3244303) (lf 6241394717)) (node (lf 129205167022243) (lf 15034163400) (lf 3490145) (lf 129205167022243)) (node (lf 8120639529) (lf 141302345441489) (lf 123156577386536) (lf 8120639529))) (node (node (lf 385041) (lf 5033746499) (lf 8523833435) (lf 385041)) (node (lf 12819095707) (lf 7449862223) (lf 3195179) (lf 12819095707)) (node (lf 15906218149) (lf 68725987057755) (lf 3375481) (lf 15906218149)) (node (lf 104466155389082) (lf 61029808365639) (lf 116560715481146) (lf 104466155389082))) (node (node (lf 10403094675) (lf 43435608825923) (lf 69826438225983) (lf 10403094675)) (node (lf 1351717) (lf 680003) (lf 3408193) (lf 1351717)) (node (lf 4362477609) (lf 123709890977949) (lf 3383707) (lf 4362477609)) (node (lf 106115557187757) (lf 130857723322570) (lf 12885934144) (lf 106115557187757))) (node (node (lf 50031738724379) (lf 129206509478091) (lf 3326211) (lf 50031738724379)) (node (lf 1384489) (lf 6510288981) (lf 3424597) (lf 1384489)) (node (lf 103366442524836) (lf 8523620447) (lf 15033491552) (lf 103366442524836)) (node (lf 9298023808194401697964) (lf 139104127639725) (lf 14630715482) (lf 9298023808194401697964)))) (node (node (node (lf 1122439) (lf 11806208975238779502624) (lf 1657385143260282928) (lf 1032312)) (node (lf 10537361557) (lf 13758980293) (lf 3522841) (lf 10537361557)) (node (lf 3020251173) (lf 104576584825608357357961290) (lf 3441003) (lf 3020251173)) (node (lf 106115288703145) (lf 6913024035) (lf 11275272232) (lf 106115288703145))) (node (node (lf 1433735) (lf 1613893) (lf 8255135803) (lf 1433735)) (node (lf 6509830173) (lf 16040845519) (lf 3375413) (lf 6509830173)) (node (lf 7449485359) (lf 51133398294557) (lf 3473785) (lf 7449485359)) (node (lf 68723839311931) (lf 843817) (lf 12483084346) (lf 68723839311931))) (node (node (lf 5704687637) (lf 12027736546106405347394) (lf 1720444884026638398) (lf 5704687637)) (node (lf 88255274378863047984037892) (lf 12544200349672429731908) (lf 3178821) (lf 88255274378863047984037892)) (node (lf 797232803100295312) (lf 139103053766861) (lf 3506559) (lf 797232803100295312)) (node (lf 103916399665309) (lf 1941613) (lf 13422755912) (lf 103916399665309))) (node (node (lf 102815008792731) (lf 120410416439491) (lf 3514795) (lf 102815008792731)) (node (lf 32438747504683) (lf 6510288969) (lf 3408215) (lf 32438747504683)) (node (lf 1564857) (lf 8523604047) (lf 15033573472) (lf 1564857)) (node (lf 1564735) (lf 1957999) (lf 15033368672) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p2458822 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32020c041001900b6269802c8003134c00042458a1e091201dc5230075094e291825282c3148c0b0415f8a6a057a257c5350961121629a8484895b151425b44a98a8a12ba24fc543096911c629e84708933152c29644918a961412246c54b099511a62ab84688917155c281409b89ba026a23bc4dd099d11d626e849e851f146414744738a32142215cc529057110a6299842888e314bc21444698a5610a2164c53108510ae627482b8851f13ac15c409b8952026a01dc499007500b6248802c84e7122c0164253891a00b2000c4770001091623a800082c311cc000415f88e20002082c43d0209056600e828e818b004c234404d809a0312027c04f02b1037e00980de823b00541224107802a09ca028c0510591008e007802280d310b43194019803201a2035c01900d5015602a815e804b01540b0401f803e0092063c11d020d014e02980c681eb00741294021804203d2075c01b01d502ce02980b285130a7c144446987320e741cf800101be11a42a184ac8dbb030c0c3821c8a4314a429045498a9210aa36dc55508b11b661ea832e898714f4261451d8a96147236bc09d04591b56123823c8da709341d945498a9214e2368c0b903611b3e08881ae80bb01740ea816c8d9b02640b6448f805a143c24746cb86f60b5417946c9885e1b1e1f184448d5b1a6c33e86ac8d8b10b422246c388620cdc22145498a96152422246c18816116235fc1b901ae05aa35ec5d90bd502ce059809d018d1aee12683aa8c8306dc0d780a10c81138e2a184e28d730cac1948139014204ec01a465d8846197235bc36b06d200d21bac36506ce00d2019c375071e0abc1794031806200cc0fa46b585ee1a82296c52d08510a2611d82888d67058c0b5406d871a01b434e4697885a1a5a351c42d088514562a4854b0a2a1a8a27bc53d09ed1ac621a845a85ff0ffc1ec422181860882163c2ff058d149e29485268d0308ec1d546538d020b7a27cc4f90ca605b2357c20308b51626357858884b3101412c863b08b11abe1dd8584892f125c01d45178a32145a356c42f07c6110a28dc51b07a11aae189842a8d5306e422346a788660714223466588661992352c67d088d1a6e21a869a8c5b017c0b742c7858e0e2a27ac30f0c5911ee27a847b0a2a0e32351c0c307191a8616782de8d37100c22c4493886a1a6a235c46b092600ea34fc35508a51a7616782e089b7158410e84818902136a34dc4030d2d1226244803a8d3301740b6469786ee1162243c48700591a56167869380be0b82348c18f08551a3e12c82f288ff11fc2a0468d8aa211fe23f82e083f3073c223410582020414190831f00ee09c4135863683ef07e401781f68cab07bc32a46898d121a2e1b283f9089d1a26331844f08a20d9c32a46878d0e0fe41fd8645006a07bc2294687889e11440f6864586c21912342c1eb02f11a0e1ef83aa8d03194429c44fd826a00d2241c48309fa0bca33fc4430cfb15542a3463b8c760bca280c53d0a0113462ab84fc841300ec10484990a461342159c2b10565126e0ad822888f300ec23c849a881f103c22c467b849e0eaa33cc20b036118be31784c28cef0ddc22e46758aaa144a29dc4c109ad0ace15984588983152c260449d8a32127223ec47d0a7512862a184a08ce7117415b845a892b00ec03d8495094715142514671880a1162337c1db03610ad617982b508b119b620384588cd705d41d84667802a0044333466981ce0eb2333c2cf05c519960df84468cc70fec01a46618a96152232fc37308b919760b584c108f6196e29c842a8cb30a14198465786a20caa263c481098d19560f6803488ff11fc27c46538a321312328c54b09e9193e29b85558aae1552326c555090614dc215464b802600440b1816e8c7f069c264c483099118f61f784508c77140429e855a8aef15dc260463582c607140b544e7854e00d2147c25105ca05f40f481e7006904ee1508634820f04ec0834273846a0a3c139824509ce150c26f451b8a8e155c28d46358546113a05bc0b70c6a17f22bfc3bb0bf515de2a5853888db11b4000456980b60b8205bc6030c7e180431e80b7022a045c088857f0aee15a421b863b0be20a14141827d001a012401a808f06c206c405d832a8c8f023c195463d816e0454088857f0aee15a431e8603085a10dc30085f1011a021c02483f7006a0f5c1af82bf065118f605b81110c7a15fc2b4832f0c0610b4300864706c200d2324c05f02d9191e1af832e8c8b0d7c01a40b7816e180a321c1e507ed02de05b857f0ad210b43008643036a18ee216860103ca18ea321c3db07ee07940da40b78afe15a405b80a10c0610b431d860107ee0f6a320c3d907ba04e41518034816f15fc2b4863d010e06bc05b83d907ee180431fc42d0c0502de05b857f0aee15a40a78049057a180c1ed842d086e18042f8808707ed18f62f884370c0518ee2bf8569085a10dc30085f103c609f401a4489892a11be016846f091118e62358469000118de000802d08d2150c2434635886a180a1fbc3f707ea00d2319c1cf088909fe130827f047911b601d846d0a8a1252318c495007518be23e854c8c5b0654215462b849e18a607383ae8c4f0eec2d545d98776179a182c301060a1762302c6050c4b18241dc86108c0b0f041dd86048c47188c17d83010bc5188e2f582f70bfd) (ReplayFast.packedGroup 6 0x17406c837b03160f1c12b85870ae609a42a3803b01b509a61e3826d04af07140b182690a9a130c1e4825684d3161c2b980db06fe12c206dc3c90bd503660c58269078e161c2b981c50872058c178837d063615342a384c30992155431a80db034e198c22d80d909590c6e1be81c50872058c35381c706360d041a181a908de11dc31885610cc50bc61e385870ae607140b185f705e215342a384c3007605b42f5805b09a50bc61e3826d8b0e15cc0e2843902c60e24285803b097e1b9201dc4390aaa198c339803a84d3062c1e385870ae610e413484c70aa61a9c0e382f10bee0df413642f18666161c2b9836f0a120dfc17845098bf200641954269878e07141bd816302da016c2fb84d304af1b942f5405d80e20f3402e83c704ae09a41e4c315079101761e6807103160172258c4390d4e071c178c34d06960992136c3410686099202ec25700ba09a61e3826d0bd5095e0e2843902c612fc26384c90aaa154c22e84590d361a9c22281c7078e0ffc203861707be0fac2b9858704ca0254344405d838a10e40b1838902da016c269805d08ba1564330856280bb058c0e2816d00b6036c28482db034201742ac855d0cc20f1c3538587096217dc199834105e2093c12b85de80bb10e422c8407040e18d406c80db02c6142402e852b05aa15f42a3848b078e161c24b826502be0d04134457d82c607140b6805b0ac71a9c19982ea8a570f1c2fb44e3830e1922269c35105d50abe1b384528327116434d84050c1d01c621c86b90b3e0abc2c78193040601c436e845a80e306ec0b1855b0ac2130c23e848102da10ac038821c855f1ae42d083cd08c6167c15785630afa16841bd85950d0e134a157c2af0799125627183670a550abe23185630afa10e40b181a1092a164c17d83c10b321b9c2ce82af0d35125623185630afa125411c85950b3a0b54282859a8cc710e410385f58812116a2b8c3f90cc5007600d85f50ae21a1a00dc6e707de006c00e83b08a57138c29581ed06e91bae1cd84988dcf18f40f7804a87930f242ef46b9878e1b9a171c05f05c51a4e18a83510b45071e0e384e187da1112036c51700d908860c88220879b0f34270454b80320bba242c48504e5137e06b854a879b1ae426f40cf819e0f32161c4c302d909b60b181c50dc9095e103816303161a4c02e86350c7e0d3c13980d90586057c12b826c895b18c420184ac8dcb062c32442d785ae0bca27cc18709f1144e24585128d27062c34980db08dd1b86101845c8dbf1b8419446b98d72165a15cc3390dbd09b623784870c6218e4203826d05711ae635c86e50dd3167c373c3bf0c211b962ad847d0c751ae635c85968dc7093c18b46df80ee0c8235cc3770dbe10e435c84588dbf0ddc1e386de8dc302e419746df8872116436ec4050b35006604f805700311a760b1869c8b2f17fc1e385968287058c0a146cd87de115235cc4050c211a760e186cc8d330a6c23744ad895a0422349c16303861a6227cc16309f11a260d680fd07b119be0e384450242069a31fc2070c6102c603280b084d309a418f45f1880a179a285c163038a1a9c222829b0be20d3c04a8099035205b426184cc869f0d3c129850a801b0014006463b86261a422f8c1630be118be2058610879b0f340844607849e0eca2fcc2eb0bd503ae07583ac8b47093c174403b82c6071401d846b094e168c353844506960d3424385f181b6048431f84be8b47058c2a68547098613240d4853100f50ad61bf82b48af70dfc31d840e8a5b0d1c353854d09ee0bdc34a42b386f20aca24ac35b089e114c24a852c8af310142d5455788a611441fd86448a77100c2fe40d381a6046227cc1bb0a750b4e27c869c84830c2c21585390ca211ac24b8631090e14640af82d304820b7a2a5c23f07610ace159838a828706a40a181a68a8b10142e745438806181a29ec4030ba114ee02f86dd0a7605b2087c10f07b114d616784708a67061c2c7453182c6070c1e9c06102d90a461e8829107a514be03d81ac896f0fcc1d8449583de195409d82a9065e12dc177414382861252296c4530d72113a295c3f708a114a615d8288896f015c25b447f88fe10aa291c4050bf514661a4834508dd036e0b180da8a1f0c3434940db8382036c0b545098022004c0b7411d85ee0b3c2ad855f09ee140408e84708907120c29b45058736102c24c85038ab21162270c58b078e16ba26fc61f078e168a157c55b08fa1a4211ec2490479099610384888473138c1b5836907ee1954228411d8a2e0bcc11c838a8003047400084e0847308e415782df04ca0a4c26f44eb82c6126226ec4dd00f1138e227845303de0fda26fc11d09be138c31c839f04bd090e1a2824305bd13a619a869c89bb128c31844d3878216620c9c4d3032606242c544d38b1e06342d344cf887210dc2dc437186e20ddc1bd85f086e3180c1b885f8899710041e744b781720242188c433085a171a182c3050bfe0c442ef430386120c0a25ac3e307d2181a258c59f0b8616bc258860885db0bb405682e886070c0c2ff44b1838a10cc1f484b10c5e1112075c0d101d512c606e863481d704ac075404b88c61a22006c575001901262b784b0803f082c3374017802e007a011c04b0045001e0038048800b0014024400380060122006c57b001912c62bc800c807f00fc006403d807a)) (q (ReplayFast.packedGroup 6 0x146e167868e885f10bc1f1851b0d8d1cde08b81b68e530f5c0a684148123011404844138826199238dc71b0e52169239ac439087e151422c473389ce169a2e0c5c101b616b2398c5c50b760d1c2db472f8b7e080c2e746f98df2187a324c2830c911cb61bb85ba8e5716cc0c485d683f7066c0bb4131826207ea17ec28307060ca20d6c30905fa17aa084c1ad03520504084410f8866043a394c1cf0b691b5e05086d6871f030c1c7414d87ae05341ed40ed81da0352021c0430829043e0e281ac81170204045810f00691c9e19480b9065d043e087803c8e4b17f43928676817302e404847258b82080c2e84723880a100c30747218b861a9c2d7471f86ae00d238ec0ad015e05f20bdc19b02f51c6e0e281bf0b4d182e2e186170c3a182c2d74719853e08ec07a47178c261c561dd861c8e2710142df45a18b8a18842d0803b0b611c1e2e1861f01b616ba325c163037606a22b2c64b0ac9037606e85a48c370f042e1443d887a10e421a85c0887b171c21e861a8123015c04846198086011c1c3460b87c6102a25ac4b50c160f8430c47038e061c1a388c31108721712387c45d08b6101438247078e0e1882048c09f01211c3632284548e17025c384c19902ed1c1e21684350c3118be31786168c0318841bb86008e0b0ddc2fd4703885a10bc30d46f986ee17fa375c455089e076c2334699868e172a157c1dd0dd5012e23182af0095056e0ad8211045d05b617782e900b60bd40b6407780ee18da348c4a100f113661c9839105d1053e15f80bb029e0012257c4af04e50c3e1e3859a83d3094417441e7870a1be209fc30f0d21025e0f481e7006901a60e7842d09b215342ad8577043a01a40fc8125027e025c34c46cf83c61b3a1b4c451089e0da41e4470181c20eba37fc11300091bf60ec81d700691ade0f281e300691a86229844f03ca15c2334c26b091116262c486a08beb16242fa44958b1212521bec58906f90c6e2c4831a879316241e445718b1215c200ec5890039103e2c4840e8473162411c401b8b12006a1a0c5890681155e2c48556800b162400240038b12000a32ac5890d6d0dd62c483748c831624320404b8b12012a322c5890ca9190e2c4864482b316240ac40178b12005a01ac58900690fde2c483f68a13162432142a9859e14242ba400d8b120d741ac8034800f1624003800c83bf16240738669075e0aa40ef46fb8cea0c2432641dd8b120772368c58907ee0f622f9c0bb0da104661ed83d7029a0462285c3bb0be50bb62c4850b089d0a062c4824f0b460eac1d782ed055604dc01a400b80160a0408d46f98b1209f401a835701020caa375c08703691b860ca85a68d63139c33e86dc88f71b74209c67d087d03762de80dd0b190c3618680c308f6143a0fec0ab03f900ee07b803a88231044023841281b705a406d466f886619ba282c4350a0910fe21c86e0838f10cc0e342b9887e0ae2205c4330dd5052620586b081e3067407840cf8242033a069c14901a508860688220809316240028003000e012223ac47509f51bde12782ee8deb0d1c35a46f388ce113a378c3790cd9002600480908ddf11f421544fd886613f2376c2ef0dc60baa375c1c508891b9e0f0845483a3074416bc34d088d054e0a982d6856b13442aa82b4864701e411a83228dcb156c2ac84f70cc20b7c341c443047e1a0a36ec433037e111220ec28506510e3e20e838e8b0b063c35941df82f605dc055858483bb07740ef80348beb05ec0bb83ad075e02ac1548585827200d2178c58505e20eb209ec13d0be90726221844707d60724243469585fa1a52239c4730abd1a8615580af00690b6616c815e8ce7078c22844dd864a0c7c04a84dc8a170fdc0f98452895b0bbc1d4817c827f116c339813f0c610d16256832a858b0b141a286a0818303041a4838c85af0554244423384660b5a1bec50b06f90c6e285831a8793142c1e445718a1615c2207c50b081d08e6285823885e3142c17843418a160d022abc50b0aad00fe285803e807b142c01e40418a16010235bc50b0d6d0dd628583748c83142c320404b8a16012a32ac50b0ca919162858644806b142c01a43f78a160fda321c50b0c851ae621b837b08b11abe14f8286844304ac08c40538152014a0abc1570441125628584948d430ddc1c5449588c61252344c19d03051a1e1bd869a8ceb10dc1bd845c8c930afc1eb45998a9a11f42bac2fb0855142e2858574883b107411141cb885e1baa0b5c33d0862111a091c1cb02d6048c10d4595822a06da2bec4af01bd15de0e7821a87a707341e9456f88061ac2270c1d309c1158e1ad82ee8aa70dcc21b845d064207fc03a81b08a570d2c221450b877615ba284c4690a6d0a560ed81ae84af063c12b429385260a5435044fd838a1522078c0f10422060a273c4390d5d06ce05d80b90365131e1a58636858f116433a82c689630bdc061847b0d2912b615d832e881f0fcc1f88034879307c40f9803486fb114422781f103e6139a1a0c451089e0eb405784fc8637078c0f286b7006a0aa422742e3859e0bf4171412d836204b40db42f181ce0fcc1f8817702f602ac01a426d86fe103a134c2d10641036e01d80da84af0c3c02f816d8d2215dc0b6411f8192047c084406f80de05c206dc0710b3d036606580de80e30eec2cd405d81ae0eb201dc071079a) (q (ReplayFast.packedGroup 6 0x1b21d3c3c10bc907e60c483a703f102c604280b0876f184c2d584fd0b7d0e661cc85be876b0eec307438d87760e321d3c6ef0a990e662d581c50c250e361e285dc86370c6c22943818bbe0ef4308434d878a176a169c3c30c110ade37e81ae85630f7c1d584b4855f10b435284588557150c306426d880617a212dc53b0c05090e36683ab049a1ada119c39b07a10806216845d0cfa1b120e8c111081e0f6a0dfc72308b504de1d781370755034606883b0837b15ac2c0848883570aac1fe414b829606d20bbc455055a1ada090c0e507590476141832e82130fc415740fd87de1ce41d640c1823a08cc06040f186ee0d1c25840c182ca000205fc0bf0719022e21984390c4101ae00e85eb0c22170c2d785ff0c460b3c30f86f9087201ac1cc839b0c12185c262861d068e022c37284ff076e1162035c61f0c22170c21c8623003a16bc03586f90bfe181406081eb098a185c0c985590a3a066428c817701d2190c22a872707be1d4a060c4390bd60b3c308861d068e066407885590ce1022e1a386510cc21a0c37a406b8bfe00742d785c30c2217ac2e986f900d60e641cd80fd0c12185c262861c80d716bc2e9861f0df218442f582cf0872188c101843f0ab2156c28082f30bfe157c28b80c109ee0c64045861d00d6119c1fc406b84b612342f582cf0b0e15cc30482430932059c03540ff8af21a5a07ec2f7073e0e741cc8421037e0d1c223854d0aa213dc28085170dea199c17c838b05260002078c6510cc21264354855681170bdc1a385150cc900ce21986dd0d32110a00ec01d0b8600cc1c283830006187c045801d0c3e170c0b185eb059e18441b785d3037603c41cc839b073a0e7c304861701fa0fbc3a484f70986048207ec61f0ba6080c0b185870ae6187423d8413087e0a6c1a685590cc21234337863681e3187c07f85d2811703c406d403182c6138a00ec611006600c407e8319073218241cd801d0c3a185c2f581690e0e170c0de874b0666107417e832b01e21054001808b0102103a07ec03100660424304804b0b86058c2f582cf0c22187421981c508d210a4238854708ee06ac30f844507be03f20d5c1690c15048602f82e309be05c207ec55b0b86071421981630b0e15cc0b48319088a1c8416b826d01fa0d2c132863f0242128c2974109806200cc2e1810908c61a7a084c1630c3a10cc0e285eb059e11a425f84f300be0b8c1d38170806300cc308816902120d540d583990736182430b84d70d9a00c43ab41ab8ba6170c2f582cf0c22187c27584050ab2139a084c1ab0c3a174c0d686110b8610cc01983890bd60b3c2c3857306320424030834d0d1a0742084c39f073a0e6c21982cf02120fb40aa81c70a9a153c2a385010a4e13241da82f30562080420286b085630adc158841e84030e042868511094611e403d82010c95042626384330376058c0fc85470992057c25284b9021106ae2e1861d0866174c0dd81630bd60b3c23482d2806717ac2e1861102d21a2c1cc839b0c12185c019852d08820fbc26b81ab079a0eac12680e50c861c32296c5ff0a5a1872345c5eb0d16170a1a4c06106920b82345c2cf0c22187c37c84050e9900ce2e18169006506ae30e81ab0c1107260e381c88097118c025868b0c89050e15b81428d0b10b439d40fd887203f20e4c4330391197e36c80348beb023c02c42f181ce0bc22bdc25d0af50b1617b82c4807705a401d4589886e197a087c163021d056e0ce815a803b118c00e456986b60ba228cc1990d09002e023800a8037118c00d423b84761aba27cc1390b11135e1f783ac806715cc2c385eb0bfe16bc01985d289a30ddc36041ab87de0eac0d583ac898b0fbc39983ac892f113436983c885a712fc27142c381ce07ea111c0e30be906f63ac86a680d3080c03440338376058c16782f70186017c0c384f909c60b4c10084bf098a1304268851709ae00cc111863102aa14620d5c71902c3053411083da80d306fc0b1818700be0b0c03440ff887e13ac2ac406b84ba05840af84a704e601ec0de81ab01fe125a02bc057013e01aa2abc4270ad205e21fcc55707f20f2234fc69f06aa191409d8328808b1cf43a04043808a010a3a5c27d06a60ca21fcc3f90e951d662a684f70d2919ae335845482f7039c0bd47578d9a0cac09a8755814200d22cec3c70b3912de07284b68ea7099c265c39b099505760ae8228834f00bc0d347518e4e0bba26dc4db0291142628484528e9f063c2d2474d8872140c275c43909d51d2e1af844e8e9310e410181bb02c603f236cc0870db20aba053c3d501a9029605280a702f1052e0a581b08d8310d4360451b8b76058c2d442f985f2146a084c07b02110c1e18385de8e8f0abc13e83da855f0abc01a4745885a1534034873b840a1cea010c02103051d0e10b821500051cfe0ee873e8e830f2422a43b7876e0bca39fc1b1035e021c08880348e7b09f415642d783aa0b5a39dc1d109111cce39980e90c861b32399c13507de038c1e4827d0231152e2db84e70b91133639985a485ff0d341a5848684ff1cec006854a834f019c13f40fd899a156c0d3845b01fa0bfa0ebc6fd0cf104be0eb812f035d1cee006832a800b085c10a80048e731b9c074864284ff0034177400784fe0102001c003000d1c7e1a9871e8d8f06c40da814b02351a3e2e981cf0b5d) (ReplayFast.packedGroup 6 0x108426b86bf0d99001621c843d099e1c441ad80050b76125400e8455089e011421084d704a21d5c09a839306c501161ad85630ad213641cb80450655007600e8420800b133c388835b087210f41c48313013a158c393827d000a025e1ad8096813b0d6c21e800505da1154227809d0b4a1d3c0dc84670cba191411380d70496094400b80fb01b900160028420813b1154227822508cd025e38686f2811f03941ba40898aea14e4330834b016a0a6435140858812081422d40838e9e170a040c1fd05c101c62988142808b0d6c022406b877614b2032c39b081900f6041803c80c7022401e4033811e00f2006c4590e6a1c4a002c3ef0e2e0074006830307de0014045840f07be019403585390cc2111422181b90666018c25a80330e61018e2078005003a003403283df07de022c181806b0a72198422281b9088614dc2aa84650332018c052870f03fe08b2019c6dd00661722035c42b030a0f1c0ef807080cb184403581a7049e0162031c01d0c06003420783ef066612fc0d3806707520564175400d87de007400283df001a0f0c1fc86270816153423e83bb008318ec2fd400d801a0074002806a801b0fbc00e800501160fcc20783df001a119430e861f0b86184438385af080a102c35885470ba6155422c845b06de07fc195819d013a04a200ec01d0d2601041c04059877a177a020c3f30e3e007417e808100060fbc02c840f000a02bc349804107be018c01e808500ca195c2698393072a02c40fb80e1032e056c29d4063881e0fcc38f82fd00c6020400180b701a9020638f81e680c70f5404086fe80b30fcc002801d015e1c7c20781a700ce0ea402c803d044605f40508181014e0cba02cc067010a016200ec063030a001404b8611003a16bc1df81df0b3d025e031818507760f1c2cd82f10127063c313406380c618442f3859907de184c00285bf0c22022c1ef84450dba0e642e783c70b36067c17840638d7a001407680630776187a031c3df07de00140458715081e0fcc38f84050d62024c22d85590cc20eec222840b0ba606e42d78199044605e403184730e4d024e1ef83ef000a022c38a84050d62103c1f9871f07e20eec2e980930a8e155422c836f083a00742d78199012e088c28a81788127161c2b9809302e6071c13281ad059e15ea076c3bb0b85022e04583110b89035608983ef000a0f7c07980d501c616843838311061203b4108818b0e361522076c30903060614070c3bb076d02de07080ec815f0a141248366800f0b3c17d84830ae900160a5840f010e00141c28383042a000a002c109081e021c1f88005000e02bc2ff85af0c3e17ac0eb80f10ba502be00380050212052c1b7840f07e20f7c05b80af040202ee1dd8614815f02ec1b7808707be075c057872b023a10b422e83330cfd02ee04383df03ae02bc08e8623066610ac29c86610d4616cc0e785d6816f103c04381ff017604240a5836f07de001400386bd07be02dc2a685470aa211f42aa851702fe16cc2d4842d068e0c2c0a78458816f11143628449097e02da0bfc007027e1af20a7c417071502ee0dc81b0800f052c207808707e6001a002c10907de052c207808707e60fc430e80050bda001e006832f068a0f5405d81b6800b16c4043800503ae02bc2ea811d03120ccc05680b5078a08fc2f08059000d02be0438215000617cc10b80af036e0f5404040058e6e045c0a783dd057600120a5c40f010e052c39b81b5015e0cb414180048297103c043865909fa00f405685f48213103c04383f302120f5419883f3081e021c1f881dd029617cc0bf8002821304243a3417f8c920fc420781dd0e7e197c056817f02f105d616782fb056902d617d82cf0ca615d2036c30100d9014e118822b016a014a09ac0ab026a05d40fa456b8ba210d42eb45338b5a10d42d943fb8d4219541fd8672831715ac0c585328ad7169c0c8858a8a870dcc360426f84de19a229dc18f0b1514b61df83b301ce167a239c28500790c862398320817702ec1c3447588ea1152295c3730d351456031803c88ef0fec23b41e783ce1b7a288c3d9057a0f6a10ac2150b29143620286b889ff019401e44fd883a191c01e43078e06064a0dac1170369083e127870080830c24183403f841e000a01ec03d008200fc001429d853a0f5a040c081065d08be2f5833d0bed04c630e82af0c3d04a6116822f0dae04c202ac12900a913d618a85a286cf00343a8414588b2051422e41e5894a15c41b381e508a50d06184842a854f0fbc22783ab054e0d0221fc1e108a2114c31e857107f6028c38e80e30d8d01261b9843e8007000c02444e383c20b0a26fc3f708a9000e1dd800284b30b5421b837b04b10d8e1b182ea89930c541b185a2898f00bc08886d0897f17bc1a38620896b019c2564475854e05f438e82e706d91036137840d079d07f623a8072825b04b40fe81b089631adc0d8433981d200d205fc339017d0bb6176845503d6119a252c451089e078c1ba447b806a15c435d409f82ba00d2022c2e5013e00641fb804488ef03a41d6446988fa13d21f5c5750bb10bfe0cb858e82e70fac29540df82ca037c0b941c9838e0bfc0e4442987821732210c3c10b790d361e283c70b210b4e1a682d30bbd0d361e0834c882b0eec2e7441381ae135a1fcc3bb0b7d0f0e1dd861280db0d1c29c85410ca2)))) (q (q (ReplayFast.packedGroup 6 0x1b0204fc67b062d026e00c86ec807b026430483df007a170c0b185af0c3e06640f584230bfe11543178333015e02b42f5862302b2155c0fb84f306e61b6a01ec5ff03b6082c00f8455035e01d405180b30666187c317809b01d607dc04f803c81d7076c10581af03320674075409b884e108c1b9832108b102661d0822c810307dc01a407d840a0c34040837306f204ac03e408180be061c0618205061a143c040837909f602640e6809a82cf114422781f70c8901262e981630b5e109c2ff857308a20f24227833303ee0dcc02480770ab1014e0c280528173085c05c817e812314a41448091042901de21d849100ee09c418f407789221264134816700ed08b630b83e10c1108ae1f1861680db0ddc03641d1887a1c9208bc43b022d00be01781d084530c641b6422586320a1a111c319051505fe197817e842f0ca40bf4215865605fa019c03302fd084e1ac817e84230d740bf420d86c205fa104c32702fd021e043817e811b02340bf420186b605fa0fec27902fd07de1af817e83eb0e140bf41f3870605fa0f8c35702fd079e1aa817e83bf0d4c0bf41dd86a205fa0e7c28302fd062613a817e81c309f40bf401180220382080c43b0201040e21b810282fb10c40c4415f833605f208bc2d102bd029e0f080a680830104308401587f2170a000c0150001019621d80648017045c00541c9861218420e3c3a70bd507162bf85fe837b189c2d7405580aa066a0dac53b0b3d06a60c786e0834f0cc40bf419f877e167a0cac1950d55066e38b842d01f5062e16a84710a3e04061e88101079d06261b985030cc21b0a0c1c37b055d01560f083c907ea10f201ec0550451008e08a8640801704540888023000609dc005803c83030a9414e403f841a00fa0a5c663023a052a0bfc50b0bed05f62f685eb03f217220bcc36f04fe0dc20b8c5410a2e0acc0a74095812a0b941d8416b832a0bfa047c6b70d9a023c26b415f84d60cec18f415381ca181a03cc4a300f104ae251811e8227155424585528207051408f402d80a200b427840d58c3a185c308839b080210ba04bc2d302260fbc26b83ab04a20924322809701aa1b340958654815b02b40f98178817f0ae428980be8203040c080815282b70dbc1968370816b02d422c407f86d615c403f415986721c2a023c047033a022c24d405d880a0b1a01bc05d006d038602e80e082a70174137414f80ba08220a5c05d0391051e02e815280d30174034414380ba1d1209ac05d0d0901de02e8076825b017426e407180ba01c2094c05d0481049e02e8264823f0174318411d80ba11aa087c05d08f1041602e8252805b017401640fd80ba11ba06ec05d090d036602e8104816b02d42e54055828e0152067c4e504bd0326073837d076501fe30380e50ca9018e1d586048047045c088806300fe09ec01a400f80ba003c242802281330174007848880bb01742c34095815e0bbc12883c902f900f601e803480f7066c0ef406f81ce013a02ec3bb0b05013e0f5870880730dcc0c9402b89ae00ac23b83ef0756058406e829f0e3219543a0402b81fa1cca014c13d009d009e0c78340802713040e28163002601bc35940138052123433081c50d9210cc270844708160a6c01383430026123c25d8039063a12cc0b181690342126406c80f7078e1c1a014c02905b6198421981c5088e102c14d84e1004e13040b4802b019e004c02e80f7031a0f3434e8389069d017601580cf0cc2102c1f48433038a111c27086c9091a0252015c66108160f7c1f48433038a111c199802905b60a6c27080270982058c2b986090cf60eb402e80d70bf205c404c834f07120c5a014c661004e03242b985eb0392127c250843305ae187c01481c5088e102c24684c102c601ec0b882dd023a126401581a8819300a4330840b07d210cc27081c50d92111c24680cf023e17bc01d809580f602540878039019215f425c407b802619842058433038a111c14d84e10d92009c2468253091e129c25d807a823f033c0098661086607143648027091a0b5c0e484a1093e01ee03d8038823b198421982d700f5033e0e284c10b0900ae10380cf0a5d00a63308433038a111c205829b09c2009c260831902d60d0c11785ef0ace09cc01d85850cc210cc0e284470686102c14d8027091a058c0158028807310cc0e281630352043c0a0811e805300a424c40378ae611b2015c31d05b203240874029824e12bc06c40278b0e00ac0138037007200a408e81bd09821984205818f074a18d202ec05b00ba05c208ec66108160f7c0c784c100ba18d206cc3a301b1044e231823882130eac09b83fc81f702ec30f40ed8a12113a070c25304e6129c191815e8183157c28b855b0a0213dc35a82f70cce0b1406040dd89ae0fbc0b083ab047609341238047044203561ec83db057a0a1a05bc019025902d61bb85d680cf019c057c65503e202ba033c0b50ae2019c0f984ac816b02dc05a866a816f0bbc05ac2510e8102be32a80e9015e05f2058c249076102be32a80e906d615c417383b0814f0fec053865506b6112c07484750761029e37384b50ae10296391845e81430c043268696813b193c35c408b8422084c001404586fe19b200ec08b087a171c24a8441099e170c002801d0b4a186c26285bc803b16dc2da8437031217142ba85390982108c2dc8355087a) (ReplayFast.packedGroup 6 0x15d429b8555004a10d41da402583ce07940c981bf06de07fc031812d03c61adc166824d055a07f40c4809901a200920a3c0530d790406166824d0201033e1f784c706ea090a003c2d1086e15d41bd83bb0a7214dc00384910aaa05d404280ce8277156c23e83ea827306442cf410f829e19d2080c0e10559033e0878101019d04de234855a8267021c01a401d88720072061c3ef005e079c09680c301c21ada096c1e708a904ae1c6838080c715c422680870361014e0318605025a04ac029412d80c60e02095c3ef0cf5018e302838d049e018c302838d008204961dd830e80c70fbc0314109860a10aa05cc3030171040611b812c81e70c5c04840f186f60032076c5b30d0e16b2075c5110449024604882ea8173193435c40918172024417440d98b76096c27340bd851a02f40a340a58bd60b4421d83cb002215cc16484710a42141c1e88101067e036202ac5ff0a86187a01fc58900aa00fc0ed80050ced00fe2c4805506ee11740758005014a080422a84df07ea021c04182bb007e12c2075c5890402115410a845d08be0014043857109be0f0415540558402119c229844f037203ac1b7845d0846015400281a9063603b40b6853281d7113c2298139042e085409d875481bb073c10b40d781c20f6a061c14d000607d410b402f839e00bc04a80bf839e07cc10b40af81c2085a053c1ef08f5020e043817e80ff0efc1dd859e80bb0104029805d00d70c54140405d876a0c0c02e842b0a6e15541dd86150e0a10d40c9405d82d206340da40538dd20106127820f00a6132403f83030dee016c33d8629075e0f7c2b880d709fe010402e86170c2216bc37c839b0802187c21a81930ab6156426185010a3a0f3c133823d02de095421382f280bb0104029807f0dee093c1d780d7026e18a402d84c9037a0c0c21585390a6e13042aa816f084603ec0bc81928083093c314809300a601fc37b824f0c52006433d83df05d2132430b86110b5e17fc1cd8401030e174c00f861f087a020c268855b0ab211f428e83cf04ce01040bf40538c56014c37b801909ea03ec181819b049e19ec15881090546056c0c987170ab6156423e8661088601dc2ff833702fd014e14083330c56093c17a831501f601ac029815300ba01de049842a80bb03ec29b855502f20c1a029c33301f601ac23283df035613e4099805d0856014c0d4406b8c2e187437c86ac80bb03ec29c85370cc215543518601060d01060b182f5062a01040c785730c2e00442ff86f908020b5405f839b03150046008822d0456187402e85eb0c22132402c405d87be0044116822b0c3a185c1f3805d0c3e1844200839b0ae6012c2e980a70e86170c035833303ce0dec03b406b8096174c0358454814f0f7c008822d0456187430b804b0ba6187c30880a703ce115403585c30d6e1aec02c4025836e023401980030e0203cc012815080d71844200839b059e139c2ac84eb077a16bc03585de814f0f7c008822d0456187430b83e7059e017402585d30c3e1844200839b06f61ae42ad85590a02124417c85df014e115405785c309d616bc035c06b079102be35b824d059a0ab43408222814f10d42b9833306ca01dc13485c300ea12c202ec61f0c5e185c1c0822d04561874008841100ba10d416582cf05b60f7c2e184a5014e0ccc0f3839106f61ae42ad85590a02124418f8267058209540d686ca814f170c21a82cf0ae60f7c22a86b7049a05dc133818906f61ae42ac8491063e0c9419f869101b9017630b86110736187c317801107020b3c115861d045a0f7c02e804b0ba6139c2ac84eb0b5e1d04035c24d00d5017630b86110736187c31783e70456187411680110ae60ccc0f3837b00ee012c2e9403180ba00c204fc33d03050266019821480ef0b4421a820308c21564248811700ed02560ef81f1006901f627585ae8023004430f405d837206ec16185ae80931a8422881f70d6d004630b8011009217ac308839b086a14d42ad80ea809304ac0248617002217fc1ef805d03b61154100837300fa184202ec05d0092026430483df08aa1914128809f05d101f616a850480bb170c04c86170c2217fc10083730c1202bc1998435079a01fc02e85de809308ac30e83df009216bc2338368809308ac30e8617013218242e981870bfe030c23383fb0b86080c0dd84db0c2100f637182ee802300f42e980490b3e187c2ff86170022170c101815709aa15540a4861080230264304807d0022029c095407d8c2e00f40088049079a170c04c860907c6049430e4011807a012430b85eb0c4602542d783cd0c3e17fc2e980f10c3a170c21383df0dd60f9c1f2833300fa004204ac5eb0c3e00f421280990c12185c1ef822b08ce18741f383e502b10126115803d013218241ef861d009204942e181630b5e039c05781fb012a07a41e4412588ce0fea024c0990c3a187c01e85d30bfe109c30483df0bd601242d781630b860eb407286eb06660c341b98081841a0202024c5eb0132187430f803d0ba617fc06184250c12185c1ef80e70c5e06142e1820309ce07ec2b081b90792120410f828d024a119c024418583c207ea0acc43f0092170a008c61d084e108c1ef816302ca170c30f85ff08ce1bac2b784510ab6156435b84f7092207dc1a482e100220b7a06ec3e707ca037201ec03d025708ac30e40eb8df2)) (q (ReplayFast.packedGroup 6 0xd600382d68067001c3874031800e04f2015c00709c100860038268803f001c319401d800e15ea00dc00708b10066003845a802f001430e4015800a184a008c007079d002e003844480130774004803b01c2045415b400983ba085a003c19b000b001437480050c3e00143088005000e181403785af001218bc30b80110bd60e841cd800b06f6005423181e50b86058c052401586f610d42ff8055077a0cd4060400b800a001c302806f0b5e002431780110bd60b3c02586f900161d342e14009800a184430280070036004431180050df217fc2f583a100de16bc0048437066a143412c80c08023181400280110bbe0ef43088005800a02ea008c0350081002e003801f010e15c43758121010100163028039000e0014005806f0a32013c0cc805701c603a4008808102fe085415d861901160082008c007000a002c28c8057003e181402780e901c6016c0cc806f0072188c21b80110b2e0dcc00a8459078e156c2c984f709d10056201859c8023001c0f583ef0d9a046405682a10451002e01c80050c461814005801100620f3421585370aaa005400b80190b821cb434d4019800e007c0158087011a15c437580810412042c08680030066098436a401780220d3200ac039000a188c0088031085614dc1e68007002e076c2cb83c700a6164a008c00b007200143918019003a06f421e801502c617640c7813f04ae004429c85370382070c0d18207098214742aa862d0aca1bc4094812701960eec148860e803b10f42fe85a90bc617ec28d818f07360aa200cc007033a076c105801f005602cc023815d023603bc344400b807200143028019001600241e68017878e1632004c00b000e067400484d701ca0204031400987de001c0b38017003a1b34040820d03ee12dc38c80f507ae1ca402182bf0012069a00ec0070c8a07b411380d701c2034c0b080f8803318141f78039000a188c0038219086e006401883cd0856007429b83730aaa051422e83bb02e20cd42f340198c0a0fbc003838d09ae0eac072824d048e029c23d86cd014602a400f804702c2088407540058c0a019c0328605007200fc1008079000a024402480310e4600641b784590ab611f403881088033080410a80190079012601c8605007e012403cc201000e026c00f4049807e00e4032860500820804079403f80ca1814038807d006201e41b9843700ca00e40038219060a10ac29b8555007e1bc4024814501b6053a03ec07906e610dc032860500720104391830508b2156c23e807680f3019401c825b0b52063c05c401d8072188c2d485e30b76017c168801d0dd501c602e81bc80cb00d43024063814e1b3201ac3ef000e19ec04b402b800e082c14a400b800e082c00f86cf052a0454005808d010e000c1fb803507ae0afc015405385a20cd4089403b81ba085404680028073001c02586048063065c0da401d866611fa003c01d000e119c1538604805707dc057401d800e119c07d8053005617ac30886050c2e0e6c21a85ff0df213441de82cf006215642ef85c3003a01f2018c3a10d4210fc19980c10b5d00ae20a802b000e06542bf402b800e14dc2aa80310a6e1554015800701f6119c03280390076018a01cc4370071019600381c4805700ac00380530852071c09b806381f6036424981d0809316b429585a880570684003846701f60c0c0158049086e0b4430286a1087e0ccc0d4842b08fe14e429b85410922155428b86b901da19d412d845700c20acc081807904d1012600384670c0a00ee3508049041a15c2018c0fb0a7a15ac05a402b800e0c0c23380fb00a617a42f184930ab611f421581c7087e06a2012c08d03ea085200ec02500fd0046391813b08b5001e302812b00a6001c008802b0ba6187c2f585c30c220074101840508b6156c261803b006100ae09586050056001a01dc025027100ae0d4816b004b05ec07382c30156125c2b880c88023001c30280110ba6184401281870b5d0096271819e8023001c30281a909c605aa003c60500a6001c2e9861f0bd60b3c01285c3003a080c0088611080a139c2ad85590ac2130c240802b0b5e06ec0b1803b0d6613ac09180c48023187c2e985c30406014c2f582cf0ae6004430b862f0ade156c2ac85610a3a1204308839b04660efc27585350b3e16bc0d282c3043608740d683c90af602f2018c5af00621c1a012c0070c0a04ac01280630dd100960d08053000e17ac167861f0ae6181409582630712004430b862f086a1044308802506f61ae428285590aba124428e8527022e132c119806504e2033431c824509da12ec02880c7083d009630b80530c2210d400885eb074200942ad855909ee147426583bf0b3e138c2d781ad059e098c2bd810705c5001e00380ba80c70fbc35d808e805b0a4c016400780a6018c00e800700e215d429b855501e101c62e485b704061bea003c063003a181400383ef0256079c096810103720f2404e85750a7214dc260848d0aaa003403884cd018616d420986b2818715d429b855509ce0fe2038c40508ae15e403885be813b014c2ec40638c0a001c09580530186033c1ff86bd013a15d2003c007003a014c03185750a6e15540df83bb0e5d018e136813b0a95001e302812b00a6001c2e4856b0ba215d429b85550d0e10440124007834204ac1318147000e04ac30281470822) (q (ReplayFast.packedGroup 5 0x11f4330802b077615b42e785e700820042002c605000601ac1c6400381f6000c00085d30b5e061c30884050bfe005c000868f0ba616bc37c86970ab2157c2b086610a2e1204181838f003d000e07d8005000e03ec1818005000206a421585370aaa000c07d80050afe00040d48605060610ac29b8555006607fc34b83770a8a003401f805506661bb2003c00103520c0c21585370aaa000c00081a9060610ac29b8555038a010c34b83470be1000e07f85a88003000c30f85af0c22101400785eb0026170c000837b00350006001861100b2000c2d7861f001e17ac0098625000e00840018617002e08ac13185eb059e184420283a1071216bc2b98219035a000400e85250ab200640a780310282107c029803d03aa074c28f84f70059008600185af0c3e003c2f580130b86189400380210dfa0194088805a8043077c1f88100802718442b9801702c6004c2ac8663008a052c2a6803b073a0e7c01b401b802e0cf430f801b008e15640dc84910cf201d4010400f800e000c3128611001301ac02c40078006187c30884050c0a0e842ff85af002e1be41de86970bbe156400985c3000e17ac02e867b07be103c0be81d9010e08440418215039e0f540d98386800f0d1c0274003802a024c0de83bb0c2a000c1dd800706f6008c1dd8003004a068420384090432072403b85370aaa043a001c125000e181401283bb0c2a082c001802306de0dfc01381c900ee14e4330802b001e00d40ea85e70d92002430740278416185414680890dfa01942f3805b01ca04bc0ee810d01620262007c0f70c2a082c001856d0712086408280fd095612f4277804d071a0f1400780510392009c29f85370a82149c2aa849d005201cc20f805f07be19ec2f340238c0a01241c6806b0bcd000e1ff8723004619040018111012900e60158041006a03f2012c1bd077616fc0e480568007009405f8002800f001c00ac3bb0029001e313818f01f60714181842b0a6e155410c8057000e181403487050b7e0284036803907fe019c2f84069880a0282003c3030172001c291406784161904088806507e2084c12880e103020ab2032c13303ad01262ba864f00350046024814280030b3c1cd86510a3a072c17186950022059414b82350001018e00b857300d2174a02bc0130cb5010e0368056800f14dc2aa8373066e1624021800680b7082c0d74005800a1c5a003c00702e10116003804480af00140af4055800a02da029c00501a900a60038028809f001c060404b800e0212024c00702e90036003800c808f00140984043800e0512020c00702e500fe00381f8807b001c119403b800e14d201cc0070325) (ReplayFast.packedGroup 3 0xc312861100fe01ec0004003824a000403d86048003001400085d30b5e061c002861f0c22101400b83b900021a3c2e985af0ae6000c1c480070bd60ef41df800b0a9a153c2a384f70986149c2aa804b008a002408e84ed001a0d2c34a400d80a200341f68155083d003625480fd07a6018406f400b800a187c00186110b5e00042f580630b86101400b85d30d1e027c3128573001600ac020803907be08ac20d8419001200bc394855f0ac2099c2408577026a09741bf828e8013012c022811e800f001430886250012000a002c0bb002a00040d4800507d606f400085390a6e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458822 : (runProg 5 (evenMask 217) (s2458822,get4 s2458822 0) p2458822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h11 h12 h43 h52 h56 h58 h64 h91 h120 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2458822 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1536,(R u56 Z2807 56),Z4145⟩,⟨Z610,Z1890,Z3339,Z610⟩,⟨Z1013,(R u43 Z2229 43),Z3719,Z1013⟩,⟨(R u123 (R u91 Z1357 91) 123),(R Z2406 u15 15),Z4001,(R u123 (R u91 Z1357 91) 123)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1612 u64 64),(R u57 Z2923 57),(R Z4167 u127 127)⟩,⟨(R u70 Z667 70),(R u70 Z1940 70),Z3441,(R u70 Z667 70)⟩,⟨(R u6 Z1067 6),Z2299,Z3806,(R u6 Z1067 6)⟩,⟨Z1428,Z2541,Z4046,Z1428⟩⟩,⟨⟨(R u71 Z310 71),Z1698,Z3158,(R u71 Z310 71)⟩,⟨Z755,Z2005,Z3564,Z755⟩,⟨(R u7 Z1124 7),Z2337,Z3863,(R u7 Z1124 7)⟩,⟨Z1486,(R u56 (R u52 Z2658 52) 56),Z4085,Z1486⟩⟩,⟨⟨Z440,Z1773,(R Z3237 u59 59),Z440⟩,⟨Z875,(R Z2140 u58 58),Z3641,Z875⟩,⟨(R Z1215 u120 120),Z2365,Z3886,(R Z1215 u120 120)⟩,⟨Z1514,(R u56 Z2754 56),Z4111,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1555 u15 15) u27 27),(R u56 Z2815 56),(R Z4150 u124 124)⟩,⟨Z618,(R Z1901 u69 69),Z3373,Z618⟩,⟨(R Z1027 u5 5),(R u43 (R u12 Z2233 12) 43),Z3739,(R Z1027 u5 5)⟩,⟨Z1388,Z2435,(R Z4010 u124 124),Z1388⟩⟩,⟨⟨(R u6 Z256 6),Z1634,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z256 6)⟩,⟨(R u70 Z674 70),(R u70 Z1950 70),Z3458,(R u70 Z674 70)⟩,⟨(R u70 Z1086 70),(R (R Z2323 u105 105) u125 125),Z3830,(R u70 Z1086 70)⟩,⟨Z1451,Z2586,Z4055,Z1451⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1727,(R (R Z3184 u58 58) u64 64),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u1 Z798 1),Z2033,Z3589,(R u1 Z798 1)⟩,⟨(R u71 Z1148 71),Z2342,Z3874,(R u71 Z1148 71)⟩,⟨Z1491,(R u56 (R u52 Z2666 52) 56),Z4091,Z1491⟩⟩,⟨⟨(R Z468 u76 76),Z1857,Z3317,(R Z468 u76 76)⟩,⟨Z889,(R (R Z2164 u105 105) u122 122),Z3684,Z889⟩,⟨Z1269,Z2372,Z3924,Z1269⟩,⟨Z1519,(R u56 Z2764 56),Z4118,Z1519⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u91 Z1565 91),(R (R (R Z2853 u115 115) u120 120) u127 127),(R (R Z4155 u115 115) u124 124)⟩,⟨(R Z627 u69 69),(R u6 Z1915 6),Z3380,(R Z627 u69 69)⟩,⟨Z1039,(R u12 Z2241 12),Z3757,Z1039⟩,⟨(R u12 Z1392 12),Z2464,Z4036,(R u12 Z1392 12)⟩⟩,⟨⟨(R u70 Z278 70),Z1639,(R u57 Z3111 57),(R u70 Z278 70)⟩,⟨Z682,(R u7 Z1967 7),Z3491,Z682⟩,⟨(R u70 Z1097 70),(R (R Z2328 u105 105) u125 125),Z3839,(R u70 Z1097 70)⟩,⟨(R (R Z1477 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z4061,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1736,(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u65 Z824 65),(R u57 Z2070 57),Z3610,(R u65 Z824 65)⟩,⟨Z1158,Z2356,Z3878,Z1158⟩,⟨Z1497,Z2722,Z4097,Z1497⟩⟩,⟨⟨(R u12 Z540 12),Z1869,Z3321,(R u12 Z540 12)⟩,⟨(R u91 Z929 91),(R Z2169 u122 122),Z3696,(R u91 Z929 91)⟩,⟨(R Z1294 u58 58),(R u43 Z2383 43),Z3930,(R Z1294 u58 58)⟩,⟨Z1525,Z2785,Z4132,Z1525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1587,(R u56 (R u52 Z2871 52) 56),Z4160⟩,⟨(R u6 Z651 6),(R u6 Z1924 6),Z3386,(R u6 Z651 6)⟩,⟨(R Z1051 u69 69),Z2276,Z3763,(R Z1051 u69 69)⟩,⟨(R u91 Z1402 91),(R u57 Z2490 57),Z4041,(R u91 Z1402 91)⟩⟩,⟨⟨(R u7 Z287 7),(R u1 Z1656 1),(R u57 Z3118 57),(R u7 Z287 7)⟩,⟨(R u71 Z727 71),Z1979,Z3521,(R u71 Z727 71)⟩,⟨(R u70 Z1103 70),Z2333,Z3859,(R u70 Z1103 70)⟩,⟨Z1481,(R u56 (R u52 Z2648 52) 56),Z4081,Z1481⟩⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),(R u43 Z1754 43),(R (R Z3232 u59 59) u64 64),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨Z847,(R u57 Z2081 57),Z3616,Z847⟩,⟨Z1184,Z2360,Z3882,Z1184⟩,⟨Z1510,(R (R Z2748 u113 113) u125 125),Z4105,Z1510⟩⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z1883,Z3328,(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z998,(R u43 Z2225 43),Z3713,Z998⟩,⟨(R (R Z1318 u89 89) u122 122),Z2390,(R Z3968 u115 115),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1530,Z2796,(R Z4139 u127 127),Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1538,(R u56 Z2808 56),(R Z4146 u127 127)⟩,⟨Z612,Z1892,Z3341,Z612⟩,⟨Z1019,(R u43 (R u12 Z2230 12) 43),Z3733,Z1019⟩,⟨(R u91 (R (R Z1369 u75 75) u89 89) 91),Z2410,(R Z4003 u115 115),(R u91 (R (R Z1369 u75 75) u89 89) 91)⟩⟩,⟨⟨(R Z164 u3 3),(R Z1613 u64 64),(R u57 Z2925 57),(R Z164 u3 3)⟩,⟨(R u70 Z668 70),(R u70 Z1941 70),Z3443,(R u70 Z668 70)⟩,⟨(R u6 Z1069 6),Z2301,Z3823,(R u6 Z1069 6)⟩,⟨Z1430,Z2548,(R Z4047 u127 127),Z1430⟩⟩,⟨⟨(R u71 Z311 71),Z1710,(R (R Z3179 u58 58) u64 64),(R u71 Z311 71)⟩,⟨(R u12 Z758 12),(R u56 Z2017 56),Z3566,(R u12 Z758 12)⟩,⟨(R u7 Z1126 7),Z2339,Z3866,(R u7 Z1126 7)⟩,⟨Z1487,(R u56 (R u52 Z2659 52) 56),(R Z4087 u124 124),Z1487⟩⟩,⟨⟨Z453,Z1799,Z3306,Z453⟩,⟨Z880,(R Z2141 u58 58),Z3642,Z880⟩,⟨(R u57 Z1223 57),Z2367,Z3906,(R u57 Z1223 57)⟩,⟨Z1516,(R u56 Z2755 56),Z4115,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1561 91),Z2817,Z4151⟩,⟨Z619,(R Z1904 u69 69),Z3375,Z619⟩,⟨Z1032,Z2235,Z3746,Z1032⟩,⟨(R u12 Z1389 12),(R Z2456 u64 64),Z4032,(R u12 Z1389 12)⟩⟩,⟨⟨(R u6 Z257 6),Z1635,(R (R (R Z3075 u58 58) u59 59) u64 64),(R u6 Z257 6)⟩,⟨(R u70 Z676 70),(R u70 Z1951 70),Z3472,(R u70 Z676 70)⟩,⟨(R u70 Z1089 70),(R (R Z2325 u105 105) u125 125),Z3833,(R u70 Z1089 70)⟩,⟨Z1452,(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4057 u115 115),Z1452⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1730,Z3198,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u1 Z802 1),Z2042,Z3591,(R u1 Z802 1)⟩,⟨(R u71 Z1150 71),Z2346,Z3875,(R u71 Z1150 71)⟩,⟨Z1492,Z2700,Z4094,Z1492⟩⟩,⟨⟨(R Z469 u76 76),Z1860,Z3318,(R Z469 u76 76)⟩,⟨Z892,(R (R Z2166 u105 105) u122 122),Z3686,Z892⟩,⟨(R Z1291 u58 58),Z2374,Z3925,(R Z1291 u58 58)⟩,⟨Z1520,(R u56 Z2767 56),(R Z4120 u124 124),Z1520⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u91 Z1566 91),(R (R (R Z2854 u115 115) u120 120) u127 127),(R Z4156 u115 115)⟩,⟨Z633,(R u6 Z1918 6),Z3382,Z633⟩,⟨Z1043,(R u12 Z2242 12),Z3758,Z1043⟩,⟨Z1393,Z2467,Z4037,Z1393⟩⟩,⟨⟨(R u70 Z279 70),(R u1 Z1644 1),(R u57 Z3112 57),(R u70 Z279 70)⟩,⟨(R u71 Z714 71),(R u7 Z1968 7),Z3495,(R u71 Z714 71)⟩,⟨(R u70 Z1099 70),Z2329,Z3841,(R u70 Z1099 70)⟩,⟨(R Z1478 u125 125),(R (R Z2593 u116 116) u122 122),(R Z4062 u127 127),(R Z1478 u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1741,(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u65 Z830 65),(R u57 Z2072 57),Z3613,(R u65 Z830 65)⟩,⟨(R u56 Z1172 56),Z2357,Z3879,(R u56 Z1172 56)⟩,⟨Z1499,Z2726,(R Z4099 u124 124),Z1499⟩⟩,⟨⟨(R u12 Z553 12),(R Z1874 u5 5),Z3323,(R u12 Z553 12)⟩,⟨(R u91 Z935 91),(R (R u43 Z2191 43) u59 59),Z3707,(R u91 Z935 91)⟩,⟨(R Z1295 u58 58),Z2385,(R Z3933 u124 124),(R Z1295 u58 58)⟩,⟨Z1526,Z2786,(R Z4134 u115 115),Z1526⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1609 u64 64),(R u56 (R u52 Z2872 52) 56),(R Z4161 u127 127)⟩,⟨Z656,(R u6 Z1925 6),Z3390,Z656⟩,⟨(R Z1053 u69 69),Z2280,Z3801,(R Z1053 u69 69)⟩,⟨(R u91 Z1403 91),(R u57 Z2499 57),(R Z4042 u115 115),(R u91 Z1403 91)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R u65 Z1673 65),(R u57 Z3122 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u71 Z732 71),(R u71 Z1999 71),Z3524,(R u71 Z732 71)⟩,⟨(R u7 Z1113 7),Z2334,Z3860,(R u7 Z1113 7)⟩,⟨Z1482,(R u56 (R u52 Z2652 52) 56),Z4082,Z1482⟩⟩,⟨⟨Z421,(R u43 Z1760 43),(R (R Z3233 u59 59) u64 64),Z421⟩,⟨Z856,Z2117,Z3619,Z856⟩,⟨Z1194,Z2361,Z3883,Z1194⟩,⟨Z1511,(R (R Z2751 u113 113) u125 125),Z4106,Z1511⟩⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z1884,Z3331,(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨(R Z1003 u116 116),(R u43 Z2226 43),Z3715,(R Z1003 u116 116)⟩,⟨(R (R Z1319 u89 89) u122 122),(R u43 Z2394 43),(R Z3974 u124 124),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1532,Z2797,(R Z4141 u115 115),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1543,(R u56 Z2811 56),(R Z4147 u115 115)⟩,⟨Z613,Z1895,Z3353,Z613⟩,⟨Z1022,(R u43 Z2231 43),Z3735,Z1022⟩,⟨Z1375,Z2412,(R Z4004 u115 115),Z1375⟩⟩,⟨⟨(R Z189 u76 76),Z1626,(R u57 Z2927 57),(R Z189 u76 76)⟩,⟨(R u70 Z670 70),(R u70 Z1947 70),Z3445,(R u70 Z670 70)⟩,⟨(R u6 Z1073 6),Z2302,Z3827,(R u6 Z1073 6)⟩,⟨Z1433,(R u52 Z2554 52),Z4049,Z1433⟩⟩,⟨⟨(R u71 Z312 71),Z1716,(R (R Z3180 u58 58) u64 64),(R u71 Z312 71)⟩,⟨(R Z763 u15 15),(R u56 Z2025 56),Z3569,(R Z763 u15 15)⟩,⟨(R u7 Z1130 7),Z2340,Z3868,(R u7 Z1130 7)⟩,⟨Z1488,(R u56 (R u52 Z2664 52) 56),Z4088,Z1488⟩⟩,⟨⟨Z454,Z1800,(R (R (R Z3311 u120 120) u124 124) u127 127),Z454⟩,⟨Z884,Z2158,Z3651,Z884⟩,⟨(R u57 Z1225 57),Z2369,Z3911,(R u57 Z1225 57)⟩,⟨Z1517,(R u56 Z2756 56),Z4116,Z1517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1562,Z2818,(R Z4152 u127 127)⟩,⟨Z622,Z1905,Z3376,Z622⟩,⟨Z1035,(R u12 Z2236 12),Z3752,Z1035⟩,⟨Z1390,(R Z2458 u64 64),Z4034,Z1390⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1636,(R u57 Z3106 57),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z677 70),Z1952,Z3488,(R u70 Z677 70)⟩,⟨(R u70 Z1091 70),(R Z2326 u125 125),Z3835,(R u70 Z1091 70)⟩,⟨Z1453,(R (R (R Z2589 u113 113) u116 116) u122 122),Z4058,Z1453⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1731,Z3199,(R u7 (R u6 Z317 6) 7)⟩,⟨(R u1 Z809 1),Z2048,Z3593,(R u1 Z809 1)⟩,⟨(R u71 Z1152 71),Z2348,Z3876,(R u71 Z1152 71)⟩,⟨Z1493,Z2707,Z4095,Z1493⟩⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z1863,Z3319,(R u12 (R u11 Z528 11) 12)⟩,⟨Z925,(R (R Z2167 u105 105) u122 122),Z3689,Z925⟩,⟨(R Z1292 u58 58),Z2377,(R Z3927 u115 115),(R Z1292 u58 58)⟩,⟨Z1522,(R u56 Z2768 56),Z4121,Z1522⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u91 Z1571 91),(R (R (R Z2857 u115 115) u120 120) u127 127),(R (R Z4157 u115 115) u127 127)⟩,⟨(R u6 Z642 6),(R u6 Z1920 6),Z3384,(R u6 Z642 6)⟩,⟨Z1045,Z2260,Z3759,Z1045⟩,⟨(R u12 Z1394 12),Z2468,Z4039,(R u12 Z1394 12)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u1 Z1647 1),(R u57 Z3116 57),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z720 71),(R u7 Z1977 7),Z3517,(R u71 Z720 71)⟩,⟨(R u70 Z1100 70),Z2330,Z3854,(R u70 Z1100 70)⟩,⟨(R (R Z1479 u89 89) u125 125),(R u52 Z2597 52),Z4077,(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1746,(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z840 u89 89) u113 113),(R u57 (R u43 Z2076 43) 57),Z3614,(R (R Z840 u89 89) u113 113)⟩,⟨(R u56 Z1178 56),Z2358,Z3880,(R u56 Z1178 56)⟩,⟨Z1500,Z2736,Z4100,Z1500⟩⟩,⟨⟨Z580,Z1880,Z3325,Z580⟩,⟨(R Z947 u115 115),Z2223,Z3708,(R Z947 u115 115)⟩,⟨Z1312,(R u43 Z2387 43),(R Z3934 u124 124),Z1312⟩,⟨Z1528,Z2787,Z4135,Z1528⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1610 u64 64),(R u56 Z2875 56),(R Z4165 u124 124)⟩,⟨(R u70 Z661 70),(R u70 Z1935 70),Z3437,(R u70 Z661 70)⟩,⟨(R u6 Z1060 6),Z2283,Z3803,(R u6 Z1060 6)⟩,⟨(R u91 Z1406 91),(R u57 Z2502 57),Z4043,(R u91 Z1406 91)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1687 u105 105) u113 113),(R u57 Z3123 57),(R u71 Z308 71)⟩,⟨(R u12 Z751 12),(R u71 Z2000 71),Z3546,(R u12 Z751 12)⟩,⟨(R u7 Z1118 7),Z2335,Z3861,(R u7 Z1118 7)⟩,⟨Z1483,(R u56 (R u52 Z2653 52) 56),Z4083,Z1483⟩⟩,⟨⟨(R u12 Z433 12),(R u43 Z1763 43),(R (R Z3234 u59 59) u64 64),(R u12 Z433 12)⟩,⟨Z860,Z2124,Z3620,Z860⟩,⟨Z1200,Z2362,Z3884,Z1200⟩,⟨Z1512,(R (R Z2752 u113 113) u125 125),(R Z4107 u115 115),Z1512⟩⟩,⟨⟨(R (R (R Z606 u5 5) u9 9) u15 15),Z1886,Z3333,(R (R (R Z606 u5 5) u9 9) u15 15)⟩,⟨Z1004,(R u43 (R u12 Z2227 12) 43),Z3716,Z1004⟩,⟨(R (R Z1320 u89 89) u122 122),Z2396,Z3982,(R (R Z1320 u89 89) u122 122)⟩,⟨Z1533,(R Z2803 u120 120),Z4142,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1549,(R u56 Z2814 56),Z4148⟩,⟨Z616,(R Z1900 u69 69),Z3372,Z616⟩,⟨(R Z1025 u5 5),(R u43 (R u12 Z2232 12) 43),Z3737,(R Z1025 u5 5)⟩,⟨(R u12 Z1387 12),(R (R Z2433 u107 107) u127 127),(R Z4009 u124 124),(R u12 Z1387 12)⟩⟩,⟨⟨(R u6 Z255 6),Z1628,(R u57 Z2928 57),(R u6 Z255 6)⟩,⟨(R u70 Z673 70),(R u70 Z1949 70),Z3446,(R u70 Z673 70)⟩,⟨(R u6 Z1076 6),Z2311,Z3829,(R u6 Z1076 6)⟩,⟨Z1450,(R u52 Z2557 52),Z4050,Z1450⟩⟩,⟨⟨(R u71 Z313 71),Z1722,(R (R Z3181 u58 58) u64 64),(R u71 Z313 71)⟩,⟨(R Z787 u76 76),(R u56 Z2028 56),Z3570,(R Z787 u76 76)⟩,⟨(R u71 Z1139 71),Z2341,Z3873,(R u71 Z1139 71)⟩,⟨Z1490,(R u56 (R u52 Z2665 52) 56),(R Z4089 u127 127),Z1490⟩⟩,⟨⟨Z466,Z1852,(R (R (R Z3315 u120 120) u124 124) u127 127),Z466⟩,⟨Z886,Z2161,Z3661,Z886⟩,⟨(R u57 Z1234 57),Z2371,Z3917,(R u57 Z1234 57)⟩,⟨Z1518,(R u56 Z2757 56),(R Z4117 u115 115),Z1518⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1563,Z2823,(R Z4153 u115 115)⟩,⟨Z625,(R u6 Z1912 6),Z3378,Z625⟩,⟨Z1037,(R u12 Z2239 12),Z3756,Z1037⟩,⟨(R u12 Z1391 12),(R Z2460 u64 64),Z4035,(R u12 Z1391 12)⟩⟩,⟨⟨(R u70 Z277 70),Z1638,(R u57 Z3110 57),(R u70 Z277 70)⟩,⟨(R u70 Z679 70),(R u7 Z1965 7),Z3489,(R u70 Z679 70)⟩,⟨(R u70 Z1093 70),(R (R Z2327 u105 105) u125 125),Z3837,(R u70 Z1093 70)⟩,⟨(R (R Z1476 u89 89) u125 125),(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4060 u124 124),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1733,(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u1 Z811 1),(R u57 (R u43 Z2067 43) 57),Z3596,(R u1 Z811 1)⟩,⟨(R u71 Z1156 71),Z2351,Z3877,(R u71 Z1156 71)⟩,⟨Z1494,Z2721,(R Z4096 u115 115),Z1494⟩⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z1866,Z3320,(R u12 (R u11 Z530 11) 12)⟩,⟨(R u91 Z926 91),(R (R Z2168 u105 105) u122 122),Z3690,(R u91 Z926 91)⟩,⟨(R Z1293 u58 58),Z2382,(R Z3928 u115 115),(R Z1293 u58 58)⟩,⟨Z1523,Z2784,(R Z4122 u127 127),Z1523⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u91 Z1572 91),(R u56 (R u52 Z2865 52) 56),(R Z4159 u124 124)⟩,⟨(R u6 Z648 6),(R u6 Z1923 6),Z3385,(R u6 Z648 6)⟩,⟨Z1048,(R (R (R Z2274 u76 76) u107 107) u124 124),Z3762,Z1048⟩,⟨(R u12 Z1395 12),Z2478,Z4040,(R u12 Z1395 12)⟩⟩,⟨⟨(R u7 Z286 7),(R u1 Z1653 1),(R u57 Z3117 57),(R u7 Z286 7)⟩,⟨(R u71 Z726 71),(R u7 Z1978 7),Z3519,(R u71 Z726 71)⟩,⟨(R u70 Z1102 70),Z2332,Z3858,(R u70 Z1102 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2606,Z4079,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z399 65),Z1747,Z3231,(R u65 Z399 65)⟩,⟨Z845,(R u57 (R u43 Z2078 43) 57),Z3615,Z845⟩,⟨(R u56 Z1181 56),Z2359,Z3881,(R u56 Z1181 56)⟩,⟨Z1509,(R (R Z2747 u113 113) u125 125),(R Z4101 u127 127),Z1509⟩⟩,⟨⟨Z590,Z1881,Z3327,Z590⟩,⟨Z951,(R u43 Z2224 43),Z3710,Z951⟩,⟨(R (R Z1317 u89 89) u122 122),(R u43 Z2388 43),Z3964,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1529,Z2788,(R Z4137 u124 124),Z1529⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1611 u64 64),(R (R u56 Z2883 56) u64 64),(R (R Z4166 u124 124) u127 127)⟩,⟨(R u70 Z664 70),(R u70 Z1938 70),Z3439,(R u70 Z664 70)⟩,⟨(R u6 Z1063 6),Z2297,Z3805,(R u6 Z1063 6)⟩,⟨Z1412,(R u57 Z2503 57),(R Z4045 u124 124),Z1412⟩⟩,⟨⟨(R u71 Z309 71),Z1693,(R u57 Z3124 57),(R u71 Z309 71)⟩,⟨(R u12 Z752 12),(R u71 Z2004 71),Z3563,(R u12 Z752 12)⟩,⟨(R u7 Z1120 7),Z2336,Z3862,(R u7 Z1120 7)⟩,⟨Z1485,(R u56 (R u52 Z2654 52) 56),(R Z4084 u115 115),Z1485⟩⟩,⟨⟨(R u12 Z437 12),(R Z1769 u3 3),(R (R Z3236 u59 59) u64 64),(R u12 Z437 12)⟩,⟨Z868,(R Z2138 u58 58),Z3632,Z868⟩,⟨(R Z1212 u120 120),Z2363,Z3885,(R Z1212 u120 120)⟩,⟨Z1513,Z2753,(R Z4110 u124 124),Z1513⟩⟩,⟨⟨Z609,Z1889,Z3337,Z609⟩,⟨Z1006,(R u43 Z2228 43),Z3718,Z1006⟩,⟨(R u123 (R u91 Z1355 91) 123),(R u43 Z2399 43),Z4000,(R u123 (R u91 Z1355 91) 123)⟩,⟨Z1534,Z2806,(R Z4144 u124 124),Z1534⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2458822 ok2458822)
